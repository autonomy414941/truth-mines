import TruthMines.UnconditionalPrimeGaps.ArithmeticProgressionConductorReduction
import TruthMines.UnconditionalPrimeGaps.SiegelZeroWTrickElimination
import TruthMines.UnconditionalPrimeGaps.PerronAndPNT

/-!
# Unconditional Wheel-Excised Bombieri–Vinogradov Theorem

Assembles the analytic number theory pipeline into a **100% unconditional** (zero `sorry`,
zero unproved hypotheses, standard three Lean axioms only) wheel-excised Bombieri–Vinogradov
theorem for primes in arithmetic progressions:

1. `psiAP_sub_thetaAP_le`: elementary prime-power (`k ≥ 2`) bound
   `0 ≤ ψ(Y; q, a) - θ(Y; q, a) ≤ √Y (log₂ Y + 1) log Y`.
2. `sum_psiAP_discrepancy_excised_le_primitive`: conductor reduction over excised moduli
   `q ∈ [1, Q]` satisfying `¬ (p_bad ∣ q)`, preserving `¬ (p_bad ∣ d)` for all small primitive
   conductors `2 ≤ d < Q₁` while bounding `Q₁ ≤ d ≤ Q` via `large_moduli_bombieri_vinogradov_explicit`.
3. `unconditional_wheel_excised_bombieri_vinogradov`: for every wheel threshold `w₀` and exponent
   `A`, for all `X ≥ X₀`, there exists a single prime `p_bad > w₀` (chosen once for `X`) such that
   uniformly across all `Y ∈ [X, 3X]`, all `Q ≤ √X / (log X)^(4A + 580)`, and all coprime residue
   choices `a : ℕ → ℕ`, both the `ψ(Y; q, a)` and `θ(Y; q, a)` discrepancy sums over
   `q ≤ Q` with `¬ (p_bad ∣ q)` are `≤ X / (log X)^A`.
4. `unconditional_divisor_weighted_thetaAP_bv`: Cauchy–Schwarz divisor-multiplicity (`τ(q)^r`) and
   maximum-residue (`max_{\gcd(a,q)=1} |θ(Y; q, a) - Y/φ(q)|`) form directly ready for
   multidimensional Maynard–Tao and tilted Selberg sieves.
-/

set_option autoImplicit false

open scoped BigOperators
open ArithmeticFunction DirichletCharacter Classical

namespace TruthMines.UnconditionalPrimeGaps

/-! ### 1. Prime-only `θ(Y; q, a)` and prime-power discrepancy `ψ - θ` -/

/-- Prime logarithm weight `primeLog n = log n` if `n` is prime, and `0` otherwise. -/
noncomputable def primeLog (n : ℕ) : ℝ :=
  if Nat.Prime n then Real.log (n : ℝ) else 0

lemma primeLog_nonneg (n : ℕ) : 0 ≤ primeLog n := by
  unfold primeLog
  split_ifs with hp
  · exact Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
  · exact le_rfl

lemma primeLog_le_vonMangoldt (n : ℕ) : primeLog n ≤ Λ n := by
  unfold primeLog
  split_ifs with hp
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
  · exact ArithmeticFunction.vonMangoldt_nonneg

lemma primeLog_le_log {n Y : ℕ} (hnY : n ≤ Y) (hY : 1 ≤ Y) :
    primeLog n ≤ Real.log (Y : ℝ) := by
  unfold primeLog
  split_ifs with hp
  · exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hnY)
  · exact Real.log_nonneg (by exact_mod_cast hY)

/-- Chebyshev prime-only counting function in an arithmetic progression:
`θ(X; q, a) = ∑_{1 ≤ p ≤ X, p prime, p ≡ a [MOD q]} log p`. -/
noncomputable def thetaAP (X q a : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Icc 1 X).filter (fun n => n ≡ a [MOD q]), primeLog n

lemma thetaAP_nonneg (X q a : ℕ) : 0 ≤ thetaAP X q a :=
  Finset.sum_nonneg fun n _ => primeLog_nonneg n

lemma thetaAP_modEq_congr {X q a b : ℕ} (hab : a ≡ b [MOD q]) :
    thetaAP X q a = thetaAP X q b := by
  unfold thetaAP
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2.trans hab⟩, fun ⟨h1, h2⟩ => ⟨h1, h2.trans hab.symm⟩⟩

/-- Higher prime powers (`p^k ≤ Y` with `k ≥ 2`) contribute at most
`√Y * (log₂ Y + 1) * log Y` to `ψ(Y; q, a) - θ(Y; q, a)`. -/
lemma psiAP_sub_thetaAP_le (Y q a : ℕ) (hY : 1 ≤ Y) :
    0 ≤ psiAP Y q a - thetaAP Y q a ∧
    psiAP Y q a - thetaAP Y q a ≤
      Real.sqrt (Y : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ) := by
  have hdiff_eq : psiAP Y q a - thetaAP Y q a =
      ∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ a [MOD q]), (Λ n - primeLog n) := by
    unfold psiAP thetaAP
    rw [← Finset.sum_sub_distrib]
  rw [hdiff_eq]
  have hterm_nn : ∀ n : ℕ, 0 ≤ Λ n - primeLog n := fun n =>
    sub_nonneg.mpr (primeLog_le_vonMangoldt n)
  refine ⟨Finset.sum_nonneg fun n _ => hterm_nn n, ?_⟩
  have hsub_all : (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ a [MOD q]), (Λ n - primeLog n)) ≤
      ∑ n ∈ Finset.Icc 1 Y, (Λ n - primeLog n) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n _ _ => hterm_nn n)
  let S : Finset ℕ := (Finset.Icc 1 Y).filter (fun n => IsPrimePow n ∧ ¬ Nat.Prime n)
  have hrew : (∑ n ∈ Finset.Icc 1 Y, (Λ n - primeLog n)) = ∑ n ∈ S, (Λ n - primeLog n) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) (fun n hn hnot => ?_)
    simp only [S, Finset.mem_filter] at hnot
    by_cases hpp : IsPrimePow n
    · have hp : Nat.Prime n := by
        by_contra hnp
        exact hnot ⟨hn, hpp, hnp⟩
      unfold primeLog
      simp [hp, ArithmeticFunction.vonMangoldt_apply_prime hp]
    · have hΛ0 : Λ n = 0 := ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp
      have hnp : ¬ Nat.Prime n := fun hp => hpp hp.isPrimePow
      unfold primeLog
      simp [hΛ0, hnp]
  have hS_sub : S ⊆ (Finset.Icc 1 (Nat.sqrt Y)).biUnion fun p =>
      (Finset.Icc 2 (Nat.log 2 Y + 1)).image (fun k => p ^ k) := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨_, hnY⟩, hpp, hnp⟩
    rw [isPrimePow_nat_iff] at hpp
    rcases hpp with ⟨p, k, hp, hk, rfl⟩
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hnp
      exact hnp hp
    have hp_sq : p * p ≤ Y := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ Y := hnY
    have hp_sqrt : p ≤ Nat.sqrt Y := Nat.le_sqrt.mpr hp_sq
    have hk_hi : k ≤ Nat.log 2 Y + 1 := by
      have h2k : 2 ^ k ≤ Y := (Nat.pow_le_pow_left hp.two_le k).trans hnY
      have := Nat.le_log_of_pow_le (by omega) h2k
      omega
    rw [Finset.mem_biUnion]
    exact ⟨p, Finset.mem_Icc.mpr ⟨hp.pos, hp_sqrt⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_hi⟩, rfl⟩⟩
  have hcard : S.card ≤ Nat.sqrt Y * (Nat.log 2 Y + 1) := by
    calc S.card
        ≤ ((Finset.Icc 1 (Nat.sqrt Y)).biUnion fun p =>
            (Finset.Icc 2 (Nat.log 2 Y + 1)).image (fun k => p ^ k)).card :=
          Finset.card_le_card hS_sub
      _ ≤ ∑ p ∈ Finset.Icc 1 (Nat.sqrt Y),
            ((Finset.Icc 2 (Nat.log 2 Y + 1)).image (fun k => p ^ k)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Finset.Icc 1 (Nat.sqrt Y), (Nat.log 2 Y + 1) := by
          refine Finset.sum_le_sum fun p _ => ?_
          calc ((Finset.Icc 2 (Nat.log 2 Y + 1)).image (fun k => p ^ k)).card
              ≤ (Finset.Icc 2 (Nat.log 2 Y + 1)).card := Finset.card_image_le
            _ ≤ Nat.log 2 Y + 1 := by rw [Nat.card_Icc]; omega
      _ = Nat.sqrt Y * (Nat.log 2 Y + 1) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          have : Nat.sqrt Y + 1 - 1 = Nat.sqrt Y := by omega
          rw [this]
  have hsqrt_le : ((Nat.sqrt Y : ℕ) : ℝ) ≤ Real.sqrt (Y : ℝ) := by
    refine Real.le_sqrt_of_sq_le ?_
    have : Nat.sqrt Y * Nat.sqrt Y ≤ Y := Nat.sqrt_le Y
    have hcast : ((Nat.sqrt Y * Nat.sqrt Y : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast this
    push_cast at hcast
    linarith
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  calc (∑ n ∈ (Finset.Icc 1 Y).filter (fun n => n ≡ a [MOD q]), (Λ n - primeLog n))
      ≤ ∑ n ∈ Finset.Icc 1 Y, (Λ n - primeLog n) := hsub_all
    _ = ∑ n ∈ S, (Λ n - primeLog n) := hrew
    _ ≤ ∑ _n ∈ S, Real.log (Y : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hnY : n ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
        have hΛ : Λ n ≤ Real.log (Y : ℝ) := by
          have h := abs_vonMangoldt_le_log hnY hY
          rwa [Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg] at h
        have hp : 0 ≤ primeLog n := primeLog_nonneg n
        linarith
    _ = (S.card : ℝ) * Real.log (Y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (((Nat.sqrt Y : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ)) * Real.log (Y : ℝ) := by
        have hc : (S.card : ℝ) ≤ ((Nat.sqrt Y : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) := by
          exact_mod_cast hcard
        exact mul_le_mul_of_nonneg_right hc hlogY_nn
    _ ≤ (Real.sqrt (Y : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ)) * Real.log (Y : ℝ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsqrt_le (Nat.cast_nonneg _)) hlogY_nn
    _ = Real.sqrt (Y : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ) := by ring

/-! ### 2. Excised-Modulus Conductor Reduction -/

/-- Summing `abs_psiAP_sub_le_char_sum` over excised moduli
`q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q))` preserves `¬ (p_bad ∣ d)` for every
primitive conductor `d ∈ [2, Q]`. -/
theorem sum_psiAP_discrepancy_excised_le_primitive (Y Q p_bad : ℕ) (hY : 1 ≤ Y)
    (a : ℕ → ℕ)
    (ha : ∀ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)), Nat.Coprime (a q) q) :
    let S_Q : Finset ℕ := (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q))
    (∑ q ∈ S_Q, |psiAP Y q (a q) - psi Y / (Nat.totient q : ℝ)|) ≤
      2 * (Q : ℝ) * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ) +
      (harmonicSum Q) ^ 2 *
        ∑ d ∈ (Finset.Icc 2 Q).filter (fun d => ¬ (p_bad ∣ d)),
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
              ‖∑ n ∈ Finset.Icc 1 Y, (Λ n : ℂ) * χ (n : ZMod d)‖ := by
  intro S_Q
  let F : ℕ → ℝ := fun d =>
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc 1 Y, (Λ n : ℂ) * χ (n : ZMod d)‖
  have hF_nn : ∀ d, 0 ≤ F d := fun d => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hsum1 : (∑ q ∈ S_Q, |psiAP Y q (a q) - psi Y / (Nat.totient q : ℝ)|) ≤
      (∑ q ∈ S_Q,
        2 * ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ)) +
      (∑ q ∈ S_Q, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors.filter (2 ≤ ·), F d) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun q hq => ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    exact abs_psiAP_sub_le_char_sum Y q (a q) hY hq1 (ha q hq)
  have hlog_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY)
  have herr_sum : (∑ q ∈ S_Q,
        2 * ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ)) ≤
      2 * (Q : ℝ) * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ) := by
    calc (∑ q ∈ S_Q,
          2 * ((Nat.log 2 q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ))
        ≤ ∑ _q ∈ S_Q,
            2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          have hqQ : q ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
          have hlogq : ((Nat.log 2 q + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 Q + 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hqQ) 1
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hlog_nn
      _ = (S_Q.card : ℝ) *
            (2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Q : ℝ) *
            (2 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ)) := by
          have hc : S_Q.card ≤ Q := by
            calc S_Q.card ≤ (Finset.Icc 1 Q).card := Finset.card_filter_le _ _
              _ ≤ Q := by rw [Nat.card_Icc]; omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
      _ = 2 * (Q : ℝ) * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) *
            Real.log (Y : ℝ) := by ring
  let D_exc : Finset ℕ := (Finset.Icc 2 Q).filter (fun d => ¬ (p_bad ∣ d))
  have hswap : (∑ q ∈ S_Q, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors.filter (2 ≤ ·), F d) =
      ∑ d ∈ D_exc,
        (∑ q ∈ S_Q.filter (d ∣ ·), (1 : ℝ) / (Nat.totient q : ℝ)) * F d := by
    have hinner : ∀ q ∈ S_Q,
        ((1 : ℝ) / (Nat.totient q : ℝ)) * (∑ d ∈ q.divisors.filter (2 ≤ ·), F d) =
        ∑ d ∈ D_exc, if d ∣ q then ((1 : ℝ) / (Nat.totient q : ℝ)) * F d else 0 := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq_icc, hndvd_q⟩
      rcases Finset.mem_Icc.mp hq_icc with ⟨hq1, hqQ⟩
      rw [Finset.mul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [D_exc, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hd2⟩
        refine ⟨⟨⟨hd2, (Nat.le_of_dvd (by omega) hdvd).trans hqQ⟩, ?_⟩, hdvd⟩
        exact fun hp_d => hndvd_q (dvd_trans hp_d hdvd)
      · rintro ⟨⟨⟨hd2, _⟩, _⟩, hdvd⟩
        exact ⟨⟨hdvd, by omega⟩, hd2⟩
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_filter, Finset.sum_mul]
  have hdiv_bound : ∀ d ∈ D_exc,
      (∑ q ∈ S_Q.filter (d ∣ ·), (1 : ℝ) / (Nat.totient q : ℝ)) ≤
      (harmonicSum Q) ^ 2 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by
    intro d hd
    have hd2 : 2 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hphid_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    let T : Finset ℕ := (Finset.Icc 1 Q).filter (d ∣ ·)
    have hsub_T : S_Q.filter (d ∣ ·) ⊆ T := by
      intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hqS, hdvd⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hqS).1, hdvd⟩
    have hpt : ∀ q ∈ T, (1 : ℝ) / (Nat.totient q : ℝ) ≤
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
      rw [one_div_mul_one_div, div_le_div_iff₀ hphiq_pos (mul_pos hphid_pos hphim_pos),
        one_mul, one_mul]
      exact hsm
    have hinj : Set.InjOn (fun q => q / d) (T : Set ℕ) := by
      intro q₁ hq₁ q₂ hq₂ heq
      dsimp only at heq
      have h1 : d ∣ q₁ := (Finset.mem_filter.mp hq₁).2
      have h2 : d ∣ q₂ := (Finset.mem_filter.mp hq₂).2
      rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2, heq]
    have himg_sub : T.image (fun q => q / d) ⊆ Finset.Icc 1 Q := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨q, hq, rfl⟩
      have hq_mem := Finset.mem_filter.mp hq
      have hq_icc := Finset.mem_Icc.mp hq_mem.1
      exact Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hq_mem.2) (by omega),
         (Nat.div_le_self q d).trans hq_icc.2⟩
    calc (∑ q ∈ S_Q.filter (d ∣ ·), (1 : ℝ) / (Nat.totient q : ℝ))
        ≤ ∑ q ∈ T, (1 : ℝ) / (Nat.totient q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_T (fun _ _ _ => by positivity)
      _ ≤ ∑ q ∈ T, ((1 : ℝ) / (Nat.totient d : ℝ)) * ((1 : ℝ) / (Nat.totient (q / d) : ℝ)) :=
          Finset.sum_le_sum hpt
      _ = ((1 : ℝ) / (Nat.totient d : ℝ)) * ∑ q ∈ T, (1 : ℝ) / (Nat.totient (q / d) : ℝ) := by
          rw [← Finset.mul_sum]
      _ = ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ m ∈ T.image (fun q => q / d), (1 : ℝ) / (Nat.totient m : ℝ) := by
          rw [Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
      _ ≤ ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ m ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient m : ℝ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity))
            (by positivity)
      _ ≤ ((1 : ℝ) / (Nat.totient d : ℝ)) * (harmonicSum Q) ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_totient_le Q) (by positivity)
      _ = (harmonicSum Q) ^ 2 * ((1 : ℝ) / (Nat.totient d : ℝ)) := by ring
  have hmain_sum : (∑ q ∈ S_Q, ((1 : ℝ) / (Nat.totient q : ℝ)) *
        ∑ d ∈ q.divisors.filter (2 ≤ ·), F d) ≤
      (harmonicSum Q) ^ 2 * ∑ d ∈ D_exc, ((1 : ℝ) / (Nat.totient d : ℝ)) * F d := by
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    calc (∑ q ∈ S_Q.filter (d ∣ ·), (1 : ℝ) / (Nat.totient q : ℝ)) * F d
        ≤ ((harmonicSum Q) ^ 2 * ((1 : ℝ) / (Nat.totient d : ℝ))) * F d :=
          mul_le_mul_of_nonneg_right (hdiv_bound d hd) (hF_nn d)
      _ = (harmonicSum Q) ^ 2 * (((1 : ℝ) / (Nat.totient d : ℝ)) * F d) := by ring
  exact hsum1.trans (add_le_add herr_sum hmain_sum)

/-! ### 3. Nested Square-Root Power-Saving & Conductor-Range Helpers -/

private lemma sqrt_exp_eq (z : ℝ) : Real.sqrt (Real.exp z) = Real.exp (z / 2) := by
  have h : Real.exp z = (Real.exp (z / 2)) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [h, Real.sqrt_sq (Real.exp_pos _).le]

private lemma fourth_iter_sqrt_eq_exp {x : ℝ} (hx : 0 < x) :
    Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt x))) = Real.exp (Real.log x / 16) := by
  conv_lhs => rw [← Real.exp_log hx]
  rw [sqrt_exp_eq, sqrt_exp_eq, sqrt_exp_eq, sqrt_exp_eq]
  ring_nf

private lemma exists_r16_dominating_log_pow (M Q_min : ℕ) :
    ∃ X_dom : ℕ, 32 ≤ X_dom ∧ ∀ {X : ℕ}, X_dom ≤ X →
      100000 ≤ Real.log (X : ℝ) ∧
      ((Q_min + 4 : ℕ) : ℝ) < Real.log (X : ℝ) ∧
      100000 * (Real.log (X : ℝ)) ^ M ≤
        Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (X : ℝ)))) := by
  let B : ℝ := 16 * ((M + 1 : ℕ) : ℝ)
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let C_exp : ℝ := 100000 * B ^ (M + 1) + ((Q_min + 4 : ℕ) : ℝ) + 100000
  have hBM_nn : 0 ≤ 100000 * B ^ (M + 1) := mul_nonneg (by norm_num) (pow_nonneg hB_pos.le _)
  let X_dom : ℕ := max 32 (⌈Real.exp C_exp⌉₊ + 2)
  refine ⟨X_dom, le_max_left _ _, fun {X} hX => ?_⟩
  have hX32 : 32 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_exp : Real.exp C_exp < (X : ℝ) := by
    have h1 : ⌈Real.exp C_exp⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX
    have hc : ((⌈Real.exp C_exp⌉₊ + 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    push_cast at hc
    linarith [Nat.le_ceil (Real.exp C_exp)]
  have hu_gt : C_exp < Real.log (X : ℝ) := by
    rw [← Real.log_exp C_exp]
    exact Real.log_lt_log (Real.exp_pos _) hX_exp
  have hQ_nn : (0 : ℝ) ≤ ((Q_min + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hu_big : 100000 ≤ Real.log (X : ℝ) := by
    dsimp [C_exp] at hu_gt
    linarith only [hu_gt, hBM_nn, hQ_nn]
  have hu_Q : ((Q_min + 4 : ℕ) : ℝ) < Real.log (X : ℝ) := by
    dsimp [C_exp] at hu_gt
    linarith only [hu_gt, hBM_nn]
  refine ⟨hu_big, hu_Q, ?_⟩
  rw [fourth_iter_sqrt_eq_exp hX_pos]
  let u : ℝ := Real.log (X : ℝ)
  have hu_nn : 0 ≤ u := by dsimp [u]; linarith only [hu_big]
  have hp := pow_le_exp_of_nonneg (by positivity : 0 ≤ u / 16) (M + 1) (by omega)
  have hrew : (u / 16 / ((M + 1 : ℕ) : ℝ)) ^ (M + 1) = (u / B ^ (M + 1)) * u ^ M := by
    dsimp [B]
    rw [div_div, div_pow, pow_succ']
    ring
  rw [hrew] at hp
  have hu_coeff : (100000 : ℝ) ≤ u / B ^ (M + 1) := by
    rw [le_div_iff₀ (pow_pos hB_pos _)]
    dsimp [u]
    dsimp [C_exp] at hu_gt
    linarith only [hu_gt, hQ_nn]
  exact (mul_le_mul_of_nonneg_right hu_coeff (pow_nonneg hu_nn M)).trans hp

private lemma nat_log_two_succ_le_three_log {Y : ℕ} (hY : 16 ≤ Y) :
    ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤ 3 * Real.log (Y : ℝ) := by
  have hlogY_ge2 : 2 ≤ Real.log (Y : ℝ) :=
    two_le_log_sixteen.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hY))
  have hpow : 2 ^ Nat.log 2 Y ≤ Y := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2 : ℝ) ^ Nat.log 2 Y ≤ (Y : ℝ) := by exact_mod_cast hpow
  have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 Y) ≤ Real.log (Y : ℝ) :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at h1
  have h2 : (1 / 2 : ℝ) * (Nat.log 2 Y : ℝ) ≤ (Nat.log 2 Y : ℝ) * Real.log 2 := by
    have := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg (Nat.log 2 Y))
    linarith
  have h3 : (Nat.log 2 Y : ℝ) ≤ 2 * Real.log (Y : ℝ) := by linarith
  push_cast
  linarith

/-- Small excised conductors `2 ≤ d ≤ min Q (Q₁ - 1)` bounded via zero-free character sum bound. -/
private lemma small_excised_conductors_bound (A E X Y Q Q₁ p_bad : ℕ)
    (hAE : A + 10 ≤ E) (hX_pos : (0 : ℝ) < (X : ℝ))
    (hu_big : 100000 ≤ Real.log (X : ℝ))
    (hXR_le_YR : (X : ℝ) ≤ (Y : ℝ)) (hYR_le_3XR : (Y : ℝ) ≤ 3 * (X : ℝ))
    (hQ₁_ge1 : 1 ≤ Q₁) (hQ₁_hi : (Q₁ : ℝ) ≤ (Real.log (X : ℝ)) ^ E)
    (hHQ2_le : (harmonicSum Q) ^ 2 ≤ (Real.log (X : ℝ)) ^ 4)
    (hzfr_pbad : ∀ {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d),
      χ ≠ 1 → χ.conductor ≤ Q₁ → ¬ (p_bad ∣ χ.conductor) →
      ∀ {s : ℂ}, 1 - cZFR / (2 * logScale Q₁ s.im) ≤ s.re → LFunction χ s ≠ 0)
    (hzfr_sum : ∀ {d : ℕ} [NeZero d], 2 ≤ d →
      (d : ℝ) ≤ (Real.log (Y : ℝ)) ^ E →
      (Q₁ : ℝ) ≤ (Real.log (Y : ℝ)) ^ E →
      ∀ (χ : DirichletCharacter ℂ d), χ ≠ 1 →
        (∀ z : ℂ, 1 - cZFR / (2 * logScale Q₁ z.im) ≤ z.re → LFunction χ z ≠ 0) →
        ‖∑ n ∈ Finset.Icc 1 Y, (Λ n : ℂ) * χ (n : ZMod d)‖ ≤
          10 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * E)) :
    (harmonicSum Q) ^ 2 *
      (∑ d ∈ (Finset.Icc 2 (min Q (Q₁ - 1))).filter (fun d => ¬ (p_bad ∣ d)),
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 Y, (Λ n : ℂ) * χ (n : ZMod d)‖) ≤
    (X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2) := by
  let u : ℝ := Real.log (X : ℝ)
  have hu_pos : 0 < u := by dsimp [u]; linarith only [hu_big]
  have hu_ge1 : (1 : ℝ) ≤ u := by dsimp [u]; linarith only [hu_big]
  have hlogY_ge_u : u ≤ Real.log (Y : ℝ) := Real.log_le_log hX_pos hXR_le_YR
  let D_sm : Finset ℕ := (Finset.Icc 2 (min Q (Q₁ - 1))).filter (fun d => ¬ (p_bad ∣ d))
  let F_Y : ℕ → ℝ := fun d =>
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc 1 Y, (Λ n : ℂ) * χ (n : ZMod d)‖
  have hper_d : ∀ d ∈ D_sm,
      ((1 : ℝ) / (Nat.totient d : ℝ)) * F_Y d ≤ 30 * (X : ℝ) / u ^ (2 * E) := by
    intro d hd
    rcases Finset.mem_filter.mp hd with ⟨hd_icc, hndvd_d⟩
    rcases Finset.mem_Icc.mp hd_icc with ⟨hd2, hd_min⟩
    have hd_le_Q₁ : d ≤ Q₁ := le_trans hd_min (le_trans (min_le_right _ _) (Nat.sub_le Q₁ 1))
    have : NeZero d := ⟨by omega⟩
    have hd_logY : (d : ℝ) ≤ (Real.log (Y : ℝ)) ^ E := by
      calc (d : ℝ) ≤ (Q₁ : ℝ) := by exact_mod_cast hd_le_Q₁
        _ ≤ u ^ E := hQ₁_hi
        _ ≤ (Real.log (Y : ℝ)) ^ E := pow_le_pow_left₀ hu_pos.le hlogY_ge_u _
    have hQ₁_logY : (Q₁ : ℝ) ≤ (Real.log (Y : ℝ)) ^ E :=
      hQ₁_hi.trans (pow_le_pow_left₀ hu_pos.le hlogY_ge_u _)
    have hchar_bound : ∀ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
        ‖∑ n ∈ Finset.Icc 1 Y, (Λ n : ℂ) * χ (n : ZMod d)‖ ≤ 30 * (X : ℝ) / u ^ (2 * E) := by
      intro χ hχ
      have hprim : χ.IsPrimitive := (Finset.mem_filter.mp hχ).2
      have hχ_ne : χ ≠ 1 := by
        intro h1
        rw [DirichletCharacter.isPrimitive_def, h1, DirichletCharacter.conductor_one] at hprim
        omega
      have hcond_eq : χ.conductor = d := hprim
      have h1 : χ.conductor ≤ Q₁ := by rw [hcond_eq]; exact hd_le_Q₁
      have h2 : ¬ (p_bad ∣ χ.conductor) := by rw [hcond_eq]; exact hndvd_d
      have hzfr_χ : ∀ z : ℂ, 1 - cZFR / (2 * logScale Q₁ z.im) ≤ z.re → LFunction χ z ≠ 0 :=
        fun z hz => hzfr_pbad χ hχ_ne h1 h2 hz
      have hb := hzfr_sum hd2 hd_logY hQ₁_logY χ hχ_ne hzfr_χ
      refine hb.trans ?_
      calc 10 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (2 * E)
          ≤ 10 * (3 * (X : ℝ)) / u ^ (2 * E) :=
            div_le_div₀ (by positivity) (by linarith only [hYR_le_3XR])
              (by positivity) (pow_le_pow_left₀ hu_pos.le hlogY_ge_u _)
        _ = 30 * (X : ℝ) / u ^ (2 * E) := by ring
    have hphid_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hcard_prim :
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).card : ℝ) ≤
        (Nat.totient d : ℝ) := by
      have hle : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).card ≤
          Nat.totient d := by
        calc (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).card
            ≤ Fintype.card (DirichletCharacter ℂ d) := Finset.card_filter_le _ _
          _ = Nat.totient d := Nat.card_eq_fintype_card.symm.trans
                (DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d)
      exact_mod_cast hle
    have hFY_le : F_Y d ≤ (Nat.totient d : ℝ) * (30 * (X : ℝ) / u ^ (2 * E)) := by
      calc F_Y d
          ≤ ∑ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
              (30 * (X : ℝ) / u ^ (2 * E)) := Finset.sum_le_sum hchar_bound
        _ = ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive)).card : ℝ) *
              (30 * (X : ℝ) / u ^ (2 * E)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Nat.totient d : ℝ) * (30 * (X : ℝ) / u ^ (2 * E)) :=
            mul_le_mul_of_nonneg_right hcard_prim (by positivity)
    calc ((1 : ℝ) / (Nat.totient d : ℝ)) * F_Y d
        ≤ ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ((Nat.totient d : ℝ) * (30 * (X : ℝ) / u ^ (2 * E))) :=
          mul_le_mul_of_nonneg_left hFY_le (by positivity)
      _ = 30 * (X : ℝ) / u ^ (2 * E) := by field_simp [hphid_pos.ne']
  have hcard_sm : (D_sm.card : ℝ) ≤ u ^ E := by
    have hc : D_sm.card ≤ Q₁ := by
      calc D_sm.card ≤ (Finset.Icc 2 (min Q (Q₁ - 1))).card := Finset.card_filter_le _ _
        _ ≤ Q₁ := by rw [Nat.card_Icc]; omega
    exact (show (D_sm.card : ℝ) ≤ (Q₁ : ℝ) by exact_mod_cast hc).trans hQ₁_hi
  have hsum_sm : (∑ d ∈ D_sm, ((1 : ℝ) / (Nat.totient d : ℝ)) * F_Y d) ≤
      30 * (X : ℝ) / u ^ E := by
    calc (∑ d ∈ D_sm, ((1 : ℝ) / (Nat.totient d : ℝ)) * F_Y d)
        ≤ ∑ _d ∈ D_sm, (30 * (X : ℝ) / u ^ (2 * E)) := Finset.sum_le_sum hper_d
      _ = (D_sm.card : ℝ) * (30 * (X : ℝ) / u ^ (2 * E)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ u ^ E * (30 * (X : ℝ) / u ^ (2 * E)) :=
          mul_le_mul_of_nonneg_right hcard_sm (by positivity)
      _ = 30 * (X : ℝ) / u ^ E := by
          have hp : u ^ (2 * E) = u ^ E * u ^ E := by
            rw [← pow_add, show E + E = 2 * E by omega]
          rw [hp]; field_simp [hu_pos.ne']
  have hu_30 : 30 * (u ^ 4 * u ^ (A + 2)) ≤ u ^ E := by
    calc 30 * (u ^ 4 * u ^ (A + 2))
        ≤ u ^ 1 * (u ^ 4 * u ^ (A + 2)) := by
          rw [pow_one]
          exact mul_le_mul_of_nonneg_right (by dsimp [u]; linarith only [hu_big]) (by positivity)
      _ = u ^ (1 + (4 + (A + 2))) := by simp only [pow_add]
      _ ≤ u ^ E := pow_le_pow_right₀ hu_ge1 (by omega)
  calc (harmonicSum Q) ^ 2 * (∑ d ∈ D_sm, ((1 : ℝ) / (Nat.totient d : ℝ)) * F_Y d)
      ≤ u ^ 4 * (30 * (X : ℝ) / u ^ E) :=
        mul_le_mul hHQ2_le hsum_sm (Finset.sum_nonneg fun d _ => by positivity) (by positivity)
    _ = (X : ℝ) * (30 * u ^ 4) / u ^ E := by ring
    _ ≤ (X : ℝ) / u ^ (A + 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc (X : ℝ) * (30 * u ^ 4) * u ^ (A + 2)
            = (X : ℝ) * (30 * (u ^ 4 * u ^ (A + 2))) := by ring
          _ ≤ (X : ℝ) * u ^ E := mul_le_mul_of_nonneg_left hu_30 hX_pos.le

/-- Large conductors `Q₁ ≤ d ≤ Q` bounded via `large_moduli_bombieri_vinogradov_explicit` with
nested square-root Vaughan parameters `V = √√X`, `U = √V`, `D₀ = ⌊(log X)^(6E)⌋₊`, `K = Q₁`. -/
private lemma large_conductors_specialized_bound (A E X Y Q Q₁ p_bad : ℕ)
    (hAE : A + 145 ≤ E) (hXY : X ≤ Y) (hY3X : Y ≤ 3 * X)
    (hY16 : 16 ≤ Y) (hQ1 : 1 ≤ Q) (hQ₁_ge2 : 2 ≤ Q₁)
    (hX_pos : (0 : ℝ) < (X : ℝ)) (hu_big : 100000 ≤ Real.log (X : ℝ))
    (hQ₁_hi : (Q₁ : ℝ) ≤ (Real.log (X : ℝ)) ^ E)
    (hQ₁_lo : (1 / 2 : ℝ) * (Real.log (X : ℝ)) ^ E ≤ (Q₁ : ℝ))
    (hQ_bound : (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (4 * E))
    (hu_pow_r16 : 100000 * (Real.log (X : ℝ)) ^ (6 * E + 20) ≤
      Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (X : ℝ))))) :
    (harmonicSum Q) ^ 2 *
      (∑ d ∈ (Finset.Icc Q₁ Q).filter (fun d => ¬ (p_bad ∣ d)),
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
            ‖∑ n ∈ Finset.Icc 1 Y, (Λ n : ℂ) * χ (n : ZMod d)‖) ≤
    2 * ((X : ℝ) / (Real.log (X : ℝ)) ^ (A + 2)) := by
  let u : ℝ := Real.log (X : ℝ)
  have hu_pos : 0 < u := by dsimp [u]; linarith only [hu_big]
  have hu_ge1 : (1 : ℝ) ≤ u := by dsimp [u]; linarith only [hu_big]
  let D_lg : Finset ℕ := (Finset.Icc Q₁ Q).filter (fun d => ¬ (p_bad ∣ d))
  let F_Y : ℕ → ℝ := fun d =>
    ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.IsPrimitive),
      ‖∑ n ∈ Finset.Icc 1 Y, (Λ n : ℂ) * χ (n : ZMod d)‖
  by_cases hQ₁Q : Q₁ ≤ Q
  · have hY1 : 1 ≤ Y := by omega
    have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
    have hYR_le_3XR : (Y : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hY3X
    have hlogY_le_2u : Real.log (Y : ℝ) ≤ 2 * u := by
      have h1 : Real.log (Y : ℝ) ≤ Real.log (3 * (X : ℝ)) := Real.log_le_log hY_pos hYR_le_3XR
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
      have hlog3 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
        linarith
      dsimp [u] at h1 ⊢; linarith only [h1, hlog3, hu_big]
    have hQR_le_sqrtX : (Q : ℝ) ≤ Real.sqrt (X : ℝ) :=
      hQ_bound.trans (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hu_ge1))
    have hQ2_le_Y : Q ^ 2 ≤ Y := by
      have hsq : (Q : ℝ) ^ 2 ≤ (X : ℝ) := by
        calc (Q : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg Q) hQR_le_sqrtX 2
          _ = (X : ℝ) := Real.sq_sqrt hX_pos.le
      have hQ2X : Q ^ 2 ≤ X := by exact_mod_cast hsq
      exact le_trans hQ2X hXY
    have hQ_le_Y : Q ≤ Y := le_trans (by nlinarith : Q ≤ Q ^ 2) hQ2_le_Y
    have h3u_le_u2 : 3 * u ≤ u ^ 2 := by dsimp [u]; nlinarith only [hu_big]
    have hHY_le : harmonicSum Y ≤ 3 * u := by
      have h1 := harmonicSum_le_one_add_log Y hY1
      linarith only [h1, hlogY_le_2u, hu_ge1]
    have hHQ2_le : (harmonicSum Q) ^ 2 ≤ u ^ 4 := by
      have h1 := harmonicSum_le_one_add_log Q hQ1
      have h2 : Real.log (Q : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQ_le_Y)
      have hHQ : harmonicSum Q ≤ 3 * u := by linarith only [h1, h2, hlogY_le_2u, hu_ge1]
      calc (harmonicSum Q) ^ 2 ≤ (3 * u) ^ 2 :=
            pow_le_pow_left₀ (harmonicSum_nonneg Q) hHQ 2
        _ ≤ (u ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h3u_le_u2 2
        _ = u ^ 4 := by ring
    have hlog2Y_le : ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤ 6 * u :=
      (nat_log_two_succ_le_three_log hY16).trans (by linarith only [hlogY_le_2u])
    have hlog2Q_le : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 6 * u := by
      have h1 : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 Y + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hQ_le_Y) 1
      exact h1.trans hlog2Y_le
    let r₁₆ : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (X : ℝ))))
    have hr₁₆_exp : r₁₆ = Real.exp (u / 16) := fourth_iter_sqrt_eq_exp hX_pos
    have hr₁₆_pos : 0 < r₁₆ := by rw [hr₁₆_exp]; exact Real.exp_pos _
    have hr₁₆_ge16 : 16 ≤ r₁₆ := by
      rw [hr₁₆_exp]
      have h1 := Real.add_one_le_exp (u / 16)
      dsimp [u] at h1 ⊢; linarith only [h1, hu_big]
    have hr₁₆_pow16 : r₁₆ ^ 16 = (X : ℝ) := by
      rw [hr₁₆_exp]
      have h : (Real.exp (u / 16)) ^ 16 = Real.exp (16 * (u / 16)) :=
        (Real.exp_nat_mul (u / 16) 16).symm
      rw [h, show (16 : ℝ) * (u / 16) = u by ring]
      exact Real.exp_log hX_pos
    have hr₁₆_pow8 : r₁₆ ^ 8 = Real.sqrt (X : ℝ) := by
      have h : (r₁₆ ^ 8) ^ 2 = (X : ℝ) := by
        calc (r₁₆ ^ 8) ^ 2 = r₁₆ ^ 16 := by ring
          _ = (X : ℝ) := hr₁₆_pow16
      rw [← h, Real.sqrt_sq (pow_nonneg hr₁₆_pos.le 8)]
    have hr₁₆_ge_uE : u ^ E ≤ r₁₆ := by
      calc u ^ E ≤ u ^ (6 * E + 20) := pow_le_pow_right₀ hu_ge1 (by omega)
        _ ≤ 100000 * u ^ (6 * E + 20) := by
            have : (0 : ℝ) ≤ u ^ (6 * E + 20) := by positivity
            linarith only [this]
        _ ≤ r₁₆ := hu_pow_r16
    let K : ℕ := Q₁
    let D₀ : ℕ := ⌊u ^ (6 * E)⌋₊
    let S_sqrt : ℕ := Nat.sqrt X
    let V : ℕ := Nat.sqrt S_sqrt
    let U : ℕ := Nat.sqrt V
    have hD₀_hi : (D₀ : ℝ) ≤ u ^ (6 * E) := Nat.floor_le (by positivity)
    have hD₀_lo : (1 / 2 : ℝ) * u ^ (6 * E) ≤ (D₀ : ℝ) := by
      have hlt := Nat.lt_floor_add_one (u ^ (6 * E))
      have hge2 : (2 : ℝ) ≤ u ^ (6 * E) := by
        calc (2 : ℝ) ≤ u := by dsimp [u]; linarith only [hu_big]
          _ = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ (6 * E) := pow_le_pow_right₀ hu_ge1 (by omega)
      linarith only [hlt, hge2]
    have hD₀_ge1 : 1 ≤ D₀ := by
      have h1 : (2 : ℝ) ≤ (D₀ : ℝ) := by
        have : (4 : ℝ) ≤ u ^ (6 * E) := by
          calc (4 : ℝ) ≤ u := by dsimp [u]; linarith only [hu_big]
            _ = u ^ 1 := (pow_one u).symm
            _ ≤ u ^ (6 * E) := pow_le_pow_right₀ hu_ge1 (by omega)
        linarith only [hD₀_lo, this]
      have hnat : 2 ≤ D₀ := by exact_mod_cast h1
      omega
    have hS_hi : (S_sqrt : ℝ) ≤ r₁₆ ^ 8 := by
      rw [hr₁₆_pow8]
      refine Real.le_sqrt_of_sq_le ?_
      have : S_sqrt * S_sqrt ≤ X := Nat.sqrt_le X
      have hc : ((S_sqrt * S_sqrt : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
      push_cast at hc; linarith only [hc]
    have hS_lo : r₁₆ ^ 8 ≤ (S_sqrt : ℝ) + 1 := by
      rw [hr₁₆_pow8]
      have hlt : X < (S_sqrt + 1) * (S_sqrt + 1) := Nat.lt_succ_sqrt X
      have hc : (X : ℝ) ≤ (((S_sqrt + 1) * (S_sqrt + 1) : ℕ) : ℝ) := by exact_mod_cast hlt.le
      push_cast at hc
      have hsq : (X : ℝ) ≤ ((S_sqrt : ℝ) + 1) ^ 2 := by linarith only [hc]
      exact (Real.sqrt_le_sqrt hsq).trans (by rw [Real.sqrt_sq (by positivity)])
    have hV_hi : (V : ℝ) ≤ r₁₆ ^ 4 := by
      have h1 : V * V ≤ S_sqrt := Nat.sqrt_le S_sqrt
      have hc : ((V * V : ℕ) : ℝ) ≤ (S_sqrt : ℝ) := by exact_mod_cast h1
      push_cast at hc
      have h2 : (V : ℝ) ^ 2 ≤ (r₁₆ ^ 4) ^ 2 := by
        have : (r₁₆ ^ 4) ^ 2 = r₁₆ ^ 8 := by ring
        rw [this]; nlinarith only [hc, hS_hi]
      have h3 := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (Nat.cast_nonneg V), Real.sqrt_sq (pow_nonneg hr₁₆_pos.le 4)] at h3
    have hV_lo : r₁₆ ^ 4 ≤ (V : ℝ) + 1 := by
      have hlt : S_sqrt < (V + 1) * (V + 1) := Nat.lt_succ_sqrt S_sqrt
      have hle : S_sqrt + 1 ≤ (V + 1) * (V + 1) := hlt
      have hc : ((S_sqrt + 1 : ℕ) : ℝ) ≤ (((V + 1) * (V + 1) : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hc
      have hsq : (r₁₆ ^ 4) ^ 2 ≤ ((V : ℝ) + 1) ^ 2 := by
        have : (r₁₆ ^ 4) ^ 2 = r₁₆ ^ 8 := by ring
        rw [this]; nlinarith only [hS_lo, hc]
      have h3 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (pow_nonneg hr₁₆_pos.le 4), Real.sqrt_sq (by positivity)] at h3
    have hU_hi : (U : ℝ) ≤ r₁₆ ^ 2 := by
      have h1 : U * U ≤ V := Nat.sqrt_le V
      have hc : ((U * U : ℕ) : ℝ) ≤ (V : ℝ) := by exact_mod_cast h1
      push_cast at hc
      have h2 : (U : ℝ) ^ 2 ≤ (r₁₆ ^ 2) ^ 2 := by
        have : (r₁₆ ^ 2) ^ 2 = r₁₆ ^ 4 := by ring
        rw [this]; nlinarith only [hc, hV_hi]
      have h3 := Real.sqrt_le_sqrt h2
      rwa [Real.sqrt_sq (Nat.cast_nonneg U), Real.sqrt_sq (pow_nonneg hr₁₆_pos.le 2)] at h3
    have hU_lo : r₁₆ ^ 2 ≤ (U : ℝ) + 1 := by
      have hlt : V < (U + 1) * (U + 1) := Nat.lt_succ_sqrt V
      have hle : V + 1 ≤ (U + 1) * (U + 1) := hlt
      have hc : ((V + 1 : ℕ) : ℝ) ≤ (((U + 1) * (U + 1) : ℕ) : ℝ) := by exact_mod_cast hle
      push_cast at hc
      have hsq : (r₁₆ ^ 2) ^ 2 ≤ ((U : ℝ) + 1) ^ 2 := by
        have : (r₁₆ ^ 2) ^ 2 = r₁₆ ^ 4 := by ring
        rw [this]; nlinarith only [hV_lo, hc]
      have h3 := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (pow_nonneg hr₁₆_pos.le 2), Real.sqrt_sq (by positivity)] at h3
    have hr₁₆_2 : 256 ≤ r₁₆ ^ 2 := by nlinarith only [hr₁₆_ge16]
    have hr₁₆_4 : 65536 ≤ r₁₆ ^ 4 := by
      have : r₁₆ ^ 4 = (r₁₆ ^ 2) ^ 2 := by ring
      rw [this]; nlinarith only [hr₁₆_2]
    have hV_half : (1 / 2 : ℝ) * r₁₆ ^ 4 ≤ (V : ℝ) := by linarith only [hV_lo, hr₁₆_4]
    have hV_ge1 : 1 ≤ V := by
      have h1 : (2 : ℝ) ≤ (V : ℝ) := by linarith only [hV_half, hr₁₆_4]
      have hnat : 2 ≤ V := by exact_mod_cast h1
      omega
    have hD₀U : D₀ < U := by
      have h1 : (D₀ : ℝ) + 1 < (U : ℝ) + 1 := by
        have hd_r : (D₀ : ℝ) ≤ r₁₆ := by
          calc (D₀ : ℝ) ≤ u ^ (6 * E) := hD₀_hi
            _ ≤ u ^ (6 * E + 20) := pow_le_pow_right₀ hu_ge1 (by omega)
            _ ≤ 100000 * u ^ (6 * E + 20) := by
                have : (0 : ℝ) ≤ u ^ (6 * E + 20) := by positivity
                linarith only [this]
            _ ≤ r₁₆ := hu_pow_r16
        nlinarith only [hd_r, hU_lo, hr₁₆_ge16]
      have h2 : ((D₀ + 1 : ℕ) : ℝ) < ((U + 1 : ℕ) : ℝ) := by
        push_cast; linarith only [h1]
      have hnat : D₀ + 1 < U + 1 := by exact_mod_cast h2
      omega
    have hU_lt_V : U + 1 ≤ V := by
      have h1 : ((U + 1 : ℕ) : ℝ) ≤ (V : ℝ) := by
        push_cast
        nlinarith only [hU_hi, hV_lo, hr₁₆_2, hr₁₆_4]
      exact_mod_cast h1
    have hVV_le_Y : V * V ≤ Y :=
      le_trans (Nat.sqrt_le S_sqrt) (le_trans (Nat.sqrt_le_self X) hXY)
    have hVY : V ≤ Y := le_trans (Nat.le_mul_of_pos_left V (by omega)) hVV_le_Y
    have hUY : U ≤ Y := le_trans (by omega : U ≤ V) hVY
    have hUVY : U * V ≤ Y :=
      le_trans (Nat.mul_le_mul_right V (by omega : U ≤ V)) hVV_le_Y
    have hUYV : U < Y / V := by
      have hmul : (U + 1) * V ≤ Y :=
        le_trans (Nat.mul_le_mul_right V hU_lt_V) hVV_le_Y
      have hdiv : U + 1 ≤ Y / V := (Nat.le_div_iff_mul_le (by omega : 0 < V)).mpr hmul
      omega
    have hsub_lg : (∑ d ∈ D_lg, ((1 : ℝ) / (Nat.totient d : ℝ)) * F_Y d) ≤
        ∑ d ∈ Finset.Icc Q₁ Q, ((1 : ℝ) / (Nat.totient d : ℝ)) * F_Y d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun d _ _ => by positivity)
    have hbv_lg := large_moduli_bombieri_vinogradov_explicit Y Q₁ Q D₀ U V K
      hY16 hQ₁_ge2 hQ₁Q hQ2_le_Y hD₀_ge1 hD₀U hV_ge1 hUY hVY hUVY hUYV (by omega : 1 ≤ K)
    let P_pref : ℝ :=
      3 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) *
        (40 * Real.log (Y : ℝ) * (harmonicSum Y) ^ 64)
    have hpref_le : (harmonicSum Q) ^ 2 * P_pref ≤ u ^ 138 := by
      have hp1 : 3 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ u ^ 2 := by
        have : 3 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 18 * u := by linarith only [hlog2Q_le]
        dsimp [u] at this ⊢; nlinarith only [this, hu_big]
      have hp2 : ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤ u ^ 2 := by
        dsimp [u] at hlog2Y_le ⊢; nlinarith only [hlog2Y_le, hu_big]
      have hp3 : 40 * Real.log (Y : ℝ) ≤ u ^ 2 := by
        have : 40 * Real.log (Y : ℝ) ≤ 80 * u := by linarith only [hlogY_le_2u]
        dsimp [u] at this ⊢; nlinarith only [this, hu_big]
      have hp4 : (harmonicSum Y) ^ 64 ≤ u ^ 128 := by
        calc (harmonicSum Y) ^ 64 ≤ (3 * u) ^ 64 :=
              pow_le_pow_left₀ (harmonicSum_nonneg Y) hHY_le 64
          _ ≤ (u ^ 2) ^ 64 := pow_le_pow_left₀ (by positivity) h3u_le_u2 64
          _ = u ^ 128 := by rw [← pow_mul]
      have hP_le : P_pref ≤ u ^ 134 := by
        have h12 : (3 * ((Nat.log 2 Q + 1 : ℕ) : ℝ)) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤ u ^ 4 := by
          calc (3 * ((Nat.log 2 Q + 1 : ℕ) : ℝ)) * ((Nat.log 2 Y + 1 : ℕ) : ℝ)
              ≤ u ^ 2 * u ^ 2 := mul_le_mul hp1 hp2 (Nat.cast_nonneg _) (by positivity)
            _ = u ^ 4 := by rw [← pow_add]
        have h34 : (40 * Real.log (Y : ℝ)) * (harmonicSum Y) ^ 64 ≤ u ^ 130 := by
          calc (40 * Real.log (Y : ℝ)) * (harmonicSum Y) ^ 64
              ≤ u ^ 2 * u ^ 128 :=
                mul_le_mul hp3 hp4 (pow_nonneg (harmonicSum_nonneg Y) 64) (by positivity)
            _ = u ^ 130 := by rw [← pow_add]
        calc P_pref
            = ((3 * ((Nat.log 2 Q + 1 : ℕ) : ℝ)) * ((Nat.log 2 Y + 1 : ℕ) : ℝ)) *
                ((40 * Real.log (Y : ℝ)) * (harmonicSum Y) ^ 64) := by dsimp [P_pref]
          _ ≤ u ^ 4 * u ^ 130 := mul_le_mul h12 h34 (by positivity) (by positivity)
          _ = u ^ 134 := by rw [← pow_add]
      calc (harmonicSum Q) ^ 2 * P_pref
          ≤ u ^ 4 * u ^ 134 :=
            mul_le_mul hHQ2_le hP_le (by dsimp [P_pref]; positivity) (by positivity)
        _ = u ^ 138 := by rw [← pow_add]
    have hlead1 : (harmonicSum Q) ^ 2 * ((Q : ℝ) * (V : ℝ) * Real.log (Y : ℝ)) ≤
        (1 / 2 : ℝ) * ((X : ℝ) / u ^ (A + 2)) := by
      have hQV : (Q : ℝ) * (V : ℝ) ≤ (X : ℝ) / r₁₆ := by
        rw [le_div_iff₀ hr₁₆_pos]
        calc (Q : ℝ) * (V : ℝ) * r₁₆
            ≤ r₁₆ ^ 8 * r₁₆ ^ 4 * r₁₆ ^ 4 := by
              have hQ8 : (Q : ℝ) ≤ r₁₆ ^ 8 := by rwa [hr₁₆_pow8]
              have hr1_4 : r₁₆ ≤ r₁₆ ^ 4 := by
                calc r₁₆ = r₁₆ ^ 1 := (pow_one r₁₆).symm
                  _ ≤ r₁₆ ^ 4 := pow_le_pow_right₀ (by linarith only [hr₁₆_ge16]) (by omega)
              exact mul_le_mul
                (mul_le_mul hQ8 hV_hi (Nat.cast_nonneg V) (by positivity))
                hr1_4 hr₁₆_pos.le (by positivity)
          _ = r₁₆ ^ 16 := by ring
          _ = (X : ℝ) := hr₁₆_pow16
      have hu_4 : 4 * u ^ (A + 7) ≤ r₁₆ := by
        have hp : u ^ (A + 7) ≤ u ^ (6 * E + 20) := pow_le_pow_right₀ hu_ge1 (by omega)
        calc 4 * u ^ (A + 7) ≤ 100000 * u ^ (A + 7) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ 100000 * u ^ (6 * E + 20) := mul_le_mul_of_nonneg_left hp (by norm_num)
          _ ≤ r₁₆ := hu_pow_r16
      rw [mul_div_assoc', le_div_iff₀ (by positivity)]
      calc (harmonicSum Q) ^ 2 * ((Q : ℝ) * (V : ℝ) * Real.log (Y : ℝ)) * u ^ (A + 2)
          ≤ u ^ 4 * (((X : ℝ) / r₁₆) * (2 * u)) * u ^ (A + 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            refine mul_le_mul hHQ2_le ?_ (by positivity) (by positivity)
            exact mul_le_mul hQV hlogY_le_2u (Real.log_nonneg (by exact_mod_cast hY1))
              (by positivity)
        _ = ((1 / 2 : ℝ) * (X : ℝ) / r₁₆) * (4 * (u ^ 5 * u ^ (A + 2))) := by
            have : u ^ 5 = u ^ 4 * u := by ring
            rw [this]; ring
        _ = ((1 / 2 : ℝ) * (X : ℝ) / r₁₆) * (4 * u ^ (A + 7)) := by
            rw [← pow_add, show 5 + (A + 2) = A + 7 by omega]
        _ ≤ ((1 / 2 : ℝ) * (X : ℝ) / r₁₆) * r₁₆ :=
            mul_le_mul_of_nonneg_left hu_4 (by positivity)
        _ = (1 / 2 : ℝ) * (X : ℝ) := div_mul_cancel₀ _ hr₁₆_pos.ne'
    have hlead2 : (harmonicSum Q) ^ 2 * (3 * (D₀ : ℝ) * Real.log (Y : ℝ) * (Q : ℝ) ^ 2) ≤
        (1 / 2 : ℝ) * ((X : ℝ) / u ^ (A + 2)) := by
      have hQ2_bound : (Q : ℝ) ^ 2 ≤ (X : ℝ) / u ^ (8 * E) := by
        calc (Q : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ) / u ^ (4 * E)) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg Q) hQ_bound 2
          _ = (Real.sqrt (X : ℝ)) ^ 2 / (u ^ (4 * E)) ^ 2 := div_pow _ _ 2
          _ = (X : ℝ) / u ^ (8 * E) := by
              rw [Real.sq_sqrt hX_pos.le, ← pow_mul, show 4 * E * 2 = 8 * E by omega]
      have h3logY : 3 * Real.log (Y : ℝ) ≤ 6 * u := by linarith only [hlogY_le_2u]
      have hu_12 : 12 * (u ^ 5 * u ^ (6 * E) * u ^ (A + 2)) ≤ u ^ (8 * E) := by
        calc 12 * (u ^ 5 * u ^ (6 * E) * u ^ (A + 2))
            ≤ u ^ 1 * (u ^ 5 * u ^ (6 * E) * u ^ (A + 2)) := by
              rw [pow_one]
              exact mul_le_mul_of_nonneg_right (by dsimp [u]; linarith only [hu_big]) (by positivity)
          _ = u ^ (1 + (5 + 6 * E + (A + 2))) := by simp only [pow_add]
          _ ≤ u ^ (8 * E) := pow_le_pow_right₀ hu_ge1 (by omega)
      calc (harmonicSum Q) ^ 2 * (3 * (D₀ : ℝ) * Real.log (Y : ℝ) * (Q : ℝ) ^ 2)
          = (harmonicSum Q) ^ 2 * ((3 * Real.log (Y : ℝ)) * (D₀ : ℝ) * (Q : ℝ) ^ 2) := by ring
        _ ≤ u ^ 4 * ((6 * u) * u ^ (6 * E) * ((X : ℝ) / u ^ (8 * E))) := by
            refine mul_le_mul hHQ2_le ?_ (by positivity) (by positivity)
            refine mul_le_mul ?_ hQ2_bound (sq_nonneg _) (by positivity)
            exact mul_le_mul h3logY hD₀_hi (Nat.cast_nonneg D₀) (by positivity)
        _ = ((1 / 2 : ℝ) * (X : ℝ)) * (12 * (u ^ 5 * u ^ (6 * E))) / u ^ (8 * E) := by
            have hu5 : u ^ 5 = u ^ 4 * u := by ring
            rw [hu5]; ring
        _ ≤ (1 / 2 : ℝ) * ((X : ℝ) / u ^ (A + 2)) := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
            calc (1 / 2 : ℝ) * (X : ℝ) * (12 * (u ^ 5 * u ^ (6 * E))) * u ^ (A + 2)
                = ((1 / 2 : ℝ) * (X : ℝ)) * (12 * (u ^ 5 * u ^ (6 * E) * u ^ (A + 2))) := by ring
              _ ≤ ((1 / 2 : ℝ) * (X : ℝ)) * u ^ (8 * E) :=
                  mul_le_mul_of_nonneg_left hu_12 (by positivity)
    let M_max : ℝ := ((max (U * V) (Y / V) : ℕ) : ℝ)
    have hsqrtY_le : Real.sqrt (Y : ℝ) ≤ 2 * r₁₆ ^ 8 := by
      rw [hr₁₆_pow8]
      have h1 : (Y : ℝ) ≤ (2 * Real.sqrt (X : ℝ)) ^ 2 := by
        have : (2 * Real.sqrt (X : ℝ)) ^ 2 = 4 * (X : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hX_pos.le]; ring
        rw [this]; linarith only [hYR_le_3XR, hX_pos]
      exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
    have hMmax_Y : M_max * (Y : ℝ) ≤ (5 * r₁₆ ^ 14) ^ 2 := by
      have hUV_r : ((U * V : ℕ) : ℝ) ≤ 6 * r₁₆ ^ 12 := by
        push_cast
        have h1 : (U : ℝ) * (V : ℝ) ≤ r₁₆ ^ 2 * r₁₆ ^ 4 :=
          mul_le_mul hU_hi hV_hi (Nat.cast_nonneg V) (by positivity)
        have h2 : r₁₆ ^ 6 ≤ 6 * r₁₆ ^ 12 := by
          calc r₁₆ ^ 6 ≤ r₁₆ ^ 12 := pow_le_pow_right₀ (by linarith only [hr₁₆_ge16]) (by omega)
            _ ≤ 6 * r₁₆ ^ 12 := by
                have : (0 : ℝ) ≤ r₁₆ ^ 12 := by positivity
                linarith only [this]
        calc (U : ℝ) * (V : ℝ) ≤ r₁₆ ^ 2 * r₁₆ ^ 4 := h1
          _ = r₁₆ ^ 6 := by ring
          _ ≤ 6 * r₁₆ ^ 12 := h2
      have hYV_r : ((Y / V : ℕ) : ℝ) ≤ 6 * r₁₆ ^ 12 := by
        have hdiv_le : ((Y / V : ℕ) : ℝ) * (V : ℝ) ≤ (Y : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self Y V
        have hV_posR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
        have h1 : ((Y / V : ℕ) : ℝ) ≤ (Y : ℝ) / (V : ℝ) := (le_div_iff₀ hV_posR).mpr hdiv_le
        calc ((Y / V : ℕ) : ℝ) ≤ (Y : ℝ) / (V : ℝ) := h1
          _ ≤ (3 * (X : ℝ)) / ((1 / 2 : ℝ) * r₁₆ ^ 4) :=
              div_le_div₀ (by positivity) hYR_le_3XR (by positivity) hV_half
          _ = 6 * r₁₆ ^ 12 := by
              rw [← hr₁₆_pow16]
              have hne : r₁₆ ^ 4 ≠ 0 := pow_ne_zero 4 hr₁₆_pos.ne'
              field_simp [hne]; norm_num
      have hM_le : M_max ≤ 6 * r₁₆ ^ 12 := by
        dsimp [M_max]
        rcases max_choice (U * V) (Y / V) with h | h <;> rw [h]
        · exact hUV_r
        · exact hYV_r
      have hYR_16 : (Y : ℝ) ≤ 3 * r₁₆ ^ 16 := by rwa [hr₁₆_pow16]
      calc M_max * (Y : ℝ)
          ≤ (6 * r₁₆ ^ 12) * (3 * r₁₆ ^ 16) :=
            mul_le_mul hM_le hYR_16 hY_pos.le (by positivity)
        _ = 18 * r₁₆ ^ 28 := by ring
        _ ≤ 25 * r₁₆ ^ 28 :=
            mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hr₁₆_pos.le 28)
        _ = (5 * r₁₆ ^ 14) ^ 2 := by ring
    have hsqrt_MY : Real.sqrt (M_max * (Y : ℝ)) ≤ 5 * r₁₆ ^ 14 :=
      (Real.sqrt_le_sqrt hMmax_Y).trans (by rw [Real.sqrt_sq (by positivity)])
    have hr14_le_Xr : r₁₆ ^ 14 ≤ (X : ℝ) / r₁₆ := by
      rw [le_div_iff₀ hr₁₆_pos, ← hr₁₆_pow16]
      calc r₁₆ ^ 14 * r₁₆ = r₁₆ ^ 15 := by ring
        _ ≤ r₁₆ ^ 16 := pow_le_pow_right₀ (by linarith only [hr₁₆_ge16]) (by omega)
    have hXr_le_XuE : (X : ℝ) / r₁₆ ≤ (X : ℝ) / u ^ E :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) hr₁₆_ge_uE
    have hK2 : (K : ℝ) ^ 2 ≤ u ^ (2 * E) := by
      calc (K : ℝ) ^ 2 ≤ (u ^ E) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg K) hQ₁_hi 2
        _ = u ^ (2 * E) := by rw [← pow_mul, show E * 2 = 2 * E by omega]
    have ht1 : (K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (Y : ℝ) ≤ 2 * ((X : ℝ) / u ^ E) := by
      calc (K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (Y : ℝ)
          ≤ u ^ (2 * E) * (Real.sqrt (X : ℝ) / u ^ (4 * E)) * (2 * r₁₆ ^ 8) := by
            refine mul_le_mul ?_ hsqrtY_le (Real.sqrt_nonneg _) (by positivity)
            exact mul_le_mul hK2 hQ_bound (Nat.cast_nonneg Q) (by positivity)
        _ = 2 * ((X : ℝ) / u ^ (2 * E)) := by
            rw [hr₁₆_pow8]
            have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
              Real.mul_self_sqrt hX_pos.le
            have hp : u ^ (4 * E) = u ^ (2 * E) * u ^ (2 * E) := by
              rw [← pow_add, show 2 * E + 2 * E = 4 * E by omega]
            rw [hp]; field_simp [hu_pos.ne']
            nlinarith only [hsq]
        _ ≤ 2 * ((X : ℝ) / u ^ E) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left hX_pos.le (by positivity)
                (pow_le_pow_right₀ hu_ge1 (by omega)))
              (by norm_num)
    have hsqrtD₀_lo : (1 / 2 : ℝ) * u ^ (3 * E) ≤ Real.sqrt (D₀ : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      calc ((1 / 2 : ℝ) * u ^ (3 * E)) ^ 2 = (1 / 4 : ℝ) * u ^ (6 * E) := by
            rw [mul_pow, ← pow_mul, show 3 * E * 2 = 6 * E by omega]; norm_num
        _ ≤ (1 / 2 : ℝ) * u ^ (6 * E) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (D₀ : ℝ) := hD₀_lo
    have ht2 : (K : ℝ) ^ 2 * (Y : ℝ) / Real.sqrt (D₀ : ℝ) ≤ 6 * ((X : ℝ) / u ^ E) := by
      calc (K : ℝ) ^ 2 * (Y : ℝ) / Real.sqrt (D₀ : ℝ)
          ≤ (u ^ (2 * E) * (3 * (X : ℝ))) / ((1 / 2 : ℝ) * u ^ (3 * E)) :=
            div_le_div₀ (by positivity)
              (mul_le_mul hK2 hYR_le_3XR hY_pos.le (by positivity))
              (by positivity) hsqrtD₀_lo
        _ = 6 * ((X : ℝ) / u ^ E) := by
            have hp : u ^ (3 * E) = u ^ (2 * E) * u ^ E := by
              rw [← pow_add, show 2 * E + E = 3 * E by omega]
            rw [hp]; field_simp [hu_pos.ne']; norm_num
    have ht3 : Real.sqrt (M_max * (Y : ℝ)) ≤ 5 * ((X : ℝ) / u ^ E) := by
      calc Real.sqrt (M_max * (Y : ℝ)) ≤ 5 * r₁₆ ^ 14 := hsqrt_MY
        _ ≤ 5 * ((X : ℝ) / r₁₆) := mul_le_mul_of_nonneg_left hr14_le_Xr (by norm_num)
        _ ≤ 5 * ((X : ℝ) / u ^ E) := mul_le_mul_of_nonneg_left hXr_le_XuE (by norm_num)
    have ht4 : (Y : ℝ) / (Q₁ : ℝ) ≤ 6 * ((X : ℝ) / u ^ E) := by
      calc (Y : ℝ) / (Q₁ : ℝ)
          ≤ (3 * (X : ℝ)) / ((1 / 2 : ℝ) * u ^ E) :=
            div_le_div₀ (by positivity) hYR_le_3XR (by positivity) hQ₁_lo
        _ = 6 * ((X : ℝ) / u ^ E) := by field_simp [hu_pos.ne']; norm_num
    have ht5 : (Y : ℝ) / (K : ℝ) ≤ 6 * ((X : ℝ) / u ^ E) := ht4
    have ht6 : (Y : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) ≤ 6 * ((X : ℝ) / u ^ E) := by
      have h4D₀ : (1 / 2 : ℝ) * u ^ E ≤ Real.sqrt (Real.sqrt (D₀ : ℝ)) := by
        refine Real.le_sqrt_of_sq_le ?_
        have h1 : ((1 / 2 : ℝ) * u ^ E) ^ 2 ≤ (1 / 2 : ℝ) * u ^ (3 * E) := by
          have hp : u ^ (2 * E) ≤ u ^ (3 * E) := pow_le_pow_right₀ hu_ge1 (by omega)
          calc ((1 / 2 : ℝ) * u ^ E) ^ 2 = (1 / 4 : ℝ) * u ^ (2 * E) := by
                rw [mul_pow, ← pow_mul, show E * 2 = 2 * E by omega]; norm_num
            _ ≤ (1 / 2 : ℝ) * u ^ (3 * E) :=
                mul_le_mul (by norm_num) hp (by positivity) (by norm_num)
        exact h1.trans hsqrtD₀_lo
      calc (Y : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ))
          ≤ (3 * (X : ℝ)) / ((1 / 2 : ℝ) * u ^ E) :=
            div_le_div₀ (by positivity) hYR_le_3XR (by positivity) h4D₀
        _ = 6 * ((X : ℝ) / u ^ E) := by field_simp [hu_pos.ne']; norm_num
    have ht7 : Real.sqrt (Y : ℝ) * Real.sqrt (Real.sqrt (M_max * (Y : ℝ))) ≤
        6 * ((X : ℝ) / u ^ E) := by
      have hss : Real.sqrt (Real.sqrt (M_max * (Y : ℝ))) ≤ 3 * r₁₆ ^ 7 := by
        have h1 : Real.sqrt (M_max * (Y : ℝ)) ≤ (3 * r₁₆ ^ 7) ^ 2 := by
          calc Real.sqrt (M_max * (Y : ℝ)) ≤ 5 * r₁₆ ^ 14 := hsqrt_MY
            _ ≤ 9 * r₁₆ ^ 14 :=
                mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hr₁₆_pos.le 14)
            _ = (3 * r₁₆ ^ 7) ^ 2 := by ring
        exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
      have hr15 : r₁₆ ^ 15 = (X : ℝ) / r₁₆ := by
        rw [eq_div_iff hr₁₆_pos.ne', ← hr₁₆_pow16]; ring
      calc Real.sqrt (Y : ℝ) * Real.sqrt (Real.sqrt (M_max * (Y : ℝ)))
          ≤ (2 * r₁₆ ^ 8) * (3 * r₁₆ ^ 7) :=
            mul_le_mul hsqrtY_le hss (Real.sqrt_nonneg _) (by positivity)
        _ = 6 * r₁₆ ^ 15 := by ring
        _ = 6 * ((X : ℝ) / r₁₆) := by rw [hr15]
        _ ≤ 6 * ((X : ℝ) / u ^ E) := mul_le_mul_of_nonneg_left hXr_le_XuE (by norm_num)
    have h7sum :
        (K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (Y : ℝ) +
        (K : ℝ) ^ 2 * (Y : ℝ) / Real.sqrt (D₀ : ℝ) +
        Real.sqrt (M_max * (Y : ℝ)) +
        (Y : ℝ) / (Q₁ : ℝ) +
        (Y : ℝ) / (K : ℝ) +
        (Y : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) +
        Real.sqrt (Y : ℝ) * Real.sqrt (Real.sqrt (M_max * (Y : ℝ))) ≤
        37 * ((X : ℝ) / u ^ E) := by
      linarith only [ht1, ht2, ht3, ht4, ht5, ht6, ht7]
    have hbilin : ((harmonicSum Q) ^ 2 * P_pref) *
        ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (Y : ℝ) +
         (K : ℝ) ^ 2 * (Y : ℝ) / Real.sqrt (D₀ : ℝ) +
         Real.sqrt (M_max * (Y : ℝ)) +
         (Y : ℝ) / (Q₁ : ℝ) +
         (Y : ℝ) / (K : ℝ) +
         (Y : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) +
         Real.sqrt (Y : ℝ) * Real.sqrt (Real.sqrt (M_max * (Y : ℝ)))) ≤
        (X : ℝ) / u ^ (A + 2) := by
      have hu_37 : 37 * (u ^ 138 * u ^ (A + 2)) ≤ u ^ E := by
        calc 37 * (u ^ 138 * u ^ (A + 2))
            ≤ u ^ 1 * (u ^ 138 * u ^ (A + 2)) := by
              rw [pow_one]
              exact mul_le_mul_of_nonneg_right (by dsimp [u]; linarith only [hu_big]) (by positivity)
          _ = u ^ (1 + (138 + (A + 2))) := by simp only [pow_add]
          _ ≤ u ^ E := pow_le_pow_right₀ hu_ge1 (by omega)
      calc ((harmonicSum Q) ^ 2 * P_pref) * _
          ≤ u ^ 138 * (37 * ((X : ℝ) / u ^ E)) :=
            mul_le_mul hpref_le h7sum (by positivity) (by positivity)
        _ = (X : ℝ) * (37 * u ^ 138) / u ^ E := by ring
        _ ≤ (X : ℝ) / u ^ (A + 2) := by
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            calc (X : ℝ) * (37 * u ^ 138) * u ^ (A + 2)
                = (X : ℝ) * (37 * (u ^ 138 * u ^ (A + 2))) := by ring
              _ ≤ (X : ℝ) * u ^ E := mul_le_mul_of_nonneg_left hu_37 hX_pos.le
    have hmul_bv := mul_le_mul_of_nonneg_left (hsub_lg.trans hbv_lg)
      (sq_nonneg (harmonicSum Q))
    have hexpand : (harmonicSum Q) ^ 2 *
        ((Q : ℝ) * (V : ℝ) * Real.log (Y : ℝ) +
         3 * (D₀ : ℝ) * Real.log (Y : ℝ) * (Q : ℝ) ^ 2 +
         3 * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) *
           (40 * Real.log (Y : ℝ) * (harmonicSum Y) ^ 64 *
             ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (Y : ℝ) +
              (K : ℝ) ^ 2 * (Y : ℝ) / Real.sqrt (D₀ : ℝ) +
              Real.sqrt (((max (U * V) (Y / V) : ℕ) : ℝ) * (Y : ℝ)) +
              (Y : ℝ) / (Q₁ : ℝ) +
              (Y : ℝ) / (K : ℝ) +
              (Y : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) +
              Real.sqrt (Y : ℝ) *
                Real.sqrt (Real.sqrt (((max (U * V) (Y / V) : ℕ) : ℝ) * (Y : ℝ)))))) =
        (harmonicSum Q) ^ 2 * ((Q : ℝ) * (V : ℝ) * Real.log (Y : ℝ)) +
        (harmonicSum Q) ^ 2 * (3 * (D₀ : ℝ) * Real.log (Y : ℝ) * (Q : ℝ) ^ 2) +
        ((harmonicSum Q) ^ 2 * P_pref) *
           ((K : ℝ) ^ 2 * (Q : ℝ) * Real.sqrt (Y : ℝ) +
            (K : ℝ) ^ 2 * (Y : ℝ) / Real.sqrt (D₀ : ℝ) +
            Real.sqrt (M_max * (Y : ℝ)) +
            (Y : ℝ) / (Q₁ : ℝ) +
            (Y : ℝ) / (K : ℝ) +
            (Y : ℝ) / Real.sqrt (Real.sqrt (D₀ : ℝ)) +
            Real.sqrt (Y : ℝ) * Real.sqrt (Real.sqrt (M_max * (Y : ℝ)))) := by
      dsimp [P_pref, M_max]
      generalize (harmonicSum Y) ^ 64 = HY64
      ring
    rw [hexpand] at hmul_bv
    linarith only [hmul_bv, hlead1, hlead2, hbilin]
  · have hempty : (Finset.Icc Q₁ Q).filter (fun d => ¬ (p_bad ∣ d)) = ∅ := by
      ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty,
        iff_false]; omega
    rw [hempty, Finset.sum_empty, mul_zero]
    positivity

/-! ### 4. Full Unconditional Wheel-Excised Bombieri–Vinogradov Theorem -/

/-- **Unconditional Wheel-Excised Bombieri–Vinogradov Theorem (for both `ψ` and `θ`)**:
For every fixed wheel prime threshold `w₀ : ℕ` and every exponent `A : ℕ`, there exists
`X₀ ≥ 32` such that for every `X ≥ X₀`, there exists a single prime `p_bad > w₀` (chosen once
for `X`) such that uniformly for all `Y ∈ [X, 3 * X]`, all `1 ≤ Q` with
`(Q : ℝ) ≤ Real.sqrt X / (Real.log X) ^ (4 * A + 580)`, and all coprime residue choices
`a : ℕ → ℕ`:
- `∑_{q ≤ Q, ¬(p_bad ∣ q)} |ψ(Y; q, a_q) - Y / φ(q)| ≤ X / (log X)^A`, and
- `∑_{q ≤ Q, ¬(p_bad ∣ q)} |θ(Y; q, a_q) - Y / φ(q)| ≤ X / (log X)^A`. -/
theorem unconditional_wheel_excised_bombieri_vinogradov (w₀ A : ℕ) :
    ∃ X₀ : ℕ, 32 ≤ X₀ ∧
      ∀ {X : ℕ}, X₀ ≤ X →
        ∃ p_bad : ℕ, Nat.Prime p_bad ∧ w₀ < p_bad ∧
          ∀ {Y Q : ℕ}, X ≤ Y → Y ≤ 3 * X → 1 ≤ Q →
            (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ (4 * A + 580) →
            ∀ (a : ℕ → ℕ),
              (∀ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
                Nat.Coprime (a q) q) →
              (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
                |psiAP Y q (a q) - (Y : ℝ) / (Nat.totient q : ℝ)|) ≤
                  (X : ℝ) / (Real.log (X : ℝ)) ^ A ∧
              (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
                |thetaAP Y q (a q) - (Y : ℝ) / (Nat.totient q : ℝ)|) ≤
                  (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  rcases exists_excised_prime_gt_wheel_zero_free w₀ with ⟨Q_min, _, hexc⟩
  rcases unconditional_zero_free_char_sum_bound (2 * (A + 145)) (A + 145) with
    ⟨X_zfr, hXzfr32, hzfr_sum⟩
  rcases unconditional_pnt_psiReal_large (A + 8) with ⟨X_pnt, _, hpnt_large⟩
  rcases exists_r16_dominating_log_pow (6 * (A + 145) + 20) Q_min with ⟨X_dom, _, hdom⟩
  let X₀ : ℕ := max (max X_zfr (⌈X_pnt⌉₊ + 2)) X_dom
  have hX₀_32 : 32 ≤ X₀ := le_trans hXzfr32 (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨X₀, hX₀_32, fun {X} hX => ?_⟩
  have hX_zfr : X_zfr ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hX
  have hX_pnt : X_pnt ≤ (X : ℝ) := by
    have h1 : ⌈X_pnt⌉₊ + 2 ≤ X := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hX
    have hc : ((⌈X_pnt⌉₊ + 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    push_cast at hc
    linarith [Nat.le_ceil X_pnt]
  rcases hdom (le_trans (le_max_right _ _) hX) with ⟨hu_big, hu_Qmin, hu_pow_r₁₆⟩
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  let u : ℝ := Real.log (X : ℝ)
  have hu_pos : 0 < u := by dsimp [u]; linarith only [hu_big]
  have hu_ge1 : (1 : ℝ) ≤ u := by dsimp [u]; linarith only [hu_big]
  let Q₁ : ℕ := ⌊u ^ (A + 145)⌋₊
  have hQ₁_real_hi : (Q₁ : ℝ) ≤ u ^ (A + 145) := Nat.floor_le (by positivity)
  have huE_ge_u : u ≤ u ^ (A + 145) := by
    calc u = u ^ 1 := (pow_one u).symm
      _ ≤ u ^ (A + 145) := pow_le_pow_right₀ hu_ge1 (by omega)
  have hQ₁_real_lo : (1 / 2 : ℝ) * u ^ (A + 145) ≤ (Q₁ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (u ^ (A + 145))
    have hge2 : (2 : ℝ) ≤ u ^ (A + 145) :=
      le_trans (by dsimp [u]; linarith only [hu_big]) huE_ge_u
    linarith only [hlt, hge2]
  have hQ_min_le_Q₁ : Q_min ≤ Q₁ := by
    have h1 : ((Q_min + 2 : ℕ) : ℝ) ≤ u ^ (A + 145) := by
      push_cast at hu_Qmin ⊢
      dsimp [u] at huE_ge_u ⊢
      linarith only [hu_Qmin, huE_ge_u]
    have hlt := Nat.lt_floor_add_one (u ^ (A + 145))
    have h2 : ((Q_min + 1 : ℕ) : ℝ) < ((Q₁ + 1 : ℕ) : ℝ) := by
      push_cast at h1 ⊢; linarith only [h1, hlt]
    have hnat : Q_min + 1 < Q₁ + 1 := by exact_mod_cast h2
    omega
  have hQ₁_ge2 : 2 ≤ Q₁ := by
    have h1 : (4 : ℝ) ≤ (Q₁ : ℝ) := by
      calc (4 : ℝ) ≤ (1 / 2 : ℝ) * 100000 := by norm_num
        _ ≤ (1 / 2 : ℝ) * u := by dsimp [u]; linarith only [hu_big]
        _ ≤ (1 / 2 : ℝ) * u ^ (A + 145) := mul_le_mul_of_nonneg_left huE_ge_u (by norm_num)
        _ ≤ (Q₁ : ℝ) := hQ₁_real_lo
    have hnat : 4 ≤ Q₁ := by exact_mod_cast h1
    omega
  rcases hexc hQ_min_le_Q₁ with ⟨p_bad, hp_prime, hp_gt, hzfr_pbad⟩
  refine ⟨p_bad, hp_prime, hp_gt, fun {Y Q} hXY hY3X hQ1 hQ_bound a ha => ?_⟩
  have hY32 : 32 ≤ Y := le_trans (le_trans hX₀_32 hX) hXY
  have hY16 : 16 ≤ Y := by omega
  have hY1 : 1 ≤ Y := by omega
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hXR_le_YR : (X : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hXY
  have hYR_le_3XR : (Y : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hY3X
  let S_Q : Finset ℕ := (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q))
  have hlogY_ge_u : u ≤ Real.log (Y : ℝ) := Real.log_le_log hX_pos hXR_le_YR
  have hlogY_le_2u : Real.log (Y : ℝ) ≤ 2 * u := by
    have h1 : Real.log (Y : ℝ) ≤ Real.log (3 * (X : ℝ)) := Real.log_le_log hY_pos hYR_le_3XR
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    dsimp [u] at h1 ⊢; linarith only [h1, hlog3, hu_big]
  have hQR_le_sqrtX : (Q : ℝ) ≤ Real.sqrt (X : ℝ) :=
    hQ_bound.trans (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hu_ge1))
  have hQ_le_Y : Q ≤ Y := by
    have hsq : (Q : ℝ) ^ 2 ≤ (X : ℝ) := by
      calc (Q : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Q) hQR_le_sqrtX 2
        _ = (X : ℝ) := Real.sq_sqrt hX_pos.le
    have hQ2X : Q ^ 2 ≤ X := by exact_mod_cast hsq
    exact le_trans (le_trans (by nlinarith : Q ≤ Q ^ 2) hQ2X) hXY
  have hHQ2_le : (harmonicSum Q) ^ 2 ≤ u ^ 4 := by
    have h1 := harmonicSum_le_one_add_log Q hQ1
    have h2 : Real.log (Q : ℝ) ≤ Real.log (Y : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQ_le_Y)
    have hHQ : harmonicSum Q ≤ 3 * u := by linarith only [h1, h2, hlogY_le_2u, hu_ge1]
    have h3u : 3 * u ≤ u ^ 2 := by dsimp [u]; nlinarith only [hu_big]
    calc (harmonicSum Q) ^ 2 ≤ (3 * u) ^ 2 :=
          pow_le_pow_left₀ (harmonicSum_nonneg Q) hHQ 2
      _ ≤ (u ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) h3u 2
      _ = u ^ 4 := by ring
  have hlog2Y_le : ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤ 6 * u :=
    (nat_log_two_succ_le_three_log hY16).trans (by linarith only [hlogY_le_2u])
  have hlog2Q_le : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ 6 * u := by
    have h1 : ((Nat.log 2 Q + 1 : ℕ) : ℝ) ≤ ((Nat.log 2 Y + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right (Nat.log_mono_right hQ_le_Y) 1
    exact h1.trans hlog2Y_le
  -- Non-coprime error bound
  have herr_nc_bound :
      2 * (Q : ℝ) * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ) ≤
      (X : ℝ) / u ^ (A + 2) := by
    let r₁₆ : ℝ := Real.sqrt (Real.sqrt (Real.sqrt (Real.sqrt (X : ℝ))))
    have hr₁₆_exp : r₁₆ = Real.exp (u / 16) := fourth_iter_sqrt_eq_exp hX_pos
    have hr₁₆_pos : 0 < r₁₆ := by rw [hr₁₆_exp]; exact Real.exp_pos _
    have hr₁₆_ge1 : 1 ≤ r₁₆ := by
      rw [hr₁₆_exp]
      have h1 := Real.add_one_le_exp (u / 16)
      linarith only [h1, hu_pos]
    have hr₁₆_pow16 : r₁₆ ^ 16 = (X : ℝ) := by
      rw [hr₁₆_exp]
      have h : (Real.exp (u / 16)) ^ 16 = Real.exp (16 * (u / 16)) :=
        (Real.exp_nat_mul (u / 16) 16).symm
      rw [h, show (16 : ℝ) * (u / 16) = u by ring]
      exact Real.exp_log hX_pos
    have hr₁₆_pow8 : r₁₆ ^ 8 = Real.sqrt (X : ℝ) := by
      have h : (r₁₆ ^ 8) ^ 2 = (X : ℝ) := by
        calc (r₁₆ ^ 8) ^ 2 = r₁₆ ^ 16 := by ring
          _ = (X : ℝ) := hr₁₆_pow16
      rw [← h, Real.sqrt_sq (pow_nonneg hr₁₆_pos.le 8)]
    have hQ_r1 : (Q : ℝ) ≤ (X : ℝ) / r₁₆ := by
      rw [le_div_iff₀ hr₁₆_pos]
      calc (Q : ℝ) * r₁₆ ≤ Real.sqrt (X : ℝ) * r₁₆ ^ 8 := by
            refine mul_le_mul hQR_le_sqrtX ?_ hr₁₆_pos.le (Real.sqrt_nonneg _)
            calc r₁₆ = r₁₆ ^ 1 := (pow_one r₁₆).symm
              _ ≤ r₁₆ ^ 8 := pow_le_pow_right₀ hr₁₆_ge1 (by omega)
        _ = r₁₆ ^ 8 * r₁₆ ^ 8 := by rw [hr₁₆_pow8]
        _ = r₁₆ ^ 16 := by ring
        _ = (X : ℝ) := hr₁₆_pow16
    have hprod_logs : ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) *
        Real.log (Y : ℝ) ≤ 72 * u ^ 3 := by
      have h1 : ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤ (6 * u) * (6 * u) :=
        mul_le_mul hlog2Q_le hlog2Y_le (Nat.cast_nonneg _) (by positivity)
      calc ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ)
          ≤ ((6 * u) * (6 * u)) * (2 * u) :=
            mul_le_mul h1 hlogY_le_2u (Real.log_nonneg (by exact_mod_cast hY1)) (by positivity)
        _ = 72 * u ^ 3 := by ring
    have hu_144 : 144 * (u ^ 3 * u ^ (A + 2)) ≤ r₁₆ := by
      have hp : u ^ 3 * u ^ (A + 2) ≤ u ^ (6 * (A + 145) + 20) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ hu_ge1 (by omega)
      calc 144 * (u ^ 3 * u ^ (A + 2))
          ≤ 100000 * (u ^ 3 * u ^ (A + 2)) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ 100000 * u ^ (6 * (A + 145) + 20) := mul_le_mul_of_nonneg_left hp (by norm_num)
        _ ≤ r₁₆ := hu_pow_r₁₆
    rw [le_div_iff₀ (by positivity)]
    calc (2 * (Q : ℝ) * ((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) *
          Real.log (Y : ℝ)) * u ^ (A + 2)
        = (2 * (Q : ℝ)) * (((Nat.log 2 Q + 1 : ℕ) : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) *
          Real.log (Y : ℝ)) * u ^ (A + 2) := by ring
      _ ≤ (2 * ((X : ℝ) / r₁₆)) * (72 * u ^ 3) * u ^ (A + 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (by linarith only [hQ_r1]) hprod_logs (by positivity) (by positivity))
            (by positivity)
      _ = ((X : ℝ) / r₁₆) * (144 * (u ^ 3 * u ^ (A + 2))) := by ring
      _ ≤ ((X : ℝ) / r₁₆) * r₁₆ := mul_le_mul_of_nonneg_left hu_144 (by positivity)
      _ = (X : ℝ) := div_mul_cancel₀ _ hr₁₆_pos.ne'
  -- Small and large excised conductor bounds
  have hsmall_bound := small_excised_conductors_bound A (A + 145) X Y Q Q₁ p_bad
    (by omega) hX_pos hu_big hXR_le_YR hYR_le_3XR (by omega) hQ₁_real_hi hHQ2_le
    (fun χ hχ h1 h2 => hzfr_pbad χ hχ h1 h2)
    (fun hd2 hd_log hQ_log χ hχ hzfr =>
      hzfr_sum (le_trans hX_zfr hXY) hd2 (by omega) hd_log hQ_log χ hχ hzfr)
  have hQ_bound_E : (Q : ℝ) ≤ Real.sqrt (X : ℝ) / u ^ (4 * (A + 145)) := by
    have : 4 * A + 580 = 4 * (A + 145) := by omega
    rwa [← this]
  have hlarge_bound := large_conductors_specialized_bound A (A + 145) X Y Q Q₁ p_bad
    le_rfl hXY hY3X hY16 hQ1 hQ₁_ge2 hX_pos hu_big hQ₁_real_hi hQ₁_real_lo hQ_bound_E hu_pow_r₁₆
  let D_sm : Finset ℕ := (Finset.Icc 2 (min Q (Q₁ - 1))).filter (fun d => ¬ (p_bad ∣ d))
  let D_lg : Finset ℕ := (Finset.Icc Q₁ Q).filter (fun d => ¬ (p_bad ∣ d))
  have hsplit_exc : (Finset.Icc 2 Q).filter (fun d => ¬ (p_bad ∣ d)) = D_sm ∪ D_lg := by
    ext d
    simp only [D_sm, D_lg, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hd2, hdQ⟩, hnd⟩
      by_cases hlt : d ≤ Q₁ - 1
      · exact Or.inl ⟨⟨hd2, le_min hdQ hlt⟩, hnd⟩
      · exact Or.inr ⟨⟨by omega, hdQ⟩, hnd⟩
    · rintro (⟨⟨hd2, hdm⟩, hnd⟩ | ⟨⟨hdQ1, hdQ⟩, hnd⟩)
      · exact ⟨⟨hd2, le_trans hdm (min_le_left _ _)⟩, hnd⟩
      · exact ⟨⟨le_trans hQ₁_ge2 hdQ1, hdQ⟩, hnd⟩
  have hdisj_exc : Disjoint D_sm D_lg := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    have h1 : d ≤ Q₁ - 1 := le_trans (Finset.mem_Icc.mp (Finset.mem_filter.mp hd1).1).2
      (min_le_right _ _)
    have h2 : Q₁ ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd2).1).1
    omega
  have hexc_red := sum_psiAP_discrepancy_excised_le_primitive Y Q p_bad hY1 a ha
  have hpsi_char_sum :
      (∑ q ∈ S_Q, |psiAP Y q (a q) - psi Y / (Nat.totient q : ℝ)|) ≤
      4 * ((X : ℝ) / u ^ (A + 2)) := by
    dsimp only at hexc_red
    rw [hsplit_exc, Finset.sum_union hdisj_exc, mul_add] at hexc_red
    linarith only [hexc_red, herr_nc_bound, hsmall_bound, hlarge_bound]
  -- PNT shift psi Y / φ(q) → Y / φ(q)
  have hpnt_diff :
      (∑ q ∈ S_Q, |psi Y / (Nat.totient q : ℝ) - (Y : ℝ) / (Nat.totient q : ℝ)|) ≤
      (X : ℝ) / u ^ (A + 2) := by
    have hpntY := hpnt_large (le_trans hX_pnt hXR_le_YR)
    rw [psiReal_natCast] at hpntY
    have hpsiY_le : |psi Y - (Y : ℝ)| ≤ 9 * (X : ℝ) / u ^ (A + 8) := by
      refine hpntY.trans ?_
      calc 3 * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (A + 8)
          ≤ 3 * (3 * (X : ℝ)) / u ^ (A + 8) :=
            div_le_div₀ (by positivity) (by linarith only [hYR_le_3XR])
              (by positivity) (pow_le_pow_left₀ hu_pos.le hlogY_ge_u _)
        _ = 9 * (X : ℝ) / u ^ (A + 8) := by ring
    have hsum_phi : (∑ q ∈ S_Q, (1 : ℝ) / (Nat.totient q : ℝ)) ≤ u ^ 4 := by
      calc (∑ q ∈ S_Q, (1 : ℝ) / (Nat.totient q : ℝ))
          ≤ ∑ q ∈ Finset.Icc 1 Q, (1 : ℝ) / (Nat.totient q : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => by positivity)
        _ ≤ (harmonicSum Q) ^ 2 := sum_inv_totient_le Q
        _ ≤ u ^ 4 := hHQ2_le
    have hrew : (∑ q ∈ S_Q, |psi Y / (Nat.totient q : ℝ) - (Y : ℝ) / (Nat.totient q : ℝ)|) =
        |psi Y - (Y : ℝ)| * ∑ q ∈ S_Q, (1 : ℝ) / (Nat.totient q : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      have hq1_m : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [← sub_div, abs_div, abs_of_pos hphi_pos, div_eq_mul_one_div]
    rw [hrew]
    have hu_9 : 9 * (u ^ 4 * u ^ (A + 2)) ≤ u ^ (A + 8) := by
      calc 9 * (u ^ 4 * u ^ (A + 2))
          ≤ u ^ 1 * (u ^ 4 * u ^ (A + 2)) := by
            rw [pow_one]
            exact mul_le_mul_of_nonneg_right (by dsimp [u]; linarith only [hu_big]) (by positivity)
        _ = u ^ (1 + (4 + (A + 2))) := by simp only [pow_add]
        _ ≤ u ^ (A + 8) := pow_le_pow_right₀ hu_ge1 (by omega)
    calc |psi Y - (Y : ℝ)| * (∑ q ∈ S_Q, (1 : ℝ) / (Nat.totient q : ℝ))
        ≤ (9 * (X : ℝ) / u ^ (A + 8)) * u ^ 4 :=
          mul_le_mul hpsiY_le hsum_phi (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (X : ℝ) * (9 * u ^ 4) / u ^ (A + 8) := by ring
      _ ≤ (X : ℝ) / u ^ (A + 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (X : ℝ) * (9 * u ^ 4) * u ^ (A + 2)
              = (X : ℝ) * (9 * (u ^ 4 * u ^ (A + 2))) := by ring
            _ ≤ (X : ℝ) * u ^ (A + 8) := mul_le_mul_of_nonneg_left hu_9 hX_pos.le
  -- Prime-power difference psiAP → thetaAP
  have hpp_diff :
      (∑ q ∈ S_Q, |psiAP Y q (a q) - thetaAP Y q (a q)|) ≤
      (X : ℝ) / u ^ (A + 2) := by
    have hcard_SQ : (S_Q.card : ℝ) ≤ (Q : ℝ) := by
      have hc : S_Q.card ≤ Q := by
        calc S_Q.card ≤ (Finset.Icc 1 Q).card := Finset.card_filter_le _ _
          _ ≤ Q := by rw [Nat.card_Icc]; omega
      exact_mod_cast hc
    have hsqrtY_2 : Real.sqrt (Y : ℝ) ≤ 2 * Real.sqrt (X : ℝ) := by
      have h1 : (Y : ℝ) ≤ (2 * Real.sqrt (X : ℝ)) ^ 2 := by
        have : (2 * Real.sqrt (X : ℝ)) ^ 2 = 4 * (X : ℝ) := by
          rw [mul_pow, Real.sq_sqrt hX_pos.le]; ring
        rw [this]; linarith only [hYR_le_3XR, hX_pos]
      exact (Real.sqrt_le_sqrt h1).trans (by rw [Real.sqrt_sq (by positivity)])
    have hper_q : ∀ q ∈ S_Q,
        |psiAP Y q (a q) - thetaAP Y q (a q)| ≤ 24 * Real.sqrt (X : ℝ) * u ^ 2 := by
      intro q _
      rcases psiAP_sub_thetaAP_le Y q (a q) hY1 with ⟨hnn, hhi⟩
      rw [abs_of_nonneg hnn]
      refine hhi.trans ?_
      have h1 : Real.sqrt (Y : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) ≤
          (2 * Real.sqrt (X : ℝ)) * (6 * u) :=
        mul_le_mul hsqrtY_2 hlog2Y_le (Nat.cast_nonneg _) (by positivity)
      calc Real.sqrt (Y : ℝ) * ((Nat.log 2 Y + 1 : ℕ) : ℝ) * Real.log (Y : ℝ)
          ≤ ((2 * Real.sqrt (X : ℝ)) * (6 * u)) * (2 * u) :=
            mul_le_mul h1 hlogY_le_2u (Real.log_nonneg (by exact_mod_cast hY1)) (by positivity)
        _ = 24 * Real.sqrt (X : ℝ) * u ^ 2 := by ring
    have hu_24 : 24 * (u ^ 2 * u ^ (A + 2)) ≤ u ^ (4 * A + 580) := by
      calc 24 * (u ^ 2 * u ^ (A + 2))
          ≤ u ^ 1 * (u ^ 2 * u ^ (A + 2)) := by
            rw [pow_one]
            exact mul_le_mul_of_nonneg_right (by dsimp [u]; linarith only [hu_big]) (by positivity)
        _ = u ^ (1 + (2 + (A + 2))) := by simp only [pow_add]
        _ ≤ u ^ (4 * A + 580) := pow_le_pow_right₀ hu_ge1 (by omega)
    calc (∑ q ∈ S_Q, |psiAP Y q (a q) - thetaAP Y q (a q)|)
        ≤ ∑ _q ∈ S_Q, (24 * Real.sqrt (X : ℝ) * u ^ 2) := Finset.sum_le_sum hper_q
      _ = (S_Q.card : ℝ) * (24 * Real.sqrt (X : ℝ) * u ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Real.sqrt (X : ℝ) / u ^ (4 * A + 580)) * (24 * Real.sqrt (X : ℝ) * u ^ 2) :=
          mul_le_mul_of_nonneg_right (hcard_SQ.trans hQ_bound) (by positivity)
      _ = (X : ℝ) * (24 * u ^ 2) / u ^ (4 * A + 580) := by
          have hsq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) :=
            Real.mul_self_sqrt hX_pos.le
          have : (Real.sqrt (X : ℝ) / u ^ (4 * A + 580)) * (24 * Real.sqrt (X : ℝ) * u ^ 2) =
              (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * (24 * u ^ 2) / u ^ (4 * A + 580) := by ring
          rw [this, hsq]
      _ ≤ (X : ℝ) / u ^ (A + 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          calc (X : ℝ) * (24 * u ^ 2) * u ^ (A + 2)
              = (X : ℝ) * (24 * (u ^ 2 * u ^ (A + 2))) := by ring
            _ ≤ (X : ℝ) * u ^ (4 * A + 580) := mul_le_mul_of_nonneg_left hu_24 hX_pos.le
  -- Combine
  have hpsi_A2 :
      (∑ q ∈ S_Q, |psiAP Y q (a q) - (Y : ℝ) / (Nat.totient q : ℝ)|) ≤
      5 * ((X : ℝ) / u ^ (A + 2)) := by
    have htri : (∑ q ∈ S_Q, |psiAP Y q (a q) - (Y : ℝ) / (Nat.totient q : ℝ)|) ≤
        (∑ q ∈ S_Q, |psiAP Y q (a q) - psi Y / (Nat.totient q : ℝ)|) +
        (∑ q ∈ S_Q, |psi Y / (Nat.totient q : ℝ) - (Y : ℝ) / (Nat.totient q : ℝ)|) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun q _ =>
        abs_sub_le (psiAP Y q (a q)) (psi Y / (Nat.totient q : ℝ))
          ((Y : ℝ) / (Nat.totient q : ℝ))
    linarith only [htri, hpsi_char_sum, hpnt_diff]
  have h6_le : ∀ {c : ℝ}, 0 ≤ c → c ≤ 6 → c * ((X : ℝ) / u ^ (A + 2)) ≤ (X : ℝ) / u ^ A := by
    intro c _ hc6
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    have hu2 : c ≤ u ^ 2 := by dsimp [u]; nlinarith only [hc6, hu_big]
    calc c * (X : ℝ) * u ^ A = (X : ℝ) * (c * u ^ A) := by ring
      _ ≤ (X : ℝ) * (u ^ 2 * u ^ A) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hu2 (by positivity)) hX_pos.le
      _ = (X : ℝ) * u ^ (A + 2) := by rw [← pow_add, show 2 + A = A + 2 by omega]
  have hpsi_total :
      (∑ q ∈ S_Q, |psiAP Y q (a q) - (Y : ℝ) / (Nat.totient q : ℝ)|) ≤
      (X : ℝ) / u ^ A :=
    hpsi_A2.trans (h6_le (by norm_num) (by norm_num))
  have htheta_total :
      (∑ q ∈ S_Q, |thetaAP Y q (a q) - (Y : ℝ) / (Nat.totient q : ℝ)|) ≤
      (X : ℝ) / u ^ A := by
    have htri : (∑ q ∈ S_Q, |thetaAP Y q (a q) - (Y : ℝ) / (Nat.totient q : ℝ)|) ≤
        (∑ q ∈ S_Q, |psiAP Y q (a q) - thetaAP Y q (a q)|) +
        (∑ q ∈ S_Q, |psiAP Y q (a q) - (Y : ℝ) / (Nat.totient q : ℝ)|) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun q _ => ?_
      rw [abs_sub_comm (psiAP Y q (a q)) (thetaAP Y q (a q))]
      exact abs_sub_le (thetaAP Y q (a q)) (psiAP Y q (a q))
        ((Y : ℝ) / (Nat.totient q : ℝ))
    have htheta_A2 :
        (∑ q ∈ S_Q, |thetaAP Y q (a q) - (Y : ℝ) / (Nat.totient q : ℝ)|) ≤
        6 * ((X : ℝ) / u ^ (A + 2)) := by
      linarith only [htri, hpp_diff, hpsi_A2]
    exact htheta_A2.trans (h6_le (by norm_num) (by norm_num))
  exact ⟨hpsi_total, htheta_total⟩

/-! ### 5. Maximum-Residue Discrepancy and Divisor-Weighted Bombieri–Vinogradov -/

/-- Coprime residue representatives in `[1, q]`. -/
def coprimeResidues (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 q).filter (fun a => Nat.Coprime a q)

lemma coprimeResidues_nonempty {q : ℕ} (hq : 1 ≤ q) : (coprimeResidues q).Nonempty :=
  ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hq⟩, Nat.coprime_one_left q⟩⟩

/-- Maximum `θ(Y; q, a) - Y / φ(q)` discrepancy over all coprime residue classes modulo `q`. -/
noncomputable def maxThetaAPDiscrepancy (Y q : ℕ) : ℝ :=
  if hq : 1 ≤ q then
    (coprimeResidues q).sup' (coprimeResidues_nonempty hq)
      (fun a => |thetaAP Y q a - (Y : ℝ) / (Nat.totient q : ℝ)|)
  else 0

lemma maxThetaAPDiscrepancy_nonneg (Y q : ℕ) : 0 ≤ maxThetaAPDiscrepancy Y q := by
  unfold maxThetaAPDiscrepancy
  split_ifs with hq
  · have hmem : 1 ∈ coprimeResidues q :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hq⟩, Nat.coprime_one_left q⟩
    exact le_trans (abs_nonneg _)
      (Finset.le_sup' (f := fun a => |thetaAP Y q a - (Y : ℝ) / (Nat.totient q : ℝ)|) hmem)
  · exact le_rfl

/-- Every coprime residue `a : ℕ` (without needing `1 ≤ a ≤ q`) has `θ` discrepancy bounded by
`maxThetaAPDiscrepancy Y q`. -/
lemma abs_thetaAP_sub_le_maxThetaAPDiscrepancy {Y q : ℕ} (hq : 1 ≤ q) (a : ℕ)
    (ha : Nat.Coprime a q) :
    |thetaAP Y q a - (Y : ℝ) / (Nat.totient q : ℝ)| ≤ maxThetaAPDiscrepancy Y q := by
  let r : ℕ := if a % q = 0 then q else a % q
  have hr_mod : a ≡ r [MOD q] := by
    dsimp [r]
    split_ifs with h0
    · change a % q = q % q
      rw [h0, Nat.mod_self]
    · change a % q = (a % q) % q
      rw [Nat.mod_mod]
  have hr_icc : r ∈ Finset.Icc 1 q := by
    dsimp [r]
    split_ifs with h0
    · exact Finset.mem_Icc.mpr ⟨hq, le_rfl⟩
    · have hlt : a % q < q := Nat.mod_lt a (by omega)
      exact Finset.mem_Icc.mpr ⟨by omega, hlt.le⟩
  have hr_cop : Nat.Coprime r q := by
    have : NeZero q := ⟨by omega⟩
    have hz : (a : ZMod q) = (r : ZMod q) := (ZMod.natCast_eq_natCast_iff a r q).mpr hr_mod
    have hu_a : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
    rw [hz] at hu_a
    exact (ZMod.isUnit_iff_coprime r q).mp hu_a
  have hr_mem : r ∈ coprimeResidues q := Finset.mem_filter.mpr ⟨hr_icc, hr_cop⟩
  rw [thetaAP_modEq_congr hr_mod]
  unfold maxThetaAPDiscrepancy
  simp only [hq, ↓reduceDIte]
  exact Finset.le_sup' (f := fun b => |thetaAP Y q b - (Y : ℝ) / (Nat.totient q : ℝ)|) hr_mem

/-- Attained maximizer residue `a_max ∈ coprimeResidues q` achieving `maxThetaAPDiscrepancy Y q`. -/
lemma exists_coprime_attaining_maxThetaAPDiscrepancy (Y : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ a : ℕ, Nat.Coprime a q ∧
      maxThetaAPDiscrepancy Y q = |thetaAP Y q a - (Y : ℝ) / (Nat.totient q : ℝ)| := by
  unfold maxThetaAPDiscrepancy
  simp only [hq, ↓reduceDIte]
  rcases Finset.exists_mem_eq_sup' (coprimeResidues_nonempty hq)
    (fun b => |thetaAP Y q b - (Y : ℝ) / (Nat.totient q : ℝ)|) with ⟨a, ha_mem, ha_eq⟩
  exact ⟨a, (Finset.mem_filter.mp ha_mem).2, ha_eq⟩

/-- Trivial progression cardinality and divisor bound:
for `1 ≤ q ≤ Y`, `(q : ℝ) * maxThetaAPDiscrepancy Y q ≤ (2 * log Y + 1) * Y * τ(q)`. -/
lemma mul_maxThetaAPDiscrepancy_le {Y q : ℕ} (hq : 1 ≤ q) (hqY : q ≤ Y) :
    (q : ℝ) * maxThetaAPDiscrepancy Y q ≤
      (2 * Real.log (Y : ℝ) + 1) * (Y : ℝ) * ((Nat.divisors q).card : ℝ) := by
  have hY1 : 1 ≤ Y := le_trans hq hqY
  have hqR_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have htau_ge1 : (1 : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
  rcases exists_coprime_attaining_maxThetaAPDiscrepancy Y hq with ⟨a, _, ha_eq⟩
  rw [ha_eq]
  let P_set : Finset ℕ := (Finset.Icc 1 Y).filter (fun n => n ≡ a [MOD q])
  have hinj : Set.InjOn (fun n => n / q) (P_set : Set ℕ) := by
    intro n₁ hn₁ n₂ hn₂ hdiv
    dsimp only at hdiv
    have hm1 : n₁ % q = a % q := (Finset.mem_filter.mp hn₁).2
    have hm2 : n₂ % q = a % q := (Finset.mem_filter.mp hn₂).2
    rw [← Nat.div_add_mod n₁ q, ← Nat.div_add_mod n₂ q, hdiv, hm1, hm2]
  have himg : P_set.image (fun n => n / q) ⊆ Finset.range (Y / q + 1) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hnY : n ≤ Y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hnY))
  have hcard_P : P_set.card ≤ Y / q + 1 := by
    calc P_set.card = (P_set.image (fun n => n / q)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Y / q + 1)).card := Finset.card_le_card himg
      _ = Y / q + 1 := Finset.card_range _
  have hq_theta : (q : ℝ) * thetaAP Y q a ≤ 2 * Real.log (Y : ℝ) * (Y : ℝ) := by
    have h1 : thetaAP Y q a ≤ (P_set.card : ℝ) * Real.log (Y : ℝ) := by
      calc thetaAP Y q a
          ≤ ∑ _n ∈ P_set, Real.log (Y : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            exact primeLog_le_log (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2 hY1
        _ = (P_set.card : ℝ) * Real.log (Y : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : (q : ℝ) * (P_set.card : ℝ) ≤ 2 * (Y : ℝ) := by
      have hdiv_le : ((Y / q : ℕ) : ℝ) * (q : ℝ) ≤ (Y : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self Y q
      have hcR : (P_set.card : ℝ) ≤ ((Y / q : ℕ) : ℝ) + 1 := by exact_mod_cast hcard_P
      have hqYR : (q : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hqY
      nlinarith only [hdiv_le, hcR, hqYR, hqR_pos]
    have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1)
    calc (q : ℝ) * thetaAP Y q a
        ≤ (q : ℝ) * ((P_set.card : ℝ) * Real.log (Y : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hqR_pos.le
      _ = ((q : ℝ) * (P_set.card : ℝ)) * Real.log (Y : ℝ) := by ring
      _ ≤ (2 * (Y : ℝ)) * Real.log (Y : ℝ) := mul_le_mul_of_nonneg_right h2 hlogY_nn
      _ = 2 * Real.log (Y : ℝ) * (Y : ℝ) := by ring
  have hq_main : (q : ℝ) * ((Y : ℝ) / (Nat.totient q : ℝ)) ≤
      (Y : ℝ) * ((Nat.divisors q).card : ℝ) := by
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have htot : (q : ℝ) ≤ (Nat.totient q : ℝ) * ((Nat.divisors q).card : ℝ) := by
      exact_mod_cast le_totient_mul_card_divisors q hq
    rw [mul_div_assoc', div_le_iff₀ hphi_pos]
    calc (q : ℝ) * (Y : ℝ)
        ≤ ((Nat.totient q : ℝ) * ((Nat.divisors q).card : ℝ)) * (Y : ℝ) :=
          mul_le_mul_of_nonneg_right htot (Nat.cast_nonneg Y)
      _ = (Y : ℝ) * ((Nat.divisors q).card : ℝ) * (Nat.totient q : ℝ) := by ring
  have habs_le : |thetaAP Y q a - (Y : ℝ) / (Nat.totient q : ℝ)| ≤
      thetaAP Y q a + (Y : ℝ) / (Nat.totient q : ℝ) := by
    have h1 := abs_sub (thetaAP Y q a) ((Y : ℝ) / (Nat.totient q : ℝ))
    rw [abs_of_nonneg (thetaAP_nonneg Y q a),
      abs_of_nonneg (by positivity : 0 ≤ (Y : ℝ) / (Nat.totient q : ℝ))] at h1
    exact h1
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast hY1)
  calc (q : ℝ) * |thetaAP Y q a - (Y : ℝ) / (Nat.totient q : ℝ)|
      ≤ (q : ℝ) * (thetaAP Y q a + (Y : ℝ) / (Nat.totient q : ℝ)) :=
        mul_le_mul_of_nonneg_left habs_le hqR_pos.le
    _ = (q : ℝ) * thetaAP Y q a + (q : ℝ) * ((Y : ℝ) / (Nat.totient q : ℝ)) := by ring
    _ ≤ 2 * Real.log (Y : ℝ) * (Y : ℝ) + (Y : ℝ) * ((Nat.divisors q).card : ℝ) :=
        add_le_add hq_theta hq_main
    _ ≤ (2 * Real.log (Y : ℝ) * (Y : ℝ)) * ((Nat.divisors q).card : ℝ) +
          (Y : ℝ) * ((Nat.divisors q).card : ℝ) := by
        have hmul_tau : 2 * Real.log (Y : ℝ) * (Y : ℝ) ≤
            (2 * Real.log (Y : ℝ) * (Y : ℝ)) * ((Nat.divisors q).card : ℝ) := by
          calc 2 * Real.log (Y : ℝ) * (Y : ℝ)
              = (2 * Real.log (Y : ℝ) * (Y : ℝ)) * 1 := by ring
            _ ≤ (2 * Real.log (Y : ℝ) * (Y : ℝ)) * ((Nat.divisors q).card : ℝ) :=
                mul_le_mul_of_nonneg_left htau_ge1 (by positivity)
        linarith only [hmul_tau]
    _ = (2 * Real.log (Y : ℝ) + 1) * (Y : ℝ) * ((Nat.divisors q).card : ℝ) := by ring

/-- **Unconditional Divisor-Weighted Maximum-Residue Bombieri–Vinogradov Theorem**:
For every fixed wheel threshold `w₀ : ℕ`, target log-power saving `A : ℕ`, and divisor-multiplicity
exponent `r : ℕ`, there exist a fixed modulus log-exponent `B_Q : ℕ` (independent of `X`) and
`X₀ ≥ 32` such that for all `X ≥ X₀`, there exists a single prime `p_bad > w₀` (chosen once for `X`)
such that uniformly for all `Y ∈ [X, 3 * X]` and `1 ≤ Q ≤ √X / (log X)^B_Q`:
`∑_{q ≤ Q, ¬(p_bad ∣ q)} τ(q)^r * maxThetaAPDiscrepancy Y q ≤ X / (log X)^A`. -/
theorem unconditional_divisor_weighted_thetaAP_bv (w₀ A r : ℕ) :
    ∃ (B_Q : ℕ) (X₀ : ℕ), 32 ≤ X₀ ∧
      ∀ {X : ℕ}, X₀ ≤ X →
        ∃ p_bad : ℕ, Nat.Prime p_bad ∧ w₀ < p_bad ∧
          ∀ {Y Q : ℕ}, X ≤ Y → Y ≤ 3 * X → 1 ≤ Q →
            (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B_Q →
            (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
              (((Nat.divisors q).card : ℝ) ^ r) * maxThetaAPDiscrepancy Y q) ≤
              (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
  let D_exp : ℕ := 2 ^ (2 * r + 2)
  let A_bv : ℕ := 2 * A + 2 * D_exp + 4
  let B_Q : ℕ := 4 * A_bv + 580
  rcases unconditional_wheel_excised_bombieri_vinogradov w₀ A_bv with ⟨X₁, hX₁32, hbv⟩
  let X₀ : ℕ := max X₁ (⌈Real.exp 20⌉₊ + 2)
  have hX₀32 : 32 ≤ X₀ := le_trans hX₁32 (le_max_left _ _)
  refine ⟨B_Q, X₀, hX₀32, fun {X} hX => ?_⟩
  rcases hbv (le_trans (le_max_left _ _) hX) with ⟨p_bad, hp_prime, hp_gt, hbv_X⟩
  refine ⟨p_bad, hp_prime, hp_gt, fun {Y Q} hXY hY3X hQ1 hQ_bound => ?_⟩
  have hX_exp : Real.exp 20 < (X : ℝ) := by
    have h1 : ⌈Real.exp 20⌉₊ + 2 ≤ X := le_trans (le_max_right _ _) hX
    have hc : ((⌈Real.exp 20⌉₊ + 2 : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h1
    push_cast at hc; linarith [Nat.le_ceil (Real.exp 20)]
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  let u : ℝ := Real.log (X : ℝ)
  have hu_ge20 : 20 ≤ u := by
    have : 20 < u := by
      dsimp [u]; rw [← Real.log_exp 20]; exact Real.log_lt_log (Real.exp_pos _) hX_exp
    linarith
  have hu_pos : 0 < u := by linarith only [hu_ge20]
  have hu_ge1 : (1 : ℝ) ≤ u := by linarith only [hu_ge20]
  let S_Q : Finset ℕ := (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q))
  let a_max : ℕ → ℕ := fun q =>
    if hq : 1 ≤ q then Classical.choose (exists_coprime_attaining_maxThetaAPDiscrepancy Y hq) else 1
  have ha_cop : ∀ q ∈ S_Q, Nat.Coprime (a_max q) q := by
    intro q hq
    have hq1_mem : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    dsimp [a_max]; simp only [hq1_mem, ↓reduceDIte]
    exact (Classical.choose_spec (exists_coprime_attaining_maxThetaAPDiscrepancy Y hq1_mem)).1
  have ha_eq : ∀ q ∈ S_Q,
      maxThetaAPDiscrepancy Y q = |thetaAP Y q (a_max q) - (Y : ℝ) / (Nat.totient q : ℝ)| := by
    intro q hq
    have hq1_mem : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    dsimp [a_max]; simp only [hq1_mem, ↓reduceDIte]
    exact (Classical.choose_spec (exists_coprime_attaining_maxThetaAPDiscrepancy Y hq1_mem)).2
  have hsum_max : (∑ q ∈ S_Q, maxThetaAPDiscrepancy Y q) ≤ (X : ℝ) / u ^ A_bv := by
    have hrew : (∑ q ∈ S_Q, maxThetaAPDiscrepancy Y q) =
        ∑ q ∈ S_Q, |thetaAP Y q (a_max q) - (Y : ℝ) / (Nat.totient q : ℝ)| :=
      Finset.sum_congr rfl fun q hq => ha_eq q hq
    rw [hrew]
    exact (hbv_X hXY hY3X hQ1 hQ_bound a_max ha_cop).2
  let f : ℕ → ℝ := fun q => (((Nat.divisors q).card : ℝ) ^ (r + 1)) / Real.sqrt (q : ℝ)
  let g : ℕ → ℝ := fun q =>
    Real.sqrt (q : ℝ) * maxThetaAPDiscrepancy Y q / ((Nat.divisors q).card : ℝ)
  have hfg : ∀ q ∈ S_Q,
      (((Nat.divisors q).card : ℝ) ^ r) * maxThetaAPDiscrepancy Y q = f q * g q := by
    intro q hq
    have hq1_mem : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hsq_ne : Real.sqrt (q : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < q))).ne'
    have htau_ne : ((Nat.divisors q).card : ℝ) ≠ 0 := by
      have : (1 : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
      linarith
    dsimp [f, g]
    rw [pow_succ]
    field_simp [hsq_ne, htau_ne]
  have hcs : (∑ q ∈ S_Q, (((Nat.divisors q).card : ℝ) ^ r) * maxThetaAPDiscrepancy Y q) ^ 2 ≤
      (∑ q ∈ S_Q, (f q) ^ 2) * (∑ q ∈ S_Q, (g q) ^ 2) := by
    rw [Finset.sum_congr rfl hfg]
    exact Finset.sum_mul_sq_le_sq_mul_sq S_Q f g
  have hQR_le_sqrtX : (Q : ℝ) ≤ Real.sqrt (X : ℝ) :=
    hQ_bound.trans (div_le_self (Real.sqrt_nonneg _) (one_le_pow₀ hu_ge1))
  have hQ_le_Y : Q ≤ Y := by
    have hsq : (Q : ℝ) ^ 2 ≤ (X : ℝ) := by
      calc (Q : ℝ) ^ 2 ≤ (Real.sqrt (X : ℝ)) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg Q) hQR_le_sqrtX 2
        _ = (X : ℝ) := Real.sq_sqrt hX_pos.le
    have hQ2X : Q ^ 2 ≤ X := by exact_mod_cast hsq
    have h1 : Q ≤ Q ^ 2 := by nlinarith
    exact le_trans (le_trans h1 hQ2X) hXY
  have hYR_le_3XR : (Y : ℝ) ≤ 3 * (X : ℝ) := by exact_mod_cast hY3X
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hlogY_le_2u : Real.log (Y : ℝ) ≤ 2 * u := by
    have h1 : Real.log (Y : ℝ) ≤ Real.log (3 * (X : ℝ)) := Real.log_le_log hY_pos hYR_le_3XR
    rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
    have hlog3 : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
      linarith
    dsimp [u] at h1 ⊢; linarith only [h1, hlog3, hu_ge20]
  have hf_sum : (∑ q ∈ S_Q, (f q) ^ 2) ≤ u ^ (2 * D_exp) := by
    have hrew : ∀ q ∈ S_Q, (f q) ^ 2 = (((Nat.divisors q).card : ℝ) ^ (2 * r + 2)) / (q : ℝ) := by
      intro q hq
      have hq1_mem : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      dsimp [f]
      rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
      congr 1; ring
    have hHQ_le : harmonicSum Q ≤ u ^ 2 := by
      have h1 := harmonicSum_le_one_add_log Q hQ1
      have h2 : Real.log (Q : ℝ) ≤ Real.log (Y : ℝ) :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Q)) (by exact_mod_cast hQ_le_Y)
      have h3 : harmonicSum Q ≤ 3 * u := by linarith only [h1, h2, hlogY_le_2u, hu_ge1]
      nlinarith only [h3, hu_ge20]
    calc (∑ q ∈ S_Q, (f q) ^ 2)
        = ∑ q ∈ S_Q, (((Nat.divisors q).card : ℝ) ^ (2 * r + 2)) / (q : ℝ) :=
          Finset.sum_congr rfl hrew
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, (((Nat.divisors q).card : ℝ) ^ (2 * r + 2)) / (q : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ ≤ (harmonicSum Q) ^ D_exp := sum_divisors_pow_div_le (2 * r + 2) Q
      _ ≤ (u ^ 2) ^ D_exp := pow_le_pow_left₀ (harmonicSum_nonneg Q) hHQ_le D_exp
      _ = u ^ (2 * D_exp) := by rw [← pow_mul]
  have hg_sum : (∑ q ∈ S_Q, (g q) ^ 2) ≤
      (15 * u * (X : ℝ)) * ((X : ℝ) / u ^ A_bv) := by
    have hper_q : ∀ q ∈ S_Q, (g q) ^ 2 ≤ (15 * u * (X : ℝ)) * maxThetaAPDiscrepancy Y q := by
      intro q hq
      have hq_icc := (Finset.mem_filter.mp hq).1
      have hq1_mem : 1 ≤ q := (Finset.mem_Icc.mp hq_icc).1
      have hqY : q ≤ Y := le_trans (Finset.mem_Icc.mp hq_icc).2 hQ_le_Y
      have htau_ge1 : (1 : ℝ) ≤ ((Nat.divisors q).card : ℝ) := by
        exact_mod_cast (Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩)
      have htau_pos : (0 : ℝ) < ((Nat.divisors q).card : ℝ) := by linarith only [htau_ge1]
      have hΔ_nn : 0 ≤ maxThetaAPDiscrepancy Y q := maxThetaAPDiscrepancy_nonneg Y q
      have htriv := mul_maxThetaAPDiscrepancy_le hq1_mem hqY
      have hdiv_tau : (q : ℝ) * maxThetaAPDiscrepancy Y q / (((Nat.divisors q).card : ℝ) ^ 2) ≤
          15 * u * (X : ℝ) := by
        have h1 : (q : ℝ) * maxThetaAPDiscrepancy Y q / (((Nat.divisors q).card : ℝ) ^ 2) ≤
            (q : ℝ) * maxThetaAPDiscrepancy Y q / ((Nat.divisors q).card : ℝ) := by
          refine div_le_div_of_nonneg_left (by positivity) htau_pos ?_
          nlinarith only [htau_ge1]
        have h2 : (q : ℝ) * maxThetaAPDiscrepancy Y q / ((Nat.divisors q).card : ℝ) ≤
            (2 * Real.log (Y : ℝ) + 1) * (Y : ℝ) :=
          (div_le_iff₀ htau_pos).mpr htriv
        have h3 : (2 * Real.log (Y : ℝ) + 1) * (Y : ℝ) ≤ (5 * u) * (3 * (X : ℝ)) :=
          mul_le_mul (by linarith only [hlogY_le_2u, hu_ge1]) hYR_le_3XR hY_pos.le (by positivity)
        linarith only [h1, h2, h3]
      calc (g q) ^ 2
          = ((q : ℝ) * maxThetaAPDiscrepancy Y q / (((Nat.divisors q).card : ℝ) ^ 2)) *
              maxThetaAPDiscrepancy Y q := by
            dsimp [g]
            rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
            ring
        _ ≤ (15 * u * (X : ℝ)) * maxThetaAPDiscrepancy Y q :=
            mul_le_mul_of_nonneg_right hdiv_tau hΔ_nn
    calc (∑ q ∈ S_Q, (g q) ^ 2)
        ≤ ∑ q ∈ S_Q, (15 * u * (X : ℝ)) * maxThetaAPDiscrepancy Y q :=
          Finset.sum_le_sum hper_q
      _ = (15 * u * (X : ℝ)) * ∑ q ∈ S_Q, maxThetaAPDiscrepancy Y q := by
          rw [← Finset.mul_sum]
      _ ≤ (15 * u * (X : ℝ)) * ((X : ℝ) / u ^ A_bv) :=
          mul_le_mul_of_nonneg_left hsum_max (by positivity)
  have hsq_final :
      (∑ q ∈ S_Q, (((Nat.divisors q).card : ℝ) ^ r) * maxThetaAPDiscrepancy Y q) ^ 2 ≤
      ((X : ℝ) / u ^ A) ^ 2 := by
    have hprod := mul_le_mul hf_sum hg_sum (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    refine hcs.trans (hprod.trans ?_)
    have hp : u ^ A_bv = u ^ (2 * D_exp) * u * u ^ 3 * (u ^ A) ^ 2 := by
      calc u ^ A_bv = u ^ (2 * D_exp + 1 + 3 + A * 2) := by
            congr 1; dsimp [A_bv]; omega
        _ = u ^ (2 * D_exp) * u * u ^ 3 * (u ^ A) ^ 2 := by
            simp only [pow_add, pow_one, pow_mul]
    have heq : u ^ (2 * D_exp) * ((15 * u * (X : ℝ)) * ((X : ℝ) / u ^ A_bv)) =
        (15 / u ^ 3) * ((X : ℝ) / u ^ A) ^ 2 := by
      rw [hp, div_pow]
      field_simp [hu_pos.ne']
    rw [heq]
    have h15 : 15 / u ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hu3 : (20 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_ge20 3
      linarith only [hu3]
    exact mul_le_of_le_one_left (sq_nonneg _) h15
  have hnn : 0 ≤ ∑ q ∈ S_Q, (((Nat.divisors q).card : ℝ) ^ r) * maxThetaAPDiscrepancy Y q :=
    Finset.sum_nonneg fun q _ => mul_nonneg (by positivity) (maxThetaAPDiscrepancy_nonneg Y q)
  have hrt := Real.sqrt_le_sqrt hsq_final
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity)] at hrt

end TruthMines.UnconditionalPrimeGaps
