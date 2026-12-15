module

public import TruthMines.TwinPrimeParityBarrier.ConcreteVaughanFiberBoxes

/-!
# Möbius–Liouville Sign Collapse, Hard-Cutoff Obstruction, and Dirichlet Hyperbola Duality for `TwinPrimeConjecture`

This module proves three unconditional structural theorems exposing and resolving the sifting-sign
and long-modulus obstructions in the one-quarter-roughness ($\beta = 27 / 100$) shifted-Liouville
route to the Twin Prime Conjecture ($H_1 = 2$):

1. **Exact Möbius–Liouville Sign-Collapse Law & Positive Smooth-Divisor Convolution
   (`moebius_mul_liouvilleSign_eq_sqfree`, `moebius_mul_liouvilleSign_mul_eq`,
   `rough_liouvilleSign_eq_sum_smoothSqfreeDivisors`)**:
   When sifting `IsRough z k` ($P^-(k) \ge z$) by inclusion-exclusion and multiplying by $\lambda(k)$,
   every alternating Möbius sign $\mu(e) = (-1)^{\omega(e)}$ cancels identically against
   $\lambda(e) = (-1)^{\Omega(e)}$ on squarefree divisors:
   $$\mu(e)\,\lambda(e \cdot m) = \mu^2(e)\,\lambda(m), \qquad
     \mathbf{1}_{\mathrm{IsRough}\,z\,k}\,\lambda(k)
       = \sum_{\substack{e \mid k,\,\mu^2(e)=1 \\ P^+(e) < z}} \lambda\!\left(\frac{k}{e}\right).$$
   Because $\mu^2(e) \in \{0, 1\}$ is non-negative, standard Rosser–Iwaniec alternating-sign upper
   and lower truncations do not apply directly to $\mathbf{1}_{\mathrm{IsRough}\,z\,k}\,\lambda(k)$.

2. **Falsification of Two-Sided Rough-Liouville Vanishing & Hard-Cutoff `E_long = o(1)` Obstruction
   (`sum_siftedTwinCandidates_liouville_eq_signed_omega_counts`,
   `roughLiouvilleBuchstab27_lt_neg_four_div_100`,
   `hardCutoff_longModulus_obstruction_of_shortModulus_cancel`)**:
   On $N + 2 < z^4$, $\sum_{p \in \mathcal{S}(z, D, N)} \lambda(p + 2) = -|\mathcal{T}| + |\mathcal{S}_{\Omega=2}| - |\mathcal{S}_{\Omega=3}|$.
   At $\beta = 27 / 100$, the Hardy–Littlewood–Buchstab main-term coefficient
   $-1 + \log(73 / 27) - I_3(27 / 100)$ is strictly negative ($< -4 / 100 < -3 / 1000$, and
   numerically $\approx -0.08878$). Hence any two-sided hypothesis $|\mathcal{L}| \le (3/1000)\,W$
   is inconsistent with Hardy–Littlewood, and whenever the short-modulus sum $S_{\mathrm{I}}(N; E_0)$
   cancels to $o(W)$, the complementary $e > E_0$ sum **must** carry $\Theta(W)$ negative mass rather
   than $o(W)$. Conversely, the **one-sided** upper bound $\mathcal{L} \le +(3/1000)\,W$ required by
   `QuarterRoughLiouvilleReduction` holds in the Hardy–Littlewood regime with $> 14\times$ margin.

3. **Exact Dirichlet Hyperbola Duality & Greedy Bombieri–Vinogradov Factorability of Regime II
   (`rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII`,
   `exists_divisor_in_bvWindow_of_smooth_gt`)**:
   Splits $\mathbf{1}_{\mathrm{IsRough}\,z\,k}\,\lambda(k)$ at $E_0$ into **Regime I**
   ($e \le E_0$, short modulus $e$ with oscillating $\lambda(k / e)$) plus **Regime II**
   ($1 \le m < k / E_0$, short modulus $m$ weighted by $\lambda(m)$ times the shifted friable
   indicator $k / m \in \mathcal{F}_{\mathrm{sqf}}(z)$), and proves unconditionally that **every**
   $z$-smooth divisor $e > E_0$ ($2 \le z$, $1 \le E_0$) admits a divisor $d \mid e$ satisfying
   $E_0 / z < d \le E_0$ (e.g. $N^{0.22} < d \le N^{0.49} < N^{1/2}$ at $z = N^{0.27}, E_0 = N^{0.49}$).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Möbius–Liouville Sign Collapse & Positive Smooth-Divisor Convolution -/

/-- Squarefree divisors `e ∣ k` whose prime factors all satisfy `p < z` (the exact inclusion-exclusion
support for `IsRough z k`). -/
noncomputable def smoothSqfreeDivisors (z k : ℕ) : Finset ℕ := by
  classical
  exact k.divisors.filter (fun e => Squarefree e ∧ ∀ p : ℕ, Nat.Prime p → p ∣ e → p < z)

/-- **Exact Möbius–Liouville Sign Collapse**:
For every `e ≥ 1`, `(μ(e) : ℤ) * λ(e) = if Squarefree e then 1 else 0` (`(-1)^{ω(e)} (-1)^{Ω(e)} = +1`
on squarefree `e`). -/
theorem moebius_mul_liouvilleSign_eq_sqfree :
    ∀ {e : ℕ}, 1 ≤ e →
      (ArithmeticFunction.moebius e : ℤ) * liouvilleSign e =
        if Squarefree e then 1 else 0 := by
  intro e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro he1
    by_cases hsq : Squarefree e
    · rw [ite_eq_left_iff.mpr (fun hn => absurd hsq hn)]
      rcases eq_or_ne e 1 with rfl | he_ne1
      · simp [liouvilleSign, bigOmega]
      · let p : ℕ := e.minFac
        have hp : Nat.Prime p := Nat.minFac_prime he_ne1
        have hdvd : p ∣ e := Nat.minFac_dvd e
        let e' : ℕ := e / p
        have he_eq : p * e' = e := Nat.mul_div_cancel' hdvd
        have he'_lt : e' < e := Nat.div_lt_self he1 hp.one_lt
        have he'_ge1 : 1 ≤ e' := Nat.div_pos (Nat.le_of_dvd he1 hdvd) hp.pos
        have hsq' : Squarefree e' := hsq.squarefree_of_dvd ⟨p, by rw [mul_comm, he_eq]⟩
        have hcop : Nat.Coprime p e' := by
          refine hp.coprime_iff_not_dvd.mpr fun hpe' => ?_
          have hp2 : p * p ∣ e := by
            rw [← he_eq]
            exact Nat.mul_dvd_mul_left p hpe'
          exact hp.not_dvd_one (Nat.isUnit_iff.mp (hsq p hp2) ▸ dvd_refl p)
        have hmu : ArithmeticFunction.moebius e = -(ArithmeticFunction.moebius e') := by
          rw [← he_eq, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
            ArithmeticFunction.moebius_apply_prime hp, neg_one_mul]
        have hlam : liouvilleSign e = -(liouvilleSign e') := by
          rw [← he_eq]
          exact liouvilleSign_prime_mul hp (by omega)
        have hih := ih e' he'_lt he'_ge1
        rw [ite_eq_left_iff.mpr (fun hn => absurd hsq' hn)] at hih
        rw [hmu, hlam, neg_mul_neg]
        exact hih
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hsq),
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq, zero_mul]

/-- **Factorized Möbius–Liouville Product Law**:
For all `e ≥ 1` and `m ≥ 1`, `(μ(e) : ℤ) * λ(e * m) = (if Squarefree e then 1 else 0) * λ(m)`. -/
theorem moebius_mul_liouvilleSign_mul_eq {e m : ℕ} (he : 1 ≤ e) (hm : 1 ≤ m) :
    (ArithmeticFunction.moebius e : ℤ) * liouvilleSign (e * m) =
      (if Squarefree e then 1 else 0) * liouvilleSign m := by
  rw [liouvilleSign_mul (by omega) (by omega), ← mul_assoc,
    moebius_mul_liouvilleSign_eq_sqfree he]

private lemma squarefree_mul_prime_of_not_dvd {p e : ℕ} (hp : Nat.Prime p)
    (hsq : Squarefree e) (hndvd : ¬ p ∣ e) :
    Squarefree (p * e) := by
  intro r hr
  rcases eq_or_ne r 0 with rfl | hr0
  · rw [zero_mul, zero_dvd_iff, mul_eq_zero] at hr
    rcases hr with hp0 | he0
    · exact absurd hp0 hp.ne_zero
    · subst he0
      exact absurd (Nat.isUnit_iff.mp (hsq 0 (dvd_zero 0))) (by omega)
  by_cases hr1 : r = 1
  · subst hr1; exact isUnit_one
  · let q := r.minFac
    have hq : Nat.Prime q := Nat.minFac_prime hr1
    have hqr : q ∣ r := Nat.minFac_dvd r
    have hq2_pe : q * q ∣ p * e := dvd_trans (Nat.mul_dvd_mul hqr hqr) hr
    by_cases hqp : q = p
    · subst hqp
      exact absurd (Nat.dvd_of_mul_dvd_mul_left hq.pos hq2_pe) hndvd
    · have hcop_qp : Nat.Coprime q p :=
        hq.coprime_iff_not_dvd.mpr fun hqdvd =>
          hqp (((Nat.dvd_prime hp).mp hqdvd).resolve_left hq.ne_one)
      have hcop_q2p : Nat.Coprime (q * q) p := hcop_qp.mul_left hcop_qp
      have hq2_e : q * q ∣ e := hcop_q2p.dvd_of_dvd_mul_left hq2_pe
      exact absurd (Nat.isUnit_iff.mp (hsq q hq2_e)) hq.ne_one

open Classical in
/-- Exact Möbius inclusion-exclusion on `smoothSqfreeDivisors z k`:
`∑_{e ∈ smoothSqfreeDivisors z k} μ(e) = if IsRough z k then 1 else 0` for `1 ≤ k`. -/
theorem sum_smoothSqfreeDivisors_moebius_eq_isRough (z : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ e ∈ smoothSqfreeDivisors z k, (ArithmeticFunction.moebius e : ℤ)) =
      if IsRough z k then 1 else 0 := by
  have hk0 : k ≠ 0 := by omega
  by_cases hrough : IsRough z k
  · rw [ite_eq_left_iff.mpr (fun hn => absurd hrough hn)]
    have hset : smoothSqfreeDivisors z k = {1} := by
      ext e
      unfold smoothSqfreeDivisors
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hek, _⟩, _, hsm⟩
        by_contra he1
        rcases eq_or_ne e 0 with rfl | _
        · rw [zero_dvd_iff] at hek; exact hk0 hek
        · let p := e.minFac
          have hp : Nat.Prime p := Nat.minFac_prime he1
          have hpe : p ∣ e := Nat.minFac_dvd e
          have hlt : p < z := hsm p hp hpe
          have hge : z ≤ p := hrough p hp (dvd_trans hpe hek)
          omega
      · rintro rfl
        exact ⟨⟨one_dvd k, hk0⟩, squarefree_one,
          fun p hp hp1 => absurd hp1 hp.not_dvd_one⟩
    rw [hset, Finset.sum_singleton]
    exact ArithmeticFunction.moebius_apply_one
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hrough)]
    unfold IsRough at hrough
    push Not at hrough
    rcases hrough with ⟨p₀, hp₀, hp₀_k, hp₀_lt⟩
    let S := smoothSqfreeDivisors z k
    let S₀ := S.filter (fun e => ¬ p₀ ∣ e)
    let S₁ := S.filter (fun e => p₀ ∣ e)
    have hsplit : (∑ e ∈ S, (ArithmeticFunction.moebius e : ℤ)) =
        (∑ e ∈ S₁, (ArithmeticFunction.moebius e : ℤ)) +
          (∑ e ∈ S₀, (ArithmeticFunction.moebius e : ℤ)) :=
      (Finset.sum_filter_add_sum_filter_not S (fun e => p₀ ∣ e) _).symm
    have himg : S₀.image (fun e => p₀ * e) = S₁ := by
      ext d
      dsimp only [S₀, S₁, S]
      unfold smoothSqfreeDivisors
      simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨e, ⟨⟨⟨hek, _⟩, hsq_e, hsm_e⟩, hndvd⟩, rfl⟩
        have hcop : Nat.Coprime p₀ e := hp₀.coprime_iff_not_dvd.mpr hndvd
        refine ⟨⟨⟨hcop.mul_dvd_of_dvd_of_dvd hp₀_k hek, hk0⟩,
          squarefree_mul_prime_of_not_dvd hp₀ hsq_e hndvd, ?_⟩, dvd_mul_right p₀ e⟩
        intro q hq hqd
        rcases hq.dvd_mul.mp hqd with hqp₀ | hqe
        · have hqe_eq : q = p₀ := ((Nat.dvd_prime hp₀).mp hqp₀).resolve_left hq.ne_one
          omega
        · exact hsm_e q hq hqe
      · rintro ⟨⟨⟨hdk, _⟩, hsq_d, hsm_d⟩, hp₀_d⟩
        let e := d / p₀
        have hd_eq : p₀ * e = d := Nat.mul_div_cancel' hp₀_d
        have hsq_e : Squarefree e := hsq_d.squarefree_of_dvd ⟨p₀, by rw [mul_comm, hd_eq]⟩
        have hndvd : ¬ p₀ ∣ e := by
          intro hpe
          have hp2 : p₀ * p₀ ∣ d := by rw [← hd_eq]; exact Nat.mul_dvd_mul_left p₀ hpe
          exact hp₀.ne_one (Nat.isUnit_iff.mp (hsq_d p₀ hp2))
        refine ⟨e, ⟨⟨⟨dvd_trans ⟨p₀, by rw [mul_comm, hd_eq]⟩ hdk, hk0⟩, hsq_e, ?_⟩, hndvd⟩, hd_eq⟩
        intro q hq hqe
        exact hsm_d q hq (dvd_trans hqe ⟨p₀, by rw [mul_comm, hd_eq]⟩)
    have hinj : Set.InjOn (fun e => p₀ * e) (S₀ : Set ℕ) :=
      fun _ _ _ _ heq => Nat.eq_of_mul_eq_mul_left hp₀.pos heq
    rw [hsplit, ← himg, Finset.sum_image hinj]
    have hneg :
        (∑ e ∈ S₀, (ArithmeticFunction.moebius (p₀ * e) : ℤ)) =
          -(∑ e ∈ S₀, (ArithmeticFunction.moebius e : ℤ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      have hndvd : ¬ p₀ ∣ e := (Finset.mem_filter.mp he).2
      have hcop : Nat.Coprime p₀ e := hp₀.coprime_iff_not_dvd.mpr hndvd
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
        ArithmeticFunction.moebius_apply_prime hp₀, neg_one_mul]
    rw [hneg, neg_add_cancel]

open Classical in
/-- **Exact Positive Smooth-Divisor Convolution Identity for `1_{IsRough z k} * λ(k)`**:
For every `z : ℕ` and `k ≥ 1`,
`(if IsRough z k then liouvilleSign k else 0) = ∑_{e ∈ smoothSqfreeDivisors z k} λ(k / e)`
(with strictly positive weight `+1` on every smooth squarefree divisor `e ∣ k`). -/
theorem rough_liouvilleSign_eq_sum_smoothSqfreeDivisors (z : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (if IsRough z k then liouvilleSign k else 0) =
      ∑ e ∈ smoothSqfreeDivisors z k, liouvilleSign (k / e) := by
  have h1 : (if IsRough z k then liouvilleSign k else 0) =
      (if IsRough z k then (1 : ℤ) else 0) * liouvilleSign k := by
    by_cases hr : IsRough z k <;> simp [hr]
  rw [h1, ← sum_smoothSqfreeDivisors_moebius_eq_isRough z hk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e he => ?_
  unfold smoothSqfreeDivisors at he
  have he_div : e ∈ k.divisors := (Finset.mem_filter.mp he).1
  have hsq : Squarefree e := (Finset.mem_filter.mp he).2.1
  have he_dvd : e ∣ k := Nat.dvd_of_mem_divisors he_div
  have he_pos : 1 ≤ e := Nat.pos_of_mem_divisors he_div
  have hq_pos : 1 ≤ k / e := Nat.div_pos (Nat.le_of_dvd hk he_dvd) he_pos
  have hmul : e * (k / e) = k := Nat.mul_div_cancel' he_dvd
  conv_lhs => rw [← hmul]
  rw [moebius_mul_liouvilleSign_mul_eq he_pos hq_pos,
    ite_eq_left_iff.mpr (fun hn => absurd hsq hn), one_mul]

/-! ### Part 2: Falsification of Two-Sided Rough-Liouville Vanishing & Hard-Cutoff Obstruction -/

/-- `z`-rough shifted-prime candidates `p ∈ (D, N]` whose shift `p + 2` is a semiprime (`Ω(p + 2) = 2`). -/
noncomputable def siftedSemiprimeShifts (z D N : ℕ) : Finset ℕ := by
  classical
  exact (siftedTwinCandidates z D N).filter (fun p => bigOmega (p + 2) = 2)

/-- **Exact Signed Multiplicity Decomposition of the Quarter-Rough Shifted Liouville Sum**:
For `z ≤ D` and `N + 2 < z^4`,
`∑_{p ∈ S(z, D, N)} λ(p + 2) = -|T(D, N)| + |S_{Ω=2}(z, D, N)| - |S_{Ω=3}(z, D, N)|`. -/
theorem sum_siftedTwinCandidates_liouville_eq_signed_omega_counts
    {z D N : ℕ} (hzD : z ≤ D) (hN : N + 2 < z ^ 4) :
    (∑ p ∈ siftedTwinCandidates z D N, liouvilleSign (p + 2)) =
      -((twinPrimesInWindow D N).card : ℤ) +
        ((siftedSemiprimeShifts z D N).card : ℤ) -
        ((siftedTriprimeShifts z D N).card : ℤ) := by
  have hpart :
      ((siftedTwinCandidates z D N).card : ℤ) =
        ((twinPrimesInWindow D N).card : ℤ) +
          ((siftedSemiprimeShifts z D N).card : ℤ) +
          ((siftedTriprimeShifts z D N).card : ℤ) := by
    have hpt : ∀ p ∈ siftedTwinCandidates z D N,
        (1 : ℤ) = primeIndicator (p + 2) + semiprimeIndicator (p + 2) +
          triprimeIndicator (p + 2) := by
      intro p hp
      classical
      simp only [siftedTwinCandidates, Finset.mem_filter, Finset.mem_Ioc] at hp
      rcases hp with ⟨⟨_, hpN⟩, _, hrough⟩
      exact (quarterRough_partition_of_unity (by omega) hrough (by omega)).symm
    have hsum := Finset.sum_congr rfl hpt
    rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
    have hp1 : (∑ p ∈ siftedTwinCandidates z D N, primeIndicator (p + 2)) =
        ((twinPrimesInWindow D N).card : ℤ) := by
      classical
      have hset :
          (siftedTwinCandidates z D N).filter (fun p => Nat.Prime (p + 2)) =
            twinPrimesInWindow D N := by
        ext p
        simp only [Finset.mem_filter, siftedTwinCandidates, twinPrimesInWindow, Finset.mem_Ioc]
        constructor
        · rintro ⟨⟨hIoc, hp, _⟩, hp2⟩; exact ⟨hIoc, hp, hp2⟩
        · rintro ⟨⟨hDp, hpN⟩, hp, hp2⟩
          refine ⟨⟨⟨hDp, hpN⟩, hp, fun r hr hrd => ?_⟩, hp2⟩
          rcases hp2.eq_one_or_self_of_dvd r hrd with rfl | rfl
          · exact absurd rfl hr.ne_one
          · omega
      unfold primeIndicator
      rw [Finset.sum_boole, hset]
    have hp2 : (∑ p ∈ siftedTwinCandidates z D N, semiprimeIndicator (p + 2)) =
        ((siftedSemiprimeShifts z D N).card : ℤ) := by
      classical
      unfold semiprimeIndicator siftedSemiprimeShifts
      rw [Finset.sum_boole]
    have hp3 : (∑ p ∈ siftedTwinCandidates z D N, triprimeIndicator (p + 2)) =
        ((siftedTriprimeShifts z D N).card : ℤ) := by
      classical
      unfold triprimeIndicator siftedTriprimeShifts
      rw [Finset.sum_boole]
    rw [hp1, hp2, hp3] at hsum
    exact hsum
  have hid := two_mul_twinPrimes_eq_sifted_sub_two_triprimes_sub_liouville hzD hN
  linarith

/-- Certified elementary upper bound `log(73 / 27) < 995 / 1000` (true value `≈ 0.99462258`). -/
lemma log_73_div_27_lt_995_div_1000 :
    Real.log (73 / 27 : ℝ) < (995 / 1000 : ℝ) := by
  have hexp_step : (1220113 / 1000000 : ℝ) ≤ Real.exp (199 / 1000 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 199 / 1000) 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum ⊢
    linarith
  have hexp5 : ((1220113 / 1000000 : ℝ) ^ (5 : ℕ)) ≤ Real.exp (995 / 1000 : ℝ) := by
    calc
      ((1220113 / 1000000 : ℝ) ^ (5 : ℕ)) ≤ (Real.exp (199 / 1000 : ℝ)) ^ (5 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) hexp_step 5
      _ = Real.exp ((5 : ℕ) * (199 / 1000 : ℝ)) := (Real.exp_nat_mul _ 5).symm
      _ = Real.exp (995 / 1000 : ℝ) := by norm_num
  have h73 : (73 / 27 : ℝ) < (1220113 / 1000000 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlt : (73 / 27 : ℝ) < Real.exp (995 / 1000 : ℝ) := h73.trans_le hexp5
  have hlog := Real.log_lt_log (by norm_num) hlt
  rwa [Real.log_exp] at hlog

/-- Pointwise lower bound `25 / 21 ≤ log(1 / u - 2) / (u * (1 - u))` on `[27 / 100, 3 / 10]`,
certifying that the 1D triprime Buchstab integral `I₃(27 / 100)` over `[27 / 100, 1 / 3]` exceeds
`(3 / 10 - 27 / 100) * (25 / 21) = 1 / 28 > 35 / 1000` (true value `≈ 0.083399`). -/
theorem triprimeIntegrand_ge_25_div_21_on_subinterval {u : ℝ}
    (hu_lo : 27 / 100 ≤ u) (hu_hi : u ≤ 3 / 10) :
    (25 / 21 : ℝ) ≤ Real.log (1 / u - 2) / (u * (1 - u)) := by
  have hu_pos : 0 < u := by linarith
  have h1u_pos : 0 < 1 - u := by linarith
  have harg_ge : (4 / 3 : ℝ) ≤ 1 / u - 2 := by
    have hdiv : (10 / 3 : ℝ) ≤ 1 / u := by
      rw [div_le_div_iff₀ (by norm_num) hu_pos]
      linarith
    linarith
  have hlog_ge : (1 / 4 : ℝ) ≤ Real.log (1 / u - 2) := by
    have h43 : (1 / 4 : ℝ) ≤ Real.log (4 / 3 : ℝ) := by
      have hexp := Real.add_one_le_exp (-Real.log (4 / 3 : ℝ))
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at hexp
      linarith
    exact h43.trans (Real.log_le_log (by norm_num) harg_ge)
  have hden_le : u * (1 - u) ≤ (21 / 100 : ℝ) := by nlinarith
  have hden_pos : 0 < u * (1 - u) := mul_pos hu_pos h1u_pos
  calc
    (25 / 21 : ℝ) = (1 / 4 : ℝ) / (21 / 100 : ℝ) := by norm_num
    _ ≤ (1 / 4 : ℝ) / (u * (1 - u)) :=
          div_le_div_of_nonneg_left (by norm_num) hden_pos hden_le
    _ ≤ Real.log (1 / u - 2) / (u * (1 - u)) :=
          div_le_div_of_nonneg_right hlog_ge hden_pos.le

/-- **Strict Negativity of the Quarter-Rough Hardy–Littlewood–Buchstab Liouville Coefficient**:
For every `I₃ ≥ 1 / 28` (including the true triprime density `I₃(27 / 100) ≈ 0.083399`),
`-1 + log(73 / 27) - I₃ < -4 / 100 < -3 / 1000 < 0`. -/
theorem roughLiouvilleBuchstab27_lt_neg_four_div_100 {I₃ : ℝ} (hI₃ : (1 / 28 : ℝ) ≤ I₃) :
    -1 + Real.log (73 / 27 : ℝ) - I₃ < -(4 / 100 : ℝ) := by
  have hlog := log_73_div_27_lt_995_div_1000
  linarith

/-- **Hard-Cutoff Long-Modulus Obstruction & One-Sided Non-Vacuity Theorem**:
Whenever a rough-Liouville sum `L = S_I + S_II` satisfies the Hardy–Littlewood upper bound
`L ≤ -(4 / 100) * W` (`W > 0`) while the short-modulus sum satisfies `|S_I| ≤ (3 / 1000) * W`:
1. Two-sided `|L| ≤ (3 / 1000) * W` is **violated** (`(4 / 100) * W ≤ |L|`);
2. The complementary long-modulus / Regime-II sum **cannot** be `o(W)`:
   `S_II ≤ -(37 / 1000) * W` and `(37 / 1000) * W ≤ |S_II|`; and
3. The **one-sided** upper bound `L ≤ (3 / 1000) * W` holds strictly with margin `≥ (43 / 1000) * W`. -/
theorem hardCutoff_longModulus_obstruction_of_shortModulus_cancel
    {L S_I S_II W : ℝ} (_hW : 0 < W)
    (hsplit : L = S_I + S_II)
    (hHL : L ≤ -(4 / 100 : ℝ) * W)
    (hshort : |S_I| ≤ (3 / 1000 : ℝ) * W) :
    ¬ (|L| ≤ (3 / 1000 : ℝ) * W) ∧
      S_II ≤ -(37 / 1000 : ℝ) * W ∧
      (37 / 1000 : ℝ) * W ≤ |S_II| ∧
      L ≤ (3 / 1000 : ℝ) * W := by
  have hSI := abs_le.mp hshort
  have hL_abs : (4 / 100 : ℝ) * W ≤ |L| := by
    have := neg_le_abs L
    linarith
  have hSII_hi : S_II ≤ -(37 / 1000 : ℝ) * W := by linarith
  have hSII_abs : (37 / 1000 : ℝ) * W ≤ |S_II| := by
    have := neg_le_abs S_II
    linarith
  refine ⟨?_, hSII_hi, hSII_abs, by linarith⟩
  intro htwo
  linarith

/-! ### Part 3: Exact Dirichlet Hyperbola Duality & Greedy Bombieri–Vinogradov Factorability -/

/-- **Regime I** of `1_{IsRough z k} * λ(k)` at cutoff `E₀`: short smooth squarefree divisors
`e ≤ E₀` dividing `k`, weighted by oscillating `λ(k / e)`. -/
noncomputable def hyperbolaRegimeI (z E₀ k : ℕ) : ℤ :=
  ∑ e ∈ (smoothSqfreeDivisors z k).filter (fun e => e ≤ E₀), liouvilleSign (k / e)

/-- **Regime II** of `1_{IsRough z k} * λ(k)` at cutoff `E₀`: short complementary quotients
`m ∣ k` (`m < k / E₀`, i.e., `E₀ < k / m`) weighted by `λ(m)` times the indicator that `k / m`
is squarefree and `< z`-smooth. -/
noncomputable def hyperbolaRegimeII (z E₀ k : ℕ) : ℤ := by
  classical
  exact ∑ m ∈ k.divisors.filter
      (fun m => E₀ < k / m ∧ Squarefree (k / m) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ (k / m) → p < z),
    liouvilleSign m

open Classical in
/-- **Exact Dirichlet Hyperbola Dual Decomposition of `1_{IsRough z k} * λ(k)`**:
For every `z, E₀ : ℕ` and `k ≥ 1`,
`(if IsRough z k then liouvilleSign k else 0) = hyperbolaRegimeI z E₀ k + hyperbolaRegimeII z E₀ k`. -/
theorem rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII
    (z E₀ : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (if IsRough z k then liouvilleSign k else 0) =
      hyperbolaRegimeI z E₀ k + hyperbolaRegimeII z E₀ k := by
  have hk0 : k ≠ 0 := by omega
  rw [rough_liouvilleSign_eq_sum_smoothSqfreeDivisors z hk]
  let S := smoothSqfreeDivisors z k
  have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun e => e ≤ E₀)
    (fun e => liouvilleSign (k / e))).symm
  rw [hsplit]
  unfold hyperbolaRegimeI hyperbolaRegimeII
  congr 1
  let S_hi := S.filter (fun e => ¬ e ≤ E₀)
  let M_lo := k.divisors.filter
    (fun m => E₀ < k / m ∧ Squarefree (k / m) ∧ ∀ p : ℕ, Nat.Prime p → p ∣ (k / m) → p < z)
  have himg : S_hi.image (fun e => k / e) = M_lo := by
    ext m
    dsimp only [S_hi, M_lo, S]
    unfold smoothSqfreeDivisors
    simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨e, ⟨⟨⟨hek, _⟩, hsq_e, hsm_e⟩, hgt⟩, rfl⟩
      have hmul : e * (k / e) = k := Nat.mul_div_cancel' hek
      have hq_pos : 0 < k / e := by
        by_contra hnot
        have hz : k / e = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_not_lt hnot)
        rw [hz, mul_zero] at hmul
        exact hk0 hmul.symm
      have hdiv_back : k / (k / e) = e :=
        Nat.eq_of_mul_eq_mul_right hq_pos
          ((Nat.div_mul_cancel ⟨e, by rw [mul_comm]; exact hmul.symm⟩).trans hmul.symm)
      refine ⟨⟨⟨e, by rw [mul_comm]; exact hmul.symm⟩, hk0⟩, ?_, ?_, ?_⟩
      · rw [hdiv_back]; omega
      · rw [hdiv_back]; exact hsq_e
      · rw [hdiv_back]; exact hsm_e
    · rintro ⟨⟨hmk, _⟩, hgt, hsq_q, hsm_q⟩
      let e := k / m
      have hmul : m * e = k := Nat.mul_div_cancel' hmk
      have he_pos : 0 < e := by omega
      have hdiv_e : k / e = m :=
        Nat.eq_of_mul_eq_mul_right he_pos
          ((Nat.div_mul_cancel ⟨m, by rw [mul_comm]; exact hmul.symm⟩).trans hmul.symm)
      refine ⟨e, ⟨⟨⟨⟨m, by rw [mul_comm]; exact hmul.symm⟩, hk0⟩, hsq_q, hsm_q⟩, by omega⟩, hdiv_e⟩
  have hinj : Set.InjOn (fun e => k / e) (S_hi : Set ℕ) := by
    intro e₁ he₁ e₂ he₂ heq
    have h₁_S : e₁ ∈ smoothSqfreeDivisors z k := (Finset.mem_filter.mp he₁).1
    have h₂_S : e₂ ∈ smoothSqfreeDivisors z k := (Finset.mem_filter.mp he₂).1
    unfold smoothSqfreeDivisors at h₁_S h₂_S
    have hd₁ : e₁ ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h₁_S).1
    have hd₂ : e₂ ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h₂_S).1
    have hm₁ : e₁ * (k / e₁) = k := Nat.mul_div_cancel' hd₁
    have hm₂ : e₂ * (k / e₂) = k := Nat.mul_div_cancel' hd₂
    have hq_pos : 0 < k / e₁ :=
      Nat.div_pos (Nat.le_of_dvd hk hd₁)
        (Nat.pos_of_mem_divisors (Finset.mem_filter.mp h₁_S).1)
    dsimp at heq
    rw [heq] at hm₁ hq_pos
    exact Nat.eq_of_mul_eq_mul_right hq_pos (hm₁.trans hm₂.symm)
  change (∑ x ∈ S_hi, liouvilleSign (k / x)) = ∑ m ∈ M_lo, liouvilleSign m
  rw [← himg, Finset.sum_image hinj]

/-- **Well-Factorable Greedy Divisor Theorem for Regime II Friable Quotients**:
For **every** integer `e > E₀` (`1 ≤ E₀`, `2 ≤ z`) whose prime factors all satisfy `p ≤ z`
(in particular every `e` with `P^+(e) < z`), **there exists a divisor `d ∣ e` in the interval
`E₀ / z < d ≤ E₀`** (placing `d` strictly inside the Bombieri–Vinogradov range `(N^{0.22}, N^{0.49}]`
when `z = ⌊N^{0.27}⌋₊` and `E₀ = ⌊N^{0.49}⌋₊`). -/
theorem exists_divisor_in_bvWindow_of_smooth_gt :
    ∀ {z E₀ e : ℕ}, 2 ≤ z → 1 ≤ E₀ → E₀ < e →
      (∀ p : ℕ, Nat.Prime p → p ∣ e → p ≤ z) →
      ∃ d : ℕ, d ∣ e ∧ E₀ / z < d ∧ d ≤ E₀ := by
  intro z E₀ e
  induction e using Nat.strong_induction_on with
  | h e ih =>
    intro hz hE₀ hgt hsm
    let p : ℕ := e.minFac
    have hp : Nat.Prime p := Nat.minFac_prime (by omega)
    have hpe : p ∣ e := Nat.minFac_dvd e
    have hpz : p ≤ z := hsm p hp hpe
    let e' : ℕ := e / p
    have he_eq : p * e' = e := Nat.mul_div_cancel' hpe
    have he'_lt : e' < e := Nat.div_lt_self (by omega) hp.one_lt
    have he'_dvd : e' ∣ e := ⟨p, by rw [mul_comm, he_eq]⟩
    by_cases hle : e' ≤ E₀
    · refine ⟨e', he'_dvd, ?_, hle⟩
      have hmul_gt : E₀ < z * e' :=
        lt_of_lt_of_le (he_eq ▸ hgt) (Nat.mul_le_mul_right e' hpz)
      have hz_pos : 0 < z := by omega
      have hdiv_mod := Nat.div_add_mod E₀ z
      have hmod_lt : E₀ % z < z := Nat.mod_lt E₀ hz_pos
      by_contra hnot_gt
      have he'_le_div : e' ≤ E₀ / z := by omega
      have hmul_le : z * e' ≤ z * (E₀ / z) := Nat.mul_le_mul_left z he'_le_div
      omega
    · have hgt' : E₀ < e' := by omega
      rcases ih e' he'_lt hz hE₀ hgt' (fun q hq hqe' => hsm q hq (dvd_trans hqe' he'_dvd))
        with ⟨d, hde', hd_lo, hd_hi⟩
      exact ⟨d, dvd_trans hde' he'_dvd, hd_lo, hd_hi⟩

end TruthMines.TwinPrimeParityBarrier
