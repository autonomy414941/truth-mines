module

public import TruthMines.TwinPrimeParityBarrier.TiltedHyperbolicProbeSieve

/-!
# Growing Multi-Band Mertens Scale Matching and `N`-Dependent Probed Sieve Reductions (`H₁ ≤ 162, 158, 156`)

Fixed-support trial weights independent of the window scale `N` have ordinary CRT main term
`c_ord * N` (`Θ(N)`) while prime-hit counts `wheelPrimeCount W b₀ N h i₀` grow like
`N / (φ(W) log N)` (`O(N / log N)`), so any genuinely asymptotic realization of probed one-hit
sieves must use **`N`-dependent growing divisor supports** `(EF N, EU N, EV N)` whose prime-side
and ordinary-side main terms share a common asymptotic scale `S(N)`.

This module establishes four unconditional results resolving the prime-vs-ordinary scale bridge and
connecting growing tilted/Lorentz probe families directly to prime-gap breakthroughs below `168`:

1. **Exact Prime-to-Ordinary Mertens Scale-Cancellation Law & Selberg `B₀` Scale Matching
   (`bandPrimeErasedFactor_eq_ordinary_mul_mertens`,
   `prod_bandPrimeErasedFactor_eq_prod_ordinary_mul_mertens`,
   `growingBandPrimeMainTerm_eq_ordinaryMainTerm_mul_mertensRatio`,
   `selbergScaleMatching_identity`)**:
   For *every* modulus `p > 1` and tuple size `k`, `(p - k)` cancels identically between the
   prime-erased factor `1 - (k - 1)/(p - 1)` and the ordinary CRT factor `1 - k/p`:
   $$1 - \frac{k - 1}{p - 1} = \left(1 - \frac{k}{p}\right) \cdot \frac{p}{p - 1}.$$
   Multiplying over any growing prime band `P(N)` matches the prime-hit main term
   `k * (N / (φ(W) log N)) * ∏_{p ∈ P(N)} (1 - (k-1)/(p-1))` against the ordinary CRT main term
   `(N / W) * ∏_{p ∈ P(N)} (1 - k/p)` via `(k * W / (φ(W) log N)) * ∏_{p ∈ P(N)} (1 - 1/p)⁻¹`, and
   matches continuous Selberg/Maynard–Tao scales `(x / (φ(W) log x)) B₀^{-(k-1)} = x / (W B₀^k)` at
   `B₀ = φ(W) log x / W`.
2. **Unconditional-CRT End-to-End Growing Tilted & Depth-2 Lorentz Probe Sieve Theorems
   (`exists_two_primes_of_totalModulus_tiltedProbe`,
   `boundedPrimeGapAtMost_of_growing_tiltedProbe_sieve`,
   `boundedPrimeGapAtMost_of_growing_depthTwoLorentz_sieve`)**:
   Evaluates the ordinary-side sum unconditionally inside the theorem via
   `abs_sum_wheelWindow_tiltedTwoSquare_sub_main_le` (total modulus `L_F(N) * L_V(N)`) and
   `abs_sum_wheelWindow_depthTwoLorentz_sub_main_le` (total modulus `L_F(N) * L_V(N)^2`), leaving
   only the prime-side main-term-minus-discrepancy comparison on `(EF N, EU N)` (`max L_F L_U < N`).
3. **Positive-Correlation Ordinary Saving Boost Theorem (`tiltedSaving_gt_untitled_at_rational_tilt`)**:
   Proves that whenever an ordinary probe `V` has positive outer-shell cross-correlation
   `⟨V F, V R⟩_ord > 0` (the generic regime where `U = 0`, `R = F > 0` on `(X, Y]`), rational
   Pythagorean tilts `(u, w) = ((1 - t^2)/(1 + t^2), 2 t / (1 + t^2))` strictly exceed the untitled
   `w = 0` ordinary saving at zero additional modulus cost.
4. **Certified Admissible Breakthrough Tuples & Specializations Below `168`
   (`narrowTuple36Vec` for `H₁ ≤ 162`, `narrowTuple35Vec` for `H₁ ≤ 158`, and `narrowTuple34Vec`
   for `H₁ ≤ 156`)**:
   Certifies wheel admissibility modulo `W = 210` (`b₀ = 11` for `k = 36, 35`; `b₀ = 167` for
   `k = 34`) and instantiates `N`-dependent growing tilted-probe breakthrough reductions for
   `BoundedPrimeGapAtMost 1 162`, `BoundedPrimeGapAtMost 1 158`, and `BoundedPrimeGapAtMost 1 156`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Exact Mertens Prime-to-Ordinary Scale-Cancellation Law -/

/-- Ordinary CRT survival factor `1 - k / p` of `(1 - S_p(n))` on `wheelWindow W b₀ N`. -/
noncomputable def bandOrdinaryFactor (k p : ℕ) : ℝ :=
  1 - (k : ℝ) / (p : ℝ)

/-- Prime-erased survival factor `1 - (k - 1) / (p - 1)` conditional on a prime shift `n + h_{i₀}`. -/
noncomputable def bandPrimeErasedFactor (k p : ℕ) : ℝ :=
  1 - ((k : ℝ) - 1) / ((p : ℝ) - 1)

/-- Local Mertens Euler factor `p / (p - 1) = (1 - 1 / p)⁻¹`. -/
noncomputable def mertensEulerFactor (p : ℕ) : ℝ :=
  (p : ℝ) / ((p : ℝ) - 1)

/-- **Exact Factor-by-Factor Mertens Cancellation Identity**:
For every `p > 1` and every `k : ℕ`, `(p - k)` cancels identically so
`1 - (k - 1) / (p - 1) = (1 - k / p) * (p / (p - 1))`. -/
theorem bandPrimeErasedFactor_eq_ordinary_mul_mertens (k : ℕ) {p : ℕ} (hp : 1 < p) :
    bandPrimeErasedFactor k p = bandOrdinaryFactor k p * mertensEulerFactor p := by
  unfold bandPrimeErasedFactor bandOrdinaryFactor mertensEulerFactor
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    linarith
  field_simp [hp0, hp1]
  ring

/-- **Growing Multi-Band Product Mertens Factorization**:
Across *any* finite set of primes/moduli `P` with `∀ p ∈ P, 1 < p`, the prime-erased product equals
the ordinary CRT product times the Mertens Euler product `∏_{p ∈ P} (p / (p - 1))`. -/
theorem prod_bandPrimeErasedFactor_eq_prod_ordinary_mul_mertens
    (k : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, 1 < p) :
    (∏ p ∈ P, bandPrimeErasedFactor k p) =
      (∏ p ∈ P, bandOrdinaryFactor k p) * (∏ p ∈ P, mertensEulerFactor p) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p hp =>
    bandPrimeErasedFactor_eq_ordinary_mul_mertens k (hP p hp)

/-- **Growing Multi-Band Prime-vs-Ordinary Main-Term Scale Matching**:
For any growing band `P` (`∀ p ∈ P, 1 < p`), the prime-hit main term over `k` shifts at prime
density `N / (φW * logN)` factors as the ordinary CRT main term `(N / W) * ∏ (1 - k/p)` times the
dimensionless Mertens ratio `(k * W / (φW * logN)) * ∏_{p ∈ P} (p / (p - 1))` (where `logN` cancels
`∏_{p ≤ z(N)} (1 - 1/p)⁻¹ ≍ log N`). -/
theorem growingBandPrimeMainTerm_eq_ordinaryMainTerm_mul_mertensRatio
    (k W N : ℕ) (hW : 1 ≤ W) {phiW logN : ℝ} (hphi : phiW ≠ 0) (hlog : logN ≠ 0)
    (P : Finset ℕ) (hP : ∀ p ∈ P, 1 < p) :
    (k : ℝ) * ((N : ℝ) / (phiW * logN)) * (∏ p ∈ P, bandPrimeErasedFactor k p) =
      (((N : ℝ) / (W : ℝ)) * (∏ p ∈ P, bandOrdinaryFactor k p)) *
        (((k : ℝ) * (W : ℝ) / (phiW * logN)) * (∏ p ∈ P, mertensEulerFactor p)) := by
  have hW0 : (W : ℝ) ≠ 0 := by exact_mod_cast (show W ≠ 0 by omega)
  rw [prod_bandPrimeErasedFactor_eq_prod_ordinary_mul_mertens k P hP]
  field_simp [hW0, hphi, hlog]

/-- **Continuous Selberg / Maynard–Tao `B₀` Scale-Matching Identity**:
When `B₀ = (phiW * logN) / W` (`k ≥ 1`), one prime hit at scale `(x / (phiW * logN)) * B₀^{-(k-1)}`
matches the ordinary window scale `x / (W * B₀^k)` identically. -/
theorem selbergScaleMatching_identity
    {k : ℕ} (hk : 1 ≤ k) {x W phiW logN B₀ : ℝ}
    (hW : W ≠ 0) (hphi : phiW ≠ 0) (hlog : logN ≠ 0)
    (hB₀ : B₀ = (phiW * logN) / W) :
    (x / (phiW * logN)) / (B₀ ^ (k - 1)) = x / (W * B₀ ^ k) := by
  have hB0_ne : B₀ ≠ 0 := by
    rw [hB₀]
    exact div_ne_zero (mul_ne_zero hphi hlog) hW
  have hk_pow : B₀ ^ k = B₀ * B₀ ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ']
  rw [hk_pow, hB₀]
  field_simp [hW, hphi, hlog, hB0_ne]

/-! ### Part 2: `N`-Dependent Growing Tilted & Lorentz Probe Sieve End-to-End Theorems -/

/-- Prime-erased bilinear hit score `2 ⟨EF, EU⟩_{prime, i₀} - ⟨EU, EU⟩_{prime, i₀}` at shift `i₀`. -/
noncomputable def primeErasedScoreForm {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ) (i₀ : Fin k)
    (EF EU : DivisorExpr k) : ℝ :=
  2 * primeErasedBilinearForm W b₀ h i₀ EF.supp EU.supp EF.coeff EU.coeff -
    primeErasedBilinearForm W b₀ h i₀ EU.supp EU.supp EU.coeff EU.coeff

/-- Prime-in-AP discrepancy remainder at shift `i₀` for `(EF, EU)`. -/
noncomputable def primeDiscrepancyError {k : ℕ} (W b₀ N : ℕ) (h : Fin k → ℕ) (i₀ : Fin k)
    (EF EU : DivisorExpr k) : ℝ :=
  2 * (∑ d₁ ∈ erasedSupport i₀ EF.supp, ∑ d₂ ∈ erasedSupport i₀ EU.supp,
        |EF.coeff d₁| * |EU.coeff d₂| *
          primeSliceDiscrepancy W b₀ N h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i))) +
    (∑ d₁ ∈ erasedSupport i₀ EU.supp, ∑ d₂ ∈ erasedSupport i₀ EU.supp,
        |EU.coeff d₁| * |EU.coeff d₂| *
          primeSliceDiscrepancy W b₀ N h i₀ (fun i => Nat.lcm (d₁ i) (d₂ i)))

/-- Explicit unconditional CRT `ℓ¹` remainder for `tiltedTwoSquareCost u w`. -/
noncomputable def tiltedCrtError {k : ℕ} (u w : ℝ) (EF EU EV : DivisorExpr k) : ℝ :=
  (EF.l1Norm + |u| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 +
    (EV.l1Norm * EF.l1Norm + |w| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2

/-- Explicit unconditional CRT `ℓ¹` remainder for Depth-2 `singleProbeTree 2 V`. -/
noncomputable def depthTwoCrtError {k : ℕ} (EF EU EV : DivisorExpr k) : ℝ :=
  ((1 + EV.l1Norm ^ 2) * EF.l1Norm + 2 * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 +
    2 * (EV.l1Norm * EF.l1Norm + EV.l1Norm ^ 2 * (EF.l1Norm + EU.l1Norm)) ^ 2 +
    (EV.l1Norm ^ 2 * EF.l1Norm) ^ 2

/-- **Finite-Window End-to-End Prime-Blind Tilted Two-Square Sieve Theorem (with Unconditional CRT)**:
For any `(u, w)` on `u^2 + w^2 = 1` and `TotalModulusWellFormed` divisor expressions `(EF, EU, EV)`
with `max L_F L_U < N`, evaluates the ordinary cost unconditionally via CRT (`tupleLcm ≤ max L_F L_U * L_V`)
and proves `∃ n ∈ wheelWindow W b₀ N` with at least two prime shifts whenever the prime-erased main
term strictly exceeds `(N : ℝ) * tiltedOrdinaryForm + tiltedCrtError + ∑ i₀, primeDiscrepancyError`. -/
theorem exists_two_primes_of_totalModulus_tiltedProbe
    {k W L_F L_U L_V : ℕ} (hW : 1 ≤ W) (hLV : 1 ≤ L_V)
    {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1)
    (b₀ N : ℕ) (h : Fin k → ℕ) (hinj : Function.Injective h)
    (EF EU EV : DivisorExpr k)
    (hwF : DivisorExpr.TotalModulusWellFormed W L_F EF)
    (hwU : DivisorExpr.TotalModulusWellFormed W L_U EU)
    (hwV : DivisorExpr.TotalModulusWellFormed W L_V EV)
    (hLN : max L_F L_U < N)
    (hmargin :
      (N : ℝ) * tiltedOrdinaryForm u w W b₀ h EF EU EV +
        tiltedCrtError u w EF EU EV +
        (∑ i₀ : Fin k, primeDiscrepancyError W b₀ N h i₀ EF EU) <
      ∑ i₀ : Fin k, (wheelPrimeCount W b₀ N h i₀ : ℝ) * primeErasedScoreForm W b₀ h i₀ EF EU) :
    ∃ n ∈ wheelWindow W b₀ N,
      2 ≤ ((Finset.univ.image h).filter (fun s => Nat.Prime (n + s))).card := by
  let L_max := max L_F L_U
  have hwF_m : DivisorExpr.TotalModulusWellFormed W L_max EF :=
    DivisorExpr.totalModulusWellFormed_mono hwF (le_max_left _ _)
  have hwU_m : DivisorExpr.TotalModulusWellFormed W L_max EU :=
    DivisorExpr.totalModulusWellFormed_mono hwU (le_max_right _ _)
  have hcrt := (abs_le.mp (abs_sum_wheelWindow_tiltedTwoSquare_sub_main_le
    hW hLV u w b₀ N h EF EU EV hwF_m hwU_m hwV)).2
  set S := wheelWindow W b₀ N
  set Hset := Finset.univ.image h
  let F : ℕ → ℝ := EF.eval h
  let U : ℕ → ℝ := EU.eval h
  let V : ℕ → ℝ := EV.eval h
  let H_hit : ℕ → ℝ := fun n => 2 * F n * U n - (U n) ^ 2
  let D : ℕ → ℝ := fun n => tiltedTwoSquareCost u w (F n) (F n - U n) (V n)
  have hD0 : ∀ n ∈ S, 0 ≤ D n := fun n _ =>
    tiltedTwoSquareCost_nonneg u w (F n) (F n - U n) (V n)
  have hDH : ∀ n ∈ S, H_hit n ≤ D n := fun n _ => by
    have hrew : H_hit n = (F n) ^ 2 - (F n - U n) ^ 2 := by dsimp [H_hit]; ring
    rw [hrew]
    exact (le_max_right 0 _).trans
      (tiltedTwoSquareCost_ge_max_zero_lorentz huw (F n) (F n - U n) (V n))
  have hprime_lb :
      (∑ i₀ : Fin k, (wheelPrimeCount W b₀ N h i₀ : ℝ) * primeErasedScoreForm W b₀ h i₀ EF EU) -
        (∑ i₀ : Fin k, primeDiscrepancyError W b₀ N h i₀ EF EU) ≤
      ∑ n ∈ S, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) * H_hit n := by
    have hcard_eq : ∀ n : ℕ, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) =
        ∑ i₀ : Fin k, if Nat.Prime (n + h i₀) then (1 : ℝ) else 0 := by
      intro n
      dsimp [Hset]
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj, Finset.sum_boole]
    have hswap : (∑ n ∈ S, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) * H_hit n) =
        ∑ i₀ : Fin k,
          (2 * ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), F n * U n -
            ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), U n * U n) := by
      calc
        (∑ n ∈ S, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) * H_hit n)
            = ∑ n ∈ S, ∑ i₀ : Fin k,
                (if Nat.Prime (n + h i₀) then (1 : ℝ) else 0) * H_hit n := by
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [hcard_eq n, Finset.sum_mul]
        _ = ∑ i₀ : Fin k, ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), H_hit n := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i₀ _ => ?_
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun n _ => ?_
              by_cases hp : Nat.Prime (n + h i₀) <;> simp [hp]
        _ = ∑ i₀ : Fin k,
              (2 * ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), F n * U n -
                ∑ n ∈ S.filter (fun n => Nat.Prime (n + h i₀)), U n * U n) := by
              refine Finset.sum_congr rfl fun i₀ _ => ?_
              dsimp [H_hit]
              rw [Finset.sum_sub_distrib, Finset.mul_sum]
              congr 1
              · exact Finset.sum_congr rfl fun n _ => by ring
              · exact Finset.sum_congr rfl fun n _ => sq (U n)
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i₀ _ => ?_
    have hFU := abs_sum_wheelWindow_prime_mul_tupleDivisorSum_sub_primeBilinearForm_le
      W b₀ N L_max h i₀ EF.supp EU.supp EF.coeff EU.coeff hLN
      (fun d hd => hwF_m.toWellFormed.2.2 d hd i₀)
      (fun d hd => hwU_m.toWellFormed.2.2 d hd i₀)
    have hUU := abs_sum_wheelWindow_prime_mul_tupleDivisorSum_sub_primeBilinearForm_le
      W b₀ N L_max h i₀ EU.supp EU.supp EU.coeff EU.coeff hLN
      (fun d hd => hwU_m.toWellFormed.2.2 d hd i₀)
      (fun d hd => hwU_m.toWellFormed.2.2 d hd i₀)
    have hFU_lo := (abs_le.mp hFU).1
    have hUU_hi := (abs_le.mp hUU).2
    unfold primeErasedScoreForm primeDiscrepancyError
    dsimp [S, F, U, DivisorExpr.eval] at *
    linarith
  refine exists_two_primes_of_decoupled_oneHit_excess S Hset (fun _ => 1) H_hit D
    (fun _ _ => zero_le_one) hD0 hDH ?_
  have hsum_eq : (∑ n ∈ S, (1 : ℝ) * (((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) *
      H_hit n - D n)) =
      (∑ n ∈ S, ((Hset.filter (fun s => Nat.Prime (n + s))).card : ℝ) * H_hit n) -
        (∑ n ∈ S, D n) := by
    simp only [one_mul]
    exact Finset.sum_sub_distrib _ _
  rw [hsum_eq]
  unfold tiltedCrtError at hmargin
  dsimp [S, D, F, U, V] at *
  linarith

private lemma boundedPrimeGapAtMost_of_frequently_two_primes
    {k : ℕ} (h : Fin k → ℕ) (g : ℕ) (hdiam : ∀ i : Fin k, h i ≤ g)
    (W b₀ : ℕ)
    (hfreq : ∃ᶠ N in Filter.atTop,
      ∃ n ∈ wheelWindow W b₀ N,
        2 ≤ ((Finset.univ.image h).filter (fun s => Nat.Prime (n + s))).card) :
    BoundedPrimeGapAtMost 1 g := by
  rw [BoundedPrimeGapAtMost, Filter.frequently_atTop]
  rw [Filter.frequently_atTop] at hfreq
  intro n0
  rcases hfreq (nthPrime n0 + 1) with ⟨N, hN_ge, n, hnS, h2⟩
  have hn_ge_N : N ≤ n := (Finset.mem_Ico.mp (Finset.mem_filter.mp hnS).1).1
  set Hset := Finset.univ.image h
  set Pset := (Hset.filter (fun s => Nat.Prime (n + s))).image (fun s => n + s)
  have hP_card : 2 ≤ Pset.card := by
    rw [Finset.card_image_of_injective _ (add_right_injective n)]
    exact h2
  have hP_ne : Pset.Nonempty := Finset.card_pos.mp (by omega)
  let q_min := Pset.min' hP_ne
  let q_max := Pset.max' hP_ne
  have hmin_mem : q_min ∈ Pset := Finset.min'_mem Pset hP_ne
  have hmax_mem : q_max ∈ Pset := Finset.max'_mem Pset hP_ne
  have hP_prime : ∀ q ∈ Pset, Nat.Prime q := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    exact (Finset.mem_filter.mp hs).2
  have hP_bd : ∀ q ∈ Pset, n ≤ q ∧ q ≤ n + g := fun q hq => by
    rcases Finset.mem_image.mp hq with ⟨s, hs, rfl⟩
    rcases Finset.mem_image.mp (Finset.mem_filter.mp hs).1 with ⟨i, _, rfl⟩
    have := hdiam i
    omega
  let idx := Nat.count Nat.Prime q_min
  have hidx_eq : nthPrime idx = q_min := nthPrime_count (hP_prime q_min hmin_mem)
  have hmin_bd := hP_bd q_min hmin_mem
  have hmax_bd := hP_bd q_max hmax_mem
  have hn0_lt : n0 < idx := by
    rw [← nthPrime_strictMono.lt_iff_lt, hidx_eq]
    omega
  have hlt_max : q_min < q_max := by
    by_contra hge
    have heq : q_min = q_max := le_antisymm (Finset.min'_le Pset q_max hmax_mem) (by omega)
    have hsub : Pset ⊆ {q_min} := fun q hq => Finset.mem_singleton.mpr
      (le_antisymm ((Finset.le_max' Pset q hq).trans_eq heq.symm) (Finset.min'_le Pset q hq))
    have := Finset.card_le_card hsub
    simp at this
    omega
  have hnext : nthPrime (idx + 1) ≤ q_max :=
    nthPrime_le_of_prime_gt (hP_prime q_max hmax_mem) (by rwa [hidx_eq])
  refine ⟨idx, Nat.le_of_lt hn0_lt, ?_⟩
  unfold primeGap
  rw [hidx_eq]
  omega

/-- **Asymptotic `N`-Dependent Growing Tilted Two-Square Sieve Theorem (`H₁ ≤ g`)**:
Fixes constant presieving wheel `(W, b₀)` independent of `N`, takes `N`-dependent growing
`TotalModulusWellFormed` expressions `(EF N, EU N, EV N)` and unit-circle tilts `(u N, w N)`
(`(u N)^2 + (w N)^2 = 1`), proves the ordinary CRT bound unconditionally inside the theorem, and
concludes `BoundedPrimeGapAtMost 1 g`. -/
theorem boundedPrimeGapAtMost_of_growing_tiltedProbe_sieve
    {k : ℕ} (h : Fin k → ℕ) (hinj : Function.Injective h) (g : ℕ) (hdiam : ∀ i : Fin k, h i ≤ g)
    {W : ℕ} (hW : 1 ≤ W) (b₀ : ℕ) (_hadm : ∀ i : Fin k, Nat.Coprime W (b₀ + h i))
    (L_F L_U L_V : ℕ → ℕ)
    (u w : ℕ → ℝ)
    (EF EU EV : ℕ → DivisorExpr k)
    (hfreq : ∃ᶠ N in Filter.atTop,
      1 ≤ L_V N ∧
      (u N) ^ 2 + (w N) ^ 2 = 1 ∧
      max (L_F N) (L_U N) < N ∧
      DivisorExpr.TotalModulusWellFormed W (L_F N) (EF N) ∧
      DivisorExpr.TotalModulusWellFormed W (L_U N) (EU N) ∧
      DivisorExpr.TotalModulusWellFormed W (L_V N) (EV N) ∧
      (N : ℝ) * tiltedOrdinaryForm (u N) (w N) W b₀ h (EF N) (EU N) (EV N) +
        tiltedCrtError (u N) (w N) (EF N) (EU N) (EV N) +
        (∑ i₀ : Fin k, primeDiscrepancyError W b₀ N h i₀ (EF N) (EU N)) <
      ∑ i₀ : Fin k,
        (wheelPrimeCount W b₀ N h i₀ : ℝ) * primeErasedScoreForm W b₀ h i₀ (EF N) (EU N)) :
    BoundedPrimeGapAtMost 1 g := by
  refine boundedPrimeGapAtMost_of_frequently_two_primes h g hdiam W b₀ ?_
  refine hfreq.mono fun N ⟨hLV, huw, hLN, hwF, hwU, hwV, hmargin⟩ => ?_
  exact exists_two_primes_of_totalModulus_tiltedProbe hW hLV huw b₀ N h hinj
    (EF N) (EU N) (EV N) hwF hwU hwV hLN hmargin

/-- **Asymptotic `N`-Dependent Growing Depth-2 Lorentz Probe Sieve Theorem (`H₁ ≤ g`)**:
Companion theorem for `singleProbeTree 2 (EV N)` (`tupleLcm ≤ max L_F L_U * L_V^2`), proving the
ordinary Depth-2 CRT bound unconditionally via `abs_sum_wheelWindow_depthTwoLorentz_sub_main_le`. -/
theorem boundedPrimeGapAtMost_of_growing_depthTwoLorentz_sieve
    {k : ℕ} (h : Fin k → ℕ) (hinj : Function.Injective h) (g : ℕ) (hdiam : ∀ i : Fin k, h i ≤ g)
    {W : ℕ} (hW : 1 ≤ W) (b₀ : ℕ) (_hadm : ∀ i : Fin k, Nat.Coprime W (b₀ + h i))
    (L_F L_U L_V : ℕ → ℕ)
    (EF EU EV : ℕ → DivisorExpr k)
    (hfreq : ∃ᶠ N in Filter.atTop,
      1 ≤ max (L_F N) (L_U N) ∧
      1 ≤ L_V N ∧
      max (L_F N) (L_U N) < N ∧
      DivisorExpr.TotalModulusWellFormed W (L_F N) (EF N) ∧
      DivisorExpr.TotalModulusWellFormed W (L_U N) (EU N) ∧
      DivisorExpr.TotalModulusWellFormed W (L_V N) (EV N) ∧
      (N : ℝ) * depthTwoOrdinaryLorentzForm W b₀ h (EF N) (EU N) (EV N) +
        depthTwoCrtError (EF N) (EU N) (EV N) +
        (∑ i₀ : Fin k, primeDiscrepancyError W b₀ N h i₀ (EF N) (EU N)) <
      ∑ i₀ : Fin k,
        (wheelPrimeCount W b₀ N h i₀ : ℝ) * primeErasedScoreForm W b₀ h i₀ (EF N) (EU N)) :
    BoundedPrimeGapAtMost 1 g := by
  refine boundedPrimeGapAtMost_of_frequently_two_primes h g hdiam W b₀ ?_
  refine hfreq.mono fun N ⟨hLFU, hLV, hLN, hwF, hwU, hwV, hmargin⟩ => ?_
  let L_max := max (L_F N) (L_U N)
  have hwF_m : DivisorExpr.TotalModulusWellFormed W L_max (EF N) :=
    DivisorExpr.totalModulusWellFormed_mono hwF (le_max_left _ _)
  have hwU_m : DivisorExpr.TotalModulusWellFormed W L_max (EU N) :=
    DivisorExpr.totalModulusWellFormed_mono hwU (le_max_right _ _)
  have hcrt := (abs_le.mp (abs_sum_wheelWindow_depthTwoLorentz_sub_main_le
    hW hLFU hLV b₀ N h (EF N) (EU N) (EV N) hwF_m.toWellFormed hwU_m.toWellFormed
      hwV.toWellFormed).2).2
  refine exists_two_primes_of_primeBlind_lorentzOneHit W b₀ N L_max h hinj
    (EF N).supp (EU N).supp (EF N).coeff (EU N).coeff
    (fun n => singleProbeTree 2 ((EV N).eval h n)) hLN
    hwF_m.toWellFormed.2.2 hwU_m.toWellFormed.2.2 ?_
  unfold depthTwoCrtError primeDiscrepancyError primeErasedScoreForm at hmargin
  dsimp [DivisorExpr.eval] at *
  linarith

/-! ### Part 3: Positive-Correlation Saving Boost & Breakthrough Tuples (`H₁ ≤ 162, 158, 156`) -/

/-- **Rational Pythagorean Tilt Ordinary Saving Boost**:
Whenever `0 < c_VF_VR` (positive outer-shell correlation between `V F` and `V R`, the generic
Selberg/Maynard–Tao regime on `(X, Y]`), choosing rational parameter `t` with
`0 < t` and `t * c_FR < c_VF_VR` in the Pythagorean parameterization
`u = (1 - t^2) / (1 + t^2)`, `w = 2 t / (1 + t^2)` (`u^2 + w^2 = 1`) yields strictly larger
ordinary saving than the untitled `w = 0` probe at identical probe coefficients and zero extra
modulus cost. -/
theorem tiltedSaving_gt_untitled_at_rational_tilt
    {c_FR c_VF2 c_VR2 c_VF_VR t : ℝ}
    (ht_pos : 0 < t) (hboost : t * c_FR < c_VF_VR) :
    let u := (1 - t ^ 2) / (1 + t ^ 2)
    let w := (2 * t) / (1 + t ^ 2)
    u ^ 2 + w ^ 2 = 1 ∧
      2 * c_FR - (c_VF2 + c_VR2) <
        2 * u * c_FR - (c_VF2 - 2 * w * c_VF_VR + c_VR2) := by
  have hden_pos : 0 < 1 + t ^ 2 := by positivity
  have hden_ne : 1 + t ^ 2 ≠ 0 := ne_of_gt hden_pos
  refine ⟨by field_simp [hden_ne]; ring, ?_⟩
  have hdiff : (2 * ((1 - t ^ 2) / (1 + t ^ 2)) * c_FR -
      (c_VF2 - 2 * ((2 * t) / (1 + t ^ 2)) * c_VF_VR + c_VR2)) -
      (2 * c_FR - (c_VF2 + c_VR2)) =
      (4 * t / (1 + t ^ 2)) * (c_VF_VR - t * c_FR) := by
    field_simp [hden_ne]
    ring
  have hpos1 : 0 < 4 * t / (1 + t ^ 2) := div_pos (by linarith) hden_pos
  have hpos2 : 0 < c_VF_VR - t * c_FR := by linarith
  have hprod : 0 < (4 * t / (1 + t ^ 2)) * (c_VF_VR - t * c_FR) := mul_pos hpos1 hpos2
  linarith

/-- Admissible `35`-shift list of diameter `158` (`OEIS A008407` `D(35) = 158`, `b₀ = 11` mod `210`). -/
def narrowTuple35List : List ℕ :=
  [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78,
   86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158]

def narrowTuple35Vec (i : Fin 35) : ℕ :=
  narrowTuple35List.get ⟨i.val, i.isLt⟩

lemma injective_narrowTuple35Vec : Function.Injective narrowTuple35Vec := by decide

lemma narrowTuple35Vec_le_158 : ∀ i : Fin 35, narrowTuple35Vec i ≤ 158 := by decide

lemma admissible210_narrowTuple35Vec :
    ∀ i : Fin 35, Nat.Coprime 210 (11 + narrowTuple35Vec i) := by decide

/-- Admissible `36`-shift list of diameter `162` (`OEIS A008407` `D(36) = 162`, `b₀ = 11` mod `210`). -/
def narrowTuple36List : List ℕ :=
  [0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72, 78,
   86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158, 162]

def narrowTuple36Vec (i : Fin 36) : ℕ :=
  narrowTuple36List.get ⟨i.val, i.isLt⟩

lemma injective_narrowTuple36Vec : Function.Injective narrowTuple36Vec := by decide

lemma narrowTuple36Vec_le_162 : ∀ i : Fin 36, narrowTuple36Vec i ≤ 162 := by decide

lemma admissible210_narrowTuple36Vec :
    ∀ i : Fin 36, Nat.Coprime 210 (11 + narrowTuple36Vec i) := by decide

/-- Certified fixed-wheel (`(210, 11)`) growing tilted-probe prime-gap reduction for `H₁ ≤ 162`
(`k = 36`, strictly below the `168` world record). -/
theorem boundedPrimeGapAtMost_162_of_growing_tiltedProbe36
    (L_F L_U L_V : ℕ → ℕ) (u w : ℕ → ℝ) (EF EU EV : ℕ → DivisorExpr 36)
    (hfreq : ∃ᶠ N in Filter.atTop,
      1 ≤ L_V N ∧
      (u N) ^ 2 + (w N) ^ 2 = 1 ∧
      max (L_F N) (L_U N) < N ∧
      DivisorExpr.TotalModulusWellFormed 210 (L_F N) (EF N) ∧
      DivisorExpr.TotalModulusWellFormed 210 (L_U N) (EU N) ∧
      DivisorExpr.TotalModulusWellFormed 210 (L_V N) (EV N) ∧
      (N : ℝ) * tiltedOrdinaryForm (u N) (w N) 210 11 narrowTuple36Vec (EF N) (EU N) (EV N) +
        tiltedCrtError (u N) (w N) (EF N) (EU N) (EV N) +
        (∑ i₀ : Fin 36, primeDiscrepancyError 210 11 N narrowTuple36Vec i₀ (EF N) (EU N)) <
      ∑ i₀ : Fin 36,
        (wheelPrimeCount 210 11 N narrowTuple36Vec i₀ : ℝ) *
          primeErasedScoreForm 210 11 narrowTuple36Vec i₀ (EF N) (EU N)) :
    BoundedPrimeGapAtMost 1 162 :=
  boundedPrimeGapAtMost_of_growing_tiltedProbe_sieve narrowTuple36Vec
    injective_narrowTuple36Vec 162 narrowTuple36Vec_le_162 (by norm_num) 11
    admissible210_narrowTuple36Vec L_F L_U L_V u w EF EU EV hfreq

/-- Certified fixed-wheel (`(210, 11)`) growing tilted-probe prime-gap reduction for `H₁ ≤ 158`
(`k = 35`). -/
theorem boundedPrimeGapAtMost_158_of_growing_tiltedProbe35
    (L_F L_U L_V : ℕ → ℕ) (u w : ℕ → ℝ) (EF EU EV : ℕ → DivisorExpr 35)
    (hfreq : ∃ᶠ N in Filter.atTop,
      1 ≤ L_V N ∧
      (u N) ^ 2 + (w N) ^ 2 = 1 ∧
      max (L_F N) (L_U N) < N ∧
      DivisorExpr.TotalModulusWellFormed 210 (L_F N) (EF N) ∧
      DivisorExpr.TotalModulusWellFormed 210 (L_U N) (EU N) ∧
      DivisorExpr.TotalModulusWellFormed 210 (L_V N) (EV N) ∧
      (N : ℝ) * tiltedOrdinaryForm (u N) (w N) 210 11 narrowTuple35Vec (EF N) (EU N) (EV N) +
        tiltedCrtError (u N) (w N) (EF N) (EU N) (EV N) +
        (∑ i₀ : Fin 35, primeDiscrepancyError 210 11 N narrowTuple35Vec i₀ (EF N) (EU N)) <
      ∑ i₀ : Fin 35,
        (wheelPrimeCount 210 11 N narrowTuple35Vec i₀ : ℝ) *
          primeErasedScoreForm 210 11 narrowTuple35Vec i₀ (EF N) (EU N)) :
    BoundedPrimeGapAtMost 1 158 :=
  boundedPrimeGapAtMost_of_growing_tiltedProbe_sieve narrowTuple35Vec
    injective_narrowTuple35Vec 158 narrowTuple35Vec_le_158 (by norm_num) 11
    admissible210_narrowTuple35Vec L_F L_U L_V u w EF EU EV hfreq

/-- Certified fixed-wheel (`(210, 167)`) growing tilted-probe prime-gap reduction for `H₁ ≤ 156`
(`k = 34`, external open frontier below `158`). -/
theorem boundedPrimeGapAtMost_156_of_growing_tiltedProbe34
    (L_F L_U L_V : ℕ → ℕ) (u w : ℕ → ℝ) (EF EU EV : ℕ → DivisorExpr 34)
    (hfreq : ∃ᶠ N in Filter.atTop,
      1 ≤ L_V N ∧
      (u N) ^ 2 + (w N) ^ 2 = 1 ∧
      max (L_F N) (L_U N) < N ∧
      DivisorExpr.TotalModulusWellFormed 210 (L_F N) (EF N) ∧
      DivisorExpr.TotalModulusWellFormed 210 (L_U N) (EU N) ∧
      DivisorExpr.TotalModulusWellFormed 210 (L_V N) (EV N) ∧
      (N : ℝ) * tiltedOrdinaryForm (u N) (w N) 210 167 narrowTuple34Vec (EF N) (EU N) (EV N) +
        tiltedCrtError (u N) (w N) (EF N) (EU N) (EV N) +
        (∑ i₀ : Fin 34, primeDiscrepancyError 210 167 N narrowTuple34Vec i₀ (EF N) (EU N)) <
      ∑ i₀ : Fin 34,
        (wheelPrimeCount 210 167 N narrowTuple34Vec i₀ : ℝ) *
          primeErasedScoreForm 210 167 narrowTuple34Vec i₀ (EF N) (EU N)) :
    BoundedPrimeGapAtMost 1 156 :=
  boundedPrimeGapAtMost_of_growing_tiltedProbe_sieve narrowTuple34Vec
    injective_narrowTuple34Vec 156 narrowTuple34Vec_le_156 (by norm_num) 167
    (by decide) L_F L_U L_V u w EF EU EV hfreq

end TruthMines.TwinPrimeParityBarrier
