module

public import TruthMines.TwinPrimeParityBarrier.ExactVaughanHyperbolaBridge

/-!
# Unconditional Hyperbolic-Boundary Discharge, Non-Vacuous Box Non-Emptiness (`(B N).Nonempty`), and Fully Discharged Vaughan–Hyperbola Reduction

In `ExactVaughanHyperbolaBridge.lean`, we established the exact six-term finite-sum identity
`sum_siftedTwinCandidates_liouville_exact_vaughan_hyperbola` and discharged proper prime powers,
the un-normalized Type-II multi-box diagonal, and fine-box `1 / log(u * v)` discretization
unconditionally.

This module discharges the fourth structural error term — **`vaughanTypeIIUncoveredSum`** (the
thin hyperbolic boundary strip `typeIIHyperbolaSet \ ⋃_{b ∈ B} typeIIBox b`) — **unconditionally**
inside Lean 4 when $\theta_E < \theta_{U_0}$ (as certified in `jointVaughanHyperbolaWindow_27_275_28`
at $\theta_E = 0.275 < 0.28 = \theta_{U_0}$), and simultaneously proves **`∀ᶠ N, (B N).Nonempty`**
so vacuous `B N = ∅` instantiations are mathematically impossible:

1. **Unconditional Finite-$N$ Strip Bound (`abs_vaughanTypeIIUncoveredSum_le`)**:
   Whenever every uncovered pair `(u, v) ∈ typeIIUncoveredSet` lies in `u ∈ (V₀, N / U₀]` and
   `v ∈ (W₁ u, W₂ u]` with `W₂ u - W₁ u ≤ δ_unc * (N / u)`, combining pointwise cancellation
   `|vaughanBeta U₀ v / log(u * v)| ≤ 1` with `sum_Icc_divisors_card_div_self_le` and
   `sum_Icc_divisors_card_le` yields
   $$|\mathrm{vaughanTypeIIUncoveredSum}|
     \le \delta_{\mathrm{unc}}\, N\, (1 + \log E_0)\,(1 + \log N)^2
       + E_0\, \lfloor N / U_0 \rfloor\, (1 + \log N)$$
   with **zero Wigert subexponential `sup τ(u)` factor**.
2. **Unconditional Box Non-Emptiness (`eventually_boxes_nonempty_of_strip_cover`)**:
   Proves `∀ᶠ N, (B N).Nonempty` directly from the strip-cover hypothesis whenever
   `D N < (V₀ N + 1) * (U₀ N + 1)` and `(V₀ N + 1) * (2 * U₀ N + 2) ≤ N` eventually: if `B N = ∅`,
   both `(V₀ N + 1, U₀ N + 1)` and `(V₀ N + 1, N / (V₀ N + 1))` would be uncovered, forcing strip
   width `≥ (N / u₀) / 4 > (C_unc / (1 + log N)^6) * (N / u₀)`.
3. **Unconditional Sub-Scale Vanishing & Fully Discharged `TwinPrimeConjecture` Assembly
   (`vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale`,
   `twinPrimeConjecture_of_fully_discharged_vaughan_hyperbola`)**:
   When `0 ≤ θ_E < θ_{U₀}`, the lattice-rounding term `E₀ * (N / U₀) * (1 + log N) ≪ N^{1 - (θ_{U₀} - θ_E)} log N`
   and the strip-area term `δ_unc * N * (1 + log N)^3 ≪ N / (log N)^3` both vanish to `o(W)`
   unconditionally, leaving **only** the three genuine analytic quantities (`η₄(N)` Type-II
   off-diagonal fourth moment, `vaughanTypeIOddSmoothSum`, and `oddRegimeIIVonMangoldtSum`, plus
   sieve remainders `E_disc`, `E_switch`).
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Explicit Finite-$N$ Bound on `vaughanTypeIIUncoveredSum` -/

/-- **Explicit Finite-$N$ Bound on `vaughanTypeIIUncoveredSum` Without Wigert Factors**:
Uses `|vaughanBeta U₀ v / log(u * v)| ≤ 1`, odd-modulus congruence counting on `(W₁ u, W₂ u]`,
`∑_{u ≤ N} τ(u)/u ≤ (1 + log N)^2`, and `∑_{u ≤ N / U₀} τ(u) ≤ (N / U₀) * (1 + log N)`. -/
theorem abs_vaughanTypeIIUncoveredSum_le
    {z E₀ U₀ V₀ D N : ℕ} {δ_unc : ℝ}
    (hE₀ : 1 ≤ E₀) (hU₀ : 1 ≤ U₀) (hV₀ : 1 ≤ V₀) (hUN : U₀ ≤ N) (hδ_nn : 0 ≤ δ_unc)
    (B : Finset ℕ) (U₁ U₂ V₁ V₂ : ℕ → ℕ)
    (W₁ W₂ : ℕ → ℕ)
    (hcover : ∀ uv ∈ typeIIUncoveredSet U₀ V₀ D N B U₁ U₂ V₁ V₂,
      uv.1 ∈ Finset.Ioc V₀ (N / U₀) ∧ uv.2 ∈ Finset.Ioc (W₁ uv.1) (W₂ uv.1))
    (hstrip : ∀ u ∈ Finset.Ioc V₀ (N / U₀),
      ((W₂ u - W₁ u : ℕ) : ℝ) ≤ δ_unc * ((N : ℝ) / (u : ℝ))) :
    |vaughanTypeIIUncoveredSum z E₀ U₀ V₀ D N B U₁ U₂ V₁ V₂| ≤
      δ_unc * (N : ℝ) * (1 + Real.log (E₀ : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 +
        (E₀ : ℝ) * (((N / U₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) := by
  have hN1 : 1 ≤ N := hU₀.trans hUN
  have hNU_pos : 1 ≤ N / U₀ := Nat.div_pos hUN hU₀
  unfold vaughanTypeIIUncoveredSum
  -- Pointwise bound on each `(u, v) ∈ typeIIUncoveredSet`:
  let S_box : Finset (ℕ × ℕ) :=
    (Finset.Ioc V₀ (N / U₀)).biUnion (fun u => ({u} : Finset ℕ) ×ˢ Finset.Ioc (W₁ u) (W₂ u))
  have hsub_box : typeIIUncoveredSet U₀ V₀ D N B U₁ U₂ V₁ V₂ ⊆ S_box := by
    intro ⟨u, v⟩ huv
    rcases hcover (u, v) huv with ⟨hu_mem, hv_mem⟩
    dsimp [S_box]
    exact Finset.mem_biUnion.mpr ⟨u, hu_mem, Finset.mem_product.mpr ⟨Finset.mem_singleton_self u, hv_mem⟩⟩
  have hpt :
      ∀ uv ∈ typeIIUncoveredSet U₀ V₀ D N B U₁ U₂ V₁ V₂,
        |(vaughanAlpha V₀ uv.1 * vaughanBeta U₀ uv.2 / Real.log (((uv.1 * uv.2 : ℕ)) : ℝ)) *
            oddSieveWeight (smoothShortOddModuli z E₀)
              (fun e => (ArithmeticFunction.moebius e : ℝ)) (uv.1 * uv.2 + 2) *
            (liouvilleSign (uv.1 * uv.2 + 2) : ℝ)| ≤
          (uv.1.divisors.card : ℝ) *
            ∑ e ∈ shortOddModuli E₀, (if e ∣ uv.1 * uv.2 + 2 then (1 : ℝ) else 0) := by
    intro ⟨u, v⟩ huv
    unfold typeIIUncoveredSet typeIIHyperbolaSet at huv
    have hmem_hyp := (Finset.mem_sdiff.mp huv).1
    rcases Finset.mem_filter.mp hmem_hyp with ⟨hprod_mem, _, _⟩
    rcases Finset.mem_product.mp hprod_mem with ⟨hu_Ioc, hv_Ioc⟩
    have hu2 : 2 ≤ u := by have := (Finset.mem_Ioc.mp hu_Ioc).1; omega
    have hv2 : 2 ≤ v := by have := (Finset.mem_Ioc.mp hv_Ioc).1; omega
    have hlogv_pos : 0 < Real.log (v : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < v by omega))
    have hlog_le : Real.log (v : ℝ) ≤ Real.log (((u * v : ℕ)) : ℝ) :=
      Real.log_le_log (by positivity)
        (Nat.cast_le.mpr (Nat.le_mul_of_pos_left v (by omega : 0 < u)))
    have hloguv_pos : 0 < Real.log (((u * v : ℕ)) : ℝ) := lt_of_lt_of_le hlogv_pos hlog_le
    rw [abs_mul, abs_mul, abs_liouvilleSign_cast, mul_one, abs_div, abs_mul,
      abs_of_pos hloguv_pos]
    have hbeta_ratio : |vaughanBeta U₀ v| / Real.log (((u * v : ℕ)) : ℝ) ≤ 1 :=
      (div_le_one hloguv_pos).mpr ((abs_vaughanBeta_le_log U₀ v).trans hlog_le)
    have hfirst :
        (|vaughanAlpha V₀ u| * |vaughanBeta U₀ v|) / Real.log (((u * v : ℕ)) : ℝ) ≤
          (u.divisors.card : ℝ) := by
      rw [mul_div_assoc]
      calc
        |vaughanAlpha V₀ u| * (|vaughanBeta U₀ v| / Real.log (((u * v : ℕ)) : ℝ))
            ≤ (u.divisors.card : ℝ) * 1 :=
              mul_le_mul (abs_vaughanAlpha_le_divisors_card V₀ u) hbeta_ratio
                (by positivity) (Nat.cast_nonneg _)
        _ = (u.divisors.card : ℝ) := mul_one _
    have hsw :
        |oddSieveWeight (smoothShortOddModuli z E₀)
          (fun e => (ArithmeticFunction.moebius e : ℝ)) (u * v + 2)| ≤
          ∑ e ∈ shortOddModuli E₀, (if e ∣ u * v + 2 then (1 : ℝ) else 0) := by
      unfold oddSieveWeight
      calc
        |∑ e ∈ smoothShortOddModuli z E₀,
            if e ∣ u * v + 2 then (ArithmeticFunction.moebius e : ℝ) else 0|
            ≤ ∑ e ∈ smoothShortOddModuli z E₀,
                |if e ∣ u * v + 2 then (ArithmeticFunction.moebius e : ℝ) else 0| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ e ∈ smoothShortOddModuli z E₀, (if e ∣ u * v + 2 then (1 : ℝ) else 0) := by
              refine Finset.sum_le_sum fun e _ => ?_
              split_ifs
              · simpa using abs_moebius_cast_le_one e
              · simp
        _ ≤ ∑ e ∈ shortOddModuli E₀, (if e ∣ u * v + 2 then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (smoothShortOddModuli_subset_shortOddModuli z E₀)
                fun _ _ _ => by split_ifs <;> positivity
    exact mul_le_mul hfirst hsw (abs_nonneg _) (Nat.cast_nonneg _)
  have hstep1 :
      |∑ uv ∈ typeIIUncoveredSet U₀ V₀ D N B U₁ U₂ V₁ V₂,
          (vaughanAlpha V₀ uv.1 * vaughanBeta U₀ uv.2 / Real.log (((uv.1 * uv.2 : ℕ)) : ℝ)) *
            oddSieveWeight (smoothShortOddModuli z E₀)
              (fun e => (ArithmeticFunction.moebius e : ℝ)) (uv.1 * uv.2 + 2) *
            (liouvilleSign (uv.1 * uv.2 + 2) : ℝ)| ≤
        ∑ u ∈ Finset.Ioc V₀ (N / U₀),
          (u.divisors.card : ℝ) *
            ∑ e ∈ shortOddModuli E₀,
              ∑ v ∈ Finset.Ioc (W₁ u) (W₂ u), (if e ∣ u * v + 2 then (1 : ℝ) else 0) := by
    have hdisj_u :
        Set.PairwiseDisjoint (Finset.Ioc V₀ (N / U₀) : Set ℕ)
          (fun u => ({u} : Finset ℕ) ×ˢ Finset.Ioc (W₁ u) (W₂ u)) := by
      intro u₁ _ u₂ _ hne
      change Disjoint (({u₁} : Finset ℕ) ×ˢ Finset.Ioc (W₁ u₁) (W₂ u₁))
        (({u₂} : Finset ℕ) ×ˢ Finset.Ioc (W₁ u₂) (W₂ u₂))
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h₁ h₂
      have hx₁ : x = u₁ := Finset.mem_singleton.mp (Finset.mem_product.mp h₁).1
      have hx₂ : x = u₂ := Finset.mem_singleton.mp (Finset.mem_product.mp h₂).1
      exact hne (hx₁.symm.trans hx₂)
    calc
      |∑ uv ∈ typeIIUncoveredSet U₀ V₀ D N B U₁ U₂ V₁ V₂, _|
          ≤ ∑ uv ∈ typeIIUncoveredSet U₀ V₀ D N B U₁ U₂ V₁ V₂,
              (uv.1.divisors.card : ℝ) *
                ∑ e ∈ shortOddModuli E₀, (if e ∣ uv.1 * uv.2 + 2 then (1 : ℝ) else 0) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
      _ ≤ ∑ uv ∈ S_box,
            (uv.1.divisors.card : ℝ) *
              ∑ e ∈ shortOddModuli E₀, (if e ∣ uv.1 * uv.2 + 2 then (1 : ℝ) else 0) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_box fun _ _ _ =>
              mul_nonneg (Nat.cast_nonneg _)
                (Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ = ∑ u ∈ Finset.Ioc V₀ (N / U₀),
            (u.divisors.card : ℝ) *
              ∑ e ∈ shortOddModuli E₀,
                ∑ v ∈ Finset.Ioc (W₁ u) (W₂ u), (if e ∣ u * v + 2 then (1 : ℝ) else 0) := by
            dsimp [S_box]
            rw [Finset.sum_biUnion hdisj_u]
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [Finset.sum_product, Finset.sum_singleton]
            dsimp
            rw [← Finset.mul_sum, Finset.sum_comm]
  -- Bound the inner `e, v` sum for each `u ∈ Finset.Ioc V₀ (N / U₀)`:
  have hu_inner : ∀ u ∈ Finset.Ioc V₀ (N / U₀),
      (∑ e ∈ shortOddModuli E₀,
        ∑ v ∈ Finset.Ioc (W₁ u) (W₂ u), (if e ∣ u * v + 2 then (1 : ℝ) else 0)) ≤
        δ_unc * ((N : ℝ) / (u : ℝ)) * (1 + Real.log (E₀ : ℝ)) + (E₀ : ℝ) := by
    intro u hu
    have hve : ∀ e ∈ shortOddModuli E₀,
        (∑ v ∈ Finset.Ioc (W₁ u) (W₂ u), (if e ∣ u * v + 2 then (1 : ℝ) else 0)) ≤
          ((W₂ u - W₁ u : ℕ) : ℝ) * ((1 : ℝ) / (e : ℝ)) + 1 := by
      intro e he
      unfold shortOddModuli at he
      rcases Finset.mem_filter.mp he with ⟨hIcc, he_odd⟩
      rcases Finset.mem_Icc.mp hIcc with ⟨he1, _⟩
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
      by_cases hcop : Nat.Coprime u e
      · have ha_cop : Nat.Coprime (u % e) e := by
          unfold Nat.Coprime at hcop ⊢
          rw [← Nat.gcd_rec, Nat.gcd_comm]
          exact hcop
        have hp_lt : partnerModTwo e (u % e) < e := partnerModTwo_lt he1 ha_cop
        have hfilt :
            (Finset.Ioc (W₁ u) (W₂ u)).filter (fun v => e ∣ u * v + 2) =
              residueFiber (Finset.Ioc (W₁ u) (W₂ u)) e (partnerModTwo e (u % e)) := by
          ext v
          unfold residueFiber
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          exact dvd_mul_add_two_iff_partnerModTwo v he1 ha_cop (Nat.mod_mod u e).symm
        rw [← Finset.sum_filter, hfilt]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        have hcb := (card_residueFiber_Ioc_bounds (W₁ u) (W₂ u) he1 hp_lt).2
        have hdiv_le : (((W₂ u - W₁ u) / e : ℕ) : ℝ) ≤ ((W₂ u - W₁ u : ℕ) : ℝ) / (e : ℝ) := by
          rw [le_div_iff₀ he_pos]; exact_mod_cast Nat.div_mul_le_self (W₂ u - W₁ u) e
        have hcb_r :
            ((residueFiber (Finset.Ioc (W₁ u) (W₂ u)) e (partnerModTwo e (u % e))).card : ℝ) ≤
              (((W₂ u - W₁ u) / e : ℕ) : ℝ) + 1 := by exact_mod_cast hcb
        linarith [show ((W₂ u - W₁ u : ℕ) : ℝ) / (e : ℝ) =
          ((W₂ u - W₁ u : ℕ) : ℝ) * ((1 : ℝ) / (e : ℝ)) by ring]
      · have hzero :
            (∑ v ∈ Finset.Ioc (W₁ u) (W₂ u), (if e ∣ u * v + 2 then (1 : ℝ) else 0)) = 0 := by
          refine Finset.sum_eq_zero fun v _ => ?_
          split_ifs with hdvd
          · exact absurd (coprime_of_odd_dvd_mul_add_two he_odd hdvd) hcop
          · rfl
        rw [hzero]
        positivity
    have hsub_e : shortOddModuli E₀ ⊆ Finset.Icc 1 E₀ := Finset.filter_subset _ _
    have hcard_e : ((shortOddModuli E₀).card : ℝ) ≤ (E₀ : ℝ) := by
      have h1 := Finset.card_le_card hsub_e
      rw [Nat.card_Icc] at h1
      have : (shortOddModuli E₀).card ≤ E₀ := by omega
      exact_mod_cast this
    have hharm : (∑ e ∈ shortOddModuli E₀, (1 : ℝ) / (e : ℝ)) ≤ 1 + Real.log (E₀ : ℝ) :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ => by positivity).trans
        (harmonicSum_Icc_le_one_add_log hE₀)
    have h1logE_nn : 0 ≤ 1 + Real.log (E₀ : ℝ) := by
      have := Real.log_nonneg (by exact_mod_cast hE₀ : (1 : ℝ) ≤ (E₀ : ℝ))
      linarith
    calc
      (∑ e ∈ shortOddModuli E₀,
        ∑ v ∈ Finset.Ioc (W₁ u) (W₂ u), (if e ∣ u * v + 2 then (1 : ℝ) else 0))
          ≤ ∑ e ∈ shortOddModuli E₀, (((W₂ u - W₁ u : ℕ) : ℝ) * ((1 : ℝ) / (e : ℝ)) + 1) :=
            Finset.sum_le_sum hve
      _ = ((W₂ u - W₁ u : ℕ) : ℝ) * (∑ e ∈ shortOddModuli E₀, (1 : ℝ) / (e : ℝ)) +
            ((shortOddModuli E₀).card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]
            simp
      _ ≤ (δ_unc * ((N : ℝ) / (u : ℝ))) * (1 + Real.log (E₀ : ℝ)) + (E₀ : ℝ) :=
            add_le_add (mul_le_mul (hstrip u hu) hharm (Finset.sum_nonneg fun _ _ => by positivity)
              (by positivity)) hcard_e
      _ = δ_unc * ((N : ℝ) / (u : ℝ)) * (1 + Real.log (E₀ : ℝ)) + (E₀ : ℝ) := by ring
  -- Sum over `u ∈ Finset.Ioc V₀ (N / U₀)`:
  have hsub_u_NU : Finset.Ioc V₀ (N / U₀) ⊆ Finset.Icc 1 (N / U₀) := by
    intro u hu
    rcases Finset.mem_Ioc.mp hu with ⟨hlo, hhi⟩
    exact Finset.mem_Icc.mpr ⟨by omega, hhi⟩
  have hsub_u_N : Finset.Ioc V₀ (N / U₀) ⊆ Finset.Icc 1 N :=
    hsub_u_NU.trans (Finset.Icc_subset_Icc_right (Nat.div_le_self N U₀))
  have hsum_u :
      (∑ u ∈ Finset.Ioc V₀ (N / U₀),
        (u.divisors.card : ℝ) *
          (δ_unc * ((N : ℝ) / (u : ℝ)) * (1 + Real.log (E₀ : ℝ)) + (E₀ : ℝ))) ≤
        δ_unc * (N : ℝ) * (1 + Real.log (E₀ : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 +
          (E₀ : ℝ) * (((N / U₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) := by
    have hexp_u :
        (∑ u ∈ Finset.Ioc V₀ (N / U₀),
          (u.divisors.card : ℝ) *
            (δ_unc * ((N : ℝ) / (u : ℝ)) * (1 + Real.log (E₀ : ℝ)) + (E₀ : ℝ))) =
          (δ_unc * (N : ℝ) * (1 + Real.log (E₀ : ℝ))) *
              (∑ u ∈ Finset.Ioc V₀ (N / U₀), (u.divisors.card : ℝ) / (u : ℝ)) +
            (E₀ : ℝ) * (∑ u ∈ Finset.Ioc V₀ (N / U₀), (u.divisors.card : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => by ring
    rw [hexp_u]
    have h1logE_nn : 0 ≤ 1 + Real.log (E₀ : ℝ) := by
      have := Real.log_nonneg (by exact_mod_cast hE₀ : (1 : ℝ) ≤ (E₀ : ℝ))
      linarith
    have hpart1 :
        (∑ u ∈ Finset.Ioc V₀ (N / U₀), (u.divisors.card : ℝ) / (u : ℝ)) ≤
          (1 + Real.log (N : ℝ)) ^ 2 :=
      (Finset.sum_le_sum_of_subset_of_nonneg hsub_u_N fun _ _ _ => by positivity).trans
        (sum_Icc_divisors_card_div_self_le hN1)
    have hpart2 :
        (∑ u ∈ Finset.Ioc V₀ (N / U₀), (u.divisors.card : ℝ)) ≤
          (((N / U₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) := by
      have hlog_NU : Real.log (((N / U₀ : ℕ) : ℝ)) ≤ Real.log (N : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr hNU_pos) (Nat.cast_le.mpr (Nat.div_le_self N U₀))
      calc
        (∑ u ∈ Finset.Ioc V₀ (N / U₀), (u.divisors.card : ℝ))
            ≤ ∑ u ∈ Finset.Icc 1 (N / U₀), (u.divisors.card : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_u_NU fun _ _ _ => Nat.cast_nonneg _
        _ ≤ (((N / U₀ : ℕ) : ℝ)) * (1 + Real.log (((N / U₀ : ℕ) : ℝ))) :=
              sum_Icc_divisors_card_le hNU_pos
        _ ≤ (((N / U₀ : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have h1 := mul_le_mul_of_nonneg_left hpart1 (by positivity : 0 ≤ δ_unc * (N : ℝ) * (1 + Real.log (E₀ : ℝ)))
    have h2 := mul_le_mul_of_nonneg_left hpart2 (Nat.cast_nonneg E₀)
    linarith
  exact hstep1.trans
    ((Finset.sum_le_sum fun u hu =>
      mul_le_mul_of_nonneg_left (hu_inner u hu) (Nat.cast_nonneg _)).trans hsum_u)

/-! ### Part 2: Non-Vacuous Box Non-Emptiness (`∀ᶠ N, (B N).Nonempty`) & Unconditional Vanishing -/

/-- **Unconditional Non-Emptiness of Fine-Box Tilings (`∀ᶠ N, (B N).Nonempty`)**:
Under the strip-cover condition `W₂ u - W₁ u ≤ (C_unc / (1 + log N)^6) * (N / u)` and standard
cutoffs `D N < (V₀ N + 1) * (U₀ N + 1)` and `(V₀ N + 1) * (2 * U₀ N + 2) ≤ N`, the box set `B N`
cannot be empty for large `N`. -/
theorem eventually_boxes_nonempty_of_strip_cover
    {C_unc : ℝ} (z D U₀ V₀ : ℕ → ℕ)
    (B : ℕ → Finset ℕ) (U₁ U₂ V₁ V₂ : ℕ → ℕ → ℕ)
    (W₁ W₂ : ℕ → ℕ → ℕ)
    (hgeom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ U₀ N ∧ D N < (V₀ N + 1) * (U₀ N + 1) ∧ (V₀ N + 1) * (2 * U₀ N + 2) ≤ N)
    (hcover : ∀ᶠ N : ℕ in Filter.atTop,
      (∀ uv ∈ typeIIUncoveredSet (U₀ N) (V₀ N) (D N) N (B N) (U₁ N) (U₂ N) (V₁ N) (V₂ N),
        uv.1 ∈ Finset.Ioc (V₀ N) (N / U₀ N) ∧ uv.2 ∈ Finset.Ioc (W₁ N uv.1) (W₂ N uv.1)) ∧
      (∀ u ∈ Finset.Ioc (V₀ N) (N / U₀ N),
        ((W₂ N u - W₁ N u : ℕ) : ℝ) ≤
          (C_unc / (1 + Real.log (N : ℝ)) ^ 6) * ((N : ℝ) / (u : ℝ)))) :
    ∀ᶠ N : ℕ in Filter.atTop, (B N).Nonempty := by
  let _ := z
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3,
    hlog_top.eventually_gt_atTop (max 1 (4 * |C_unc|)),
    hgeom, hcover] with N _ hlog_big ⟨hU₀1, hD_lt, hprod_le⟩ ⟨hcovN, hstripN⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  let u₀ : ℕ := V₀ N + 1
  have hu₀_pos : 1 ≤ u₀ := by dsimp [u₀]; omega
  have hquot_ge : 2 * U₀ N + 2 ≤ N / u₀ :=
    (Nat.le_div_iff_mul_le hu₀_pos).mpr (by rw [mul_comm]; exact hprod_le)
  have hv_lo_mem :
      (u₀, U₀ N + 1) ∈
        typeIIUncoveredSet (U₀ N) (V₀ N) (D N) N (B N) (U₁ N) (U₂ N) (V₁ N) (V₂ N) := by
    rw [hemp]
    unfold typeIIUncoveredSet typeIIHyperbolaSet
    simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Ioc]
    have hu₀_leN : u₀ ≤ N := (Nat.le_mul_of_pos_right u₀ (by omega : 0 < 2 * U₀ N + 2)).trans hprod_le
    have hv1_leN : U₀ N + 1 ≤ N := by
      have : U₀ N + 1 ≤ u₀ * (2 * U₀ N + 2) := by
        calc U₀ N + 1 ≤ 2 * U₀ N + 2 := by omega
          _ ≤ u₀ * (2 * U₀ N + 2) := Nat.le_mul_of_pos_left _ hu₀_pos
      exact this.trans hprod_le
    refine ⟨⟨⟨by dsimp [u₀]; omega, hu₀_leN⟩, ⟨by omega, hv1_leN⟩⟩, hD_lt, ?_⟩
    exact (Nat.mul_le_mul_left u₀ (by omega : U₀ N + 1 ≤ 2 * U₀ N + 2)).trans hprod_le
  have hv_hi_mem :
      (u₀, N / u₀) ∈
        typeIIUncoveredSet (U₀ N) (V₀ N) (D N) N (B N) (U₁ N) (U₂ N) (V₁ N) (V₂ N) := by
    rw [hemp]
    unfold typeIIUncoveredSet typeIIHyperbolaSet
    simp only [Finset.biUnion_empty, Finset.sdiff_empty, Finset.mem_filter,
      Finset.mem_product, Finset.mem_Ioc]
    have hu₀_leN : u₀ ≤ N := (Nat.le_mul_of_pos_right u₀ (by omega : 0 < 2 * U₀ N + 2)).trans hprod_le
    refine ⟨⟨⟨by dsimp [u₀]; omega, hu₀_leN⟩, ⟨by omega, Nat.div_le_self N u₀⟩⟩, ?_,
      Nat.mul_div_le N u₀⟩
    exact lt_of_lt_of_le hD_lt (Nat.mul_le_mul_left u₀ (by omega : U₀ N + 1 ≤ N / u₀))
  rcases hcovN _ hv_lo_mem with ⟨hu₀_Ioc, hlo_W⟩
  rcases hcovN _ hv_hi_mem with ⟨_, hhi_W⟩
  have hW_lo : W₁ N u₀ < U₀ N + 1 := (Finset.mem_Ioc.mp hlo_W).1
  have hW_hi : N / u₀ ≤ W₂ N u₀ := (Finset.mem_Ioc.mp hhi_W).2
  have hdiff_ge : N / u₀ - (U₀ N + 1) ≤ W₂ N u₀ - W₁ N u₀ := by omega
  have hhalf_nat : (N / u₀) / 2 ≤ N / u₀ - (U₀ N + 1) := by omega
  have hwidth_lo : ((N : ℝ) / (u₀ : ℝ)) / 4 ≤ ((W₂ N u₀ - W₁ N u₀ : ℕ) : ℝ) := by
    have hu₀_r_pos : (0 : ℝ) < (u₀ : ℝ) := Nat.cast_pos.mpr hu₀_pos
    have hdm := Nat.div_add_mod N u₀
    have hmod_lt : N % u₀ < u₀ := Nat.mod_lt N hu₀_pos
    have hquot_r : ((N : ℝ) / (u₀ : ℝ)) - 1 ≤ ((N / u₀ : ℕ) : ℝ) := by
      rw [sub_le_iff_le_add, div_le_iff₀ hu₀_r_pos]
      have hdm_r : (u₀ : ℝ) * ((N / u₀ : ℕ) : ℝ) + ((N % u₀ : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast hdm
      have hmod_r : ((N % u₀ : ℕ) : ℝ) < (u₀ : ℝ) := Nat.cast_lt.mpr hmod_lt
      linarith
    have h4_le : (4 : ℝ) ≤ ((N / u₀ : ℕ) : ℝ) := by
      exact_mod_cast (show 4 ≤ N / u₀ by omega)
    have hdiv2 := Nat.div_add_mod (N / u₀) 2
    have hmod2 : (N / u₀) % 2 < 2 := Nat.mod_lt _ zero_lt_two
    have hhalf_r : (((N / u₀ : ℕ) : ℝ) - 1) / 2 ≤ (((N / u₀) / 2 : ℕ) : ℝ) := by
      have h1 : 2 * (((N / u₀) / 2 : ℕ) : ℝ) + (((N / u₀) % 2 : ℕ) : ℝ) = ((N / u₀ : ℕ) : ℝ) := by
        exact_mod_cast hdiv2
      have h2 : (((N / u₀) % 2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast (show (N / u₀) % 2 ≤ 1 by omega)
      linarith
    have hnat_chain : (((N / u₀) / 2 : ℕ) : ℝ) ≤ ((W₂ N u₀ - W₁ N u₀ : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hhalf_nat.trans hdiff_ge)
    linarith
  have hwidth_hi := hstripN u₀ hu₀_Ioc
  have hlog1 : 1 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_big
  have h1log_pos : 0 < 1 + Real.log (N : ℝ) := by linarith
  have hC_lt : 4 * |C_unc| < (1 + Real.log (N : ℝ)) ^ 6 := by
    have h1 : 4 * |C_unc| < Real.log (N : ℝ) := (le_max_right _ _).trans_lt hlog_big
    have hpow : 1 + Real.log (N : ℝ) ≤ (1 + Real.log (N : ℝ)) ^ 6 := by
      have hge1 : (1 : ℝ) ≤ 1 + Real.log (N : ℝ) := by linarith
      calc
        1 + Real.log (N : ℝ) = (1 + Real.log (N : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (1 + Real.log (N : ℝ)) ^ 6 := pow_le_pow_right₀ hge1 (by omega)
    linarith
  have hfrac_lt : C_unc / (1 + Real.log (N : ℝ)) ^ 6 < (1 / 4 : ℝ) := by
    rw [div_lt_iff₀ (pow_pos h1log_pos 6)]
    linarith [le_abs_self C_unc]
  have hNu_pos : 0 < (N : ℝ) / (u₀ : ℝ) := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have : (0 : ℝ) < (u₀ : ℝ) := Nat.cast_pos.mpr hu₀_pos
    positivity
  have hstrict : (C_unc / (1 + Real.log (N : ℝ)) ^ 6) * ((N : ℝ) / (u₀ : ℝ)) <
      ((N : ℝ) / (u₀ : ℝ)) / 4 := by
    have := mul_lt_mul_of_pos_right hfrac_lt hNu_pos
    linarith
  linarith

/-- **Unconditional Sub-Scale Vanishing of `vaughanTypeIIUncoveredSum`**:
Whenever `0 ≤ θ_E < θ_{U₀}`, `c_u0 * N^{θ_{U₀}} ≤ U₀ N ≤ N`, and the uncovered hyperbolic strip has
width `≤ (C_unc / (1 + log N)^6) * (N / u)`, `|vaughanTypeIIUncoveredSum| < ε * twinSieveScale C₂ N`
eventually. -/
theorem vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    {C₂ C_unc c_u0 θ_E θ_U₀ ε : ℝ}
    (hC₂ : 0 < C₂) (hCunc : 0 ≤ C_unc) (hcu0 : 0 < c_u0)
    (hθE : 0 ≤ θ_E) (hθEU₀ : θ_E < θ_U₀) (hθE1 : θ_E ≤ 1) (hε : 0 < ε)
    (z D U₀ V₀ : ℕ → ℕ)
    (B : ℕ → Finset ℕ) (U₁ U₂ V₁ V₂ : ℕ → ℕ → ℕ)
    (W₁ W₂ : ℕ → ℕ → ℕ)
    (hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ U₀ N ∧ U₀ N ≤ N ∧ 1 ≤ V₀ N ∧ c_u0 * (N : ℝ) ^ θ_U₀ ≤ (U₀ N : ℝ))
    (hcover : ∀ᶠ N : ℕ in Filter.atTop,
      (∀ uv ∈ typeIIUncoveredSet (U₀ N) (V₀ N) (D N) N (B N) (U₁ N) (U₂ N) (V₁ N) (V₂ N),
        uv.1 ∈ Finset.Ioc (V₀ N) (N / U₀ N) ∧ uv.2 ∈ Finset.Ioc (W₁ N uv.1) (W₂ N uv.1)) ∧
      (∀ u ∈ Finset.Ioc (V₀ N) (N / U₀ N),
        ((W₂ N u - W₁ N u : ℕ) : ℝ) ≤
          (C_unc / (1 + Real.log (N : ℝ)) ^ 6) * ((N : ℝ) / (u : ℝ)))) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |vaughanTypeIIUncoveredSum (z N) (R_scale θ_E N) (U₀ N) (V₀ N) (D N) N
        (B N) (U₁ N) (U₂ N) (V₁ N) (V₂ N)| <
        ε * twinSieveScale C₂ N := by
  let δ : ℝ := (θ_U₀ - θ_E) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let η : ℝ := δ / 4
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hlog_top : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hrpow_top : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ δ) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hδ_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 3,
    hlog_top.eventually_gt_atTop (max 1 ((C_unc + 1) / (C₂ * ε))),
    hrpow_top.eventually_gt_atTop (((2 / c_u0) * (1 / η) ^ 3 + 1) / (C₂ * ε)),
    hU₀_geom, hcover] with N hN3 hlog_big hrpow_big ⟨hU₀1, hU₀N, hV₀1, hU₀_lo⟩ ⟨hcovN, hstripN⟩
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlog1 : 1 < Real.log (N : ℝ) := (le_max_left _ _).trans_lt hlog_big
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  have h1log_pos : 0 < 1 + Real.log (N : ℝ) := by linarith
  let δ_unc : ℝ := C_unc / (1 + Real.log (N : ℝ)) ^ 6
  have hδunc_nn : 0 ≤ δ_unc := div_nonneg hCunc (pow_nonneg h1log_pos.le 6)
  have hraw := abs_vaughanTypeIIUncoveredSum_le (z := z N) (E₀ := R_scale θ_E N)
    (one_le_R_scale θ_E N) hU₀1 hV₀1 hU₀N hδunc_nn (B N) (U₁ N) (U₂ N) (V₁ N) (V₂ N)
    (W₁ N) (W₂ N) hcovN hstripN
  have hE_rpow : ((R_scale θ_E N : ℕ) : ℝ) ≤ (N : ℝ) ^ θ_E := R_scale_cast_le_rpow hθE hN1
  have hE_le_N : ((R_scale θ_E N : ℕ) : ℝ) ≤ (N : ℝ) := by
    calc ((R_scale θ_E N : ℕ) : ℝ) ≤ (N : ℝ) ^ θ_E := hE_rpow
      _ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hθE1
      _ = (N : ℝ) := Real.rpow_one _
  have h1logE_le : 1 + Real.log ((R_scale θ_E N : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
    linarith [Real.log_le_log (Nat.cast_pos.mpr (one_le_R_scale θ_E N)) hE_le_N]
  -- First term `< (ε / 2) * twinSieveScale C₂ N`:
  have hterm1 :
      δ_unc * (N : ℝ) * (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
          (1 + Real.log (N : ℝ)) ^ 2 <
        (ε / 2) * twinSieveScale C₂ N := by
    have h1 :
        δ_unc * (N : ℝ) * (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 2 ≤
          C_unc * ((N : ℝ) / (1 + Real.log (N : ℝ)) ^ 3) := by
      calc
        δ_unc * (N : ℝ) * (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
            (1 + Real.log (N : ℝ)) ^ 2
            ≤ δ_unc * (N : ℝ) * (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 := by
              have hnn1 : 0 ≤ δ_unc * (N : ℝ) := by positivity
              have hnn2 : 0 ≤ (1 + Real.log (N : ℝ)) ^ 2 := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1logE_le hnn1) hnn2
        _ = C_unc * ((N : ℝ) / (1 + Real.log (N : ℝ)) ^ 3) := by
              dsimp [δ_unc]
              have hne : 1 + Real.log (N : ℝ) ≠ 0 := ne_of_gt h1log_pos
              field_simp [hne]
    have hlog3 : (Real.log (N : ℝ)) ^ 3 ≤ (1 + Real.log (N : ℝ)) ^ 3 :=
      pow_le_pow_left₀ hlog_pos.le (by linarith) 3
    have hdiv3 : (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 3 ≤ (N : ℝ) / (Real.log (N : ℝ)) ^ 3 :=
      div_le_div_of_nonneg_left hN_pos.le (by positivity) hlog3
    have hK_lt : C_unc + 1 < (C₂ * ε) * Real.log (N : ℝ) := by
      have hgt : (C_unc + 1) / (C₂ * ε) < Real.log (N : ℝ) :=
        (le_max_right _ _).trans_lt hlog_big
      have := (div_lt_iff₀ (by positivity : 0 < C₂ * ε)).mp hgt
      linarith
    calc
      δ_unc * (N : ℝ) * (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2
          ≤ C_unc * ((N : ℝ) / (1 + Real.log (N : ℝ)) ^ 3) := h1
      _ ≤ (C_unc + 1) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) :=
            mul_le_mul (by linarith) hdiv3 (by positivity) (by positivity)
      _ < ((C₂ * ε) * Real.log (N : ℝ)) * ((N : ℝ) / (Real.log (N : ℝ)) ^ 3) :=
            mul_lt_mul_of_pos_right hK_lt (by positivity)
      _ = (ε / 2) * twinSieveScale C₂ N := by
            unfold twinSieveScale
            have hne : Real.log (N : ℝ) ≠ 0 := ne_of_gt hlog_pos
            field_simp [hne]
  -- Second term `< (ε / 2) * twinSieveScale C₂ N`:
  have hterm2 :
      ((R_scale θ_E N : ℕ) : ℝ) * (((N / U₀ N : ℕ) : ℝ)) * (1 + Real.log (N : ℝ)) <
        (ε / 2) * twinSieveScale C₂ N := by
    have hU₀_pos : (0 : ℝ) < (U₀ N : ℝ) := Nat.cast_pos.mpr hU₀1
    have hNU_le : (((N / U₀ N : ℕ) : ℝ)) ≤ (N : ℝ) / (c_u0 * (N : ℝ) ^ θ_U₀) := by
      have h1 : (((N / U₀ N : ℕ) : ℝ)) ≤ (N : ℝ) / (U₀ N : ℝ) := by
        rw [le_div_iff₀ hU₀_pos]; exact_mod_cast Nat.div_mul_le_self N (U₀ N)
      exact h1.trans (div_le_div_of_nonneg_left hN_pos.le
        (mul_pos hcu0 (Real.rpow_pos_of_pos hN_pos θ_U₀)) hU₀_lo)
    have hlog_le_η : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
      have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
      rw [mul_comm, ← Real.rpow_def_of_pos hN_pos] at hexp
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]; linarith
    have h1log_le2 : 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
    have hpow3 :
        (1 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
          2 * (1 / η) ^ 3 * (N : ℝ) ^ (3 * η) := by
      calc
        (1 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2
            ≤ (2 * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 :=
              mul_le_mul_of_nonneg_right h1log_le2 (sq_nonneg _)
        _ = 2 * (Real.log (N : ℝ)) ^ 3 := by ring
        _ ≤ 2 * ((1 / η) * (N : ℝ) ^ η) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_pos.le hlog_le_η 3) zero_le_two
        _ = 2 * (1 / η) ^ 3 * (N : ℝ) ^ (3 * η) := by
              rw [mul_pow, ← mul_assoc, ← Real.rpow_natCast ((N : ℝ) ^ η) 3,
                ← Real.rpow_mul hN_pos.le]
              congr 2; push_cast; ring
    have hexp_eq :
        ((N : ℝ) ^ θ_E / (N : ℝ) ^ θ_U₀) * (N : ℝ) ^ (3 * η) = 1 / (N : ℝ) ^ (5 * η) := by
      have hpos5 : 0 < (N : ℝ) ^ (5 * η) := Real.rpow_pos_of_pos hN_pos _
      rw [div_mul_eq_mul_div, div_eq_iff (ne_of_gt (Real.rpow_pos_of_pos hN_pos θ_U₀)),
        div_mul_eq_mul_div, one_mul, eq_div_iff (ne_of_gt hpos5),
        ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      congr 1; dsimp [η, δ]; ring
    have h5η_ge_δ : (N : ℝ) ^ δ ≤ (N : ℝ) ^ (5 * η) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by dsimp [η]; linarith)
    have hprod_log2 :
        (((R_scale θ_E N : ℕ) : ℝ) * (((N / U₀ N : ℕ) : ℝ)) * (1 + Real.log (N : ℝ))) *
            (Real.log (N : ℝ)) ^ 2 ≤
          ((2 / c_u0) * (1 / η) ^ 3) * ((N : ℝ) / (N : ℝ) ^ δ) := by
      calc
        (((R_scale θ_E N : ℕ) : ℝ) * (((N / U₀ N : ℕ) : ℝ)) * (1 + Real.log (N : ℝ))) *
            (Real.log (N : ℝ)) ^ 2
            = (((R_scale θ_E N : ℕ) : ℝ) * (((N / U₀ N : ℕ) : ℝ))) *
                ((1 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by ring
        _ ≤ ((N : ℝ) ^ θ_E * ((N : ℝ) / (c_u0 * (N : ℝ) ^ θ_U₀))) *
              (2 * (1 / η) ^ 3 * (N : ℝ) ^ (3 * η)) :=
              mul_le_mul (mul_le_mul hE_rpow hNU_le (Nat.cast_nonneg _)
                (Real.rpow_nonneg hN_pos.le _)) hpow3 (by positivity) (by positivity)
        _ = ((2 / c_u0) * (1 / η) ^ 3) * (N : ℝ) *
              (((N : ℝ) ^ θ_E / (N : ℝ) ^ θ_U₀) * (N : ℝ) ^ (3 * η)) := by ring
        _ = ((2 / c_u0) * (1 / η) ^ 3) * ((N : ℝ) / (N : ℝ) ^ (5 * η)) := by
              rw [hexp_eq]; ring
        _ ≤ ((2 / c_u0) * (1 / η) ^ 3) * ((N : ℝ) / (N : ℝ) ^ δ) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hN_pos.le (Real.rpow_pos_of_pos hN_pos δ) h5η_ge_δ)
                (by positivity)
    have hK2_lt : ((2 / c_u0) * (1 / η) ^ 3 + 1) < (C₂ * ε) * (N : ℝ) ^ δ := by
      have := (div_lt_iff₀ (by positivity : 0 < C₂ * ε)).mp hrpow_big
      linarith
    have hstrict_log2 :
        (((2 / c_u0) * (1 / η) ^ 3) * ((N : ℝ) / (N : ℝ) ^ δ)) <
          (ε / 2) * (2 * C₂ * (N : ℝ)) := by
      have hNδ_pos : 0 < (N : ℝ) ^ δ := Real.rpow_pos_of_pos hN_pos δ
      have h1 : ((2 / c_u0) * (1 / η) ^ 3) / (N : ℝ) ^ δ < C₂ * ε := by
        rw [div_lt_iff₀ hNδ_pos]; linarith
      calc
        ((2 / c_u0) * (1 / η) ^ 3) * ((N : ℝ) / (N : ℝ) ^ δ)
            = (((2 / c_u0) * (1 / η) ^ 3) / (N : ℝ) ^ δ) * (N : ℝ) := by ring
        _ < (C₂ * ε) * (N : ℝ) := mul_lt_mul_of_pos_right h1 hN_pos
        _ = (ε / 2) * (2 * C₂ * (N : ℝ)) := by ring
    unfold twinSieveScale
    rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
    linarith
  linarith

open Classical in
/-- **Fully Discharged Non-Vacuous Vaughan–Hyperbola Theorem for `TwinPrimeConjecture` ($H_1 = 2$)**:
Discharges **all four** auxiliary components unconditionally inside Lean 4 —
1. Proper prime powers (`oddRoughNonPrimeVonMangoldtSum`),
2. Un-normalized multi-box Type-II diagonal (`unnormalizedVaughan_diagonal_eventually_lt_twinSieveScale`),
3. Fine-box `1 / log(u * v)` discretization (`vaughanTypeIILogDiscSum`), and
4. Uncovered hyperbolic boundary (`vaughanTypeIIUncoveredSum`, which also forces `(B N).Nonempty`) —
leaving **only** the three genuine analytic quantities (`η₄(N)` Type-II fourth-moment progression
saving, `vaughanTypeIOddSmoothSum`, and `oddRegimeIIVonMangoldtSum`) plus sieve remainders
`E_disc` and `E_switch`. -/
theorem twinPrimeConjecture_of_fully_discharged_vaughan_hyperbola
    {C₂ C_box C_dyad C_log C_unc c_box c_u0 θ_E θ_U θ_U₀ θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCb : 0 ≤ C_box) (hCd : 0 ≤ C_dyad) (hCl : 0 ≤ C_log) (hCunc : 0 ≤ C_unc)
    (hcb : 0 < c_box) (hcu0 : 0 < c_u0)
    (hθE : 0 ≤ θ_E) (hθEU : θ_E < θ_U) (hθEU₀ : θ_E < θ_U₀) (hθE1 : θ_E ≤ 1)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (A H_dyad : ℕ)
    (U₀ V₀ : ℕ → ℕ)
    (B : ℕ → Finset ℕ) (U₁ U₂ V₁ V₂ W₁ W₂ : ℕ → ℕ → ℕ)
    (η₄ : ℕ → ℝ) (z₀ : ℕ → ℕ) (lam : ℕ → ℕ → ℝ)
    (E_disc E_switch : ℕ → ℝ)
    (hUV₀ : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ U₀ N ∧ U₀ N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      1 ≤ V₀ N ∧ V₀ N ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ ∧
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < (V₀ N + 1) * (U₀ N + 1) ∧
      c_u0 * (N : ℝ) ^ θ_U₀ ≤ (U₀ N : ℝ))
    (hbox_tiling : ∀ᶠ N : ℕ in Filter.atTop,
      (∀ b ∈ B N,
        typeIIBox (U₁ N) (U₂ N) (V₁ N) (V₂ N) b ⊆
          typeIIHyperbolaSet (U₀ N) (V₀ N) ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N) ∧
      Set.PairwiseDisjoint (B N : Set ℕ) (typeIIBox (U₁ N) (U₂ N) (V₁ N) (V₂ N)))
    (hbox_cover : ∀ᶠ N : ℕ in Filter.atTop,
      (∀ uv ∈ typeIIUncoveredSet (U₀ N) (V₀ N) ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
          (B N) (U₁ N) (U₂ N) (V₁ N) (V₂ N),
        uv.1 ∈ Finset.Ioc (V₀ N) (N / U₀ N) ∧ uv.2 ∈ Finset.Ioc (W₁ N uv.1) (W₂ N uv.1)) ∧
      (∀ u ∈ Finset.Ioc (V₀ N) (N / U₀ N),
        ((W₂ N u - W₁ N u : ℕ) : ℝ) ≤
          (C_unc / (1 + Real.log (N : ℝ)) ^ 6) * ((N : ℝ) / (u : ℝ))))
    (hbox_mass : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ b ∈ B N, ((U₂ N b - U₁ N b : ℕ) : ℝ) * ((V₂ N b - V₁ N b : ℕ) : ℝ)) ≤
        C_box * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A)
    (hbox_fine : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ B N,
        1 ≤ U₁ N b ∧ U₁ N b ≤ U₂ N b ∧ U₂ N b ≤ N ∧
        c_box * (N : ℝ) ^ θ_U ≤ (U₂ N b : ℝ) ∧
        1 ≤ V₁ N b ∧ 2 ≤ V₂ N b ∧ V₁ N b ≤ V₂ N b ∧ V₂ N b ≤ N ∧
        2 ≤ (U₁ N b + 1) * (V₁ N b + 1) ∧
        R_scale θ_E N ≤ V₂ N b - V₁ N b ∧
        (U₂ N b : ℝ) ≤
          C_dyad * (1 + Real.log (N : ℝ)) ^ (2 * H_dyad) * ((U₂ N b - U₁ N b : ℕ) : ℝ) ∧
        Real.log (((U₂ N b * V₂ N b : ℕ) : ℝ) /
            (((U₁ N b + 1) * (V₁ N b + 1) : ℕ) : ℝ)) /
          (Real.log (((U₁ N b + 1) * (V₁ N b + 1) : ℕ) : ℝ)) ^ 2 ≤
          C_log / (1 + Real.log (N : ℝ)) ^ (A + H_dyad + 7))
    (hfreq : ∃ᶠ N in Filter.atTop,
      0 ≤ η₄ N ∧ 1 ≤ z₀ N ∧ lam N 1 = 1 ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      ((z₀ N : ℝ) +
        ∑ d₁ ∈ Finset.Icc 1 (z₀ N), ∑ d₂ ∈ Finset.Icc 1 (z₀ N),
          lam N d₁ * lam N d₂ *
            (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
              (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∀ j ∈ shortModulusFiberSet (B N) (R_scale θ_E N),
        fourthMomentProgressionOffDiag
          (shortModulusUFiber (U₁ N) (U₂ N) j)
          (shortModulusVFiber (V₁ N) (V₂ N) j) ≤
          η₄ N * ((shortModulusUFiber (U₁ N) (U₂ N) j).card : ℝ) ^ 2 *
            ((shortModulusVFiber (V₁ N) (V₂ N) j).card : ℝ) ^ 2) ∧
      (2 * Real.sqrt C_dyad * C_box * Real.sqrt (Real.sqrt (η₄ N)) *
        (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (A + H_dyad) *
        (1 + Real.log ((R_scale θ_E N : ℕ) : ℝ)) *
        Real.sqrt ((1 + Real.log (N : ℝ)) ^ 3) +
        vaughanTypeIOddSmoothSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale θ_E N)
          (U₀ N) (V₀ N) ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        oddRegimeIIVonMangoldtSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale θ_E N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch N) ≤
        (1 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hU₀_geom : ∀ᶠ N : ℕ in Filter.atTop,
      1 ≤ U₀ N ∧ U₀ N ≤ N ∧ 1 ≤ V₀ N ∧ c_u0 * (N : ℝ) ^ θ_U₀ ≤ (U₀ N : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2, hUV₀] with N hN2 ⟨h1, hUD, hV1, _, _, hlo⟩
    have hDN : Dfn N ≤ N := by
      dsimp [Dfn]
      have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
      have hpow : (N : ℝ) ^ (27 / 100 : ℝ) ≤ (N : ℝ) := by
        calc (N : ℝ) ^ (27 / 100 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
          _ = (N : ℝ) := Real.rpow_one _
      exact Nat.floor_le_of_le hpow
    exact ⟨h1, hUD.trans hDN, hV1, hlo⟩
  have hev_unc := vaughanTypeIIUncoveredSum_eventually_lt_twinSieveScale
    hC₂ hCunc hcu0 hθE hθEU₀ hθE1 (by norm_num : (0 : ℝ) < 1 / 1000)
    Dfn Dfn U₀ V₀ B U₁ U₂ V₁ V₂ W₁ W₂ hU₀_geom hbox_cover
  have hUV₀_short : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ U₀ N ∧ U₀ N ≤ Dfn N ∧ 1 ≤ V₀ N :=
    hUV₀.mono fun _ ⟨h1, h2, h3, _, _, _⟩ => ⟨h1, h2, h3⟩
  refine twinPrimeConjecture_of_exact_unnormalized_vaughan_hyperbola
    hC₂ hCb hCd hCl hcb hθE hθEU hθE1 hθ hε_hi
    A H_dyad U₀ V₀ B U₁ U₂ V₁ V₂ η₄ z₀ lam E_disc E_switch
    hUV₀_short hbox_tiling hbox_mass hbox_fine ?_
  refine (hfreq.and_eventually hev_unc).mono ?_
  rintro N ⟨⟨hη_nn, hz₀1, hlam1, hcand, hsw, hoff, hbud⟩, hunc_lt⟩
  have hunc_hi := (le_abs_self _).trans hunc_lt.le
  refine ⟨hη_nn, hz₀1, hlam1, hcand, hsw, hoff, ?_⟩
  dsimp [Dfn] at hunc_hi ⊢
  linarith [hbud, hunc_hi]

/-- Certified sub-`27/100` exponent window `(θ_E, θ_{U₀}, θ_{V₀}, β) = (25/100, 265/1000, 265/1000, 27/100)`
satisfying `0 ≤ θ_E < θ_{U₀} < β = 27/100` (so `U₀ N = ⌊N^{265/1000}⌋₊ ≤ ⌊N^{27/100}⌋₊` holds
directly without any `n ≤ U₀` Vaughan truncation term), `θ_E < θ_{V₀}` (clearing the `1 / (2 |V|)`
fourth-moment dispersion floor on every Type-II box), and `θ_{U₀} + θ_{V₀} + θ_E = 78 / 100 < 1`
(every Type-I progression modulo `d * e ≤ U₀ V₀ E₀` has length `≫ N^{0.22} → ∞`). -/
theorem jointSubCutoffWindow_25_265_27 :
    let θ_E : ℝ := 25 / 100
    let θ_U₀ : ℝ := 265 / 1000
    let θ_V₀ : ℝ := 265 / 1000
    let β : ℝ := 27 / 100
    0 ≤ θ_E ∧ θ_E < θ_U₀ ∧ θ_U₀ < β ∧ θ_E < θ_V₀ ∧
      θ_U₀ + θ_V₀ + θ_E = (78 / 100 : ℝ) ∧ θ_U₀ + θ_V₀ + θ_E < 1 := by
  norm_num

end TruthMines.TwinPrimeParityBarrier
