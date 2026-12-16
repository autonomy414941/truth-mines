import TruthMines.UnconditionalPrimeGaps.ProbedOrdinarySieveCore

/-!
# Three-Array Probed Ordinary Sieve Assembly and Unconditional `DHL` Criterion

Completes the three-array probed ordinary sieve (`(F_n, U_n, V_n)` with non-negative majorant
`probedMajorantWeight F_n U_n V_n = (F_n - V_n (F_n - U_n))^2 + (V_n F_n)^2 ≥ max(0, 2 F_n U_n - U_n^2)`)
and establishes the unconditional prime-capturing criterion
`unconditional_dhl_of_probed_coordPoly_rayleigh` and its coordinate-symmetric canonical form
`unconditional_dhl_of_canonical_probed_coordPoly_rayleigh`.

## Main Results
- `selbergWeight_finset_sum` & `sieveFactor_finset_sum`: linearity of Selberg divisor weights and
  sieve factors in the profile `y`.
- `probedSieve_weighted_atoms_asymptotic`: uniform multi-configuration asymptotic evaluation of
  weighted sums of smooth simplex-atom pairings against `multiSitePairing`.
- `probedSieve_atoms_S1_uniform_thresholds`: uniform `S₁` upper bound for `probedMajorantWeight`
  on smooth-atom approximations `(y_apx_F, y_apx_U)` paired with `ProbePacket.evalDiscrete`.
- `abs_fiber_totient_collar_sub_le` & `probed_twoArray_S2_uniform_thresholds`: 1D collar totient
  comparison and uniform `S₂` lower bound for the exact same smooth-atom approximations `(y_apx_F, y_apx_U)`.
- `unconditional_dhl_of_probed_coordPoly_rayleigh` &
  `unconditional_dhl_of_canonical_probed_coordPoly_rayleigh`: unconditional `DHL (k + 1) (m_target + 1)`
  from the continuum Rayleigh inequality
  `totalTwoArrayMarginalEnergy α β F U / probedThreeArrayEnergy (k + 1) α β pkt F U > 4 * m_target`.
-/

set_option autoImplicit false

open scoped BigOperators
open Complex MeasureTheory Set Filter TruthMines.TwinPrimeActiveTubeBounds

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 4: Smooth-Atom Linearity and Uniform `S₁` Thresholds for `probedMajorantWeight` -/

private lemma sixteen_mul_mul_le_pow_four_two {B t : ℝ} (hBt : B ≤ t) (ht4 : 4 ≤ t) :
    16 * B * t ≤ t ^ 4 := by
  have ht0 : 0 ≤ t := by linarith
  have h1 : 16 * B ≤ 4 * 4 * t := by linarith
  have h2 : 4 * 4 * t ≤ t * (t * t) := by nlinarith
  calc 16 * B * t ≤ (t * (t * t)) * t := mul_le_mul_of_nonneg_right (h1.trans h2) ht0
    _ = t ^ 4 := by ring

private lemma self_le_pow_four_two {t : ℝ} (ht : 1 ≤ t) : t ≤ t ^ 4 :=
  le_self_pow₀ ht (by omega)

private lemma fourthRoot_pow_four_self_two {t : ℝ} (ht : 0 ≤ t) : fourthRoot (t ^ 4) = t := by
  unfold fourthRoot
  have hsq : t ^ 4 = (t ^ 2) ^ 2 := by ring
  rw [hsq, Real.sqrt_sq (sq_nonneg t), Real.sqrt_sq ht]

lemma selbergWeight_finset_sum {n W : ℕ} {Z : ℝ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (y : ι → (Fin n → ℕ) → ℝ) (d : Fin n → ℕ) :
    selbergWeight W Z (fun u => ∑ a ∈ s, w a * y a u) d =
      ∑ a ∈ s, w a * selbergWeight W Z (y a) d := by
  classical
  unfold selbergWeight
  split_ifs with hd
  · simp_rw [Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun _ _ => by ring))
  · simp

lemma sieveFactor_finset_sum {k W' : ℕ} {Z : ℝ} {ι : Type*} (s : Finset ι)
    (w : ι → ℝ) (y : ι → (Fin (k + 1) → ℕ) → ℝ)
    (h_vec : Fin (k + 1) → ℕ) (m : ℕ) :
    sieveFactor W' Z (fun u => ∑ a ∈ s, w a * y a u) h_vec m =
      ∑ a ∈ s, w a * sieveFactor W' Z (y a) h_vec m := by
  classical
  unfold sieveFactor
  simp_rw [selbergWeight_finset_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- **Uniform Weighted Multi-Configuration Asymptotic for Smooth-Atom Sums**:
Given a finite index family `t : ι` of `≤ 4`-active-site configurations `cfg t` with weights
`wt t` and exponent budget `γ₁ + γ₂ + ∑_i (cfg t i).cutoff ≤ 15 / 4`, and finite linear combinations
`∑_a w₁ a * atom₁ a` (`cutoff ≤ γ₁`) and `∑_b w₂ b * atom₂ b` (`cutoff ≤ γ₂`), the normalized
progression sum converges to `(u_{W'})^{k+1} * ∑_t wt t * multiSitePairing (k + 1) (cfg t) (...)`,
with `(w₀_min, J_min, R_min)` independent of `ω_max`. -/
theorem probedSieve_weighted_atoms_asymptotic
    {ι : Type*} [Fintype ι] (k : ℕ)
    (wt : ι → ℝ) (cfg : ι → Fin (k + 1) → SiteInsertion)
    (hactive : ∀ t : ι,
      (open Classical in
        (Finset.univ.filter fun i : Fin (k + 1) => cfg t i ≠ SiteInsertion.none).card ≤ 4))
    {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ₂ : 0 ≤ γ₂)
    (hbudget : ∀ t : ι, γ₁ + γ₂ + (∑ i : Fin (k + 1), (cfg t i).cutoff) ≤ 15 / 4)
    {N₁ N₂ : ℕ}
    (atom₁ : Fin N₁ → SmoothExpSimplexAtom (k + 1)) (w₁ : Fin N₁ → ℝ)
    (atom₂ : Fin N₂ → SmoothExpSimplexAtom (k + 1)) (w₂ : Fin N₂ → ℝ)
    (hcut₁ : ∀ a : Fin N₁, (atom₁ a).cutoff ≤ γ₁)
    (hcut₂ : ∀ b : Fin N₂, (atom₂ b).cutoff ≤ γ₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (w₀_min J_min : ℕ) (R_min : ℝ),
      max 16 (15000 * (k + 2) ^ 2) ≤ w₀_min ∧ 1 ≤ J_min ∧ 2 ≤ R_min ∧
      ∀ (ω_max : ℕ),
        ∃ (uW_min C_X : ℝ),
          totientLogErrConst ω_max 0 + 1 ≤ uW_min ∧ 0 < C_X ∧
          ∀ {W₀ v₀ W' w₀ N X : ℕ} {R : ℝ} {h_vec : Fin (k + 1) → ℕ},
            1 ≤ X → 1 ≤ W₀ → W₀ ∣ W' → 1 ≤ W' → W'.primeFactors.card ≤ ω_max →
            w₀_min ≤ w₀ →
            (∀ q : ℕ, Nat.Prime q → q ≤ w₀ → q ∣ W₀) →
            Function.Injective h_vec → (∀ i : Fin (k + 1), h_vec i ≤ w₀) →
            1 ≤ R → R_min ≤ Real.log R → R ≤ fourthRoot (X : ℝ) →
            Real.exp ((J_min : ℝ) * Real.log R) ≤ (N : ℝ) →
            uW_min ≤ ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R →
            let logR : ℝ := Real.log R
            let u_W' : ℝ := ((W'.totient : ℝ) / (W' : ℝ)) * logR
            let Z₁ : ℝ := Real.exp (γ₁ * logR)
            let Z₂ : ℝ := Real.exp (γ₂ * logR)
            let y₁ : (Fin (k + 1) → ℕ) → ℝ :=
              fun u => ∑ a : Fin N₁, w₁ a * (atom₁ a).eval (fun i => Real.log (u i : ℝ) / logR)
            let y₂ : (Fin (k + 1) → ℕ) → ℝ :=
              fun u => ∑ b : Fin N₂, w₂ b * (atom₂ b).eval (fun i => Real.log (u i : ℝ) / logR)
            |((W₀ : ℝ) / (X : ℝ)) *
                (∑ m ∈ (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀]),
                  sieveFactor W' Z₁ y₁ h_vec m *
                    sieveFactor W' Z₂ y₂ h_vec m *
                    (∑ t : ι, wt t *
                      ∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg t i))) -
              (u_W' ^ (k + 1)) *
                (∑ t : ι, wt t *
                  multiSitePairing (k + 1) (cfg t)
                    (fun x y => (∑ a : Fin N₁, w₁ a * (atom₁ a).evalOrth x) *
                                (∑ b : Fin N₂, w₂ b * (atom₂ b).evalOrth y)))| ≤
              (u_W' ^ (k + 1)) * ε + (C_X * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) := by
  classical
  let Idx := ι × Fin N₁ × Fin N₂
  let W_q : Idx → ℝ := fun q => wt q.1 * w₁ q.2.1 * w₂ q.2.2
  let S_W : ℝ := 1 + ∑ q : Idx, |W_q q|
  have hSW_ge1 : 1 ≤ S_W := by
    have : 0 ≤ ∑ q : Idx, |W_q q| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    dsimp [S_W]; linarith
  have hSW_pos : 0 < S_W := lt_of_lt_of_le zero_lt_one hSW_ge1
  let ε_q : ℝ := ε / S_W
  have hε_q_pos : 0 < ε_q := div_pos hε hSW_pos
  have hex_q := fun (q : Idx) =>
    probedSieve_atoms_config_asymptotic k (cfg q.1) (hactive q.1) hγ₁ hγ₂ (hbudget q.1)
      (atom₁ q.2.1) (atom₂ q.2.2) (hcut₁ q.2.1) (hcut₂ q.2.2) hε_q_pos
  choose w_q J_q R_q hw_q hJ_q hR_q h_ω_q using hex_q
  let w₀_min : ℕ := max (max 16 (15000 * (k + 2) ^ 2)) (∑ q : Idx, w_q q)
  let J_min : ℕ := 1 + ∑ q : Idx, J_q q
  let R_min : ℝ := 2 + ∑ q : Idx, R_q q
  have hw₀_base : max 16 (15000 * (k + 2) ^ 2) ≤ w₀_min := le_max_left _ _
  have hJ_ge1 : 1 ≤ J_min := by dsimp [J_min]; omega
  have hR_ge2 : 2 ≤ R_min := by
    have : 0 ≤ ∑ q : Idx, R_q q :=
      Finset.sum_nonneg (fun q _ => le_trans (by norm_num) (hR_q q))
    dsimp [R_min]; linarith
  refine ⟨w₀_min, J_min, R_min, hw₀_base, hJ_ge1, hR_ge2, fun ω_max => ?_⟩
  choose uW_q CX_q huW_q hCX_q h_bound_q using fun q => h_ω_q q ω_max
  have hCtot_pos : 0 < totientLogErrConst ω_max 0 := totientLogErrConst_pos ω_max 0
  let uW_min : ℝ := (totientLogErrConst ω_max 0 + 1) + ∑ q : Idx, uW_q q
  let C_X : ℝ := 1 + ∑ q : Idx, |W_q q| * CX_q q
  have huW_ge_base : totientLogErrConst ω_max 0 + 1 ≤ uW_min := by
    have : 0 ≤ ∑ q : Idx, uW_q q :=
      Finset.sum_nonneg (fun q _ => le_trans (by linarith) (huW_q q))
    dsimp [uW_min]; linarith
  have hCX_pos : 0 < C_X := by
    have : 0 ≤ ∑ q : Idx, |W_q q| * CX_q q :=
      Finset.sum_nonneg (fun q _ => mul_nonneg (abs_nonneg _) (hCX_q q).le)
    dsimp [C_X]; linarith
  refine ⟨uW_min, C_X, huW_ge_base, hCX_pos, ?_⟩
  intro W₀ v₀ W' w₀ N X R h_vec hX hW₀ hW_dvd hW' hω' hw₀ hW₀_wheel hinj hh_le
    hR1 hlogR hR_le hNJ huW logR u_W' Z₁ Z₂ y₁ y₂
  have hlogR_pos : 0 < logR := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_trans hR_ge2 hlogR)
  have huW_pos : 0 < u_W' := by
    have := le_trans huW_ge_base huW
    linarith
  have huWn_nn : 0 ≤ u_W' ^ (k + 1) := pow_nonneg huW_pos.le (k + 1)
  have ht32_pos : 0 < thirtySecondRoot (X : ℝ) := thirtySecondRoot_pos (by exact_mod_cast hX)
  let y_a : Fin N₁ → (Fin (k + 1) → ℕ) → ℝ :=
    fun a u => (atom₁ a).eval (fun i => Real.log (u i : ℝ) / logR)
  let y_b : Fin N₂ → (Fin (k + 1) → ℕ) → ℝ :=
    fun b u => (atom₂ b).eval (fun i => Real.log (u i : ℝ) / logR)
  have hdisc_expand :
      ((W₀ : ℝ) / (X : ℝ)) *
        (∑ m ∈ (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀]),
          sieveFactor W' Z₁ y₁ h_vec m *
            sieveFactor W' Z₂ y₂ h_vec m *
            (∑ t : ι, wt t *
              ∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg t i))) =
      ∑ q : Idx, W_q q *
        (((W₀ : ℝ) / (X : ℝ)) *
          (∑ m ∈ (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀]),
            sieveFactor W' Z₁ (y_a q.2.1) h_vec m *
              sieveFactor W' Z₂ (y_b q.2.2) h_vec m *
              (∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg q.1 i)))) := by
    have hpt : ∀ m : ℕ,
        sieveFactor W' Z₁ y₁ h_vec m *
          sieveFactor W' Z₂ y₂ h_vec m *
          (∑ t : ι, wt t *
            ∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg t i)) =
        ∑ q : Idx, W_q q *
          (sieveFactor W' Z₁ (y_a q.2.1) h_vec m *
            sieveFactor W' Z₂ (y_b q.2.2) h_vec m *
            (∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg q.1 i))) := by
      intro m
      dsimp [y₁, y₂, y_a, y_b, Idx, W_q]
      rw [sieveFactor_finset_sum, sieveFactor_finset_sum, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl (fun b _ => by ring)
    simp_rw [hpt]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [← Finset.mul_sum, ← mul_assoc, mul_comm ((W₀ : ℝ) / (X : ℝ)) (W_q q), mul_assoc]
  have hcont_expand :
      (u_W' ^ (k + 1)) *
        (∑ t : ι, wt t *
          multiSitePairing (k + 1) (cfg t)
            (fun x y => (∑ a : Fin N₁, w₁ a * (atom₁ a).evalOrth x) *
                        (∑ b : Fin N₂, w₂ b * (atom₂ b).evalOrth y))) =
      ∑ q : Idx, W_q q *
        ((u_W' ^ (k + 1)) *
          multiSitePairing (k + 1) (cfg q.1)
            (fun x y => (atom₁ q.2.1).evalOrth x * (atom₂ q.2.2).evalOrth y)) := by
    let B : ℝ := max γ₁ γ₂
    have hB_nn : 0 ≤ B := le_trans hγ₁ (le_max_left _ _)
    have hpair_t : ∀ t : ι,
        multiSitePairing (k + 1) (cfg t)
          (fun x y => (∑ a : Fin N₁, w₁ a * (atom₁ a).evalOrth x) *
                      (∑ b : Fin N₂, w₂ b * (atom₂ b).evalOrth y)) =
        ∑ p : Fin N₁ × Fin N₂, (w₁ p.1 * w₂ p.2) *
          multiSitePairing (k + 1) (cfg t)
            (fun x y => (atom₁ p.1).evalOrth x * (atom₂ p.2).evalOrth y) := by
      intro t
      have hfn :
          (fun x y : Fin (k + 1) → ℝ =>
            (∑ a : Fin N₁, w₁ a * (atom₁ a).evalOrth x) *
            (∑ b : Fin N₂, w₂ b * (atom₂ b).evalOrth y)) =
          fun x y => ∑ p : Fin N₁ × Fin N₂,
            (w₁ p.1 * w₂ p.2) * ((atom₁ p.1).evalOrth x * (atom₂ p.2).evalOrth y) := by
        ext x y
        rw [Fintype.sum_prod_type, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b _ => by ring)
      have hbox : ∀ p ∈ (Finset.univ : Finset (Fin N₁ × Fin N₂)),
          IsBoxBounded2 (k + 1) B
            (fun x y => (w₁ p.1 * w₂ p.2) * ((atom₁ p.1).evalOrth x * (atom₂ p.2).evalOrth y)) := by
        intro p _
        refine IsBoxBounded2.const_mul (w₁ p.1 * w₂ p.2) ?_
        exact isBoxBounded2_prod
          (atom₁ p.1).measurable_evalOrth (atom₂ p.2).measurable_evalOrth
          ((atom₁ p.1).evalOrth_supp_box (le_trans (hcut₁ p.1) (le_max_left _ _)))
          ((atom₂ p.2).evalOrth_supp_box (le_trans (hcut₂ p.2) (le_max_right _ _)))
          (div_nonneg (pow_nonneg (atom₁ p.1).cutoff_nonneg _) (Nat.cast_nonneg _))
          (div_nonneg (pow_nonneg (atom₂ p.2).cutoff_nonneg _) (Nat.cast_nonneg _))
          (atom₁ p.1).abs_evalOrth_le (atom₂ p.2).abs_evalOrth_le
      rw [hfn, multiSitePairing_finset_sum (cfg t) hB_nn Finset.univ _ hbox]
      refine Finset.sum_congr rfl (fun p _ => ?_)
      exact multiSitePairing_const_mul (k + 1) (cfg t) (w₁ p.1 * w₂ p.2) _
    simp_rw [hpair_t]
    dsimp [Idx, W_q]
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun p _ => by ring)
  rw [hdisc_expand, hcont_expand, ← Finset.sum_sub_distrib]
  have hper_q : ∀ q : Idx,
      |W_q q *
          (((W₀ : ℝ) / (X : ℝ)) *
            (∑ m ∈ (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀]),
              sieveFactor W' Z₁ (y_a q.2.1) h_vec m *
                sieveFactor W' Z₂ (y_b q.2.2) h_vec m *
                (∏ i : Fin (k + 1), siteProbeVal W' N logR (m + h_vec i) (cfg q.1 i)))) -
        W_q q *
          ((u_W' ^ (k + 1)) *
            multiSitePairing (k + 1) (cfg q.1)
              (fun x y => (atom₁ q.2.1).evalOrth x * (atom₂ q.2.2).evalOrth y))| ≤
      |W_q q| * ((u_W' ^ (k + 1)) * ε_q + (CX_q q * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ)) := by
    intro q
    rw [← mul_sub, abs_mul]
    have hw_le : w_q q ≤ w₀ := by
      have h1 : w_q q ≤ ∑ q' : Idx, w_q q' :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
      exact le_trans (le_trans h1 (le_max_right _ _)) hw₀
    have hR_le_q : R_q q ≤ logR := by
      have h1 : R_q q ≤ ∑ q' : Idx, R_q q' :=
        Finset.single_le_sum (fun q' _ => le_trans (by norm_num) (hR_q q')) (Finset.mem_univ q)
      have h2 : R_q q ≤ R_min := by dsimp [R_min]; linarith
      exact le_trans h2 hlogR
    have hJ_le_q : Real.exp ((J_q q : ℝ) * logR) ≤ (N : ℝ) := by
      have h1 : J_q q ≤ J_min := by
        have hs : J_q q ≤ ∑ q' : Idx, J_q q' :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
        dsimp [J_min]; omega
      have h2 : (J_q q : ℝ) ≤ (J_min : ℝ) := by exact_mod_cast h1
      exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2 hlogR_pos.le)).trans hNJ
    have huW_le_q : uW_q q ≤ u_W' := by
      have h1 : uW_q q ≤ ∑ q' : Idx, uW_q q' :=
        Finset.single_le_sum (fun q' _ => le_trans (by linarith) (huW_q q')) (Finset.mem_univ q)
      have h2 : uW_q q ≤ uW_min := by dsimp [uW_min]; linarith
      exact le_trans h2 huW
    exact mul_le_mul_of_nonneg_left
      (h_bound_q q hX hW₀ hW_dvd hW' hω' hw_le hW₀_wheel hinj hh_le
        hR1 hR_le_q hR_le hJ_le_q huW_le_q)
      (abs_nonneg _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun q _ => hper_q q)).trans ?_)
  have hsum_split :
      (∑ q : Idx, |W_q q| *
        ((u_W' ^ (k + 1)) * ε_q + (CX_q q * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ))) =
      (u_W' ^ (k + 1)) * ((∑ q : Idx, |W_q q|) * ε_q) +
        (((∑ q : Idx, |W_q q| * CX_q q) * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ)) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun q _ => by ring)
    · rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl (fun q _ => by ring)
  rw [hsum_split]
  have h1 : (∑ q : Idx, |W_q q|) * ε_q ≤ ε := by
    dsimp [ε_q]
    rw [← mul_div_assoc, div_le_iff₀ hSW_pos]
    have hle : (∑ q : Idx, |W_q q|) ≤ S_W := by dsimp [S_W]; linarith
    have hε_nn : 0 ≤ ε := le_of_lt (by assumption)
    calc (∑ q : Idx, |W_q q|) * ε ≤ S_W * ε := mul_le_mul_of_nonneg_right hle hε_nn
      _ = ε * S_W := mul_comm _ _
  have h2 : ((∑ q : Idx, |W_q q| * CX_q q) * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) ≤
      (C_X * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ ht32_pos.le
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg W₀)
    dsimp [C_X]; linarith
  exact add_le_add (mul_le_mul_of_nonneg_left h1 huWn_nn) h2

set_option maxHeartbeats 600000 in
/-- **Uniform `S₁` Thresholds for `probedMajorantWeight` on Smooth-Atom Profiles**:
For fixed smooth-atom linear combinations `(atomF, wF)` (`cutoff ≤ α`) and `(atomU, wU)`
(`cutoff ≤ β`) whose continuum `probedThreeArrayBilinear` energy lies within `δ / (64 m_target)`
of `I_val`, and `ProbePacket` `pkt` satisfying `2 * α + 2 * C_V ≤ 15 / 4`, the discrete
progression sum of `probedMajorantWeight` is bounded above by
`((X / W₀) * u_W^{k+1}) * (I_val + δ / (16 m_target))`. -/
theorem probedSieve_atoms_S1_uniform_thresholds {k m_target : ℕ}
    (hm : 1 ≤ m_target)
    {α β C_V : ℝ} (hβ_pos : 0 < β) (hβα : β ≤ α)
    (hCV_nn : 0 ≤ C_V) (hbudget : 2 * α + 2 * C_V ≤ 15 / 4)
    (pkt : ProbePacket)
    (hL_cut : ∀ a : Fin pkt.numL, (pkt.probeL a).cutoff ≤ C_V)
    (hH_cut : ∀ b₁ b₂ : Fin pkt.numH, (pkt.probeH b₁).cutoff + (pkt.probeH b₂).cutoff ≤ C_V)
    {N_F N_U : ℕ}
    (atomF : Fin N_F → SmoothExpSimplexAtom (k + 1)) (wF : Fin N_F → ℝ)
    (atomU : Fin N_U → SmoothExpSimplexAtom (k + 1)) (wU : Fin N_U → ℝ)
    (hcutF : ∀ a : Fin N_F, (atomF a).cutoff ≤ α)
    (hcutU : ∀ b : Fin N_U, (atomU b).cutoff ≤ β)
    {h_v : Fin (k + 1) → ℕ} (hinj : Function.Injective h_v)
    {I_val δ : ℝ} (hδ_pos : 0 < δ)
    (hI_approx :
      |probedThreeArrayBilinear (k + 1) pkt
          (fun x => ∑ a : Fin N_F, wF a * (atomF a).evalOrth x)
          (fun y => ∑ b : Fin N_U, wU b * (atomU b).evalOrth y) - I_val| ≤
        δ / (64 * (m_target : ℝ))) :
    ∃ (w₀_S1 J_S1 : ℕ),
      8 ≤ w₀_S1 ∧ 1 ≤ J_S1 ∧ (∀ i : Fin (k + 1), h_v i ≤ w₀_S1) ∧
      ∀ {w₀ : ℕ}, w₀_S1 ≤ w₀ →
        ∀ (B_Q : ℕ),
          ∃ (t_L_S1_min t_X_S1_min : ℝ),
            4 ≤ t_L_S1_min ∧ 4 ≤ t_X_S1_min ∧
            ∀ {X v₀ p_bad N_univ : ℕ},
              32 ≤ X →
              t_L_S1_min ^ 4 ≤ Real.log (X : ℝ) →
              t_X_S1_min ≤ thirtySecondRoot (X : ℝ) →
              Nat.Prime p_bad → w₀ < p_bad →
              let W₀ := wheelModulus w₀
              let W' := W₀ * p_bad
              let L := Real.log (X : ℝ)
              let R := fourthRoot (X : ℝ) / L ^ (B_Q + 1)
              let u_W := ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R
              let Z_F := Real.exp (α * Real.log R)
              let Z_U := Real.exp (β * Real.log R)
              let y_F : (Fin (k + 1) → ℕ) → ℝ :=
                fun u => ∑ a : Fin N_F, wF a *
                  (atomF a).eval (fun i => Real.log (u i : ℝ) / Real.log R)
              let y_U : (Fin (k + 1) → ℕ) → ℝ :=
                fun u => ∑ b : Fin N_U, wU b *
                  (atomU b).eval (fun i => Real.log (u i : ℝ) / Real.log R)
              Real.exp ((J_S1 : ℝ) * Real.log R) ≤ (N_univ : ℝ) →
              (∑ m ∈ (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀]),
                probedMajorantWeight
                  (sieveFactor W' Z_F y_F h_v)
                  (sieveFactor W' Z_U y_U h_v)
                  (pkt.evalDiscrete W' N_univ (Real.log R) h_v) m) ≤
                (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
                  (I_val + δ / (16 * (m_target : ℝ))) := by
  classical
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hβα
  let ε₁ : ℝ := δ / (320 * (m_target : ℝ))
  have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
  let cfg0 : Unit → Fin (k + 1) → SiteInsertion := fun _ _ => .none
  let wt0 : Unit → ℝ := fun _ => 1
  have hact0 : ∀ u : Unit,
      (Finset.univ.filter fun i : Fin (k + 1) => cfg0 u i ≠ SiteInsertion.none).card ≤ 4 := by
    intro _; simp [cfg0]
  have hbud0_FF : ∀ u : Unit, α + α + (∑ i : Fin (k + 1), (cfg0 u i).cutoff) ≤ 15 / 4 := by
    intro _; simp [cfg0, SiteInsertion.cutoff]; linarith
  let cfg1 : ProbeTermIdx (k + 1) pkt → Fin (k + 1) → SiteInsertion :=
    fun idx l => optToInsertion (probeTermAssign (k + 1) pkt idx l)
  let wt1 : ProbeTermIdx (k + 1) pkt → ℝ := probeTermWeight (k + 1) pkt
  have hact1 : ∀ idx : ProbeTermIdx (k + 1) pkt,
      (Finset.univ.filter fun i : Fin (k + 1) => cfg1 idx i ≠ SiteInsertion.none).card ≤ 4 :=
    fun idx => activeSites_probeTermAssign_le_four pkt idx
  have hbud1_FF : ∀ idx : ProbeTermIdx (k + 1) pkt,
      α + α + (∑ i : Fin (k + 1), (cfg1 idx i).cutoff) ≤ 15 / 4 := by
    intro idx
    have h1 := sum_cutoff_probeTermAssign_le pkt hCV_nn hL_cut hH_cut idx
    dsimp [cfg1]; linarith
  have hbud1_FU : ∀ idx : ProbeTermIdx (k + 1) pkt,
      α + β + (∑ i : Fin (k + 1), (cfg1 idx i).cutoff) ≤ 15 / 4 := by
    intro idx
    have h1 := hbud1_FF idx; linarith
  let Idx2 := ProbeTermIdx (k + 1) pkt × ProbeTermIdx (k + 1) pkt
  let cfg2 : Idx2 → Fin (k + 1) → SiteInsertion :=
    fun p l => mergeOptionProbe (probeTermAssign (k + 1) pkt p.1 l)
      (probeTermAssign (k + 1) pkt p.2 l)
  let wt2 : Idx2 → ℝ := fun p => probeTermWeight (k + 1) pkt p.1 * probeTermWeight (k + 1) pkt p.2
  have hact2 : ∀ p : Idx2,
      (Finset.univ.filter fun i : Fin (k + 1) => cfg2 p i ≠ SiteInsertion.none).card ≤ 4 :=
    fun p => activeSites_merge_probeTermAssign_le_four pkt p.1 p.2
  have hbud2_FF : ∀ p : Idx2,
      α + α + (∑ i : Fin (k + 1), (cfg2 p i).cutoff) ≤ 15 / 4 := by
    intro p
    have h2 := sum_cutoff_merge_probeTermAssign_le pkt hCV_nn hL_cut hH_cut p.1 p.2
    dsimp [cfg2]; linarith
  have hbud2_FU : ∀ p : Idx2,
      α + β + (∑ i : Fin (k + 1), (cfg2 p i).cutoff) ≤ 15 / 4 :=
    fun p => by have := hbud2_FF p; linarith
  have hbud2_UU : ∀ p : Idx2,
      β + β + (∑ i : Fin (k + 1), (cfg2 p i).cutoff) ≤ 15 / 4 :=
    fun p => by have := hbud2_FF p; linarith
  rcases probedSieve_weighted_atoms_asymptotic k wt0 cfg0 hact0 hα_pos.le hα_pos.le hbud0_FF
      atomF wF atomF wF hcutF hcutF hε₁_pos with
    ⟨w1, J1, R1, hw1, hJ1, hR1, hω1⟩
  rcases probedSieve_weighted_atoms_asymptotic k wt1 cfg1 hact1 hα_pos.le hα_pos.le hbud1_FF
      atomF wF atomF wF hcutF hcutF hε₁_pos with
    ⟨w2, J2, R2, hw2, hJ2, hR2, hω2⟩
  rcases probedSieve_weighted_atoms_asymptotic k wt1 cfg1 hact1 hα_pos.le hβ_pos.le hbud1_FU
      atomF wF atomU wU hcutF hcutU hε₁_pos with
    ⟨w3, J3, R3, hw3, hJ3, hR3, hω3⟩
  rcases probedSieve_weighted_atoms_asymptotic k wt2 cfg2 hact2 hα_pos.le hα_pos.le hbud2_FF
      atomF wF atomF wF hcutF hcutF hε₁_pos with
    ⟨w4, J4, R4, hw4, hJ4, hR4, hω4⟩
  rcases probedSieve_weighted_atoms_asymptotic k wt2 cfg2 hact2 hα_pos.le hβ_pos.le hbud2_FU
      atomF wF atomU wU hcutF hcutU hε₁_pos with
    ⟨w5, J5, R5, hw5, hJ5, hR5, hω5⟩
  rcases probedSieve_weighted_atoms_asymptotic k wt2 cfg2 hact2 hβ_pos.le hβ_pos.le hbud2_UU
      atomU wU atomU wU hcutU hcutU hε₁_pos with
    ⟨w6, J6, R6, hw6, hJ6, hR6, hω6⟩
  let h_max : ℕ := 1 + ∑ i : Fin (k + 1), h_v i
  have hh_lt_max : ∀ i : Fin (k + 1), h_v i < h_max := fun i =>
    Nat.lt_one_add_iff.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let w₀_S1 : ℕ := max (max 16 h_max) (w1 + w2 + w3 + w4 + w5 + w6)
  let J_S1 : ℕ := 1 + J1 + J2 + J3 + J4 + J5 + J6
  let R_S1 : ℝ := 2 + R1 + R2 + R3 + R4 + R5 + R6
  have hw₀_S1_8 : 8 ≤ w₀_S1 := by
    have : 16 ≤ w₀_S1 := le_trans (le_max_left 16 h_max) (le_max_left _ _)
    omega
  have hJ_S1_1 : 1 ≤ J_S1 := by dsimp [J_S1]; omega
  have hR_S1_2 : 2 ≤ R_S1 := by dsimp [R_S1]; linarith
  refine ⟨w₀_S1, J_S1, hw₀_S1_8, hJ_S1_1,
    fun i => le_trans (hh_lt_max i).le (le_trans (le_max_right 16 h_max) (le_max_left _ _)), ?_⟩
  intro w₀ hw₀_ge B_Q
  have hw₀8 : 8 ≤ w₀ := le_trans hw₀_S1_8 hw₀_ge
  have hw₀2 : 2 ≤ w₀ := by omega
  have hh_le_w₀ : ∀ i : Fin (k + 1), h_v i ≤ w₀ := fun i =>
    le_trans (le_trans (hh_lt_max i).le (le_trans (le_max_right 16 h_max) (le_max_left _ _))) hw₀_ge
  have hw_sum : w1 + w2 + w3 + w4 + w5 + w6 ≤ w₀ :=
    le_trans (le_max_right _ _) hw₀_ge
  rcases hω1 (w₀ + 1) with ⟨uW1, CX1, huW1, hCX1, hb1⟩
  rcases hω2 (w₀ + 1) with ⟨uW2, CX2, huW2, hCX2, hb2⟩
  rcases hω3 (w₀ + 1) with ⟨uW3, CX3, huW3, hCX3, hb3⟩
  rcases hω4 (w₀ + 1) with ⟨uW4, CX4, huW4, hCX4, hb4⟩
  rcases hω5 (w₀ + 1) with ⟨uW5, CX5, huW5, hCX5, hb5⟩
  rcases hω6 (w₀ + 1) with ⟨uW6, CX6, huW6, hCX6, hb6⟩
  let W₀ := wheelModulus w₀
  have hW₀1 : 1 ≤ W₀ := wheelModulus_ge_one w₀
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW₀1
  have hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀ :=
    fun _ hp hle => dvd_wheelModulus_of_prime_le hp hle
  let c_W : ℝ := ((W₀.totient : ℝ) / (W₀ : ℝ)) / 2
  have hc_W_pos : 0 < c_W := by
    have : (0 : ℝ) < (W₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW₀1
    positivity
  let C_tot := totientLogErrConst (w₀ + 1) 0
  have hC_tot_pos : 0 < C_tot := totientLogErrConst_pos (w₀ + 1) 0
  let uW_all : ℝ := (C_tot + 1) + uW1 + uW2 + uW3 + uW4 + uW5 + uW6
  have huW_all_pos : 0 < uW_all := by
    dsimp [uW_all, C_tot] at *
    linarith [hC_tot_pos, huW1, huW2, huW3, huW4, huW5, huW6]
  let CX_tot : ℝ := CX1 + 2 * CX2 + 2 * CX3 + 2 * CX4 + 2 * CX5 + CX6
  have hCX_tot_pos : 0 < CX_tot := by dsimp [CX_tot]; positivity
  let K_logR_min : ℝ := max R_S1 (uW_all / c_W)
  have hK_logR_pos : 2 ≤ K_logR_min := le_trans hR_S1_2 (le_max_left _ _)
  let t_L_S1_min : ℝ := max 4 (16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min)
  let t_X_S1_min : ℝ := max 4 ((64 * (m_target : ℝ) * (W₀ : ℝ) * CX_tot) / δ + 1)
  refine ⟨t_L_S1_min, t_X_S1_min, le_max_left _ _, le_max_left _ _, ?_⟩
  intro X v₀ p_bad N_univ hX32 hL_ge htX_ge hp_bad hgt_pbad
    _W₀_let W' L R u_W Z_F Z_U y_F y_U hN_univ
  have hX1 : 1 ≤ X := by omega
  have htL_ge4 : 4 ≤ t_L_S1_min := le_max_left _ _
  have hL_ge1 : 1 ≤ L := by
    have h256 : (256 : ℝ) ≤ t_L_S1_min ^ 4 := by
      calc (256 : ℝ) = (4 : ℝ) ^ 4 := by norm_num
        _ ≤ t_L_S1_min ^ 4 := pow_le_pow_left₀ (by norm_num) htL_ge4 4
    change t_L_S1_min ^ 4 ≤ L at hL_ge
    linarith only [h256, hL_ge]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let t_L := fourthRoot L
  have htL_min_le : t_L_S1_min ≤ t_L := by
    have h1 : fourthRoot (t_L_S1_min ^ 4) ≤ fourthRoot L := fourthRoot_mono hL_ge
    rwa [fourthRoot_pow_four_self_two (le_trans (by norm_num : (0 : ℝ) ≤ 4) htL_ge4)] at h1
  have ht_ge4 : 4 ≤ t_L := le_trans htL_ge4 htL_min_le
  have htL4 : t_L ^ 4 = L := fourthRoot_pow_four hL_pos.le
  have hlogL_le : Real.log L ≤ 4 * t_L := by
    simpa using log_pow_le_mul_fourthRoot 1 hL_ge1
  have hW'1 : 1 ≤ W' := Nat.mul_pos hW₀1 hp_bad.pos
  have hW_dvd : W₀ ∣ W' := dvd_mul_right W₀ p_bad
  have hW'_ω : W'.primeFactors.card ≤ w₀ + 1 := card_primeFactors_wheelModulus_mul_prime_le hp_bad
  rcases totient_div_excised_wheel hw₀2 hp_bad hgt_pbad with ⟨_, hcW_le_W', _, _⟩
  change c_W ≤ (W'.totient : ℝ) / (W' : ℝ) at hcW_le_W'
  have hR_pos : 0 < R := div_pos (fourthRoot_pos (by exact_mod_cast hX1)) (pow_pos hL_pos _)
  have hlog_fourthX : Real.log (fourthRoot (X : ℝ)) = L / 4 := by
    have h4 : (fourthRoot (X : ℝ)) ^ 4 = (X : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg X)
    have hlog4 : Real.log ((fourthRoot (X : ℝ)) ^ 4) = 4 * Real.log (fourthRoot (X : ℝ)) := by
      rw [Real.log_pow]; norm_num
    rw [h4] at hlog4
    change L = 4 * Real.log (fourthRoot (X : ℝ)) at hlog4
    linarith only [hlog4]
  have hlogR_eq : Real.log R = L / 4 - ((B_Q + 1 : ℕ) : ℝ) * Real.log L := by
    dsimp [R]
    rw [Real.log_div (fourthRoot_pos (by exact_mod_cast hX1)).ne' (pow_pos hL_pos _).ne',
      hlog_fourthX, Real.log_pow]
  have hlogR_ge_K : K_logR_min ≤ Real.log R := by
    have ht1 : 16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min ≤ t_L :=
      le_trans (le_max_right _ _) htL_min_le
    let B₁ : ℝ := ((B_Q + 1 : ℕ) : ℝ) + K_logR_min
    have hB₁_le : B₁ ≤ t_L := by
      have h0 : 0 ≤ ((B_Q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      change ((B_Q + 1 : ℕ) : ℝ) + K_logR_min ≤ t_L
      linarith only [ht1, h0, hK_logR_pos]
    have ht4_ge : 16 * B₁ * t_L ≤ t_L ^ 4 := sixteen_mul_mul_le_pow_four_two hB₁_le ht_ge4
    have h1 : ((B_Q + 1 : ℕ) : ℝ) * Real.log L ≤ ((B_Q + 1 : ℕ) : ℝ) * (4 * t_L) :=
      mul_le_mul_of_nonneg_left hlogL_le (Nat.cast_nonneg _)
    have hK_t : K_logR_min ≤ K_logR_min * t_L :=
      le_mul_of_one_le_right (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
    have hexp_B : 16 * B₁ * t_L =
        4 * (((B_Q + 1 : ℕ) : ℝ) * (4 * t_L)) + 16 * (K_logR_min * t_L) := by
      dsimp [B₁]; ring
    have hKt_nn : 0 ≤ K_logR_min * t_L :=
      mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (0 : ℝ) ≤ 4) ht_ge4)
    rw [htL4] at ht4_ge
    rw [hlogR_eq]
    linarith only [ht4_ge, h1, hK_t, hexp_B, hKt_nn]
  have hlogR_RS1 : R_S1 ≤ Real.log R := le_trans (le_max_left _ _) hlogR_ge_K
  have hlogR1 : 1 ≤ Real.log R := le_trans (le_trans one_le_two hK_logR_pos) hlogR_ge_K
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le zero_lt_one hlogR1
  have hR1_val : 1 ≤ R := by
    by_contra hlt; push Not at hlt
    have hlog_le0 : Real.log R ≤ 0 := by
      have := Real.log_le_log hR_pos hlt.le
      rwa [Real.log_one] at this
    linarith only [hlogR1, hlog_le0]
  have hR_le_fourthX : R ≤ fourthRoot (X : ℝ) :=
    div_le_self (fourthRoot_nonneg _) (one_le_pow₀ hL_ge1)
  have huW_ge_all : uW_all ≤ u_W := by
    have h1 : uW_all / c_W ≤ K_logR_min := le_max_right _ _
    have h2 := (div_le_iff₀ hc_W_pos).mp h1
    have h3 : c_W * K_logR_min ≤ u_W :=
      mul_le_mul hcW_le_W' hlogR_ge_K (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans hc_W_pos.le hcW_le_W')
    have hring : K_logR_min * c_W = c_W * K_logR_min := mul_comm _ _
    linarith only [h2, h3, hring]
  have huW_nn_each : 0 ≤ uW1 ∧ 0 ≤ uW2 ∧ 0 ≤ uW3 ∧ 0 ≤ uW4 ∧ 0 ≤ uW5 ∧ 0 ≤ uW6 := by
    dsimp [C_tot] at *
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have huW_ge1 : 1 ≤ u_W := by
    dsimp [uW_all] at huW_ge_all
    linarith [hC_tot_pos, huW_ge_all, huW_nn_each.1, huW_nn_each.2.1, huW_nn_each.2.2.1,
      huW_nn_each.2.2.2.1, huW_nn_each.2.2.2.2.1, huW_nn_each.2.2.2.2.2]
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  have hJ_le : ∀ {J : ℕ}, J ≤ J_S1 → Real.exp ((J : ℝ) * Real.log R) ≤ (N_univ : ℝ) := by
    intro J hJ
    have hJc : (J : ℝ) ≤ (J_S1 : ℝ) := by exact_mod_cast hJ
    exact (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hJc hlogR_pos.le)).trans hN_univ
  have hT1 := hb1 (v₀ := v₀) hX1 hW₀1 hW_dvd hW'1 hW'_ω (by omega) hW₀_wheel hinj hh_le_w₀
    hR1_val (by dsimp [R_S1] at hlogR_RS1; linarith) hR_le_fourthX
    (hJ_le (by dsimp [J_S1]; omega))
    (by dsimp [uW_all] at huW_ge_all; linarith [hC_tot_pos, huW_nn_each.2.1, huW_nn_each.2.2.1,
      huW_nn_each.2.2.2.1, huW_nn_each.2.2.2.2.1, huW_nn_each.2.2.2.2.2])
  have hT2 := hb2 (v₀ := v₀) hX1 hW₀1 hW_dvd hW'1 hW'_ω (by omega) hW₀_wheel hinj hh_le_w₀
    hR1_val (by dsimp [R_S1] at hlogR_RS1; linarith) hR_le_fourthX
    (hJ_le (by dsimp [J_S1]; omega))
    (by dsimp [uW_all] at huW_ge_all; linarith [hC_tot_pos, huW_nn_each.1, huW_nn_each.2.2.1,
      huW_nn_each.2.2.2.1, huW_nn_each.2.2.2.2.1, huW_nn_each.2.2.2.2.2])
  have hT3 := hb3 (v₀ := v₀) hX1 hW₀1 hW_dvd hW'1 hW'_ω (by omega) hW₀_wheel hinj hh_le_w₀
    hR1_val (by dsimp [R_S1] at hlogR_RS1; linarith) hR_le_fourthX
    (hJ_le (by dsimp [J_S1]; omega))
    (by dsimp [uW_all] at huW_ge_all; linarith [hC_tot_pos, huW_nn_each.1, huW_nn_each.2.1,
      huW_nn_each.2.2.2.1, huW_nn_each.2.2.2.2.1, huW_nn_each.2.2.2.2.2])
  have hT4 := hb4 (v₀ := v₀) hX1 hW₀1 hW_dvd hW'1 hW'_ω (by omega) hW₀_wheel hinj hh_le_w₀
    hR1_val (by dsimp [R_S1] at hlogR_RS1; linarith) hR_le_fourthX
    (hJ_le (by dsimp [J_S1]; omega))
    (by dsimp [uW_all] at huW_ge_all; linarith [hC_tot_pos, huW_nn_each.1, huW_nn_each.2.1,
      huW_nn_each.2.2.1, huW_nn_each.2.2.2.2.1, huW_nn_each.2.2.2.2.2])
  have hT5 := hb5 (v₀ := v₀) hX1 hW₀1 hW_dvd hW'1 hW'_ω (by omega) hW₀_wheel hinj hh_le_w₀
    hR1_val (by dsimp [R_S1] at hlogR_RS1; linarith) hR_le_fourthX
    (hJ_le (by dsimp [J_S1]; omega))
    (by dsimp [uW_all] at huW_ge_all; linarith [hC_tot_pos, huW_nn_each.1, huW_nn_each.2.1,
      huW_nn_each.2.2.1, huW_nn_each.2.2.2.1, huW_nn_each.2.2.2.2.2])
  have hT6 := hb6 (v₀ := v₀) hX1 hW₀1 hW_dvd hW'1 hW'_ω (by omega) hW₀_wheel hinj hh_le_w₀
    hR1_val (by dsimp [R_S1] at hlogR_RS1; linarith) hR_le_fourthX
    (hJ_le (by dsimp [J_S1]; omega))
    (by dsimp [uW_all] at huW_ge_all; linarith [hC_tot_pos, huW_nn_each.1, huW_nn_each.2.1,
      huW_nn_each.2.2.1, huW_nn_each.2.2.2.1, huW_nn_each.2.2.2.2.1])
  dsimp only at hT1 hT2 hT3 hT4 hT5 hT6
  let AP := (Finset.Ioc X (2 * X)).filter (fun m => m ≡ v₀ [MOD W₀])
  let SF := sieveFactor W' Z_F y_F h_v
  let SU := sieveFactor W' Z_U y_U h_v
  let SV := pkt.evalDiscrete W' N_univ (Real.log R) h_v
  have hdisc_match :
      ((W₀ : ℝ) / (X : ℝ)) * (∑ m ∈ AP, probedMajorantWeight SF SU SV m) =
      ((W₀ : ℝ) / (X : ℝ)) *
          (∑ m ∈ AP, SF m * SF m *
            (∑ u : Unit, wt0 u * ∏ i : Fin (k + 1), siteProbeVal W' N_univ (Real.log R) (m + h_v i) (cfg0 u i)))
        - 2 * (((W₀ : ℝ) / (X : ℝ)) *
          (∑ m ∈ AP, SF m * SF m *
            (∑ idx : ProbeTermIdx (k + 1) pkt, wt1 idx *
              ∏ i : Fin (k + 1), siteProbeVal W' N_univ (Real.log R) (m + h_v i) (cfg1 idx i))))
        + 2 * (((W₀ : ℝ) / (X : ℝ)) *
          (∑ m ∈ AP, SF m * SU m *
            (∑ idx : ProbeTermIdx (k + 1) pkt, wt1 idx *
              ∏ i : Fin (k + 1), siteProbeVal W' N_univ (Real.log R) (m + h_v i) (cfg1 idx i))))
        + 2 * (((W₀ : ℝ) / (X : ℝ)) *
          (∑ m ∈ AP, SF m * SF m *
            (∑ p : Idx2, wt2 p *
              ∏ i : Fin (k + 1), siteProbeVal W' N_univ (Real.log R) (m + h_v i) (cfg2 p i))))
        - 2 * (((W₀ : ℝ) / (X : ℝ)) *
          (∑ m ∈ AP, SF m * SU m *
            (∑ p : Idx2, wt2 p *
              ∏ i : Fin (k + 1), siteProbeVal W' N_univ (Real.log R) (m + h_v i) (cfg2 p i))))
        + (((W₀ : ℝ) / (X : ℝ)) *
          (∑ m ∈ AP, SU m * SU m *
            (∑ p : Idx2, wt2 p *
              ∏ i : Fin (k + 1), siteProbeVal W' N_univ (Real.log R) (m + h_v i) (cfg2 p i)))) := by
    have h0_eq : ∀ m : ℕ,
        (∑ u : Unit, wt0 u * ∏ i : Fin (k + 1), siteProbeVal W' N_univ (Real.log R) (m + h_v i) (cfg0 u i)) = 1 := by
      intro m; simp [wt0, cfg0, siteProbeVal]
    have h1_eq : ∀ m : ℕ,
        (∑ idx : ProbeTermIdx (k + 1) pkt, wt1 idx *
          ∏ i : Fin (k + 1), siteProbeVal W' N_univ (Real.log R) (m + h_v i) (cfg1 idx i)) = SV m := by
      intro m
      dsimp [SV, wt1, cfg1]
      exact (pkt.evalDiscrete_eq_sum_terms W' N_univ (Real.log R) h_v m).symm
    have h2_eq : ∀ m : ℕ,
        (∑ p : Idx2, wt2 p *
          ∏ i : Fin (k + 1), siteProbeVal W' N_univ (Real.log R) (m + h_v i) (cfg2 p i)) = (SV m) ^ 2 := by
      intro m
      dsimp [SV, Idx2, wt2, cfg2]
      rw [Fintype.sum_prod_type]
      exact (pkt.evalDiscrete_sq_eq_sum_terms W' N_univ (Real.log R) h_v m).symm
    simp_rw [h0_eq, h1_eq, h2_eq, mul_one, probedMajorantWeight_expand]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  let fF_orth : (Fin (k + 1) → ℝ) → ℝ := fun x => ∑ a : Fin N_F, wF a * (atomF a).evalOrth x
  let fU_orth : (Fin (k + 1) → ℝ) → ℝ := fun y => ∑ b : Fin N_U, wU b * (atomU b).evalOrth y
  let I_tilde : ℝ := probedThreeArrayBilinear (k + 1) pkt fF_orth fU_orth
  have hcont_match :
      (u_W ^ (k + 1)) * I_tilde =
      (u_W ^ (k + 1)) *
          (∑ u : Unit, wt0 u * multiSitePairing (k + 1) (cfg0 u) (fun x y => fF_orth x * fF_orth y))
        - 2 * ((u_W ^ (k + 1)) *
          (∑ idx : ProbeTermIdx (k + 1) pkt, wt1 idx *
            multiSitePairing (k + 1) (cfg1 idx) (fun x y => fF_orth x * fF_orth y)))
        + 2 * ((u_W ^ (k + 1)) *
          (∑ idx : ProbeTermIdx (k + 1) pkt, wt1 idx *
            multiSitePairing (k + 1) (cfg1 idx) (fun x y => fF_orth x * fU_orth y)))
        + 2 * ((u_W ^ (k + 1)) *
          (∑ p : Idx2, wt2 p *
            multiSitePairing (k + 1) (cfg2 p) (fun x y => fF_orth x * fF_orth y)))
        - 2 * ((u_W ^ (k + 1)) *
          (∑ p : Idx2, wt2 p *
            multiSitePairing (k + 1) (cfg2 p) (fun x y => fF_orth x * fU_orth y)))
        + ((u_W ^ (k + 1)) *
          (∑ p : Idx2, wt2 p *
            multiSitePairing (k + 1) (cfg2 p) (fun x y => fU_orth x * fU_orth y))) := by
    have hu0 :
        (∑ u : Unit, wt0 u * multiSitePairing (k + 1) (cfg0 u) (fun x y => fF_orth x * fF_orth y)) =
        multiSitePairing (k + 1) (fun _ => .none) (fun x y => fF_orth x * fF_orth y) := by
      simp [wt0, cfg0]
    rw [hu0]
    dsimp [I_tilde, probedThreeArrayBilinear, probeLinearPairing, probeQuadPairing,
      wt1, cfg1, Idx2, wt2, cfg2]
    simp_rw [Fintype.sum_prod_type]
    ring
  have hcomb_disc :
      ((W₀ : ℝ) / (X : ℝ)) * (∑ m ∈ AP, probedMajorantWeight SF SU SV m) -
        (u_W ^ (k + 1)) * I_tilde ≤
      (u_W ^ (k + 1)) * (10 * ε₁) + (CX_tot * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) := by
    have h1 := (abs_le.mp hT1).2
    have h2 := (abs_le.mp hT2).1
    have h3 := (abs_le.mp hT3).2
    have h4 := (abs_le.mp hT4).2
    have h5 := (abs_le.mp hT5).1
    have h6 := (abs_le.mp hT6).2
    have hcx_alg :
        (CX1 * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) +
          2 * ((CX2 * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ)) +
          2 * ((CX3 * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ)) +
          2 * ((CX4 * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ)) +
          2 * ((CX5 * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ)) +
          (CX6 * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) =
        (CX_tot * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) := by
      dsimp [CX_tot]; ring
    rw [hdisc_match, hcont_match]
    dsimp [AP, SF, SU, fF_orth, fU_orth] at *
    linarith
  have h10ε : 10 * ε₁ = δ / (32 * (m_target : ℝ)) := by dsimp [ε₁]; ring
  have hX_err :
      (CX_tot * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) ≤
        (u_W ^ (k + 1)) * (δ / (64 * (m_target : ℝ))) := by
    have ht32_pos : 0 < thirtySecondRoot (X : ℝ) :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) (le_trans (le_max_left _ _) htX_ge)
    have ht_bound : (64 * (m_target : ℝ) * (W₀ : ℝ) * CX_tot) / δ ≤ thirtySecondRoot (X : ℝ) :=
      le_trans (le_trans (le_add_of_nonneg_right zero_le_one) (le_max_right _ _)) htX_ge
    have hmul := (div_le_iff₀ hδ_pos).mp ht_bound
    have hdiv : (CX_tot * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ) ≤ δ / (64 * (m_target : ℝ)) := by
      rw [div_le_div_iff₀ ht32_pos (by positivity)]
      linarith
    have hu1 : (1 : ℝ) ≤ u_W ^ (k + 1) := one_le_pow₀ huW_ge1
    calc (CX_tot * (W₀ : ℝ)) / thirtySecondRoot (X : ℝ)
        ≤ 1 * (δ / (64 * (m_target : ℝ))) := by rw [one_mul]; exact hdiv
      _ ≤ (u_W ^ (k + 1)) * (δ / (64 * (m_target : ℝ))) :=
          mul_le_mul_of_nonneg_right hu1 (by positivity)
  have hI_hi : I_tilde ≤ I_val + δ / (64 * (m_target : ℝ)) := by
    have h := (abs_le.mp hI_approx).2
    dsimp [I_tilde, fF_orth, fU_orth]
    linarith
  have hnorm_bound :
      ((W₀ : ℝ) / (X : ℝ)) * (∑ m ∈ AP, probedMajorantWeight SF SU SV m) ≤
        (u_W ^ (k + 1)) * (I_val + δ / (16 * (m_target : ℝ))) := by
    have huWn_nn : 0 ≤ u_W ^ (k + 1) := pow_nonneg huW_pos.le (k + 1)
    have hIt_mul : (u_W ^ (k + 1)) * I_tilde ≤
        (u_W ^ (k + 1)) * (I_val + δ / (64 * (m_target : ℝ))) :=
      mul_le_mul_of_nonneg_left hI_hi huWn_nn
    have halg_δ :
        (u_W ^ (k + 1)) * (I_val + δ / (64 * (m_target : ℝ))) +
          (u_W ^ (k + 1)) * (δ / (32 * (m_target : ℝ))) +
          (u_W ^ (k + 1)) * (δ / (64 * (m_target : ℝ))) =
        (u_W ^ (k + 1)) * (I_val + δ / (16 * (m_target : ℝ))) := by ring
    rw [h10ε] at hcomb_disc
    linarith
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hmul_XW := mul_le_mul_of_nonneg_left hnorm_bound (div_nonneg hX_pos.le hW₀_pos.le)
  have hcancel :
      ((X : ℝ) / (W₀ : ℝ)) * (((W₀ : ℝ) / (X : ℝ)) *
        (∑ m ∈ AP, probedMajorantWeight SF SU SV m)) =
      ∑ m ∈ AP, probedMajorantWeight SF SU SV m := by
    field_simp [hX_pos.ne', hW₀_pos.ne']
  rw [hcancel, ← mul_assoc] at hmul_XW
  exact hmul_XW

/-! ## Section 5: 1D Collar Totient Perturbation, Smooth-Atom `S₂` Thresholds, and Master `DHL` Theorem -/

/-- **1D Decoupled-Fiber Collar Perturbation Bound (`S₂`)**:
Compares the 1D totient-weighted fiber sum of a smooth-atom profile `g_apx` (`|g_apx| ≤ M_G + ε_u`
on `ℝ_{≥ 0}^{k+1}` and `|g_apx - G| ≤ ε_u` on the simplex interior `∑ t_i ≤ γ - η`) against the
exact polynomial profile `G` (`|G| ≤ M_G` on `[0, γ]^{k+1}`), splitting `sqFreeCoprimeIcc W ⌊Q⌋₊`
at the collar threshold `Q_cut = Q * exp (- η * logR)`. -/
lemma abs_fiber_totient_collar_sub_le {k W ω_max : ℕ}
    (hW1 : 1 ≤ W) (hω : W.primeFactors.card ≤ ω_max) (m : Fin (k + 1))
    {γ logR ε_u η M_G : ℝ}
    (hγ_pos : 0 < γ) (hγ_le2 : γ ≤ 2) (hlogR1 : 1 ≤ logR)
    (hε_pos : 0 < ε_u) (hε_le1 : ε_u ≤ 1)
    (hη_pos : 0 < η) (hMG_pos : 0 < M_G)
    {G g_apx : (Fin (k + 1) → ℝ) → ℝ}
    (hMG_box : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ γ) → |G t| ≤ M_G)
    (hgapx_bd : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i) → |g_apx t| ≤ M_G + ε_u)
    (hgapx_int : ∀ t : Fin (k + 1) → ℝ,
      (∀ i, 0 ≤ t i) → (∑ i, t i) ≤ γ - η → |g_apx t - G t| ≤ ε_u)
    (huW_ge : totientLogErrConst ω_max 0 + 1 ≤ ((W.totient : ℝ) / (W : ℝ)) * logR)
    {r' : Fin k → ℕ} (hr'_pos : ∀ j : Fin k, 1 ≤ r' j)
    (hP'_le : ((∏ j : Fin k, r' j : ℕ) : ℝ) ≤ Real.exp (γ * logR)) :
    let Z_γ := Real.exp (γ * logR)
    let u_W := ((W.totient : ℝ) / (W : ℝ)) * logR
    let P' := ((∏ j : Fin k, r' j : ℕ) : ℝ)
    |(∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_γ / P'⌋₊,
        g_apx (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / logR) /
          (rₘ.totient : ℝ)) -
     (∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_γ / P'⌋₊,
        G (fun l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / logR) /
          (rₘ.totient : ℝ))| ≤
      (3 * ε_u + (2 * M_G + 1) * η) * u_W + (4 * M_G + 2) * totientLogErrConst ω_max 0 := by
  classical
  intro Z_γ u_W P'
  have hlogR_pos : 0 < logR := lt_of_lt_of_le zero_lt_one hlogR1
  have hZγ1 : 1 ≤ Z_γ := Real.one_le_exp (mul_nonneg hγ_pos.le hlogR_pos.le)
  have hP'1_nat : 1 ≤ ∏ j : Fin k, r' j := Finset.one_le_prod (fun j _ => hr'_pos j)
  have hP'1 : (1 : ℝ) ≤ P' := by dsimp [P']; exact_mod_cast hP'1_nat
  have hP'_pos : 0 < P' := lt_of_lt_of_le zero_lt_one hP'1
  let Q : ℝ := Z_γ / P'
  have hQ1 : 1 ≤ Q := (one_le_div hP'_pos).mpr hP'_le
  have hQ_pos : 0 < Q := lt_of_lt_of_le zero_lt_one hQ1
  have hQ_le_Zγ : Q ≤ Z_γ := div_le_self (le_trans zero_le_one hZγ1) hP'1
  let Q_cut : ℝ := Q * Real.exp (- η * logR)
  have hQcut_pos : 0 < Q_cut := mul_pos hQ_pos (Real.exp_pos _)
  have hQcut_le_Q : Q_cut ≤ Q :=
    mul_le_of_le_one_right hQ_pos.le (Real.exp_le_one_iff.mpr (by nlinarith))
  let C_tot : ℝ := totientLogErrConst ω_max 0
  have hCtot_pos : 0 < C_tot := totientLogErrConst_pos ω_max 0
  have huW_pos : 0 < u_W := by dsimp [u_W]; linarith
  let t_of : ℕ → Fin (k + 1) → ℝ :=
    fun rₘ l => Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / logR
  have ht_nn_and_sum : ∀ {rₘ : ℕ}, 1 ≤ rₘ →
      (∀ l : Fin (k + 1), 0 ≤ t_of rₘ l) ∧
      (∑ l : Fin (k + 1), t_of rₘ l) = Real.log ((rₘ : ℝ) * P') / logR := by
    intro rₘ hrₘ1
    have hcoord1 : ∀ l : Fin (k + 1), 1 ≤ (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l := by
      intro l
      refine m.succAboveCases ?_ ?_ l
      · rw [Fin.insertNth_apply_same]; exact hrₘ1
      · intro j; rw [Fin.insertNth_apply_succAbove]; exact hr'_pos j
    refine ⟨fun l => div_nonneg (Real.log_nonneg (by exact_mod_cast hcoord1 l)) hlogR_pos.le, ?_⟩
    dsimp [t_of]
    rw [← Finset.sum_div, Fin.sum_univ_succAbove _ m, Fin.insertNth_apply_same]
    have hsucc : (∑ j : Fin k,
        Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) (m.succAbove j) : ℝ)) = Real.log P' := by
      simp only [Fin.insertNth_apply_succAbove]
      dsimp [P']
      rw [Nat.cast_prod, Real.log_prod (fun j _ => by
        have h1 : (1 : ℝ) ≤ (r' j : ℝ) := by exact_mod_cast hr'_pos j
        linarith)]
    rw [hsucc, ← Real.log_mul (by
      have h1 : (1 : ℝ) ≤ (rₘ : ℝ) := by exact_mod_cast hrₘ1
      linarith) hP'_pos.ne']
  have hdiff_glob : ∀ rₘ ∈ sqFreeCoprimeIcc W ⌊Q⌋₊,
      |g_apx (t_of rₘ) - G (t_of rₘ)| ≤ 2 * M_G + 1 := by
    intro rₘ hrₘ
    rcases mem_sqFreeCoprimeIcc.mp hrₘ with ⟨hrₘ1, hrₘQ, _, _⟩
    rcases ht_nn_and_sum hrₘ1 with ⟨ht_nn, ht_sum⟩
    have hrₘ_le_Q : (rₘ : ℝ) ≤ Q := le_trans (by exact_mod_cast hrₘQ) (Nat.floor_le hQ_pos.le)
    have hprod_le : (rₘ : ℝ) * P' ≤ Z_γ := by
      calc (rₘ : ℝ) * P' ≤ Q * P' := mul_le_mul_of_nonneg_right hrₘ_le_Q hP'_pos.le
        _ = Z_γ := div_mul_cancel₀ Z_γ hP'_pos.ne'
    have hsum_le_γ : (∑ l : Fin (k + 1), t_of rₘ l) ≤ γ := by
      rw [ht_sum, div_le_iff₀ hlogR_pos]
      have hrp_pos : 0 < (rₘ : ℝ) * P' := mul_pos (by exact_mod_cast hrₘ1) hP'_pos
      have hlog := Real.log_le_log hrp_pos hprod_le
      dsimp [Z_γ] at hlog
      rwa [Real.log_exp] at hlog
    have ht_box : ∀ l : Fin (k + 1), 0 ≤ t_of rₘ l ∧ t_of rₘ l ≤ γ := fun l =>
      ⟨ht_nn l, le_trans (Finset.single_le_sum (fun i _ => ht_nn i) (Finset.mem_univ l)) hsum_le_γ⟩
    have h1 := hgapx_bd (t_of rₘ) ht_nn
    have h2 := hMG_box (t_of rₘ) ht_box
    have htri := abs_sub (g_apx (t_of rₘ)) (G (t_of rₘ))
    linarith
  have hdiff_int : ∀ rₘ ∈ sqFreeCoprimeIcc W ⌊Q_cut⌋₊,
      |g_apx (t_of rₘ) - G (t_of rₘ)| ≤ ε_u := by
    intro rₘ hrₘ
    rcases mem_sqFreeCoprimeIcc.mp hrₘ with ⟨hrₘ1, hrₘQc, _, _⟩
    rcases ht_nn_and_sum hrₘ1 with ⟨ht_nn, ht_sum⟩
    have hrₘ_le_Qc : (rₘ : ℝ) ≤ Q_cut :=
      le_trans (by exact_mod_cast hrₘQc) (Nat.floor_le hQcut_pos.le)
    have hprod_le : (rₘ : ℝ) * P' ≤ Real.exp ((γ - η) * logR) := by
      calc (rₘ : ℝ) * P' ≤ Q_cut * P' := mul_le_mul_of_nonneg_right hrₘ_le_Qc hP'_pos.le
        _ = (Q * P') * Real.exp (- η * logR) := by dsimp [Q_cut]; ring
        _ = Z_γ * Real.exp (- η * logR) := by rw [div_mul_cancel₀ Z_γ hP'_pos.ne']
        _ = Real.exp ((γ - η) * logR) := by
            dsimp [Z_γ]; rw [← Real.exp_add]; congr 1; ring
    have hsum_le : (∑ l : Fin (k + 1), t_of rₘ l) ≤ γ - η := by
      rw [ht_sum, div_le_iff₀ hlogR_pos]
      have hrp_pos : 0 < (rₘ : ℝ) * P' := mul_pos (by exact_mod_cast hrₘ1) hP'_pos
      have hlog := Real.log_le_log hrp_pos hprod_le
      rwa [Real.log_exp] at hlog
    exact hgapx_int (t_of rₘ) ht_nn hsum_le
  let S_all := sqFreeCoprimeIcc W ⌊Q⌋₊
  let S_int := sqFreeCoprimeIcc W ⌊Q_cut⌋₊
  have hsub_int : S_int ⊆ S_all := sqFreeCoprimeIcc_mono (Nat.floor_mono hQcut_le_Q)
  have hSint_tot_le : (∑ rₘ ∈ S_int, (1 : ℝ) / (rₘ.totient : ℝ)) ≤ 3 * u_W := by
    have hsub_Zγ : S_int ⊆ sqFreeCoprimeIcc W ⌊Z_γ⌋₊ :=
      hsub_int.trans (sqFreeCoprimeIcc_mono (Nat.floor_mono hQ_le_Zγ))
    have hle_Zγ : (∑ rₘ ∈ S_int, (1 : ℝ) / (rₘ.totient : ℝ)) ≤
        ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_γ⌋₊, (1 : ℝ) / (rₘ.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_Zγ (fun _ _ _ => by positivity)
    have hap := sum_totient_inv_log_pow_approx hW1 hω 0 hZγ1
    have hconv : (∑ r ∈ (Finset.Icc 1 ⌊Z_γ⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        (Real.log (r : ℝ)) ^ 0 / (r.totient : ℝ)) =
        ∑ rₘ ∈ sqFreeCoprimeIcc W ⌊Z_γ⌋₊, (1 : ℝ) / (rₘ.totient : ℝ) := by
      dsimp [sqFreeCoprimeIcc]; exact Finset.sum_congr rfl (fun _ _ => by simp)
    rw [hconv] at hap
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hap
    have hhi := (le_abs_self _).trans hap
    have hmain : ((W.totient : ℝ) / (W : ℝ)) * Real.log Z_γ = γ * u_W := by
      dsimp [Z_γ, u_W]; rw [Real.log_exp]; ring
    rw [hmain] at hhi
    have hγu : γ * u_W ≤ 2 * u_W := mul_le_mul_of_nonneg_right hγ_le2 huW_pos.le
    dsimp [C_tot, u_W] at *
    linarith
  have hScol_tot_le :
      (∑ rₘ ∈ S_all \ S_int, (1 : ℝ) / (rₘ.totient : ℝ)) ≤ η * u_W + 2 * C_tot := by
    rw [Finset.sum_sdiff_eq_sub hsub_int]
    have hapQ := sum_totient_inv_log_pow_approx hW1 hω 0 hQ1
    have hconvQ : (∑ r ∈ (Finset.Icc 1 ⌊Q⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
        (Real.log (r : ℝ)) ^ 0 / (r.totient : ℝ)) =
        ∑ rₘ ∈ S_all, (1 : ℝ) / (rₘ.totient : ℝ) := by
      dsimp [S_all, sqFreeCoprimeIcc]; exact Finset.sum_congr rfl (fun _ _ => by simp)
    rw [hconvQ] at hapQ
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hapQ
    have hQ_hi : (∑ rₘ ∈ S_all, (1 : ℝ) / (rₘ.totient : ℝ)) ≤
        ((W.totient : ℝ) / (W : ℝ)) * Real.log Q + C_tot := by
      have h1 := (le_abs_self _).trans hapQ
      dsimp [C_tot]; linarith
    by_cases hQc1 : 1 ≤ Q_cut
    · have hapQc := sum_totient_inv_log_pow_approx hW1 hω 0 hQc1
      have hconvQc : (∑ r ∈ (Finset.Icc 1 ⌊Q_cut⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W),
          (Real.log (r : ℝ)) ^ 0 / (r.totient : ℝ)) =
          ∑ rₘ ∈ S_int, (1 : ℝ) / (rₘ.totient : ℝ) := by
        dsimp [S_int, sqFreeCoprimeIcc]; exact Finset.sum_congr rfl (fun _ _ => by simp)
      rw [hconvQc] at hapQc
      simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hapQc
      have hQc_lo : ((W.totient : ℝ) / (W : ℝ)) * Real.log Q_cut - C_tot ≤
          (∑ rₘ ∈ S_int, (1 : ℝ) / (rₘ.totient : ℝ)) := by
        have h2 := (abs_le.mp hapQc).1
        dsimp [C_tot]; linarith
      have hlogQc : Real.log Q_cut = Real.log Q - η * logR := by
        dsimp [Q_cut]
        rw [Real.log_mul hQ_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        ring
      have hdiff_log :
          ((W.totient : ℝ) / (W : ℝ)) * Real.log Q -
            ((W.totient : ℝ) / (W : ℝ)) * Real.log Q_cut = η * u_W := by
        rw [hlogQc]; dsimp [u_W]; ring
      linarith
    · have hQc_lt1 : Q_cut < 1 := not_le.mp hQc1
      have hSint_nn : 0 ≤ ∑ rₘ ∈ S_int, (1 : ℝ) / (rₘ.totient : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by positivity)
      have hQ_le_exp : Q ≤ Real.exp (η * logR) := by
        have hQ_eq : Q = Q_cut * Real.exp (η * logR) := by
          dsimp [Q_cut]
          rw [mul_assoc, ← Real.exp_add]
          simp
        rw [hQ_eq]
        exact mul_le_of_le_one_left (Real.exp_pos _).le hQc_lt1.le
      have hlogQ_le : Real.log Q ≤ η * logR := by
        have := Real.log_le_log hQ_pos hQ_le_exp
        rwa [Real.log_exp] at this
      have hW_ratio_nn : 0 ≤ (W.totient : ℝ) / (W : ℝ) := by positivity
      have hmain_le : ((W.totient : ℝ) / (W : ℝ)) * Real.log Q ≤ η * u_W := by
        calc ((W.totient : ℝ) / (W : ℝ)) * Real.log Q
            ≤ ((W.totient : ℝ) / (W : ℝ)) * (η * logR) :=
              mul_le_mul_of_nonneg_left hlogQ_le hW_ratio_nn
          _ = η * u_W := by dsimp [u_W]; ring
      linarith
  change |(∑ rₘ ∈ S_all, g_apx (t_of rₘ) / (rₘ.totient : ℝ)) -
      (∑ rₘ ∈ S_all, G (t_of rₘ) / (rₘ.totient : ℝ))| ≤
    (3 * ε_u + (2 * M_G + 1) * η) * u_W + (4 * M_G + 2) * C_tot
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [← sub_div, abs_div, Nat.abs_cast]
  rw [← Finset.union_sdiff_of_subset hsub_int,
    Finset.sum_union Finset.disjoint_sdiff]
  have hpart1 :
      (∑ rₘ ∈ S_int, |g_apx (t_of rₘ) - G (t_of rₘ)| / (rₘ.totient : ℝ)) ≤ 3 * ε_u * u_W := by
    calc (∑ rₘ ∈ S_int, |g_apx (t_of rₘ) - G (t_of rₘ)| / (rₘ.totient : ℝ))
        ≤ ∑ rₘ ∈ S_int, ε_u * ((1 : ℝ) / (rₘ.totient : ℝ)) := by
          refine Finset.sum_le_sum (fun rₘ hrₘ => ?_)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right (hdiff_int rₘ hrₘ) (Nat.cast_nonneg _)
      _ = ε_u * (∑ rₘ ∈ S_int, (1 : ℝ) / (rₘ.totient : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ ε_u * (3 * u_W) := mul_le_mul_of_nonneg_left hSint_tot_le hε_pos.le
      _ = 3 * ε_u * u_W := by ring
  have hpart2 :
      (∑ rₘ ∈ S_all \ S_int, |g_apx (t_of rₘ) - G (t_of rₘ)| / (rₘ.totient : ℝ)) ≤
        (2 * M_G + 1) * (η * u_W + 2 * C_tot) := by
    calc (∑ rₘ ∈ S_all \ S_int, |g_apx (t_of rₘ) - G (t_of rₘ)| / (rₘ.totient : ℝ))
        ≤ ∑ rₘ ∈ S_all \ S_int, (2 * M_G + 1) * ((1 : ℝ) / (rₘ.totient : ℝ)) := by
          refine Finset.sum_le_sum (fun rₘ hrₘ => ?_)
          rw [mul_one_div]
          exact div_le_div_of_nonneg_right
            (hdiff_glob rₘ (Finset.sdiff_subset hrₘ)) (Nat.cast_nonneg _)
      _ = (2 * M_G + 1) * (∑ rₘ ∈ S_all \ S_int, (1 : ℝ) / (rₘ.totient : ℝ)) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (2 * M_G + 1) * (η * u_W + 2 * C_tot) :=
          mul_le_mul_of_nonneg_left hScol_tot_le (by positivity)
  linarith

set_option maxHeartbeats 1600000 in
/-- **Uniform `S₂` Thresholds for Smooth-Atom Approximations `(g_F, g_U)` of `(F, U)`**:
Given smooth-atom approximations `(g_F, g_U)` of `(F, U)` at collar tolerance `(ε_u, η)` chosen
small enough that `((k + 1 : ℝ) * 3 ^ k) * (24 * (max M_F M_U + 1) * (2 * max M_F M_U + 3)) * (ε_u + η) ≤ δ / 64`,
the prime-weighted sum `S₂` with `(y_apx_F, y_apx_U)` satisfies the exact same lower bound
`((X / W₀) * u_W^{k+1}) * ((4 m_target I_val + (5 / 8) δ) * log R) ≤ S2_sum` and strict sieve
dominance as `(y_F, y_U)`. -/
theorem probed_twoArray_S2_uniform_thresholds {k m_target : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m_target)
    {α β : ℝ} (hβ_pos : 0 < β) (hβα : β ≤ α) (hαβ2 : α + β ≤ 2)
    {F U g_F g_U : (Fin (k + 1) → ℝ) → ℝ}
    (hF : IsCoordPolynomial (k + 1) F) (hU : IsCoordPolynomial (k + 1) U)
    {M_F M_U ε_u η : ℝ}
    (hMF_pos : 0 < M_F) (hMU_pos : 0 < M_U)
    (hMF_box : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ max 1 α) → |F t| ≤ M_F)
    (hMU_box : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ max 1 β) → |U t| ≤ M_U)
    (hε_pos : 0 < ε_u) (hε_le1 : ε_u ≤ 1)
    (hη_pos : 0 < η)
    (hgF_bd : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i) → |g_F t| ≤ M_F + ε_u)
    (hgF_int : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i) → (∑ i, t i) ≤ α - η → |g_F t - F t| ≤ ε_u)
    (hgU_bd : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i) → |g_U t| ≤ M_U + ε_u)
    (hgU_int : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i) → (∑ i, t i) ≤ β - η → |g_U t - U t| ≤ ε_u)
    {h_v : Fin (k + 1) → ℕ} (hinj : Function.Injective h_v)
    {I_val δ : ℝ} (hI_pos : 0 < I_val) (hδ_pos : 0 < δ)
    (hJ_eq_δ : totalTwoArrayMarginalEnergy α β F U = 4 * (m_target : ℝ) * I_val + δ)
    (hcol_small :
      (((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k) *
        (24 * (max M_F M_U + 1) * (2 * max M_F M_U + 3)) * (ε_u + η) ≤ δ / 64) :
    ∃ w₀_S2 : ℕ,
      8 ≤ w₀_S2 ∧ (∀ i : Fin (k + 1), h_v i ≤ w₀_S2) ∧
      ∀ {w₀ : ℕ}, w₀_S2 ≤ w₀ →
        ∀ {v₀ : ℕ}, (∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_v i) (wheelModulus w₀)) →
          ∀ (B_Q : ℕ),
            ∃ t_L_S2_min : ℝ, 4 ≤ t_L_S2_min ∧
              ∀ {X p_bad : ℕ},
                32 ≤ X → (∀ i : Fin (k + 1), h_v i ≤ X) →
                t_L_S2_min ^ 4 ≤ Real.log (X : ℝ) →
                4 ≤ fourthRoot (X : ℝ) →
                Nat.Prime p_bad → w₀ < p_bad →
                (∀ {Y Q : ℕ}, X ≤ Y → Y ≤ 3 * X → 1 ≤ Q →
                  (Q : ℝ) ≤ Real.sqrt (X : ℝ) / (Real.log (X : ℝ)) ^ B_Q →
                  (∑ q ∈ (Finset.Icc 1 Q).filter (fun q => ¬ (p_bad ∣ q)),
                    (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy Y q)) ≤
                    (X : ℝ) / (Real.log (X : ℝ)) ^ (3 * k + 10)) →
                let W₀ := wheelModulus w₀
                let W' := W₀ * p_bad
                let L := Real.log (X : ℝ)
                let R := fourthRoot (X : ℝ) / L ^ (B_Q + 1)
                let u_W := ((W'.totient : ℝ) / (W' : ℝ)) * Real.log R
                let Z_F := Real.exp (α * Real.log R)
                let Z_U := Real.exp (β * Real.log R)
                let y_apx_F : (Fin (k + 1) → ℕ) → ℝ :=
                  fun r => g_F (fun l => Real.log (r l : ℝ) / Real.log R)
                let y_apx_U : (Fin (k + 1) → ℕ) → ℝ :=
                  fun r => g_U (fun l => Real.log (r l : ℝ) / Real.log R)
                let S2_sum :=
                  ∑ m : Fin (k + 1),
                    ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
                      primeLog (n + h_v m) *
                        primeSieveWeight (sieveFactor W' Z_F y_apx_F h_v)
                          (sieveFactor W' Z_U y_apx_U h_v) n
                1 ≤ Real.log R ∧ 1 ≤ u_W ∧
                (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
                  ((4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R) ≤ S2_sum ∧
                (∀ {S1_val : ℝ}, 0 ≤ S1_val →
                  S1_val ≤ (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
                    (I_val + δ / (16 * (m_target : ℝ))) →
                  (m_target : ℝ) * Real.log ((3 * X : ℕ) : ℝ) * S1_val < S2_sum) := by
  classical
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hβα
  have hα_le2 : α ≤ 2 := by linarith
  have hβ_le2 : β ≤ 2 := le_trans hβα hα_le2
  let J_val : ℝ := totalTwoArrayMarginalEnergy α β F U
  have hJ_pos : 0 < J_val := by
    have hmI : 0 < (m_target : ℝ) * I_val := mul_pos hm_pos hI_pos
    change J_val = 4 * (m_target : ℝ) * I_val + δ at hJ_eq_δ
    linarith only [hmI, hδ_pos, hJ_eq_δ]
  let M_F' : ℝ := M_F + 1
  let M_U' : ℝ := M_U + 1
  have hMF'_pos : 0 < M_F' := by dsimp [M_F']; positivity
  have hMU'_pos : 0 < M_U' := by dsimp [M_U']; positivity
  let M_max : ℝ := max M_F M_U
  have hMmax_pos : 0 < M_max := lt_of_lt_of_le hMF_pos (le_max_left _ _)
  let h_max : ℕ := 1 + ∑ i : Fin (k + 1), h_v i
  have hh_lt_max : ∀ i : Fin (k + 1), h_v i < h_max := fun i =>
    Nat.lt_one_add_iff.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let C₂ : ℝ :=
    ((k + 1 : ℝ) *
      (((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ)))) *
      (M_F' ^ 2 + (M_F' + M_U') ^ 2) * (3 : ℝ) ^ (k + 2)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  let w₀_S2 : ℕ :=
    max (max 8 h_max)
      (max (8 * (k * k + k))
        (Nat.ceil (max ((8 * C₂) / δ) ((8 * J_val) / δ)) + 1))
  have hw₀_S2_8 : 8 ≤ w₀_S2 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hw₀_S2_ceil : max ((8 * C₂) / δ) ((8 * J_val) / δ) ≤ (w₀_S2 : ℝ) := by
    have h1 : Nat.ceil (max ((8 * C₂) / δ) ((8 * J_val) / δ)) ≤ w₀_S2 :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  refine ⟨w₀_S2, hw₀_S2_8,
    fun i => le_trans (hh_lt_max i).le (le_trans (le_max_right _ _) (le_max_left _ _)), ?_⟩
  intro w₀ hw₀_ge v₀ hv₀ B_Q
  have hw₀8 : 8 ≤ w₀ := le_trans hw₀_S2_8 hw₀_ge
  have hw₀2 : 2 ≤ w₀ := by omega
  have hw₀_pos : (0 : ℝ) < (w₀ : ℝ) := by positivity
  have hh_le_w₀ : ∀ i : Fin (k + 1), h_v i ≤ w₀ := fun i =>
    le_trans (le_trans (hh_lt_max i).le (le_trans (le_max_right _ _) (le_max_left _ _))) hw₀_ge
  have hw₀_k : 8 * (k * k + k) ≤ w₀ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hw₀_ge
  have hC₂_w₀ : C₂ / (w₀ : ℝ) ≤ δ / 8 := by
    have h1 : (8 * C₂) / δ ≤ (w₀ : ℝ) :=
      le_trans (le_trans (le_max_left _ _) hw₀_S2_ceil) (by exact_mod_cast hw₀_ge)
    rw [div_le_div_iff₀ hw₀_pos (by norm_num)]
    have hmul := (div_le_iff₀ hδ_pos).mp h1
    linarith only [hmul]
  have hJ_w₀ : J_val / (w₀ : ℝ) ≤ δ / 8 := by
    have h1 : (8 * J_val) / δ ≤ (w₀ : ℝ) :=
      le_trans (le_trans (le_max_right _ _) hw₀_S2_ceil) (by exact_mod_cast hw₀_ge)
    rw [div_le_div_iff₀ hw₀_pos (by norm_num)]
    have hmul := (div_le_iff₀ hδ_pos).mp h1
    linarith only [hmul]
  let W₀ := wheelModulus w₀
  have hW₀1 : 1 ≤ W₀ := wheelModulus_ge_one w₀
  have hW₀_pos : (0 : ℝ) < (W₀ : ℝ) := by exact_mod_cast hW₀1
  have hW₀_tot_pos : (0 : ℝ) < (W₀.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW₀1
  have hW₀_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W₀ :=
    fun _ hp hle => dvd_wheelModulus_of_prime_le hp hle
  let c_W : ℝ := ((W₀.totient : ℝ) / (W₀ : ℝ)) / 2
  have hc_W_pos : 0 < c_W := by positivity
  let C_tot := totientLogErrConst (w₀ + 1) 0
  have hC_tot_pos : 0 < C_tot := totientLogErrConst_pos (w₀ + 1) 0
  choose C_J hCJ_pos hCJ_bound using fun (m : Fin (k + 1)) =>
    twoArray_marginal_lattice_approx hk (w₀ + 1) m hβ_pos hβα hF hU
  let C_J_sum : ℝ := ∑ m : Fin (k + 1), C_J m
  have hCJ_sum_pos : 0 < C_J_sum := Finset.sum_pos (fun m _ => hCJ_pos m) Finset.univ_nonempty
  let C_tot2 : ℝ :=
    (((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k) * (12 * (M_max + 1) * (8 * M_max + 4) * C_tot)
  have hCtot2_pos : 0 < C_tot2 := by dsimp [C_tot2]; positivity
  let M_bv : ℝ := 4 * M_F' * M_U' + 2 * M_U' ^ 2
  have hMbv_pos : 0 < M_bv := by positivity
  let C_bv_L : ℝ :=
    (16 * (W₀.totient : ℝ) * ((k + 1 : ℝ) * M_bv * (3 : ℝ) ^ (2 * k + 4))) / δ
  let C_neg1 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * ((B_Q + 1 : ℕ) : ℝ)
  let C_neg2 : ℝ := (4 * (m_target : ℝ) * I_val + δ) * 2
  let K_logR_min : ℝ :=
    max 2
      (max ((C_tot + 1) / c_W)
        (max ((32 * C_J_sum * (2 / c_W) ^ (k + 1)) / (δ * c_W))
          ((64 * C_tot2) / (δ * c_W))))
  have hK_logR_pos : 2 ≤ K_logR_min := le_max_left _ _
  let t_L_S2_min : ℝ :=
    max 4
      (max (16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min)
        (max ((W₀ : ℝ) + C_bv_L + 4)
          ((256 * (C_neg1 + C_neg2 + 1)) / (3 * δ) + 4)))
  have htL_ge4 : 4 ≤ t_L_S2_min := le_max_left _ _
  refine ⟨t_L_S2_min, htL_ge4, ?_⟩
  intro X p_bad hX32 hh_le_X hL_ge htX_ge4 hp_bad hgt_pbad hBV_X
    _W₀_let W' L R u_W Z_F Z_U y_apx_F y_apx_U S2_sum
  have hX1 : 1 ≤ X := by omega
  have hL_ge1 : 1 ≤ L := by
    have h256 : (256 : ℝ) ≤ t_L_S2_min ^ 4 := by
      calc (256 : ℝ) = (4 : ℝ) ^ 4 := by norm_num
        _ ≤ t_L_S2_min ^ 4 := pow_le_pow_left₀ (by norm_num) htL_ge4 4
    change t_L_S2_min ^ 4 ≤ L at hL_ge
    linarith only [h256, hL_ge]
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL_ge1
  let t_L := fourthRoot L
  have htL_min_le : t_L_S2_min ≤ t_L := by
    have h1 : fourthRoot (t_L_S2_min ^ 4) ≤ fourthRoot L := fourthRoot_mono hL_ge
    rwa [fourthRoot_pow_four_self_two (le_trans (by norm_num : (0 : ℝ) ≤ 4) htL_ge4)] at h1
  have ht_ge4 : 4 ≤ t_L := le_trans htL_ge4 htL_min_le
  have htL4 : t_L ^ 4 = L := fourthRoot_pow_four hL_pos.le
  have hlogL_le : Real.log L ≤ 4 * t_L := by
    simpa using log_pow_le_mul_fourthRoot 1 hL_ge1
  have hcop_Wp : Nat.Coprime W₀ p_bad := coprime_wheelModulus_of_prime_gt hp_bad hgt_pbad
  have hW'1 : 1 ≤ W' := Nat.mul_pos hW₀1 hp_bad.pos
  have hW'_ω : W'.primeFactors.card ≤ w₀ + 1 := card_primeFactors_wheelModulus_mul_prime_le hp_bad
  have hW'_wheel : ∀ p : ℕ, Nat.Prime p → p ≤ w₀ → p ∣ W' :=
    fun p hp hle => dvd_mul_of_dvd_left (hW₀_wheel p hp hle) p_bad
  rcases totient_div_excised_wheel hw₀2 hp_bad hgt_pbad with
    ⟨_, hcW_le_W', hW'_le1, hw₀_ratio_le⟩
  change c_W ≤ (W'.totient : ℝ) / (W' : ℝ) at hcW_le_W'
  have hR_pos : 0 < R := div_pos (fourthRoot_pos (by exact_mod_cast hX1)) (pow_pos hL_pos _)
  have hlog_fourthX : Real.log (fourthRoot (X : ℝ)) = L / 4 := by
    have h4 : (fourthRoot (X : ℝ)) ^ 4 = (X : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg X)
    have hlog4 : Real.log ((fourthRoot (X : ℝ)) ^ 4) = 4 * Real.log (fourthRoot (X : ℝ)) := by
      rw [Real.log_pow]; norm_num
    rw [h4] at hlog4
    change L = 4 * Real.log (fourthRoot (X : ℝ)) at hlog4
    linarith only [hlog4]
  have hlogR_eq : Real.log R = L / 4 - ((B_Q + 1 : ℕ) : ℝ) * Real.log L := by
    dsimp [R]
    rw [Real.log_div (fourthRoot_pos (by exact_mod_cast hX1)).ne' (pow_pos hL_pos _).ne',
      hlog_fourthX, Real.log_pow]
  have hlogR_ge_K : K_logR_min ≤ Real.log R := by
    have ht1 : 16 * ((B_Q + 1 : ℕ) : ℝ) + 4 * K_logR_min ≤ t_L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) htL_min_le)
    let B₁ : ℝ := ((B_Q + 1 : ℕ) : ℝ) + K_logR_min
    have hB₁_le : B₁ ≤ t_L := by
      have h0 : 0 ≤ ((B_Q + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      change ((B_Q + 1 : ℕ) : ℝ) + K_logR_min ≤ t_L
      linarith only [ht1, h0, hK_logR_pos]
    have ht4_ge : 16 * B₁ * t_L ≤ t_L ^ 4 := sixteen_mul_mul_le_pow_four_two hB₁_le ht_ge4
    have h1 : ((B_Q + 1 : ℕ) : ℝ) * Real.log L ≤ ((B_Q + 1 : ℕ) : ℝ) * (4 * t_L) :=
      mul_le_mul_of_nonneg_left hlogL_le (Nat.cast_nonneg _)
    have hK_t : K_logR_min ≤ K_logR_min * t_L :=
      le_mul_of_one_le_right (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
    have hexp_B : 16 * B₁ * t_L =
        4 * (((B_Q + 1 : ℕ) : ℝ) * (4 * t_L)) + 16 * (K_logR_min * t_L) := by
      dsimp [B₁]; ring
    have hKt_nn : 0 ≤ K_logR_min * t_L :=
      mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
        (le_trans (by norm_num : (0 : ℝ) ≤ 4) ht_ge4)
    rw [htL4] at ht4_ge
    rw [hlogR_eq]
    linarith only [ht4_ge, h1, hK_t, hexp_B, hKt_nn]
  have hlogR1 : 1 ≤ Real.log R := le_trans (le_trans one_le_two hK_logR_pos) hlogR_ge_K
  have hlogR_pos : 0 < Real.log R := lt_of_lt_of_le zero_lt_one hlogR1
  have hR_le_fourthX : R ≤ fourthRoot (X : ℝ) :=
    div_le_self (fourthRoot_nonneg _) (one_le_pow₀ hL_ge1)
  have hlogR_le_L : Real.log R ≤ L := by
    rw [hlogR_eq]
    have hnn : 0 ≤ ((B_Q + 1 : ℕ) : ℝ) * Real.log L :=
      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL_ge1)
    linarith only [hnn, hL_ge1]
  have huW_ge : c_W * K_logR_min ≤ u_W :=
    mul_le_mul hcW_le_W' hlogR_ge_K (le_trans (by norm_num : (0 : ℝ) ≤ 2) hK_logR_pos)
      (le_trans hc_W_pos.le hcW_le_W')
  have huW_ge_Ctot1 : C_tot + 1 ≤ u_W := by
    have h1 : (C_tot + 1) / c_W ≤ K_logR_min :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 := (div_le_iff₀ hc_W_pos).mp h1
    have hring : K_logR_min * c_W = c_W * K_logR_min := mul_comm _ _
    linarith only [h2, huW_ge, hring]
  have huW_ge1 : 1 ≤ u_W := by linarith only [huW_ge_Ctot1, hC_tot_pos]
  have huW_pos : 0 < u_W := lt_of_lt_of_le zero_lt_one huW_ge1
  have huW_le_L : u_W ≤ L := by
    have h1 : u_W ≤ Real.log R :=
      (mul_le_mul_of_nonneg_right hW'_le1 hlogR_pos.le).trans_eq (one_mul _)
    exact h1.trans hlogR_le_L
  have hZU1 : 1 ≤ Z_U := Real.one_le_exp (mul_nonneg hβ_pos.le hlogR_pos.le)
  have hZUF : Z_U ≤ Z_F :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hβα hlogR_pos.le)
  have hZF1 : 1 ≤ Z_F := le_trans hZU1 hZUF
  have hlogZU : Real.log Z_U = β * Real.log R := Real.log_exp _
  have hlogZF : Real.log Z_F = α * Real.log R := Real.log_exp _
  have hZF_le_R2 : Z_F ≤ R ^ 2 := by
    have h1 : α * Real.log R ≤ Real.log (R ^ 2) := by
      rw [Real.log_pow]; norm_num
      exact mul_le_mul_of_nonneg_right hα_le2 hlogR_pos.le
    calc Z_F ≤ Real.exp (Real.log (R ^ 2)) := Real.exp_le_exp.mpr h1
      _ = R ^ 2 := Real.exp_log (pow_pos hR_pos 2)
  have hZF_lt_X : Z_F < (X : ℝ) := by
    have hR2_le : R ^ 2 ≤ (fourthRoot (X : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hR_pos.le hR_le_fourthX 2
    have htX4 : (fourthRoot (X : ℝ)) ^ 4 = (X : ℝ) := fourthRoot_pow_four (Nat.cast_nonneg X)
    have htX_lt : (fourthRoot (X : ℝ)) ^ 2 < (fourthRoot (X : ℝ)) ^ 4 := by
      have htX2 : (16 : ℝ) ≤ (fourthRoot (X : ℝ)) ^ 2 := by nlinarith only [htX_ge4]
      have hsq4 : (fourthRoot (X : ℝ)) ^ 4 = ((fourthRoot (X : ℝ)) ^ 2) ^ 2 := by ring
      rw [hsq4]; nlinarith only [htX2]
    linarith only [hZF_le_R2, hR2_le, htX_lt, htX4]
  have hZU_lt_X : Z_U < (X : ℝ) := lt_of_le_of_lt hZUF hZF_lt_X
  let S_1d_F := ∑ t ∈ sqFreeCoprimeIcc W' ⌊Z_F⌋₊, (1 : ℝ) / (t.totient : ℝ)
  let S_1d_U := ∑ t ∈ sqFreeCoprimeIcc W' ⌊Z_U⌋₊, (1 : ℝ) / (t.totient : ℝ)
  have hS1dF_nn : 0 ≤ S_1d_F := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS1dU_nn : 0 ≤ S_1d_U := Finset.sum_nonneg (fun _ _ => by positivity)
  have hS1dF_le_3uW : S_1d_F ≤ 3 * u_W := by
    have hap := sum_totient_inv_log_pow_approx hW'1 hW'_ω 0 hZF1
    have hconv : (∑ r ∈ (Finset.Icc 1 ⌊Z_F⌋₊).filter (fun r => Squarefree r ∧ Nat.Coprime r W'),
        (Real.log (r : ℝ)) ^ 0 / (r.totient : ℝ)) = S_1d_F := by
      dsimp [S_1d_F, sqFreeCoprimeIcc]; exact Finset.sum_congr rfl (fun _ _ => by simp)
    rw [hconv] at hap
    simp only [Nat.cast_zero, zero_add, pow_zero, pow_one, div_one, mul_one] at hap
    have hlo := (le_abs_self _).trans hap
    have hmain : ((W'.totient : ℝ) / (W' : ℝ)) * Real.log Z_F = α * u_W := by
      rw [hlogZF]; dsimp [u_W]; ring
    rw [hmain] at hlo
    have hαu : α * u_W ≤ 2 * u_W := mul_le_mul_of_nonneg_right hα_le2 huW_pos.le
    linarith only [hlo, hαu, huW_ge_Ctot1]
  have hS1dU_le_F : S_1d_U ≤ S_1d_F :=
    Finset.sum_le_sum_of_subset_of_nonneg
      (sqFreeCoprimeIcc_mono (Nat.floor_mono hZUF)) (fun _ _ _ => by positivity)
  have hS1dF_le_3L : S_1d_F ≤ 3 * L := hS1dF_le_3uW.trans (by linarith only [huW_le_L])
  have hS1dU_le_3L : S_1d_U ≤ 3 * L := hS1dU_le_F.trans hS1dF_le_3L
  let y_F : (Fin (k + 1) → ℕ) → ℝ := fun r => F (fun l => Real.log (r l : ℝ) / Real.log R)
  let y_U : (Fin (k + 1) → ℕ) → ℝ := fun r => U (fun l => Real.log (r l : ℝ) / Real.log R)
  have hy_apx_F_box : ∀ t : Fin (k + 1) → ℕ,
      (∀ l, 1 ≤ t l ∧ (t l : ℝ) ≤ Z_F) → |y_apx_F t| ≤ M_F' := by
    intro t ht
    have h1 := hgF_bd (fun l => Real.log (t l : ℝ) / Real.log R) (fun l =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (ht l).1)) hlogR_pos.le)
    dsimp [y_apx_F, M_F']; linarith
  have hy_apx_U_box : ∀ t : Fin (k + 1) → ℕ,
      (∀ l, 1 ≤ t l ∧ (t l : ℝ) ≤ Z_U) → |y_apx_U t| ≤ M_U' := by
    intro t ht
    have h1 := hgU_bd (fun l => Real.log (t l : ℝ) / Real.log R) (fun l =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast (ht l).1)) hlogR_pos.le)
    dsimp [y_apx_U, M_U']; linarith
  have hy_apx_F_coup : ∀ u ∈ coupledSimplex (k + 1) W' Z_F, |y_apx_F u| ≤ M_F' := by
    intro u hu
    rcases (mem_coupledSimplex (le_trans zero_le_one hZF1)).mp hu with ⟨huc, hup, _⟩
    exact hy_apx_F_box u (fun l => ⟨(huc l).1,
      le_trans (by exact_mod_cast prod_ge_coord_of_pos (fun i => (huc i).1) l) hup⟩)
  have hy_apx_U_coup : ∀ u ∈ coupledSimplex (k + 1) W' Z_U, |y_apx_U u| ≤ M_U' := by
    intro u hu
    rcases (mem_coupledSimplex (le_trans zero_le_one hZU1)).mp hu with ⟨huc, hup, _⟩
    exact hy_apx_U_box u (fun l => ⟨(huc l).1,
      le_trans (by exact_mod_cast prod_ge_coord_of_pos (fun i => (huc i).1) l) hup⟩)
  have hQ_FU_bv :
      ((W₀ * (⌊Z_F⌋₊ * ⌊Z_U⌋₊) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / L ^ B_Q := by
    have hfl_FU : ((⌊Z_F⌋₊ * ⌊Z_U⌋₊ : ℕ) : ℝ) ≤ R ^ 2 := by
      rw [Nat.cast_mul]
      have h1 : (⌊Z_F⌋₊ : ℝ) * (⌊Z_U⌋₊ : ℝ) ≤ Z_F * Z_U :=
        mul_le_mul (Nat.floor_le (le_trans zero_le_one hZF1))
          (Nat.floor_le (le_trans zero_le_one hZU1))
          (Nat.cast_nonneg _) (le_trans zero_le_one hZF1)
      have h2 : Z_F * Z_U ≤ R ^ 2 := by
        dsimp [Z_F, Z_U]
        rw [← Real.exp_add, ← add_mul]
        have hexp_le : (α + β) * Real.log R ≤ Real.log (R ^ 2) := by
          rw [Real.log_pow]; norm_num
          exact mul_le_mul_of_nonneg_right hαβ2 hlogR_pos.le
        calc Real.exp ((α + β) * Real.log R)
            ≤ Real.exp (Real.log (R ^ 2)) := Real.exp_le_exp.mpr hexp_le
          _ = R ^ 2 := Real.exp_log (pow_pos hR_pos 2)
      exact h1.trans h2
    have hR2_eq : R ^ 2 = Real.sqrt (X : ℝ) / L ^ (2 * B_Q + 2) := by
      dsimp [R]
      rw [div_pow, ← pow_mul]
      have h4_sq : (fourthRoot (X : ℝ)) ^ 2 = Real.sqrt (X : ℝ) := by
        unfold fourthRoot; exact Real.sq_sqrt (Real.sqrt_nonneg _)
      have hexp_mul : (B_Q + 1) * 2 = 2 * B_Q + 2 := by ring
      rw [h4_sq, hexp_mul]
    have hW₀_le_L : (W₀ : ℝ) ≤ L ^ (B_Q + 2) := by
      have hCbv_nn : 0 ≤ C_bv_L := by positivity
      have htW : (W₀ : ℝ) ≤ t_L :=
        le_trans (by linarith only [hCbv_nn] : (W₀ : ℝ) ≤ (W₀ : ℝ) + C_bv_L + 4)
          (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans htL_min_le))
      have ht_le_L : t_L ≤ L := by
        rw [← htL4]; exact self_le_pow_four_two (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
      exact le_trans htW (le_trans ht_le_L (le_self_pow₀ hL_ge1 (by omega)))
    rw [Nat.cast_mul]
    calc (W₀ : ℝ) * ((⌊Z_F⌋₊ * ⌊Z_U⌋₊ : ℕ) : ℝ)
        ≤ (W₀ : ℝ) * (Real.sqrt (X : ℝ) / L ^ (2 * B_Q + 2)) := by
          rw [← hR2_eq]; exact mul_le_mul_of_nonneg_left hfl_FU hW₀_pos.le
      _ ≤ L ^ (B_Q + 2) * (Real.sqrt (X : ℝ) / L ^ (2 * B_Q + 2)) :=
          mul_le_mul_of_nonneg_right hW₀_le_L (by positivity)
      _ = Real.sqrt (X : ℝ) / L ^ B_Q := by
          have hpow_sp : L ^ (2 * B_Q + 2) = L ^ (B_Q + 2) * L ^ B_Q := by
            rw [← pow_add]; congr 1; ring
          rw [hpow_sp]
          field_simp [(pow_pos hL_pos (B_Q + 2)).ne', (pow_pos hL_pos B_Q).ne']
  have hQ_UU_bv :
      ((W₀ * (⌊Z_U⌋₊ * ⌊Z_U⌋₊) : ℕ) : ℝ) ≤ Real.sqrt (X : ℝ) / L ^ B_Q := by
    have hle : W₀ * (⌊Z_U⌋₊ * ⌊Z_U⌋₊) ≤ W₀ * (⌊Z_F⌋₊ * ⌊Z_U⌋₊) :=
      Nat.mul_le_mul_left W₀ (Nat.mul_le_mul_right ⌊Z_U⌋₊ (Nat.floor_mono hZUF))
    exact le_trans (by exact_mod_cast hle) hQ_FU_bv
  have hper_m_lower :
      ∀ m : Fin (k + 1),
        ((X : ℝ) / (W₀.totient : ℝ)) *
          ((∑ r' ∈ decoupledSimplex k W' Z_U,
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (2 *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_apx_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                 (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
            (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                (w₀ : ℝ)) * (M_F' ^ 2 + (M_F' + M_U') ^ 2) * S_1d_F ^ (k + 2))) -
        (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) ≤
        ∑ n ∈ (Finset.Ioc X (2 * X)).filter (fun n => n ≡ v₀ [MOD W₀]),
          primeLog (n + h_v m) *
            primeSieveWeight (sieveFactor W' Z_F y_apx_F h_v) (sieveFactor W' Z_U y_apx_U h_v) n := by
    intro m
    rw [sum_primeLog_mul_primeSieveWeight_eq]
    have hh_m : h_v m ≤ X := hh_le_X m
    let Q_FU := W₀ * (⌊Z_F⌋₊ * ⌊Z_U⌋₊)
    let Q_UU := W₀ * (⌊Z_U⌋₊ * ⌊Z_U⌋₊)
    have hZU_fl1 : 1 ≤ ⌊Z_U⌋₊ := Nat.le_floor (by exact_mod_cast hZU1)
    have hZF_fl1 : 1 ≤ ⌊Z_F⌋₊ := Nat.le_floor (by exact_mod_cast hZF1)
    have hQFU1 : 1 ≤ Q_FU := Nat.mul_pos hW₀1 (Nat.mul_pos hZF_fl1 hZU_fl1)
    have hQUU1 : 1 ≤ Q_UU := Nat.mul_pos hW₀1 (Nat.mul_pos hZU_fl1 hZU_fl1)
    have hbv_FU := abs_sieveS2Bilinear_sub_main_le hX1 hW₀1 hW₀_wheel hp_bad hcop_Wp
      hinj hh_le_w₀ hv₀ hZF1 hZF_lt_X hZU1 hZU_lt_X hMF'_pos.le hMU'_pos.le
      hy_apx_F_coup hy_apx_U_coup m
    have hbv_UU := abs_sieveS2Bilinear_sub_main_le hX1 hW₀1 hW₀_wheel hp_bad hcop_Wp
      hinj hh_le_w₀ hv₀ hZU1 hZU_lt_X hZU1 hZU_lt_X hMU'_pos.le hMU'_pos.le
      hy_apx_U_coup hy_apx_U_coup m
    have hsum_QFU :
        (∑ q ∈ (Finset.Icc 1 Q_FU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
         (∑ q ∈ (Finset.Icc 1 Q_FU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q)) ≤
        2 * ((X : ℝ) / L ^ (3 * k + 10)) := by
      have h2 := hBV_X (Y := 2 * X + h_v m) (Q := Q_FU) (by omega) (by omega) hQFU1 hQ_FU_bv
      have h1 := hBV_X (Y := X + h_v m) (Q := Q_FU) (by omega) (by omega) hQFU1 hQ_FU_bv
      linarith only [h1, h2]
    have hsum_QUU :
        (∑ q ∈ (Finset.Icc 1 Q_UU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
         (∑ q ∈ (Finset.Icc 1 Q_UU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q)) ≤
        2 * ((X : ℝ) / L ^ (3 * k + 10)) := by
      have h2 := hBV_X (Y := 2 * X + h_v m) (Q := Q_UU) (by omega) (by omega) hQUU1 hQ_UU_bv
      have h1 := hBV_X (Y := X + h_v m) (Q := Q_UU) (by omega) (by omega) hQUU1 hQ_UU_bv
      linarith only [h1, h2]
    have hpow_SF : S_1d_F ^ (k + 2) ≤ (3 : ℝ) ^ (k + 2) * L ^ (k + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1dF_nn hS1dF_le_3L (k + 2)
    have hpow_SU : S_1d_U ^ (k + 2) ≤ (3 : ℝ) ^ (k + 2) * L ^ (k + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1dU_nn hS1dU_le_3L (k + 2)
    have hL_cancel :
        L ^ (k + 2) * L ^ (k + 2) * ((X : ℝ) / L ^ (3 * k + 10)) =
          (X : ℝ) / L ^ (k + 6) := by
      have hsp : L ^ (3 * k + 10) = L ^ (k + 2) * L ^ (k + 2) * L ^ (k + 6) := by
        rw [← pow_add, ← pow_add]; congr 1; ring
      rw [hsp]
      have hne1 : L ^ (k + 2) ≠ 0 := (pow_pos hL_pos (k + 2)).ne'
      have hne2 : L ^ (k + 6) ≠ 0 := (pow_pos hL_pos (k + 6)).ne'
      field_simp [hne1, hne2]
    have herr_FU :
        |sieveS2Bilinear W₀ v₀ W' Z_F y_apx_F Z_U y_apx_U h_v X m -
          ((X : ℝ) / (W₀.totient : ℝ)) *
            (∑ d' ∈ coupledSimplex k W' Z_F,
              ∑ e' ∈ coupledSimplex k W' Z_U,
                if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                  (selbergWeight W' Z_F y_apx_F (m.insertNth 1 d') *
                    selbergWeight W' Z_U y_apx_U (m.insertNth 1 e')) /
                    ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
                else 0)| ≤
        2 * M_F' * M_U' * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
      refine hbv_FU.trans ?_
      have hprod_S : S_1d_F ^ (k + 2) * S_1d_U ^ (k + 2) ≤
          (3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2)) := by
        calc S_1d_F ^ (k + 2) * S_1d_U ^ (k + 2)
            ≤ ((3 : ℝ) ^ (k + 2) * L ^ (k + 2)) * ((3 : ℝ) ^ (k + 2) * L ^ (k + 2)) :=
              mul_le_mul hpow_SF hpow_SU (pow_nonneg hS1dU_nn _) (by positivity)
          _ = ((3 : ℝ) ^ (k + 2) * (3 : ℝ) ^ (k + 2)) * (L ^ (k + 2) * L ^ (k + 2)) := by ring
          _ = (3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2)) := by
              rw [← pow_add]; congr 2; ring
      have hnn_bv : 0 ≤
          (∑ q ∈ (Finset.Icc 1 Q_FU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
          (∑ q ∈ (Finset.Icc 1 Q_FU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q)) :=
        add_nonneg
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (maxThetaAPDiscrepancy_nonneg _ _)))
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (maxThetaAPDiscrepancy_nonneg _ _)))
      calc (M_F' * M_U' * S_1d_F ^ (k + 2) * S_1d_U ^ (k + 2)) * _
          = (M_F' * M_U') * (S_1d_F ^ (k + 2) * S_1d_U ^ (k + 2)) * _ := by ring
        _ ≤ (M_F' * M_U') * ((3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2))) *
              (2 * ((X : ℝ) / L ^ (3 * k + 10))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod_S (by positivity)) hsum_QFU
              hnn_bv (by positivity)
        _ = 2 * M_F' * M_U' * (3 : ℝ) ^ (2 * k + 4) *
              (L ^ (k + 2) * L ^ (k + 2) * ((X : ℝ) / L ^ (3 * k + 10))) := by ring
        _ = 2 * M_F' * M_U' * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
            rw [hL_cancel]
    have herr_UU :
        |sieveS2Bilinear W₀ v₀ W' Z_U y_apx_U Z_U y_apx_U h_v X m -
          ((X : ℝ) / (W₀.totient : ℝ)) *
            (∑ d' ∈ coupledSimplex k W' Z_U,
              ∑ e' ∈ coupledSimplex k W' Z_U,
                if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                  (selbergWeight W' Z_U y_apx_U (m.insertNth 1 d') *
                    selbergWeight W' Z_U y_apx_U (m.insertNth 1 e')) /
                    ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
                else 0)| ≤
        2 * M_U' ^ 2 * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
      refine hbv_UU.trans ?_
      have hprod_S : S_1d_U ^ (k + 2) * S_1d_U ^ (k + 2) ≤
          (3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2)) := by
        calc S_1d_U ^ (k + 2) * S_1d_U ^ (k + 2)
            ≤ ((3 : ℝ) ^ (k + 2) * L ^ (k + 2)) * ((3 : ℝ) ^ (k + 2) * L ^ (k + 2)) :=
              mul_le_mul hpow_SU hpow_SU (pow_nonneg hS1dU_nn _) (by positivity)
          _ = ((3 : ℝ) ^ (k + 2) * (3 : ℝ) ^ (k + 2)) * (L ^ (k + 2) * L ^ (k + 2)) := by ring
          _ = (3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2)) := by
              rw [← pow_add]; congr 2; ring
      have hnn_bv : 0 ≤
          (∑ q ∈ (Finset.Icc 1 Q_UU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (2 * X + h_v m) q)) +
          (∑ q ∈ (Finset.Icc 1 Q_UU).filter (fun q => ¬ (p_bad ∣ q)),
            (((q.divisors.card : ℝ) ^ (2 * k)) * maxThetaAPDiscrepancy (X + h_v m) q)) :=
        add_nonneg
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (maxThetaAPDiscrepancy_nonneg _ _)))
          (Finset.sum_nonneg (fun _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
            (maxThetaAPDiscrepancy_nonneg _ _)))
      calc (M_U' * M_U' * S_1d_U ^ (k + 2) * S_1d_U ^ (k + 2)) * _
          = M_U' ^ 2 * (S_1d_U ^ (k + 2) * S_1d_U ^ (k + 2)) * _ := by ring
        _ ≤ M_U' ^ 2 * ((3 : ℝ) ^ (2 * k + 4) * (L ^ (k + 2) * L ^ (k + 2))) *
              (2 * ((X : ℝ) / L ^ (3 * k + 10))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hprod_S (by positivity)) hsum_QUU
              hnn_bv (by positivity)
        _ = 2 * M_U' ^ 2 * (3 : ℝ) ^ (2 * k + 4) *
              (L ^ (k + 2) * L ^ (k + 2) * ((X : ℝ) / L ^ (3 * k + 10))) := by ring
        _ = 2 * M_U' ^ 2 * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)) := by
            rw [hL_cancel]
    have hmain_lo := selberg_S2_twoArray_main_lower hw₀8 hw₀_k hW'_wheel hZU1 hZUF
      hMF'_pos hMU'_pos hy_apx_F_box hy_apx_U_box m
    have hXφ_nn : 0 ≤ (X : ℝ) / (W₀.totient : ℝ) := div_nonneg (Nat.cast_nonneg X) hW₀_tot_pos.le
    have hmul_main := mul_le_mul_of_nonneg_left hmain_lo hXφ_nn
    have hlo_FU := (abs_le.mp herr_FU).1
    have hhi_UU := (abs_le.mp herr_UU).2
    have hbv_comb :
        (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) =
        2 * (2 * M_F' * M_U' * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) +
          (2 * M_U' ^ 2 * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) := by
      dsimp [M_bv]; ring
    rw [hbv_comb]
    have hdist_X :
        ((X : ℝ) / (W₀.totient : ℝ)) *
          (2 *
            (∑ d' ∈ coupledSimplex k W' Z_F,
              ∑ e' ∈ coupledSimplex k W' Z_U,
                if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                  (selbergWeight W' Z_F y_apx_F (m.insertNth 1 d') *
                    selbergWeight W' Z_U y_apx_U (m.insertNth 1 e')) /
                    ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
                else 0) -
          (∑ d' ∈ coupledSimplex k W' Z_U,
            ∑ e' ∈ coupledSimplex k W' Z_U,
              if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                (selbergWeight W' Z_U y_apx_U (m.insertNth 1 d') *
                  selbergWeight W' Z_U y_apx_U (m.insertNth 1 e')) /
                  ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
              else 0)) =
        2 * (((X : ℝ) / (W₀.totient : ℝ)) *
          (∑ d' ∈ coupledSimplex k W' Z_F,
            ∑ e' ∈ coupledSimplex k W' Z_U,
              if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                (selbergWeight W' Z_F y_apx_F (m.insertNth 1 d') *
                  selbergWeight W' Z_U y_apx_U (m.insertNth 1 e')) /
                  ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
              else 0)) -
        ((X : ℝ) / (W₀.totient : ℝ)) *
          (∑ d' ∈ coupledSimplex k W' Z_U,
            ∑ e' ∈ coupledSimplex k W' Z_U,
              if ∀ p : OffDiag k, Nat.Coprime (d' p.1.1) (e' p.1.2) then
                (selbergWeight W' Z_U y_apx_U (m.insertNth 1 d') *
                  selbergWeight W' Z_U y_apx_U (m.insertNth 1 e')) /
                  ∏ j : Fin k, ((Nat.lcm (d' j) (e' j)).totient : ℝ)
              else 0) := by ring
    linarith only [hmul_main, hdist_X, hlo_FU, hhi_UU]
  have hlat_poly :
      u_W ^ (k + 2) * J_val - C_J_sum * (1 + Real.log R) ^ (k + 1) ≤
      ∑ m : Fin (k + 1),
        ∑ r' ∈ decoupledSimplex k W' Z_U,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (2 *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
             (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) := by
    have hdiff_le :
        u_W ^ (k + 2) * J_val -
          (∑ m : Fin (k + 1),
            ∑ r' ∈ decoupledSimplex k W' Z_U,
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (2 *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                 (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) ≤
        C_J_sum * (1 + Real.log R) ^ (k + 1) := by
      have hdiff_eq :
          u_W ^ (k + 2) * J_val -
            (∑ m : Fin (k + 1),
              ∑ r' ∈ decoupledSimplex k W' Z_U,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (2 *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                   (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) =
          ∑ m : Fin (k + 1),
            (u_W ^ (k + 2) * twoArrayMarginalEnergy α β m F U -
              ∑ r' ∈ decoupledSimplex k W' Z_U,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (2 *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                   (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) := by
        dsimp [J_val, totalTwoArrayMarginalEnergy]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      rw [hdiff_eq]
      dsimp [C_J_sum]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum (fun m _ => (le_abs_self _).trans ?_)
      rw [abs_sub_comm]
      exact hCJ_bound m hW'1 hW'_ω hlogR1 hZU1 hZUF hlogZU hlogZF
    linarith only [hdiff_le]
  have hMF_α : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ α) → |F t| ≤ M_max := fun t ht =>
    (hMF_box t (fun i => ⟨(ht i).1, le_trans (ht i).2 (le_max_right 1 α)⟩)).trans (le_max_left _ _)
  have hMU_β : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ β) → |U t| ≤ M_max := fun t ht =>
    (hMU_box t (fun i => ⟨(ht i).1, le_trans (ht i).2 (le_max_right 1 β)⟩)).trans (le_max_right _ _)
  have hgF_bd_max : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i) → |g_F t| ≤ M_max + ε_u := fun t ht =>
    (hgF_bd t ht).trans (add_le_add (le_max_left _ _) le_rfl)
  have hgU_bd_max : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i) → |g_U t| ≤ M_max + ε_u := fun t ht =>
    (hgU_bd t ht).trans (add_le_add (le_max_right _ _) le_rfl)
  have hsum_r'_tot :
      (∑ r' ∈ decoupledSimplex k W' Z_U, ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) ≤
        (3 : ℝ) ^ k * u_W ^ k := by
    have hsub_pi : decoupledSimplex k W' Z_U ⊆
        Fintype.piFinset (fun _ : Fin k => sqFreeCoprimeIcc W' ⌊Z_U⌋₊) :=
      Finset.filter_subset _ _
    have h1 : (∑ r' ∈ decoupledSimplex k W' Z_U, ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) ≤
        S_1d_U ^ k := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_pi
        (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))).trans_eq ?_
      rw [← Finset.prod_univ_sum (fun _ : Fin k => sqFreeCoprimeIcc W' ⌊Z_U⌋₊)
        (fun _ a => (1 : ℝ) / (a.totient : ℝ))]
      simp [S_1d_U]
    have h2 : S_1d_U ^ k ≤ (3 * u_W) ^ k :=
      pow_le_pow_left₀ hS1dU_nn (hS1dU_le_F.trans hS1dF_le_3uW) k
    rw [mul_pow] at h2
    exact h1.trans h2
  have hcollar_sum :
      (∑ m : Fin (k + 1),
        ∑ r' ∈ decoupledSimplex k W' Z_U,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (2 *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
             (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
      (∑ m : Fin (k + 1),
        ∑ r' ∈ decoupledSimplex k W' Z_U,
          (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
            (2 *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_apx_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
              (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
             (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) ≤
      (δ / 64) * u_W ^ (k + 2) + C_tot2 * u_W ^ (k + 1) := by
    let E_per_r : ℝ :=
      24 * (M_max + 1) * (2 * M_max + 3) * (ε_u + η) * u_W ^ 2 +
        12 * (M_max + 1) * (8 * M_max + 4) * C_tot * u_W
    have hE_nn : 0 ≤ E_per_r := by dsimp [E_per_r]; positivity
    have hper_mr : ∀ (m : Fin (k + 1)) (r' : Fin k → ℕ), r' ∈ decoupledSimplex k W' Z_U →
        (2 *
          (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
         (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) -
        (2 *
          (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_apx_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
          (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
         (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
            y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2) ≤ E_per_r := by
      intro m r' hr'
      rcases (mem_decoupledSimplex (le_trans zero_le_one hZU1)).mp hr' with ⟨hr'_c, hr'_p⟩
      have hr'_pos : ∀ j : Fin k, 1 ≤ r' j := fun j => (hr'_c j).1
      let P' : ℝ := ((∏ j : Fin k, r' j : ℕ) : ℝ)
      have hP'1 : (1 : ℝ) ≤ P' := by
        have h1 : 1 ≤ ∏ j : Fin k, r' j := Finset.one_le_prod (fun j _ => hr'_pos j)
        dsimp [P']
        exact_mod_cast h1
      let A_F := ∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / P'⌋₊, y_apx_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)
      let B_F := ∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / P'⌋₊, y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)
      let A_U := ∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / P'⌋₊, y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)
      let B_U := ∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / P'⌋₊, y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)
      have hfib_crude : ∀ {Z_γ : ℝ} (hZγ_le : Z_γ ≤ Z_F) (hZγ1 : 1 ≤ Z_γ)
          {y : (Fin (k + 1) → ℕ) → ℝ}
          (hy_bd : ∀ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_γ / P'⌋₊, |y (m.insertNth rₘ r')| ≤ M_max + 1),
          |∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_γ / P'⌋₊, y (m.insertNth rₘ r') / (rₘ.totient : ℝ)| ≤
            3 * (M_max + 1) * u_W := by
        intro Z_γ hZγ_le hZγ1 y hy_bd
        have hsub : sqFreeCoprimeIcc W' ⌊Z_γ / P'⌋₊ ⊆ sqFreeCoprimeIcc W' ⌊Z_F⌋₊ :=
          sqFreeCoprimeIcc_mono (Nat.floor_mono
            ((div_le_self (le_trans zero_le_one hZγ1) hP'1).trans hZγ_le))
        calc |∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_γ / P'⌋₊, y (m.insertNth rₘ r') / (rₘ.totient : ℝ)|
            ≤ ∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_γ / P'⌋₊, |y (m.insertNth rₘ r')| / (rₘ.totient : ℝ) := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
              refine Finset.sum_congr rfl (fun rₘ _ => ?_)
              rw [abs_div, Nat.abs_cast]
          _ ≤ ∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_γ / P'⌋₊, (M_max + 1) * ((1 : ℝ) / (rₘ.totient : ℝ)) := by
              refine Finset.sum_le_sum (fun rₘ hrₘ => ?_)
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right (hy_bd rₘ hrₘ) (Nat.cast_nonneg _)
          _ = (M_max + 1) * (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_γ / P'⌋₊, (1 : ℝ) / (rₘ.totient : ℝ)) :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (M_max + 1) * S_1d_F :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
                (by positivity)
          _ ≤ (M_max + 1) * (3 * u_W) :=
              mul_le_mul_of_nonneg_left hS1dF_le_3uW (by positivity)
          _ = 3 * (M_max + 1) * u_W := by ring
      have hcoord_in_box : ∀ {Z_γ γ : ℝ} (hZγ_eq : Real.log Z_γ = γ * Real.log R)
          (hZUF' : Z_U ≤ Z_γ) (hZγ1 : 1 ≤ Z_γ) (rₘ : ℕ), rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_γ / P'⌋₊ →
          ∀ l : Fin (k + 1),
            0 ≤ Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R ∧
            Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) / Real.log R ≤ max 1 γ := by
        intro Z_γ γ hZγ_eq hZUF' hZγ1 rₘ hrₘ l
        rcases mem_sqFreeCoprimeIcc.mp hrₘ with ⟨hrₘ1, hrₘQ, _, _⟩
        have hc1 : 1 ≤ (m.insertNth rₘ r' : Fin (k + 1) → ℕ) l := by
          refine m.succAboveCases ?_ ?_ l
          · rw [Fin.insertNth_apply_same]; exact hrₘ1
          · intro j; rw [Fin.insertNth_apply_succAbove]; exact hr'_pos j
        have hc_le : ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) ≤ Z_γ := by
          refine m.succAboveCases ?_ ?_ l
          · simp only [Fin.insertNth_apply_same]
            have hQ_nn : 0 ≤ Z_γ / P' :=
              div_nonneg (le_trans zero_le_one hZγ1) (le_trans zero_le_one hP'1)
            exact (le_trans (by exact_mod_cast hrₘQ) (Nat.floor_le hQ_nn)).trans
              (div_le_self (le_trans zero_le_one hZγ1) hP'1)
          · intro j
            simp only [Fin.insertNth_apply_succAbove]
            have hj_le : r' j ≤ ∏ i : Fin k, r' i := prod_ge_coord_of_pos hr'_pos j
            exact (le_trans (by exact_mod_cast hj_le) hr'_p).trans hZUF'
        refine ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hc1)) hlogR_pos.le, ?_⟩
        have hlog_le : Real.log ((m.insertNth rₘ r' : Fin (k + 1) → ℕ) l : ℝ) ≤ γ * Real.log R := by
          rw [← hZγ_eq]; exact Real.log_le_log (by exact_mod_cast hc1) hc_le
        exact le_trans ((div_le_iff₀ hlogR_pos).mpr hlog_le) (le_max_right 1 γ)
      have hAU_bd : |A_U| ≤ 3 * (M_max + 1) * u_W :=
        hfib_crude hZUF hZU1 (fun rₘ hrₘ => by
          have hc := hcoord_in_box hlogZU le_rfl hZU1 rₘ hrₘ
          have h1 := hgU_bd_max _ (fun l => (hc l).1)
          dsimp [y_apx_U]; linarith)
      have hBF_bd : |B_F| ≤ 3 * (M_max + 1) * u_W :=
        hfib_crude le_rfl hZF1 (fun rₘ hrₘ => by
          have hc := hcoord_in_box hlogZF hZUF hZF1 rₘ hrₘ
          have h1 : |y_F (m.insertNth rₘ r')| ≤ M_F := hMF_box _ hc
          have h2 : M_F ≤ M_max := le_max_left _ _
          linarith)
      have hBU_bd : |B_U| ≤ 3 * (M_max + 1) * u_W :=
        hfib_crude hZUF hZU1 (fun rₘ hrₘ => by
          have hc := hcoord_in_box hlogZU le_rfl hZU1 rₘ hrₘ
          have h1 : |y_U (m.insertNth rₘ r')| ≤ M_U := hMU_box _ hc
          have h2 : M_U ≤ M_max := le_max_right _ _
          linarith)
      have hdiff_F : |A_F - B_F| ≤
          (2 * M_max + 3) * (ε_u + η) * u_W + (4 * M_max + 2) * C_tot := by
        have h1 := abs_fiber_totient_collar_sub_le hW'1 hW'_ω m hα_pos hα_le2 hlogR1
          hε_pos hε_le1 hη_pos hMmax_pos hMF_α hgF_bd_max hgF_int huW_ge_Ctot1
          hr'_pos (le_trans hr'_p hZUF)
        dsimp [A_F, B_F, y_apx_F, y_F, Z_F, u_W, C_tot, P'] at h1 ⊢
        refine h1.trans ?_
        have hMε : 0 ≤ M_max * ε_u := mul_nonneg hMmax_pos.le hε_pos.le
        have hcoef : 3 * ε_u + (2 * M_max + 1) * η ≤ (2 * M_max + 3) * (ε_u + η) := by
          linarith only [hMε, hη_pos]
        exact add_le_add (mul_le_mul_of_nonneg_right hcoef huW_pos.le) le_rfl
      have hdiff_U : |A_U - B_U| ≤
          (2 * M_max + 3) * (ε_u + η) * u_W + (4 * M_max + 2) * C_tot := by
        have h1 := abs_fiber_totient_collar_sub_le hW'1 hW'_ω m hβ_pos hβ_le2 hlogR1
          hε_pos hε_le1 hη_pos hMmax_pos hMU_β hgU_bd_max hgU_int huW_ge_Ctot1
          hr'_pos hr'_p
        dsimp [A_U, B_U, y_apx_U, y_U, Z_U, u_W, C_tot, P'] at h1 ⊢
        refine h1.trans ?_
        have hMε : 0 ≤ M_max * ε_u := mul_nonneg hMmax_pos.le hε_pos.le
        have hcoef : 3 * ε_u + (2 * M_max + 1) * η ≤ (2 * M_max + 3) * (ε_u + η) := by
          linarith only [hMε, hη_pos]
        exact add_le_add (mul_le_mul_of_nonneg_right hcoef huW_pos.le) le_rfl
      have halg_quad :
          (2 * B_F * B_U - B_U ^ 2) - (2 * A_F * A_U - A_U ^ 2) =
          -(2 * A_U * (A_F - B_F)) - (2 * B_F - A_U - B_U) * (A_U - B_U) := by ring
      have hquad_abs :
          (2 * B_F * B_U - B_U ^ 2) - (2 * A_F * A_U - A_U ^ 2) ≤
            (12 * (M_max + 1) * u_W) * (|A_F - B_F| + |A_U - B_U|) := by
        refine (le_abs_self _).trans ?_
        rw [halg_quad]
        have h2AU : |2 * A_U| ≤ 6 * (M_max + 1) * u_W := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [hAU_bd]
        have h2BF : |2 * B_F - A_U - B_U| ≤ 12 * (M_max + 1) * u_W := by
          have ht1 := abs_sub (2 * B_F - A_U) B_U
          have ht2 := abs_sub (2 * B_F) A_U
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht2
          linarith only [ht1, ht2, hBF_bd, hAU_bd, hBU_bd]
        have hstep1 : |2 * A_U| * |A_F - B_F| + |2 * B_F - A_U - B_U| * |A_U - B_U| ≤
            (12 * (M_max + 1) * u_W) * |A_F - B_F| + (12 * (M_max + 1) * u_W) * |A_U - B_U| := by
          refine add_le_add
            (mul_le_mul_of_nonneg_right (h2AU.trans (by have hMu : 0 ≤ (M_max + 1) * u_W := mul_nonneg (by linarith only [hMmax_pos]) huW_pos.le; linarith only [hMu])) (abs_nonneg _))
            (mul_le_mul_of_nonneg_right h2BF (abs_nonneg _))
        calc |-(2 * A_U * (A_F - B_F)) - (2 * B_F - A_U - B_U) * (A_U - B_U)|
            ≤ |-(2 * A_U * (A_F - B_F))| + |(2 * B_F - A_U - B_U) * (A_U - B_U)| := abs_sub _ _
          _ = |2 * A_U| * |A_F - B_F| + |2 * B_F - A_U - B_U| * |A_U - B_U| := by
              rw [abs_neg, abs_mul (2 * A_U) (A_F - B_F), abs_mul (2 * B_F - A_U - B_U) (A_U - B_U)]
          _ ≤ (12 * (M_max + 1) * u_W) * |A_F - B_F| + (12 * (M_max + 1) * u_W) * |A_U - B_U| := hstep1
          _ = (12 * (M_max + 1) * u_W) * (|A_F - B_F| + |A_U - B_U|) := by ring
      change (2 * B_F * B_U - B_U ^ 2) - (2 * A_F * A_U - A_U ^ 2) ≤ E_per_r
      refine hquad_abs.trans ?_
      have hsum_d : |A_F - B_F| + |A_U - B_U| ≤
          2 * (2 * M_max + 3) * (ε_u + η) * u_W + (8 * M_max + 4) * C_tot := by
        linarith
      calc (12 * (M_max + 1) * u_W) * (|A_F - B_F| + |A_U - B_U|)
          ≤ (12 * (M_max + 1) * u_W) *
              (2 * (2 * M_max + 3) * (ε_u + η) * u_W + (8 * M_max + 4) * C_tot) :=
            mul_le_mul_of_nonneg_left hsum_d (by positivity)
        _ = E_per_r := by dsimp [E_per_r]; ring
    rw [← Finset.sum_sub_distrib]
    calc (∑ m : Fin (k + 1),
          ((∑ r' ∈ decoupledSimplex k W' Z_U,
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (2 *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                 (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
           (∑ r' ∈ decoupledSimplex k W' Z_U,
              (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                (2 *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_apx_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                  (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                 (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                    y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2))))
        ≤ ∑ _m : Fin (k + 1), ((3 : ℝ) ^ k * u_W ^ k) * E_per_r := by
          refine Finset.sum_le_sum (fun m _ => ?_)
          rw [← Finset.sum_sub_distrib]
          calc (∑ r' ∈ decoupledSimplex k W' Z_U, _)
              ≤ ∑ r' ∈ decoupledSimplex k W' Z_U,
                  (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * E_per_r := by
                refine Finset.sum_le_sum (fun r' hr' => ?_)
                rw [← mul_sub]
                exact mul_le_mul_of_nonneg_left (hper_mr m r' hr')
                  (Finset.prod_nonneg (fun _ _ => by positivity))
            _ = (∑ r' ∈ decoupledSimplex k W' Z_U,
                  ∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) * E_per_r :=
                (Finset.sum_mul _ _ _).symm
            _ ≤ ((3 : ℝ) ^ k * u_W ^ k) * E_per_r :=
                mul_le_mul_of_nonneg_right hsum_r'_tot hE_nn
      _ = (((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k) *
            (24 * (M_max + 1) * (2 * M_max + 3)) * (ε_u + η) * u_W ^ (k + 2) +
          C_tot2 * u_W ^ (k + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [E_per_r, C_tot2]
          have hp2 : u_W ^ k * u_W ^ 2 = u_W ^ (k + 2) := by rw [← pow_add]
          have hp1 : u_W ^ k * u_W = u_W ^ (k + 1) := by rw [← pow_succ]
          linear_combination
            (((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k * 24 * (M_max + 1) * (2 * M_max + 3) * (ε_u + η)) * hp2 +
            (((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k * 12 * (M_max + 1) * (8 * M_max + 4) * C_tot) * hp1
      _ ≤ (δ / 64) * u_W ^ (k + 2) + C_tot2 * u_W ^ (k + 1) :=
          add_le_add
            (mul_le_mul_of_nonneg_right hcol_small (pow_nonneg huW_pos.le (k + 2))) le_rfl
  have hlat_CJ_err :
      C_J_sum * (1 + Real.log R) ^ (k + 1) ≤ (δ / 32) * u_W ^ (k + 2) := by
    have h1log : 1 + Real.log R ≤ (2 / c_W) * u_W := by
      have h1 : 1 + Real.log R ≤ 2 * Real.log R := by linarith only [hlogR1]
      have h2 : c_W * Real.log R ≤ u_W :=
        mul_le_mul_of_nonneg_right hcW_le_W' hlogR_pos.le
      have h3 : Real.log R ≤ u_W / c_W := (le_div_iff₀ hc_W_pos).mpr (by linarith only [h2])
      calc 1 + Real.log R ≤ 2 * Real.log R := h1
        _ ≤ 2 * (u_W / c_W) := mul_le_mul_of_nonneg_left h3 (by norm_num)
        _ = (2 / c_W) * u_W := by ring
    have hpow : (1 + Real.log R) ^ (k + 1) ≤ (2 / c_W) ^ (k + 1) * u_W ^ (k + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by linarith only [hlogR1]) h1log (k + 1)
    have huW_CJ : 32 * C_J_sum * (2 / c_W) ^ (k + 1) ≤ δ * u_W := by
      have hK : (32 * C_J_sum * (2 / c_W) ^ (k + 1)) / (δ * c_W) ≤ K_logR_min :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hmul := (div_le_iff₀ (mul_pos hδ_pos hc_W_pos)).mp hK
      have hmul2 : δ * (c_W * K_logR_min) ≤ δ * u_W :=
        mul_le_mul_of_nonneg_left huW_ge hδ_pos.le
      have hring : K_logR_min * (δ * c_W) = δ * (c_W * K_logR_min) := by ring
      linarith only [hmul, hmul2, hring]
    have huW_CJ' : C_J_sum * (2 / c_W) ^ (k + 1) ≤ (δ / 32) * u_W := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      linarith only [huW_CJ]
    calc C_J_sum * (1 + Real.log R) ^ (k + 1)
        ≤ C_J_sum * ((2 / c_W) ^ (k + 1) * u_W ^ (k + 1)) :=
          mul_le_mul_of_nonneg_left hpow hCJ_sum_pos.le
      _ = (C_J_sum * (2 / c_W) ^ (k + 1)) * u_W ^ (k + 1) := by ring
      _ ≤ ((δ / 32) * u_W) * u_W ^ (k + 1) :=
          mul_le_mul_of_nonneg_right huW_CJ' (pow_nonneg huW_pos.le (k + 1))
      _ = (δ / 32) * u_W ^ (k + 2) := by rw [mul_assoc, ← pow_succ']
  have hlat_Ctot2_err :
      C_tot2 * u_W ^ (k + 1) ≤ (δ / 64) * u_W ^ (k + 2) := by
    have hK : (64 * C_tot2) / (δ * c_W) ≤ K_logR_min :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
    have hmul := (div_le_iff₀ (mul_pos hδ_pos hc_W_pos)).mp hK
    have hmul2 : δ * (c_W * K_logR_min) ≤ δ * u_W :=
      mul_le_mul_of_nonneg_left huW_ge hδ_pos.le
    have hring : K_logR_min * (δ * c_W) = δ * (c_W * K_logR_min) := by ring
    have huW_Ct : C_tot2 ≤ (δ / 64) * u_W := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num)]
      linarith only [hmul, hmul2, hring]
    calc C_tot2 * u_W ^ (k + 1)
        ≤ ((δ / 64) * u_W) * u_W ^ (k + 1) :=
          mul_le_mul_of_nonneg_right huW_Ct (pow_nonneg huW_pos.le (k + 1))
      _ = (δ / 64) * u_W ^ (k + 2) := by rw [mul_assoc, ← pow_succ']
  have hw₀_S2_err :
      ((k + 1 : ℕ) : ℝ) *
        (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
            (w₀ : ℝ)) * (M_F' ^ 2 + (M_F' + M_U') ^ 2) * S_1d_F ^ (k + 2)) ≤
      (δ / 8) * u_W ^ (k + 2) := by
    have hpow : S_1d_F ^ (k + 2) ≤ (3 : ℝ) ^ (k + 2) * u_W ^ (k + 2) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hS1dF_nn hS1dF_le_3uW (k + 2)
    calc ((k + 1 : ℕ) : ℝ) *
          (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
              (w₀ : ℝ)) * (M_F' ^ 2 + (M_F' + M_U') ^ 2) * S_1d_F ^ (k + 2))
        ≤ ((k + 1 : ℕ) : ℝ) *
            (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                (w₀ : ℝ)) * (M_F' ^ 2 + (M_F' + M_U') ^ 2) * ((3 : ℝ) ^ (k + 2) * u_W ^ (k + 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hpow (by positivity)) (Nat.cast_nonneg _)
      _ = (C₂ / (w₀ : ℝ)) * u_W ^ (k + 2) := by dsimp [C₂]; push_cast; ring
      _ ≤ (δ / 8) * u_W ^ (k + 2) :=
          mul_le_mul_of_nonneg_right hC₂_w₀ (pow_nonneg huW_pos.le _)
  have hbv_S2_err :
      ((k + 1 : ℕ) : ℝ) * (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) ≤
      ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * u_W ^ (k + 2)) := by
    have hC_bv_le_L : C_bv_L ≤ L := by
      have htC : C_bv_L ≤ t_L :=
        le_trans (by linarith only [hW₀_pos] : C_bv_L ≤ (W₀ : ℝ) + C_bv_L + 4)
          (le_trans (le_max_left _ _)
            (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans htL_min_le))
      have ht_le_L : t_L ≤ L := by
        rw [← htL4]; exact self_le_pow_four_two (le_trans (by norm_num : (1 : ℝ) ≤ 4) ht_ge4)
      exact le_trans htC ht_le_L
    have hL_pow_ge : L ≤ L ^ (k + 6) := le_self_pow₀ hL_ge1 (by omega)
    have hdiv_L : (X : ℝ) / L ^ (k + 6) ≤ (X : ℝ) / L :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg X) hL_pos hL_pow_ge
    have hmul_L :
        ((k + 1 : ℝ) * M_bv * (3 : ℝ) ^ (2 * k + 4)) / L ≤
        (δ / 16) / (W₀.totient : ℝ) := by
      rw [div_le_div_iff₀ hL_pos hW₀_tot_pos]
      have hmul' := (div_le_iff₀ hδ_pos).mp hC_bv_le_L
      change 16 * (W₀.totient : ℝ) * ((k + 1 : ℝ) * M_bv * (3 : ℝ) ^ (2 * k + 4)) ≤ L * δ at hmul'
      linarith only [hmul']
    have huW_pow1 : (1 : ℝ) ≤ u_W ^ (k + 2) := one_le_pow₀ huW_ge1
    calc ((k + 1 : ℕ) : ℝ) * (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6)))
        ≤ ((k + 1 : ℕ) : ℝ) * (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiv_L (by positivity))
            (Nat.cast_nonneg _)
      _ = (X : ℝ) * (((k + 1 : ℝ) * M_bv * (3 : ℝ) ^ (2 * k + 4)) / L) := by
          push_cast; ring
      _ ≤ (X : ℝ) * ((δ / 16) / (W₀.totient : ℝ)) :=
          mul_le_mul_of_nonneg_left hmul_L (Nat.cast_nonneg X)
      _ = ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * 1) := by ring
      _ ≤ ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * u_W ^ (k + 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left huW_pow1 (by positivity))
            (div_nonneg (Nat.cast_nonneg X) hW₀_tot_pos.le)
  have hS2_mid :
      ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - δ / 4)) ≤ S2_sum := by
    have hsum_m :=
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (k + 1))))
        (fun m _ => hper_m_lower m)
    have hsum_lhs :
        (∑ m : Fin (k + 1),
          (((X : ℝ) / (W₀.totient : ℝ)) *
            ((∑ r' ∈ decoupledSimplex k W' Z_U,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (2 *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_apx_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                   (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
              (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                  (w₀ : ℝ)) * (M_F' ^ 2 + (M_F' + M_U') ^ 2) * S_1d_F ^ (k + 2))) -
          (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))))) =
        ((X : ℝ) / (W₀.totient : ℝ)) *
          ((∑ m : Fin (k + 1),
              ∑ r' ∈ decoupledSimplex k W' Z_U,
                (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
                  (2 *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_apx_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                    (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
                   (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                      y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
            ((k + 1 : ℕ) : ℝ) *
              (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                  (w₀ : ℝ)) * (M_F' ^ 2 + (M_F' + M_U') ^ 2) * S_1d_F ^ (k + 2))) -
        ((k + 1 : ℕ) : ℝ) *
          (M_bv * (3 : ℝ) ^ (2 * k + 4) * ((X : ℝ) / L ^ (k + 6))) := by
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hsum_lhs] at hsum_m
    have hXφ_nn : 0 ≤ (X : ℝ) / (W₀.totient : ℝ) := div_nonneg (Nat.cast_nonneg X) hW₀_tot_pos.le
    have hinner :
        u_W ^ (k + 2) * (J_val - (3 / 16 : ℝ) * δ) ≤
        (∑ m : Fin (k + 1),
          ∑ r' ∈ decoupledSimplex k W' Z_U,
            (∏ j : Fin k, (1 : ℝ) / ((r' j).totient : ℝ)) *
              (2 *
                (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_F / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  y_apx_F (m.insertNth rₘ r') / (rₘ.totient : ℝ)) *
                (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) -
               (∑ rₘ ∈ sqFreeCoprimeIcc W' ⌊Z_U / ((∏ j : Fin k, r' j : ℕ) : ℝ)⌋₊,
                  y_apx_U (m.insertNth rₘ r') / (rₘ.totient : ℝ)) ^ 2)) -
          ((k + 1 : ℕ) : ℝ) *
            (((((2 ^ (k + 5) * (k * k + k) : ℕ) : ℝ) + (2 * (k : ℝ) ^ 2 + 4 * (k : ℝ))) /
                (w₀ : ℝ)) * (M_F' ^ 2 + (M_F' + M_U') ^ 2) * S_1d_F ^ (k + 2)) := by
      have hJ_split :
          u_W ^ (k + 2) * (J_val - (3 / 16 : ℝ) * δ) =
          u_W ^ (k + 2) * J_val - (δ / 8) * u_W ^ (k + 2) -
            (δ / 32) * u_W ^ (k + 2) - (δ / 64) * u_W ^ (k + 2) -
            (δ / 64) * u_W ^ (k + 2) := by ring
      linarith only [hJ_split, hlat_poly, hcollar_sum, hw₀_S2_err, hlat_CJ_err, hlat_Ctot2_err]
    have hmul_in := mul_le_mul_of_nonneg_left hinner hXφ_nn
    calc ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - δ / 4))
        = ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - (3 / 16 : ℝ) * δ)) -
            ((X : ℝ) / (W₀.totient : ℝ)) * ((δ / 16) * u_W ^ (k + 2)) := by ring
      _ ≤ S2_sum := (sub_le_sub hmul_in hbv_S2_err).trans hsum_m
  have hS2_bound :
      (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
        ((4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ) * Real.log R) ≤ S2_sum := by
    have hfactor_W :
        ((X : ℝ) / (W₀.totient : ℝ)) * (u_W ^ (k + 2) * (J_val - δ / 4)) =
        (((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1)) *
          ((((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) *
            (J_val - δ / 4) * Real.log R) := by
      dsimp [u_W]; rw [pow_succ']; field_simp [hW₀_pos.ne', hW₀_tot_pos.ne']
    have hJ_quarter_pos : 0 < J_val - δ / 4 := by
      have hmI_pos : 0 < (m_target : ℝ) * I_val := mul_pos hm_pos hI_pos
      change J_val = 4 * (m_target : ℝ) * I_val + δ at hJ_eq_δ
      linarith only [hmI_pos, hδ_pos, hJ_eq_δ]
    have hw_J :
        4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ ≤
        (((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) * (J_val - δ / 4) := by
      have h1 : (1 - 1 / (w₀ : ℝ)) * (J_val - δ / 4) ≤
          (((W₀ : ℝ) / (W₀.totient : ℝ)) * ((W'.totient : ℝ) / (W' : ℝ))) * (J_val - δ / 4) :=
        mul_le_mul_of_nonneg_right hw₀_ratio_le hJ_quarter_pos.le
      have h2 : 4 * (m_target : ℝ) * I_val + (5 / 8 : ℝ) * δ ≤
          (1 - 1 / (w₀ : ℝ)) * (J_val - δ / 4) := by
        have hpos_div : 0 ≤ δ / (4 * (w₀ : ℝ)) :=
          div_nonneg hδ_pos.le (mul_nonneg (by norm_num) (Nat.cast_nonneg w₀))
        have hexp : (1 - 1 / (w₀ : ℝ)) * (J_val - δ / 4) =
            J_val - δ / 4 - J_val / (w₀ : ℝ) + δ / (4 * (w₀ : ℝ)) := by ring
        rw [hexp]
        change J_val = 4 * (m_target : ℝ) * I_val + δ at hJ_eq_δ
        linarith only [hpos_div, hJ_eq_δ, hJ_w₀]
      exact h2.trans h1
    refine le_trans ?_ hS2_mid
    rw [hfactor_W]
    refine mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hw_J hlogR_pos.le)
      (mul_nonneg (div_nonneg (Nat.cast_nonneg X) hW₀_pos.le) (pow_nonneg huW_pos.le _))
  refine ⟨hlogR1, huW_ge1, hS2_bound, ?_⟩
  intro S1_val hS1_nn hS1_bound
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    have hexp2 : (3 : ℝ) ≤ Real.exp 2 := by
      have h1 := Real.add_one_le_exp (2 : ℝ)
      linarith only [h1]
    have := Real.log_le_log (by norm_num) hexp2
    rwa [Real.log_exp] at this
  have hlog3X_le : Real.log ((3 * X : ℕ) : ℝ) ≤ L + 2 := by
    rw [Nat.cast_mul, Nat.cast_ofNat,
      Real.log_mul (by norm_num) (by exact_mod_cast (by omega : X ≠ 0))]
    change Real.log 3 + L ≤ L + 2
    linarith only [hlog3_le2]
  have ht_dom : (256 * (C_neg1 + C_neg2 + 1)) / (3 * δ) ≤ t_L :=
    le_trans (le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_right _ _))
      (le_trans (le_max_right _ _) (le_max_right _ _) |>.trans htL_min_le)
  have hP_pos : 0 < ((X : ℝ) / (W₀ : ℝ)) * u_W ^ (k + 1) :=
    mul_pos (div_pos (by exact_mod_cast hX1) hW₀_pos) (pow_pos huW_pos _)
  exact twoArray_strict_sieve_dominance hm hI_pos hδ_pos hL_ge1 ht_ge4 htL4 hlogL_le
    hlog3X_le hlogR_eq ht_dom hP_pos hS1_nn hS1_bound hS2_bound

/-- **Master Unconditional Three-Array Probed Sieve Theorem (`DHL (k + 1) (m_target + 1)`)**:
Whenever polynomial divisor profiles `F, U` on `(α Δ_{k+1}, β Δ_{k+1})` (`0 < β ≤ α`, `α + β ≤ 2`)
and a smooth truncation probe packet `pkt : ProbePacket` with `2 * α + 2 * C_V ≤ 15 / 4` satisfy
`0 < probedThreeArrayEnergy (k + 1) α β pkt F U` and the strict Rayleigh inequality
`4 * m_target < totalTwoArrayMarginalEnergy α β F U / probedThreeArrayEnergy (k + 1) α β pkt F U`,
every admissible `(k + 1)`-tuple captures at least `m_target + 1` primes infinitely often. -/
theorem unconditional_dhl_of_probed_coordPoly_rayleigh {k m_target : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ m_target)
    {α β C_V : ℝ} (hβ_pos : 0 < β) (hβα : β ≤ α) (hαβ2 : α + β ≤ 2)
    (hCV_nn : 0 ≤ C_V) (hbudget : 2 * α + 2 * C_V ≤ 15 / 4)
    (pkt : ProbePacket)
    (hL_cut : ∀ a : Fin pkt.numL, (pkt.probeL a).cutoff ≤ C_V)
    (hH_cut : ∀ b₁ b₂ : Fin pkt.numH, (pkt.probeH b₁).cutoff + (pkt.probeH b₂).cutoff ≤ C_V)
    {F U : (Fin (k + 1) → ℝ) → ℝ}
    (hF : IsCoordPolynomial (k + 1) F) (hU : IsCoordPolynomial (k + 1) U)
    (hI_pos : 0 < probedThreeArrayEnergy (k + 1) α β pkt F U)
    (hRayleigh : 4 * (m_target : ℝ) <
      totalTwoArrayMarginalEnergy α β F U /
        probedThreeArrayEnergy (k + 1) α β pkt F U) :
    DHL (k + 1) (m_target + 1) := by
  classical
  intro H hH_card hadm
  rw [Filter.frequently_atTop]
  have hex_enum : ∃ h_v : Fin (k + 1) → ℕ,
      Function.Injective h_v ∧ (∀ i, h_v i ∈ H) ∧
      ∀ x ∈ H, ∃ i, h_v i = x := by
    let eH : Fin (k + 1) ≃ {x // x ∈ H} :=
      (Fintype.equivFinOfCardEq (by simp [hH_card])).symm
    refine ⟨fun i => (eH i).1, ?_, fun i => (eH i).2, fun x hx => ⟨eH.symm ⟨x, hx⟩, by simp⟩⟩
    intro i₁ i₂ heq
    exact eH.injective (Subtype.ext heq)
  rcases hex_enum with ⟨h_v, hinj, hh_mem, hh_surj⟩
  have hm_pos : (0 : ℝ) < (m_target : ℝ) := by exact_mod_cast hm
  have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hβα
  let I_val := probedThreeArrayEnergy (k + 1) α β pkt F U
  let J_val := totalTwoArrayMarginalEnergy α β F U
  have hJ_gt : 4 * (m_target : ℝ) * I_val < J_val := (lt_div_iff₀ hI_pos).mp hRayleigh
  let δ := J_val - 4 * (m_target : ℝ) * I_val
  have hδ_pos : 0 < δ := sub_pos.mpr hJ_gt
  have hJ_eq_δ : J_val = 4 * (m_target : ℝ) * I_val + δ := by dsimp [δ]; ring
  obtain ⟨M_F, hMF_pos, hMF_box⟩ := hF.exists_sup_bound_on_box (le_max_left (1 : ℝ) α)
  obtain ⟨M_U, hMU_pos, hMU_box⟩ := hU.exists_sup_bound_on_box (le_max_left (1 : ℝ) β)
  have hMF_α : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ α) → |F t| ≤ M_F := fun t ht =>
    hMF_box t (fun i => ⟨(ht i).1, le_trans (ht i).2 (le_max_right 1 α)⟩)
  have hMU_β : ∀ t : Fin (k + 1) → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ β) → |U t| ≤ M_U := fun t ht =>
    hMU_box t (fun i => ⟨(ht i).1, le_trans (ht i).2 (le_max_right 1 β)⟩)
  rcases abs_probedThreeArrayBilinear_sub_energy_le hβ_pos hβα pkt hF hU
      hMF_pos hMU_pos hMF_α hMU_β with
    ⟨C_cont, hCcont_pos, hI_pert⟩
  let C_col2 : ℝ :=
    (((k + 1 : ℕ) : ℝ) * (3 : ℝ) ^ k) * (24 * (max M_F M_U + 1) * (2 * max M_F M_U + 3))
  have hCcol2_pos : 0 < C_col2 := by
    have : 0 < max M_F M_U := lt_of_lt_of_le hMF_pos (le_max_left _ _)
    dsimp [C_col2]; positivity
  let ε_col : ℝ :=
    min (1 / 2)
      (min (β / 2)
        (min (δ / (128 * (m_target : ℝ) * C_cont))
          (δ / (128 * C_col2))))
  have hε_col_pos : 0 < ε_col :=
    lt_min (by norm_num) (lt_min (half_pos hβ_pos) (lt_min (by positivity) (by positivity)))
  have hε_col_le1 : ε_col ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hε_col_lt_β : ε_col < β :=
    lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (half_lt_self hβ_pos)
  have hε_col_lt_α : ε_col < α := lt_of_lt_of_le hε_col_lt_β hβα
  obtain ⟨N_F, atomF, wF, hcutF, hbdF, htopF, hintF⟩ :=
    exists_smoothAtomSum_approx_coordPoly hα_pos hF hMF_pos.le hMF_α
      hε_col_pos hε_col_pos hε_col_lt_α
  obtain ⟨N_U, atomU, wU, hcutU, hbdU, htopU, hintU⟩ :=
    exists_smoothAtomSum_approx_coordPoly hβ_pos hU hMU_pos.le hMU_β
      hε_col_pos hε_col_pos hε_col_lt_β
  let g_F : (Fin (k + 1) → ℝ) → ℝ := fun t => ∑ a : Fin N_F, wF a * (atomF a).eval t
  let g_U : (Fin (k + 1) → ℝ) → ℝ := fun t => ∑ b : Fin N_U, wU b * (atomU b).eval t
  have hI_approx :
      |probedThreeArrayBilinear (k + 1) pkt
          (fun x => ∑ a : Fin N_F, wF a * (atomF a).evalOrth x)
          (fun y => ∑ b : Fin N_U, wU b * (atomU b).evalOrth y) - I_val| ≤
        δ / (64 * (m_target : ℝ)) := by
    have h1 := hI_pert hε_col_pos hε_col_le1 hε_col_pos hε_col_lt_β
      hcutF hbdF htopF hintF hcutU hbdU htopU hintU
    have hle : ε_col ≤ δ / (128 * (m_target : ℝ) * C_cont) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hmul : C_cont * (ε_col + ε_col) ≤ δ / (64 * (m_target : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hle hCcont_pos.le
      have hne : C_cont ≠ 0 := hCcont_pos.ne'
      have hm_ne : (m_target : ℝ) ≠ 0 := hm_pos.ne'
      have hcalc : C_cont * (δ / (128 * (m_target : ℝ) * C_cont)) =
          δ / (128 * (m_target : ℝ)) := by
        field_simp [hne, hm_ne]
      rw [hcalc] at hm
      have hdist : C_cont * (ε_col + ε_col) = 2 * (C_cont * ε_col) := by ring
      have hdiv2 : 2 * (δ / (128 * (m_target : ℝ))) = δ / (64 * (m_target : ℝ)) := by ring
      linarith
    exact h1.trans hmul
  have hcol_small : C_col2 * (ε_col + ε_col) ≤ δ / 64 := by
    have hle : ε_col ≤ δ / (128 * C_col2) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hm := mul_le_mul_of_nonneg_left hle hCcol2_pos.le
    have hcalc : C_col2 * (δ / (128 * C_col2)) = δ / 128 := by
      field_simp [hCcol2_pos.ne']
    rw [hcalc] at hm
    have hdist : C_col2 * (ε_col + ε_col) = 2 * (C_col2 * ε_col) := by ring
    linarith
  obtain ⟨w₀_S2, _, _, hS2_unif⟩ :=
    probed_twoArray_S2_uniform_thresholds hk hm hβ_pos hβα hαβ2 hF hU
      hMF_pos hMU_pos hMF_box hMU_box hε_col_pos hε_col_le1 hε_col_pos
      hbdF hintF hbdU hintU hinj hI_pos hδ_pos hJ_eq_δ hcol_small
  obtain ⟨w₀_S1, J_S1, _, _, _, hS1_unif⟩ :=
    probedSieve_atoms_S1_uniform_thresholds hm hβ_pos hβα hCV_nn hbudget pkt hL_cut hH_cut
      atomF wF atomU wU hcutF hcutU hinj hδ_pos hI_approx
  let w₀ : ℕ := max w₀_S1 w₀_S2
  let W₀ := wheelModulus w₀
  obtain ⟨v₀, _, hv₀_H⟩ := exists_wheel_translate_coprime hadm (squarefree_wheelModulus w₀)
  have hv₀ : ∀ i : Fin (k + 1), Nat.Coprime (v₀ + h_v i) W₀ :=
    fun i => hv₀_H (h_v i) (hh_mem i)
  obtain ⟨B_Q, X₀_bv, hX₀_bv32, hBV⟩ :=
    unconditional_divisor_weighted_thetaAP_bv w₀ (3 * k + 10) (2 * k)
  obtain ⟨t_L_S2_min, htL2_ge4, hS2_X⟩ := hS2_unif (le_max_right _ _) hv₀ B_Q
  obtain ⟨t_L_S1_min, t_X_S1_min, htL1_ge4, htX1_ge4, hS1_X⟩ :=
    hS1_unif (le_max_left _ _) B_Q
  intro N₀
  let h_max : ℕ := 1 + ∑ i : Fin (k + 1), h_v i
  have hh_lt_max : ∀ i : Fin (k + 1), h_v i < h_max := fun i =>
    Nat.lt_one_add_iff.mpr (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let L_need : ℝ := max (t_L_S1_min ^ 4) (t_L_S2_min ^ 4)
  let X_cand : ℕ :=
    max (max N₀ X₀_bv)
      (max h_max
        (max (Nat.ceil (Real.exp L_need) + 1)
          (Nat.ceil (t_X_S1_min ^ 32) + 1)))
  have hX_N₀ : N₀ ≤ X_cand := le_trans (le_max_left _ _) (le_max_left _ _)
  have hX_bv : X₀_bv ≤ X_cand := le_trans (le_max_right _ _) (le_max_left _ _)
  have hX32 : 32 ≤ X_cand := le_trans hX₀_bv32 hX_bv
  have hh_le_X : ∀ i : Fin (k + 1), h_v i ≤ X_cand := fun i =>
    le_trans (hh_lt_max i).le (le_trans (le_max_left _ _) (le_max_right _ _))
  have hL_ge_need : L_need ≤ Real.log (X_cand : ℝ) := by
    have h1 : Nat.ceil (Real.exp L_need) ≤ X_cand :=
      le_trans (Nat.le_succ _)
        (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 : Real.exp L_need ≤ (X_cand : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 := Real.log_le_log (Real.exp_pos L_need) h2
    rwa [Real.log_exp] at h3
  have htX32_ge : t_X_S1_min ≤ thirtySecondRoot (X_cand : ℝ) := by
    have h1 : Nat.ceil (t_X_S1_min ^ 32) ≤ X_cand :=
      le_trans (Nat.le_succ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
    have h2 : t_X_S1_min ^ 32 ≤ (X_cand : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
    have h3 : thirtySecondRoot (t_X_S1_min ^ 32) ≤ thirtySecondRoot (X_cand : ℝ) :=
      thirtySecondRoot_mono h2
    rwa [thirtySecondRoot_pow_thirty_two_self (by linarith [htX1_ge4])] at h3
  have htX4_ge : 4 ≤ fourthRoot (X_cand : ℝ) := by
    have ht8 : (thirtySecondRoot (X_cand : ℝ)) ^ 8 = fourthRoot (X_cand : ℝ) := by
      have h32 := thirtySecondRoot_pow_thirty_two (Nat.cast_nonneg X_cand)
      have hpow4 : ((thirtySecondRoot (X_cand : ℝ)) ^ 8) ^ 4 = (X_cand : ℝ) := by
        calc ((thirtySecondRoot (X_cand : ℝ)) ^ 8) ^ 4
            = (thirtySecondRoot (X_cand : ℝ)) ^ 32 := by ring
          _ = (X_cand : ℝ) := h32
      have hc := congrArg fourthRoot hpow4
      rw [fourthRoot_pow_four_self_two (pow_nonneg (thirtySecondRoot_nonneg _) 8)] at hc
      exact hc
    rw [← ht8]
    have h4_le : (4 : ℝ) ≤ thirtySecondRoot (X_cand : ℝ) := le_trans htX1_ge4 htX32_ge
    calc (4 : ℝ) ≤ (4 : ℝ) ^ 8 := by norm_num
      _ ≤ (thirtySecondRoot (X_cand : ℝ)) ^ 8 := pow_le_pow_left₀ (by norm_num) h4_le 8
  obtain ⟨p_bad, hp_bad, hgt_pbad, hBV_X⟩ := hBV hX_bv
  let W' := W₀ * p_bad
  let L := Real.log (X_cand : ℝ)
  let R := fourthRoot (X_cand : ℝ) / L ^ (B_Q + 1)
  let N_univ : ℕ := Nat.ceil (Real.exp ((J_S1 : ℝ) * Real.log R)) + 1
  have hN_univ : Real.exp ((J_S1 : ℝ) * Real.log R) ≤ (N_univ : ℝ) := by
    have h1 : Nat.ceil (Real.exp ((J_S1 : ℝ) * Real.log R)) ≤ N_univ := Nat.le_succ _
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hS1_val := hS1_X (v₀ := v₀) (N_univ := N_univ) hX32
    (le_trans (le_max_left _ _) hL_ge_need) htX32_ge hp_bad hgt_pbad hN_univ
  rcases hS2_X hX32 hh_le_X (le_trans (le_max_right _ _) hL_ge_need) htX4_ge
      hp_bad hgt_pbad hBV_X with ⟨_, _, _, hdom⟩
  let Z_F := Real.exp (α * Real.log R)
  let Z_U := Real.exp (β * Real.log R)
  let y_apx_F : (Fin (k + 1) → ℕ) → ℝ :=
    fun u => g_F (fun i => Real.log (u i : ℝ) / Real.log R)
  let y_apx_U : (Fin (k + 1) → ℕ) → ℝ :=
    fun u => g_U (fun i => Real.log (u i : ℝ) / Real.log R)
  have hS1_nn :
      0 ≤ ∑ m ∈ (Finset.Ioc X_cand (2 * X_cand)).filter (fun m => m ≡ v₀ [MOD W₀]),
        probedMajorantWeight
          (sieveFactor W' Z_F y_apx_F h_v)
          (sieveFactor W' Z_U y_apx_U h_v)
          (pkt.evalDiscrete W' N_univ (Real.log R) h_v) m :=
    Finset.sum_nonneg (fun m _ => probedMajorantWeight_nonneg _ _ _ m)
  have hstrict := hdom hS1_nn hS1_val
  obtain ⟨n, hnIoc, hcard_fin⟩ :=
    exists_multiPrime_translate_of_probed_sieve_gt (by omega : 1 ≤ X_cand) hh_le_X hstrict
  refine ⟨n, le_trans hX_N₀ (Finset.mem_Ioc.mp hnIoc).1.le, ?_⟩
  have himg_eq :
      (Finset.univ.filter (fun i : Fin (k + 1) => Nat.Prime (n + h_v i))).image h_v =
      H.filter (fun h => Nat.Prime (n + h)) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hpr, rfl⟩; exact ⟨hh_mem i, hpr⟩
    · rintro ⟨hxH, hpr⟩; obtain ⟨i, rfl⟩ := hh_surj x hxH; exact ⟨i, hpr, rfl⟩
  rw [← himg_eq, Finset.card_image_of_injective _ hinj]
  exact hcard_fin

/-- **Canonical Symmetric Probed Sieve Theorem (`4 ≤ k + 1`)**:
Specializes `unconditional_dhl_of_probed_coordPoly_rayleigh` to coordinate-symmetric polynomial
profiles `(F, U)` (`IsPermSymmetric (k + 1)`), reducing both `totalTwoArrayMarginalEnergy`
and `probedThreeArrayEnergy` to their low-dimensional canonical evaluations on sites `0, 1, 2, 3`. -/
theorem unconditional_dhl_of_canonical_probed_coordPoly_rayleigh {k m_target : ℕ}
    (hk3 : 3 ≤ k) (hm : 1 ≤ m_target)
    {α β C_V : ℝ} (hβ_pos : 0 < β) (hβα : β ≤ α) (hαβ2 : α + β ≤ 2)
    (hCV_nn : 0 ≤ C_V) (hbudget : 2 * α + 2 * C_V ≤ 15 / 4)
    (pkt : ProbePacket)
    (hL_cut : ∀ a : Fin pkt.numL, (pkt.probeL a).cutoff ≤ C_V)
    (hH_cut : ∀ b₁ b₂ : Fin pkt.numH, (pkt.probeH b₁).cutoff + (pkt.probeH b₂).cutoff ≤ C_V)
    {F U : (Fin (k + 1) → ℝ) → ℝ}
    (hF : IsCoordPolynomial (k + 1) F) (hU : IsCoordPolynomial (k + 1) U)
    (hF_sym : IsPermSymmetric (k + 1) F) (hU_sym : IsPermSymmetric (k + 1) U)
    (hI_pos : 0 < canonicalProbedThreeArrayEnergy (k + 1) α β pkt F U)
    (hRayleigh : 4 * (m_target : ℝ) <
      (((k + 1 : ℕ) : ℝ) * twoArrayMarginalEnergy α β 0 F U) /
        canonicalProbedThreeArrayEnergy (k + 1) α β pkt F U) :
    DHL (k + 1) (m_target + 1) := by
  have hα_pos : 0 < α := lt_of_lt_of_le hβ_pos hβα
  have hI_eq :=
    probedThreeArrayEnergy_eq_canonical (by omega : 4 ≤ k + 1) hα_pos hβ_pos pkt hF hU hF_sym hU_sym
  have hJ_eq := totalTwoArrayMarginalEnergy_eq_mul_zero α β hF_sym hU_sym
  refine unconditional_dhl_of_probed_coordPoly_rayleigh (by omega) hm hβ_pos hβα hαβ2
    hCV_nn hbudget pkt hL_cut hH_cut hF hU ?_ ?_
  · rwa [hI_eq]
  · rwa [hJ_eq, hI_eq]

end TruthMines.UnconditionalPrimeGaps
