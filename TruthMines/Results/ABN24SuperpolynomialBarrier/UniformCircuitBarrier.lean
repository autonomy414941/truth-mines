module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.Statement
import TruthMines.Results.ABN24SuperpolynomialBarrier.BulkBellDistribution
import TruthMines.Results.ABN24SuperpolynomialBarrier.FrustrationFreeGroundState
import TruthMines.Results.ABN24SuperpolynomialBarrier.RotatedBellEnergy
import TruthMines.Results.ABN24SuperpolynomialBarrier.AdversarialTraceSeparation

/-!
# Uniform GHZ fan-out family for the ABN24 energy-density barrier

Assembles the uniform block-height schedule `k(D)` and cut-radius schedule `B(D) = ⌊(k(D) - 3) / 4⌋`
for arbitrary inverse-polynomial injectivity parameters `0 < δ(D) ≤ C₀ · D^{-κ}` (`κ > 1 / 2`) and
arbitrary vanishing adversarial noise schedules `ε(D) → 0`, completing the proof of
`Claim.abn24_superpolynomial_soundness_barrier`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ABN24SuperpolynomialBarrier

noncomputable section

private lemma exists_nat_rpow_neg_le {β η : ℝ} (hβ : 0 < β) (hη : 0 < η) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D → (D : ℝ) ^ (-β) ≤ η := by
  refine ⟨max 1 (Nat.ceil ((η⁻¹) ^ (1 / β))), le_max_left _ _, ?_⟩
  intro D hD
  have hD1 : 1 ≤ D := le_trans (le_max_left _ _) hD
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have hceil : (η⁻¹) ^ (1 / β) ≤ (D : ℝ) := by
    have hN : Nat.ceil ((η⁻¹) ^ (1 / β)) ≤ D := le_trans (le_max_right _ _) hD
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hpow : η⁻¹ ≤ (D : ℝ) ^ β := by
    have hnn : 0 ≤ (η⁻¹) ^ (1 / β) := Real.rpow_nonneg (inv_nonneg.mpr hη.le) _
    have hp := Real.rpow_le_rpow hnn hceil hβ.le
    have hmul : (1 / β) * β = 1 := one_div_mul_cancel hβ.ne'
    rwa [← Real.rpow_mul (inv_nonneg.mpr hη.le), hmul, Real.rpow_one] at hp
  have hprod : (D : ℝ) ^ β * (D : ℝ) ^ (-β) = 1 := by
    rw [← Real.rpow_add hD_pos, add_neg_cancel, Real.rpow_zero]
  have hneg_pos : 0 < (D : ℝ) ^ (-β) := Real.rpow_pos_of_pos hD_pos _
  calc (D : ℝ) ^ (-β)
      = η * (η⁻¹ * (D : ℝ) ^ (-β)) := by field_simp [hη.ne']
    _ ≤ η * ((D : ℝ) ^ β * (D : ℝ) ^ (-β)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow hneg_pos.le) hη.le
    _ = η := by rw [hprod, mul_one]

private lemma exists_nat_eight_ninths_pow_lt {c₁ c : ℝ} (hc₁ : 0 < c₁) (hc : 0 < c) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ D : ℕ, N ≤ D → (8 / 9 : ℝ) ^ D < c₁ * (D : ℝ) ^ (-c) := by
  set γ : ℝ := Real.log (9 / 8)
  have hγ : 0 < γ := Real.log_pos (by norm_num)
  set m : ℕ := Nat.ceil c + 2
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hcm : c + 1 ≤ (m : ℝ) := by
    have h1 : c ≤ (Nat.ceil c : ℝ) := Nat.le_ceil c
    have h2 : (m : ℝ) = (Nat.ceil c : ℝ) + 2 := by dsimp [m]; push_cast; ring
    linarith
  set K : ℝ := ((m : ℝ) / γ) ^ m
  have hK_pos : 0 < K := pow_pos (div_pos hm_real hγ) m
  obtain ⟨N, hN1, hN⟩ := exists_nat_rpow_neg_le zero_lt_one (by positivity : 0 < c₁ / (2 * K))
  refine ⟨N, hN1, ?_⟩
  intro D hD
  have hD1 : 1 ≤ D := le_trans hN1 hD
  have hD_ge_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
  have hD_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le zero_lt_one hD_ge_one
  have hexp_bound : ((γ * (D : ℝ)) / (m : ℝ)) ^ m ≤ (9 / 8 : ℝ) ^ D := by
    set x : ℝ := (γ * (D : ℝ)) / (m : ℝ)
    have hx_nn : 0 ≤ x := by positivity
    have hx_exp : x ≤ Real.exp x := by
      have := Real.add_one_le_exp x
      linarith
    calc x ^ m
        ≤ (Real.exp x) ^ m := pow_le_pow_left₀ hx_nn hx_exp m
      _ = Real.exp ((m : ℝ) * x) := by rw [← Real.exp_nat_mul]
      _ = Real.exp ((D : ℝ) * γ) := by
          congr 1
          dsimp [x]
          field_simp [hm_real.ne']
      _ = (Real.exp γ) ^ D := by rw [Real.exp_nat_mul]
      _ = (9 / 8 : ℝ) ^ D := by
          dsimp [γ]
          rw [Real.exp_log (by norm_num)]
  have hpow_le : (8 / 9 : ℝ) ^ D ≤ K * (D : ℝ) ^ (-(m : ℝ)) := by
    have h98_pos : (0 : ℝ) < (9 / 8 : ℝ) ^ D := by positivity
    have hDm_pos : (0 : ℝ) < (D : ℝ) ^ m := pow_pos hD_pos m
    have hinv_eq : (8 / 9 : ℝ) ^ D = ((9 / 8 : ℝ) ^ D)⁻¹ := by
      rw [← inv_pow]
      norm_num
    have hK_inv : ((γ * (D : ℝ)) / (m : ℝ)) ^ m = K⁻¹ * (D : ℝ) ^ m := by
      dsimp [K]
      rw [← inv_pow, inv_div]
      have hsplit : (γ * (D : ℝ)) / (m : ℝ) = (γ / (m : ℝ)) * (D : ℝ) := by ring
      rw [hsplit, mul_pow]
    have hpos_lhs : 0 < K⁻¹ * (D : ℝ) ^ m := by positivity
    rw [hK_inv] at hexp_bound
    have hinv_le : ((9 / 8 : ℝ) ^ D)⁻¹ ≤ (K⁻¹ * (D : ℝ) ^ m)⁻¹ :=
      (inv_le_inv₀ h98_pos hpos_lhs).mpr hexp_bound
    rw [hinv_eq]
    refine hinv_le.trans ?_
    rw [mul_inv, inv_inv, Real.rpow_neg hD_pos.le, Real.rpow_natCast]
  have hrpow_le : (D : ℝ) ^ (-(m : ℝ)) ≤ (D : ℝ) ^ (-1 : ℝ) * (D : ℝ) ^ (-c) := by
    rw [← Real.rpow_add hD_pos]
    refine Real.rpow_le_rpow_of_exponent_le hD_ge_one ?_
    linarith
  have hD_inv_le : K * (D : ℝ) ^ (-1 : ℝ) ≤ c₁ / 2 := by
    have h1 := hN D hD
    calc K * (D : ℝ) ^ (-1 : ℝ)
        ≤ K * (c₁ / (2 * K)) := mul_le_mul_of_nonneg_left h1 hK_pos.le
      _ = c₁ / 2 := by field_simp [hK_pos.ne']
  have hDc_pos : 0 < (D : ℝ) ^ (-c) := Real.rpow_pos_of_pos hD_pos _
  calc (8 / 9 : ℝ) ^ D
      ≤ K * (D : ℝ) ^ (-(m : ℝ)) := hpow_le
    _ ≤ K * ((D : ℝ) ^ (-1 : ℝ) * (D : ℝ) ^ (-c)) :=
        mul_le_mul_of_nonneg_left hrpow_le hK_pos.le
    _ = (K * (D : ℝ) ^ (-1 : ℝ)) * (D : ℝ) ^ (-c) := by ring
    _ ≤ (c₁ / 2) * (D : ℝ) ^ (-c) := mul_le_mul_of_nonneg_right hD_inv_le hDc_pos.le
    _ < c₁ * (D : ℝ) ^ (-c) :=
        mul_lt_mul_of_pos_right (by linarith) hDc_pos

/-- Admissible block-height predicate for depth `D` under exponent `κ` and noise schedule `ε`. -/
private def AdmissibleBlockScale (κ : ℝ) (ε : ℕ → ℝ) (D k : ℕ) : Prop :=
  1 ≤ k ∧ k + 2 ≤ D ∧
    ((2 ^ k : ℕ) : ℝ) ≤ (D : ℝ) ^ ((κ - 1 / 2) / 2) ∧
    |ε D| * ((2 ^ k : ℕ) : ℝ) ≤ 1 / 4

/-- Uniform block-height selector `k(D)` choosing the largest admissible `k < D` (fallback `1`). -/
private def chooseBlockHeight (κ : ℝ) (ε : ℕ → ℝ) (D : ℕ) : ℕ :=
  letI : DecidablePred (AdmissibleBlockScale κ ε D) := Classical.decPred _
  let S := (Finset.range D).filter (AdmissibleBlockScale κ ε D)
  if hS : S.Nonempty then S.max' hS else 1

private lemma chooseBlockHeight_spec {κ : ℝ} {ε : ℕ → ℝ} {D k₀ : ℕ}
    (hk₀ : AdmissibleBlockScale κ ε D k₀) :
    AdmissibleBlockScale κ ε D (chooseBlockHeight κ ε D) ∧
      k₀ ≤ chooseBlockHeight κ ε D := by
  classical
  unfold chooseBlockHeight
  set S := (Finset.range D).filter (AdmissibleBlockScale κ ε D)
  have hk₀_mem : k₀ ∈ S := by
    rw [Finset.mem_filter, Finset.mem_range]
    have hkD2 : k₀ + 2 ≤ D := hk₀.2.1
    exact ⟨by omega, hk₀⟩
  have hS : S.Nonempty := ⟨k₀, hk₀_mem⟩
  simp only [hS, ↓reduceDIte]
  have hmax_mem : S.max' hS ∈ S := Finset.max'_mem S hS
  rw [Finset.mem_filter] at hmax_mem
  exact ⟨hmax_mem.2, Finset.le_max' S k₀ hk₀_mem⟩

private lemma exists_admissible_fixed_height {κ : ℝ} (hκ : (1 / 2 : ℝ) < κ)
    {ε : ℕ → ℝ} (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (K : ℕ) (hK : 1 ≤ K) :
    ∃ N : ℕ, ∀ D : ℕ, N ≤ D → AdmissibleBlockScale κ ε D K := by
  set α : ℝ := (κ - 1 / 2) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  have h2K_pos : (0 : ℝ) < ((2 ^ K : ℕ) : ℝ) := by positivity
  obtain ⟨N₁, _, hN₁⟩ := exists_nat_rpow_neg_le hα (inv_pos.mpr h2K_pos)
  have hε_lim := Metric.tendsto_atTop.mp hε ((1 / 4 : ℝ) / ((2 ^ K : ℕ) : ℝ)) (by positivity)
  rcases hε_lim with ⟨N₂, hN₂⟩
  refine ⟨max (K + 2) (max N₁ N₂), ?_⟩
  intro D hD
  have hDK : K + 2 ≤ D := le_trans (le_max_left _ _) hD
  have hDN₁ : N₁ ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD
  have hDN₂ : N₂ ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD
  have hD1 : 1 ≤ D := by omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  refine ⟨hK, hDK, ?_, ?_⟩
  · have hneg := hN₁ D hDN₁
    have hprod : (D : ℝ) ^ (-α) * (D : ℝ) ^ α = 1 := by
      rw [← Real.rpow_add hD_pos, neg_add_cancel, Real.rpow_zero]
    have hDα_pos : 0 < (D : ℝ) ^ α := Real.rpow_pos_of_pos hD_pos _
    calc ((2 ^ K : ℕ) : ℝ)
        = ((2 ^ K : ℕ) : ℝ) * ((D : ℝ) ^ (-α) * (D : ℝ) ^ α) := by rw [hprod, mul_one]
      _ ≤ ((2 ^ K : ℕ) : ℝ) * ((((2 ^ K : ℕ) : ℝ))⁻¹ * (D : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hneg hDα_pos.le) h2K_pos.le
      _ = (D : ℝ) ^ α := by field_simp [h2K_pos.ne']
  · have hdist := hN₂ D hDN₂
    rw [Real.dist_eq, sub_zero] at hdist
    have hmul := mul_lt_mul_of_pos_right hdist h2K_pos
    rw [div_mul_cancel₀ _ h2K_pos.ne'] at hmul
    exact hmul.le

private lemma six_mul_block_volume_delta_sq_le
    {C₀ κ : ℝ}
    {D k : ℕ} (hD1 : 1 ≤ D)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ_ub : δ ≤ C₀ * (D : ℝ) ^ (-κ))
    (h2k : ((2 ^ k : ℕ) : ℝ) ≤ (D : ℝ) ^ ((κ - 1 / 2) / 2)) :
    let α : ℝ := (κ - 1 / 2) / 2
    6 * ((D * 2 ^ k : ℝ)) * δ ^ 2 ≤
      (6 * C₀ ^ 2 * (D : ℝ) ^ (-(2 * α))) * (D : ℝ) ^ (-α) := by
  intro α
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD1
  have h2k' : (2 : ℝ) ^ k ≤ (D : ℝ) ^ α := by
    dsimp [α]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2k
  have hδ_sq : δ ^ 2 ≤ C₀ ^ 2 * (D : ℝ) ^ (-(2 * κ)) := by
    have h1 : δ ^ 2 ≤ (C₀ * (D : ℝ) ^ (-κ)) ^ 2 :=
      pow_le_pow_left₀ hδ0.le hδ_ub 2
    refine h1.trans (le_of_eq ?_)
    rw [mul_pow, ← Real.rpow_natCast ((D : ℝ) ^ (-κ)) 2, ← Real.rpow_mul hD_pos.le]
    congr 2
    push_cast
    ring
  have hvol : (D : ℝ) * (2 : ℝ) ^ k ≤ (D : ℝ) * (D : ℝ) ^ α :=
    mul_le_mul_of_nonneg_left h2k' hD_pos.le
  have hexp_eq : (1 : ℝ) + α + -(2 * κ) = -(2 * α) + (-α) := by
    dsimp [α]
    ring
  calc 6 * ((D * 2 ^ k : ℝ)) * δ ^ 2
      ≤ 6 * ((D : ℝ) * (D : ℝ) ^ α) * (C₀ ^ 2 * (D : ℝ) ^ (-(2 * κ))) := by
        have hlhs : 6 * ((D * 2 ^ k : ℝ)) ≤ 6 * ((D : ℝ) * (D : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hvol (by norm_num)
        exact mul_le_mul hlhs hδ_sq (by positivity) (by positivity)
    _ = 6 * C₀ ^ 2 * ((D : ℝ) ^ (1 : ℝ) * (D : ℝ) ^ α * (D : ℝ) ^ (-(2 * κ))) := by
        rw [Real.rpow_one]
        ring
    _ = 6 * C₀ ^ 2 * (D : ℝ) ^ ((1 : ℝ) + α + -(2 * κ)) := by
        rw [← Real.rpow_add hD_pos, ← Real.rpow_add hD_pos]
    _ = (6 * C₀ ^ 2 * (D : ℝ) ^ (-(2 * α))) * (D : ℝ) ^ (-α) := by
        rw [hexp_eq, Real.rpow_add hD_pos]
        ring

end

/-- For each pair of schedules, the same circuit family beats every inverse-power threshold. -/
public theorem uniformCircuitBarrier :
    Claim.abn24_superpolynomial_soundness_barrier := by
  intro C₀ κ hC₀ hκ δ hδ ε hε
  set α : ℝ := (κ - 1 / 2) / 2
  have hα : 0 < α := by dsimp [α]; linarith
  let kD : ℕ → ℕ := chooseBlockHeight κ ε
  let BD : ℕ → ℕ := fun D => (kD D - 3) / 4
  let layers : ∀ D : ℕ, Fin D → List (ABNTwoQubitGate (2 ^ D)) :=
    fun D =>
      if h : 1 ≤ kD D ∧ kD D ≤ D then
        abnTreeLayers D (kD D) h.1 h.2
      else
        fun _ => []
  let Ψgs : ∀ D : ℕ, ABNVec (2 ^ D) D :=
    fun D =>
      if h : 1 ≤ kD D ∧ kD D ≤ D then
        abnGroundState D (kD D) h.1 h.2 (δ D)
      else
        0
  let Ψ : ∀ D : ℕ, ABNVec (2 ^ D) D :=
    fun D =>
      if h : 1 ≤ kD D ∧ kD D ≤ D then
        abnFlipState D (kD D) (BD D) h.1 h.2 (δ D)
      else
        0
  obtain ⟨N_k11, hN_k11⟩ := exists_admissible_fixed_height hκ hε 11 (by norm_num)
  obtain ⟨N_δ1, _, hN_δ1⟩ := exists_nat_rpow_neg_le (by linarith : 0 < κ) (inv_pos.mpr hC₀)
  have h6C_pos : 0 < 6 * C₀ ^ 2 := by positivity
  obtain ⟨N_small, _, hN_small⟩ := exists_nat_rpow_neg_le (by linarith : 0 < 2 * α)
    (div_pos (by norm_num : (0 : ℝ) < 1 / 25) h6C_pos)
  set D₁ : ℕ := max N_k11 (max N_δ1 N_small)
  refine ⟨D₁, layers, Ψgs, Ψ, ?_, ?_⟩
  · intro D hD₁
    have hD_k11 : N_k11 ≤ D := le_trans (le_max_left _ _) hD₁
    have hD_δ1 : N_δ1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD₁
    have hD_small : N_small ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD₁
    obtain ⟨hadm, h11_le⟩ := chooseBlockHeight_spec (hN_k11 D hD_k11)
    change AdmissibleBlockScale κ ε D (kD D) at hadm
    change 11 ≤ kD D at h11_le
    rcases hadm with ⟨hk1, hkD2, h2k, hε_adm⟩
    have hkD : kD D ≤ D := by omega
    have hD_pos : 0 < D := by omega
    have hD1 : 1 ≤ D := by omega
    have hcond : 1 ≤ kD D ∧ kD D ≤ D := ⟨hk1, hkD⟩
    have hlayers_eq : layers D = abnTreeLayers D (kD D) hk1 hkD := by
      dsimp [layers]; simp only [hcond, and_self, ↓reduceDIte]
    have hΨgs_eq : Ψgs D = abnGroundState D (kD D) hk1 hkD (δ D) := by
      dsimp [Ψgs]; simp only [hcond, and_self, ↓reduceDIte]
    have hΨ_eq : Ψ D = abnFlipState D (kD D) (BD D) hk1 hkD (δ D) := by
      dsimp [Ψ]; simp only [hcond, and_self, ↓reduceDIte]
    have hgs_unit : IsUnitVec (abnGroundState D (kD D) hk1 hkD (δ D)) :=
      isUnitVec_abnGroundState D (kD D) hk1 hkD (δ D)
    have hflip_unit : IsUnitVec (abnFlipState D (kD D) (BD D) hk1 hkD (δ D)) :=
      isUnitVec_abnFlipState D (kD D) (BD D) hk1 hkD (δ D) hgs_unit
    have hΨ_unit : IsUnitVec (Ψ D) := by rwa [hΨ_eq]
    refine ⟨hD_pos, hΨ_unit, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hlayers_eq]
      exact isWirePartitionLayer_abnTreeLayers D (kD D) hk1 hkD
    · rw [hlayers_eq]
      exact finalLayer_abnTreeLayers_eq_one hk1 hkD2
    · rwa [hΨgs_eq]
    · rw [hlayers_eq, hΨgs_eq]
      exact expVal_abnHParent_abnGroundState hD_pos hk1 hkD2 (δ D)
    · rw [hlayers_eq]
      exact expVal_abnHParent_nonneg hD_pos (2 ^ D) _
        (fun ℓ => (isWirePartitionLayer_abnTreeLayers D (kD D) hk1 hkD ℓ).1) (δ D) (Ψ D)
    · intro A P
      rw [hΨ_eq, hΨgs_eq]
      exact ⟨expVal_abnRegionBellProj_abnFlipState D (kD D) (BD D) hk1 hkD (δ D) A P,
        expVal_abnRegionBellProj_abnGroundState D (kD D) hk1 hkD (δ D) A P⟩
    · intro regions τ
      rw [hΨ_eq, hΨgs_eq]
      exact expVal_abnHLow_abnFlipState_eq D (kD D) (BD D) hk1 hkD (δ D) regions τ
    · intro ρ hρ
      have hB_sep : 2 * BD D + 2 ≤ (kD D + 1) / 2 := by
        dsimp [BD]; omega
      obtain ⟨hδ0, hδ_ub⟩ := hδ D hD1
      have hD_ge_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
      have hDneg_le_one : (D : ℝ) ^ (-α) ≤ 1 := by
        have h1 := Real.rpow_le_rpow_of_exponent_le hD_ge_one (by linarith : -α ≤ 0)
        rwa [Real.rpow_zero] at h1
      have h6_le : 6 * ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2 ≤ 1 / 25 := by
        have hstep := six_mul_block_volume_delta_sq_le hD1 hδ0 hδ_ub h2k
        have h2α : 6 * C₀ ^ 2 * (D : ℝ) ^ (-(2 * α)) ≤ 1 / 25 := by
          calc 6 * C₀ ^ 2 * (D : ℝ) ^ (-(2 * α))
              ≤ 6 * C₀ ^ 2 * ((1 / 25) / (6 * C₀ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hN_small D hD_small) h6C_pos.le
            _ = 1 / 25 := by field_simp [h6C_pos.ne']
        calc 6 * ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2
            ≤ (6 * C₀ ^ 2 * (D : ℝ) ^ (-(2 * α))) * (D : ℝ) ^ (-α) := hstep
          _ ≤ (1 / 25) * 1 :=
              mul_le_mul h2α hDneg_le_one (by positivity) (by norm_num)
          _ = 1 / 25 := mul_one _
      have h3_le : 3 * ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2 ≤ 1 / 25 := by
        have hnn : 0 ≤ ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2 := by positivity
        linarith
      have hε_lt : ε D * ((2 ^ (kD D) : ℕ) : ℝ) < 1 / 2 := by
        have habs : ε D * ((2 ^ (kD D) : ℕ) : ℝ) ≤ |ε D| * ((2 ^ (kD D) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
        linarith
      have hout_eq : abnOutputState hΨ_unit = abnOutputState hflip_unit := by
        congr 1
      rw [hlayers_eq] at hρ
      rw [hout_eq]
      exact traceDistance_abnOutputState_gt_nine_tenths
        hk1 (by omega) hB_sep h3_le hε_lt hflip_unit ρ hρ
  · intro c₁ c hc₁ hc
    set M : ℕ := Nat.ceil ((c + 1) / α) + 1
    have hM_mul : c + 1 ≤ (M : ℝ) * α := by
      have h1 : (c + 1) / α ≤ (Nat.ceil ((c + 1) / α) : ℝ) := Nat.le_ceil _
      have h2 : (c + 1) / α ≤ (M : ℝ) := by
        have hM_cast : (M : ℝ) = (Nat.ceil ((c + 1) / α) : ℝ) + 1 := by
          dsimp [M]; push_cast; ring
        linarith
      exact (div_le_iff₀ hα).mp h2
    set K_target : ℕ := max 11 (4 * (M + 2) + 3)
    obtain ⟨N_KM, hN_KM⟩ := exists_admissible_fixed_height hκ hε K_target (by dsimp [K_target]; omega)
    obtain ⟨N_c1, _, hN_c1⟩ := exists_nat_rpow_neg_le zero_lt_one
      (div_pos hc₁ (by norm_num : (0 : ℝ) < 16))
    obtain ⟨N_hlow, _, hN_hlow⟩ := exists_nat_eight_ninths_pow_lt hc₁ hc
    set D₀ : ℕ := max D₁ (max N_KM (max N_c1 N_hlow))
    refine ⟨D₀, le_max_left _ _, ?_⟩
    intro D hD₀ hD
    have hD₁ : D₁ ≤ D := le_trans (le_max_left _ _) hD₀
    have hD_rest : max N_KM (max N_c1 N_hlow) ≤ D := le_trans (le_max_right _ _) hD₀
    have hD_KM : N_KM ≤ D := le_trans (le_max_left _ _) hD_rest
    have hD_rest2 : max N_c1 N_hlow ≤ D := le_trans (le_max_right _ _) hD_rest
    have hD_c1 : N_c1 ≤ D := le_trans (le_max_left _ _) hD_rest2
    have hD_hlow : N_hlow ≤ D := le_trans (le_max_right _ _) hD_rest2
    have hD_δ1 : N_δ1 ≤ D := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hD₁
    have hD_small : N_small ≤ D := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hD₁
    obtain ⟨hadm, hKM_le⟩ := chooseBlockHeight_spec (hN_KM D hD_KM)
    change AdmissibleBlockScale κ ε D (kD D) at hadm
    change K_target ≤ kD D at hKM_le
    rcases hadm with ⟨hk1, hkD2, h2k, _⟩
    have hkD : kD D ≤ D := by omega
    have hD1 : 1 ≤ D := by omega
    have hcond : 1 ≤ kD D ∧ kD D ≤ D := ⟨hk1, hkD⟩
    have hlayers_eq : layers D = abnTreeLayers D (kD D) hk1 hkD := by
      dsimp [layers]; simp only [hcond, and_self, ↓reduceDIte]
    have hΨ_eq : Ψ D = abnFlipState D (kD D) (BD D) hk1 hkD (δ D) := by
      dsimp [Ψ]; simp only [hcond, and_self, ↓reduceDIte]
    obtain ⟨hδ0, hδ_ub⟩ := hδ D hD1
    have hδ1 : δ D ≤ 1 := by
      calc δ D
          ≤ C₀ * (D : ℝ) ^ (-κ) := hδ_ub
        _ ≤ C₀ * C₀⁻¹ := mul_le_mul_of_nonneg_left (hN_δ1 D hD_δ1) hC₀.le
        _ = 1 := mul_inv_cancel₀ hC₀.ne'
    have hD_ge_one : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD1
    have hD_real_pos : (0 : ℝ) < (D : ℝ) := lt_of_lt_of_le zero_lt_one hD_ge_one
    have hDneg_le_one : (D : ℝ) ^ (-α) ≤ 1 := by
      have h1 := Real.rpow_le_rpow_of_exponent_le hD_ge_one (by linarith : -α ≤ 0)
      rwa [Real.rpow_zero] at h1
    have h6_le_rpow : 6 * ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2 ≤ (D : ℝ) ^ (-α) := by
      have hstep := six_mul_block_volume_delta_sq_le hD1 hδ0 hδ_ub h2k
      have h2α : 6 * C₀ ^ 2 * (D : ℝ) ^ (-(2 * α)) ≤ 1 := by
        calc 6 * C₀ ^ 2 * (D : ℝ) ^ (-(2 * α))
            ≤ 6 * C₀ ^ 2 * ((1 / 25) / (6 * C₀ ^ 2)) :=
              mul_le_mul_of_nonneg_left (hN_small D hD_small) h6C_pos.le
          _ = 1 / 25 := by field_simp [h6C_pos.ne']
          _ ≤ 1 := by norm_num
      calc 6 * ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2
          ≤ (6 * C₀ ^ 2 * (D : ℝ) ^ (-(2 * α))) * (D : ℝ) ^ (-α) := hstep
        _ ≤ 1 * (D : ℝ) ^ (-α) :=
            mul_le_mul_of_nonneg_right h2α (by positivity)
        _ = (D : ℝ) ^ (-α) := one_mul _
    have hsmall : 6 * ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2 ≤ 1 :=
      h6_le_rpow.trans hDneg_le_one
    have hB_ge_two : 2 ≤ BD D := by
      dsimp [BD]; have : 11 ≤ kD D := le_trans (le_max_left _ _) hKM_le; omega
    have hBM : M ≤ BD D - 2 := by
      dsimp [BD]; have : 4 * (M + 2) + 3 ≤ kD D := le_trans (le_max_right _ _) hKM_le; omega
    refine ⟨?_, ?_⟩
    · rw [hlayers_eq, hΨ_eq]
      have hed := energy_density_abnHParent_abnFlipState_le
        (B := BD D) hD hk1 hkD2 hB_ge_two hδ0 hδ1 hsmall
      have hpow_M :
          (6 * ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2) ^ (BD D - 2) ≤
            (D : ℝ) ^ (-1 : ℝ) * (D : ℝ) ^ (-c) := by
        calc (6 * ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2) ^ (BD D - 2)
            ≤ ((D : ℝ) ^ (-α)) ^ (BD D - 2) :=
              pow_le_pow_left₀ (by positivity) h6_le_rpow _
          _ ≤ ((D : ℝ) ^ (-α)) ^ M :=
              pow_le_pow_of_le_one (by positivity) hDneg_le_one hBM
          _ = (D : ℝ) ^ (-(M : ℝ) * α) := by
              rw [← Real.rpow_natCast ((D : ℝ) ^ (-α)) M, ← Real.rpow_mul hD_real_pos.le]
              congr 1; ring
          _ ≤ (D : ℝ) ^ (-((1 : ℝ) + c)) := by
              refine Real.rpow_le_rpow_of_exponent_le hD_ge_one ?_
              linarith
          _ = (D : ℝ) ^ (-1 : ℝ) * (D : ℝ) ^ (-c) := by
              rw [neg_add, Real.rpow_add hD_real_pos]
      have h8D : 8 * (D : ℝ) ^ (-1 : ℝ) < c₁ := by
        have h1 := hN_c1 D hD_c1
        linarith
      have hDc_pos : 0 < (D : ℝ) ^ (-c) := Real.rpow_pos_of_pos hD_real_pos _
      calc expVal (abnHParent hD (2 ^ D) (abnTreeLayers D (kD D) hk1 hkD) (δ D))
            (abnFlipState D (kD D) (BD D) hk1 hkD (δ D)) /
            (abnTermCount (2 ^ D) (abnTreeLayers D (kD D) hk1 hkD) : ℝ)
          ≤ 8 * (6 * ((D * 2 ^ (kD D) : ℝ)) * (δ D) ^ 2) ^ (BD D - 2) := hed
        _ ≤ 8 * ((D : ℝ) ^ (-1 : ℝ) * (D : ℝ) ^ (-c)) :=
            mul_le_mul_of_nonneg_left hpow_M (by norm_num)
        _ = (8 * (D : ℝ) ^ (-1 : ℝ)) * (D : ℝ) ^ (-c) := by ring
        _ < c₁ * (D : ℝ) ^ (-c) :=
            mul_lt_mul_of_pos_right h8D hDc_pos
    · intro regions τ hreg hDτ
      rw [hΨ_eq]
      have hbnd := expVal_abnHLow_bounds D (kD D) (BD D) hk1 hkD (δ D) regions τ hreg
      have hD_le_τ : D ≤ τ := Nat.cast_le.mp hDτ
      refine ⟨hbnd.1, ?_⟩
      calc expVal (abnHLow regions τ) (abnFlipState D (kD D) (BD D) hk1 hkD (δ D))
          ≤ (8 / 9 : ℝ) ^ τ := hbnd.2
        _ ≤ (8 / 9 : ℝ) ^ D :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hD_le_τ
        _ < c₁ * (D : ℝ) ^ (-c) := hN_hlow D hD_hlow

end TruthMines.Results.ABN24SuperpolynomialBarrier
