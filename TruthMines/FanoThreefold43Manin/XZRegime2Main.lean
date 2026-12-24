import TruthMines.FanoThreefold43Manin.XZRegime2Assembly

/-!
# Regime 2 Continuous Slice Variation, Principal Shifted `z`-Grid & Full Hyperbola Assembly

Completes the Regime 2 (`Z_lo < X_lo`) hyperbola count and combines it with Regime 1 (`X_lo ≤ Z_lo`):

1. **Section 3 (`omegaZeroArea_le_div`, `xContZSlice_variation_le`, `abs_xContZSlice_sub_of_z_shift_le`)**:
   - Uniform `O(H log B / (‖ξ‖² ‖ζ‖²))` bound on the unshaved fiber area `omegaZeroArea H ξ ζ`
     whenever `1 ≤ |sQuadReal ζ ξ|`.
   - Total variation bound `W_var = O(B log B / Z_lo²)` for `n ↦ xContZSlice (E₀ n) (c_inv n) (S_cut n) z`
     under monotone `S_cut` and monotone `(E₀, c_inv)` (both increasing and decreasing branches).
   - Perturbation/Lipschitz bound `W_lip = O(B / (Z_lo² (log B)⁶))` across shifts
     `‖z - z₀‖_∞ ≤ Z_lo / (log B)²⁵`.
2. **Section 4 (Step R2-5: Principal `u = 1`, `m₂ ≤ M₂_cut B` Shifted `z`-Grid Evaluation)**:
   Evaluates `∑_{z ∈ canonNonSqZFinset} modQuadWeight m₂ z * xContZSlice z` via `IsSquare`
   restoration, `ℓ_z` Möbius truncation at `L_z_r2 B = ⌊(log B)²⁴⌋₊`, residue-class shifting
   modulo `m₂`, `abs_zSublattice_sum_sub_integral_le`, and `prod_one_sub_inv_sq_mul_tsum_coprime_eq`.
3. **Section 5 (`abs_discHypSum_sub_cont_of_z_lt_x` & `abs_discHypSum_sub_cont_le`)**:
   Dirichlet-expands `∏_{p ∣ M₀ * n} (p / (p + 1))` on the non-principal contribution, combines
   with Section 4 and `sum_Icc_zNsq_quadSublatWeight_le` (`hQuadAvg`), and merges Regime 1 and
   Regime 2 into the unconditional dyadic hyperbola theorem `abs_discHypSum_sub_cont_le`.
-/

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ## Section 3: Unshaved Fiber Bound, `xContZSlice` Variation & `z`-Shift Lipschitz Bound -/

/-- Helper: Any sheared strip `{ η | |F₁(ξ, η)| ≤ W ∧ ‖η‖_∞ ≤ R }` with `X = ‖ξ‖_∞ > 0`
has 2D Lebesgue measure at most `ENNReal.ofReal ((4 * W * R) / X)`. -/
private lemma volume_shear_strip_le {W R : ℝ} (hW : 0 ≤ W) (_hR : 0 ≤ R)
    {ξ : ℝ × ℝ} (hX : 0 < realNorm2 ξ) :
    volume { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W ∧ realNorm2 η ≤ R } ≤
      ENNReal.ofReal ((4 * W * R) / realNorm2 ξ) := by
  let X := realNorm2 ξ
  let Box : Set (ℝ × ℝ) := Set.Icc (-W) W ×ˢ Set.Icc (-R) R
  have hbox_vol : volume Box = ENNReal.ofReal (4 * W * R) := by
    have hW2 : 0 ≤ W - -W := by linarith
    dsimp [Box]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul hW2]
    congr 1; ring
  rcases max_choice |ξ.1| |ξ.2| with hdom1 | hdom2
  · have hX_abs : |ξ.1| = X := by unfold X realNorm2; exact hdom1.symm
    let L₁ := shearLin (-ξ.2) 1 ξ.1 0
    have hdet1 : |(-ξ.2) * 0 - 1 * ξ.1| = X := by
      rw [show (-ξ.2) * 0 - 1 * ξ.1 = -ξ.1 by ring, abs_neg, hX_abs]
    have hdet1_ne : (-ξ.2) * 0 - 1 * ξ.1 ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hdet1; linarith
    have hsub1 : { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W ∧ realNorm2 η ≤ R } ⊆ L₁ ⁻¹' Box := by
      intro η ⟨hf1, hnorm⟩
      dsimp [L₁, Box]
      rw [Set.mem_preimage, shearLin_apply]
      have hf1_eq : -ξ.2 * η.1 + ξ.1 * η.2 = F1RealVec ξ η := by unfold F1RealVec; ring
      have h1_eq : 1 * η.1 + 0 * η.2 = η.1 := by ring
      rw [hf1_eq, h1_eq]
      exact ⟨abs_le.mp hf1, abs_le.mp ((le_max_left _ _).trans hnorm)⟩
    calc volume { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W ∧ realNorm2 η ≤ R }
        ≤ volume (L₁ ⁻¹' Box) := measure_mono hsub1
      _ = ENNReal.ofReal (1 / X) * ENNReal.ofReal (4 * W * R) := by
          rw [volume_preimage_shearLin hdet1_ne, hdet1, hbox_vol]
      _ = ENNReal.ofReal ((4 * W * R) / X) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  · have hX_abs : |ξ.2| = X := by unfold X realNorm2; exact hdom2.symm
    let L₂ := shearLin (-ξ.2) 0 ξ.1 1
    have hdet2 : |(-ξ.2) * 1 - 0 * ξ.1| = X := by
      rw [show (-ξ.2) * 1 - 0 * ξ.1 = -ξ.2 by ring, abs_neg, hX_abs]
    have hdet2_ne : (-ξ.2) * 1 - 0 * ξ.1 ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hdet2; linarith
    have hsub2 : { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W ∧ realNorm2 η ≤ R } ⊆ L₂ ⁻¹' Box := by
      intro η ⟨hf1, hnorm⟩
      dsimp [L₂, Box]
      rw [Set.mem_preimage, shearLin_apply]
      have hf1_eq : -ξ.2 * η.1 + ξ.1 * η.2 = F1RealVec ξ η := by unfold F1RealVec; ring
      have h2_eq : 0 * η.1 + 1 * η.2 = η.2 := by ring
      rw [hf1_eq, h2_eq]
      exact ⟨abs_le.mp hf1, abs_le.mp ((le_max_right _ _).trans hnorm)⟩
    calc volume { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W ∧ realNorm2 η ≤ R }
        ≤ volume (L₂ ⁻¹' Box) := measure_mono hsub2
      _ = ENNReal.ofReal (1 / X) * ENNReal.ofReal (4 * W * R) := by
          rw [volume_preimage_shearLin hdet2_ne, hdet2, hbox_vol]
      _ = ENNReal.ofReal ((4 * W * R) / X) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Unshaved Continuous `y`-Fiber Area Bound**:
Whenever `1 ≤ |sQuadReal ζ ξ|`, `1 ≤ ‖ξ‖_∞ ≤ 2 B`, `1 ≤ ‖ζ‖_∞ ≤ 2 B`, and `0 < H`,
`omegaZeroArea H ξ ζ ≤ (96 * H * Real.log B) / (‖ξ‖_∞² * ‖ζ‖_∞²)`. -/
theorem omegaZeroArea_le_div {B H : ℝ} (hB : Real.exp 32 ≤ B) (hH_pos : 0 < H)
    {ξ ζ : ℝ × ℝ}
    (hξ_lo : 1 ≤ realNorm2 ξ) (hξ_hi : realNorm2 ξ ≤ 2 * B)
    (hζ_lo : 1 ≤ realNorm2 ζ) (hζ_hi : realNorm2 ζ ≤ 2 * B)
    (hs_ge1 : 1 ≤ |sQuadReal ζ ξ|) :
    omegaZeroArea H ξ ζ ≤
      (96 * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hB_ge33 : (33 : ℝ) ≤ B := (by norm_num : (33 : ℝ) ≤ 32 + 1).trans
    ((Real.add_one_le_exp 32).trans hB)
  let X := realNorm2 ξ
  let Z := realNorm2 ζ
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hξ_lo
  have hZ_pos : 0 < Z := lt_of_lt_of_le zero_lt_one hζ_lo
  let R₀ : ℝ := Real.sqrt (2 * H)
  have hR₀_pos : 0 < R₀ := Real.sqrt_pos.mpr (by positivity)
  have hR₀_sq : R₀ * R₀ = 2 * H := Real.mul_self_sqrt (by positivity)
  let W₀ : ℝ := R₀ / (X * (Z ^ 2))
  have hW₀_pos : 0 < W₀ := by dsimp [W₀]; positivity
  -- Every `η ∈ omegaZeroSet H ξ ζ` satisfies `realNorm2 η ≤ R₀` and `|F1RealVec ξ η| ≤ 2 X R₀`
  have hη_R₀ : ∀ η ∈ omegaZeroSet H ξ ζ, realNorm2 η ≤ R₀ := by
    intro η hη
    change X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| ≤ H at hη
    have hη_nn := realNorm2_nonneg η
    have hcram := realNorm2_mul_abs_sQuadReal_le ξ ζ η
    have hZs_ge1 : (1 : ℝ) ≤ Z * |sQuadReal ζ ξ| :=
      by simpa using mul_le_mul hζ_lo hs_ge1 zero_le_one hZ_pos.le
    have hsq : (realNorm2 η) ^ 2 ≤ R₀ ^ 2 := by
      rw [sq, sq, hR₀_sq]
      calc realNorm2 η * realNorm2 η
          ≤ (realNorm2 η * realNorm2 η) * (Z * |sQuadReal ζ ξ|) :=
            le_mul_of_one_le_right (mul_nonneg hη_nn hη_nn) hZs_ge1
        _ = (realNorm2 η * Z) * (realNorm2 η * |sQuadReal ζ ξ|) := by ring
        _ ≤ (realNorm2 η * Z) *
              (2 * X * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) :=
            mul_le_mul_of_nonneg_left hcram (mul_nonneg hη_nn hZ_pos.le)
        _ = 2 * (X * realNorm2 η * Z *
              max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) := by ring
        _ ≤ 2 * H := mul_le_mul_of_nonneg_left hη zero_le_two
    nlinarith only [hsq, hη_nn, hR₀_pos]
  have hF1_hi : ∀ η ∈ omegaZeroSet H ξ ζ, |F1RealVec ξ η| / W₀ ≤ 32 * (B ^ 4) := by
    intro η hη
    have hR := hη_R₀ η hη
    have hf1 : |F1RealVec ξ η| ≤ 2 * X * R₀ := by
      unfold F1RealVec
      have h1 : |ξ.1| ≤ X := le_max_left _ _
      have h2 : |ξ.2| ≤ X := le_max_right _ _
      have hy1 : |η.1| ≤ R₀ := (le_max_left _ _).trans hR
      have hy2 : |η.2| ≤ R₀ := (le_max_right _ _).trans hR
      calc |ξ.1 * η.2 - ξ.2 * η.1|
          ≤ |ξ.1 * η.2| + |ξ.2 * η.1| := abs_sub _ _
        _ = |ξ.1| * |η.2| + |ξ.2| * |η.1| := by rw [abs_mul, abs_mul]
        _ ≤ X * R₀ + X * R₀ :=
            add_le_add (mul_le_mul h1 hy2 (abs_nonneg _) hX_pos.le)
              (mul_le_mul h2 hy1 (abs_nonneg _) hX_pos.le)
        _ = 2 * X * R₀ := by ring
    have hrat_eq : (2 * X * R₀) / W₀ = 2 * (X ^ 2) * (Z ^ 2) := by
      dsimp [W₀]
      rw [div_div_eq_mul_div, div_eq_iff hR₀_pos.ne']; ring
    calc |F1RealVec ξ η| / W₀
        ≤ (2 * X * R₀) / W₀ := div_le_div_of_nonneg_right hf1 hW₀_pos.le
      _ = 2 * (X ^ 2) * (Z ^ 2) := hrat_eq
      _ ≤ 2 * ((2 * B) ^ 2) * ((2 * B) ^ 2) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hX_pos.le hξ_hi 2) zero_le_two)
            (pow_le_pow_left₀ hZ_pos.le hζ_hi 2)
            (sq_nonneg Z) (by positivity)
      _ = 32 * (B ^ 4) := by ring
  let M_B : ℕ := Nat.ceil (32 * (B ^ 4)) + 1
  let K_j : ℕ := Nat.log 2 M_B + 1
  have hKj_le : ((K_j : ℕ) : ℝ) ≤ 11 * Real.log B := by
    have hMB_pos : 1 ≤ M_B := Nat.le_add_left 1 _
    have hMB_hi : (M_B : ℝ) ≤ B ^ 5 := by
      have hc : ((Nat.ceil (32 * (B ^ 4)) : ℕ) : ℝ) < 32 * (B ^ 4) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have h1 : (M_B : ℝ) ≤ 32 * (B ^ 4) + 2 := by dsimp [M_B]; push_cast; linarith
      have h2 : 32 * (B ^ 4) + 2 ≤ 33 * (B ^ 4) := by
        have : (2 : ℝ) ≤ B ^ 4 :=
          (by norm_num : (2 : ℝ) ≤ (33 : ℝ) ^ 4).trans (pow_le_pow_left₀ (by norm_num) hB_ge33 4)
        linarith
      have h3 : 33 * (B ^ 4) ≤ B * (B ^ 4) :=
        mul_le_mul_of_nonneg_right hB_ge33 (by positivity)
      calc (M_B : ℝ) ≤ 33 * (B ^ 4) := h1.trans h2
        _ ≤ B * (B ^ 4) := h3
        _ = B ^ 5 := by ring
    have hlog2_lo : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have hexp_neg : (1 / 2 : ℝ) ≤ Real.exp (-1 / 2) := by
        linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
      have hexp_half : Real.exp (1 / 2) ≤ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hexp_neg (Real.exp_pos (1 / 2)).le
        rw [← Real.exp_add, show (-1 / 2 : ℝ) + 1 / 2 = 0 by ring, Real.exp_zero] at hmul
        linarith
      calc (1 / 2 : ℝ) = Real.log (Real.exp (1 / 2)) := (Real.log_exp (1 / 2)).symm
        _ ≤ Real.log 2 := Real.log_le_log (Real.exp_pos _) hexp_half
    have hpow_le : ((2 : ℝ) ^ (Nat.log 2 M_B)) ≤ B ^ 5 := by
      have h1 : 2 ^ (Nat.log 2 M_B) ≤ M_B := Nat.pow_log_le_self 2 (by omega)
      exact (by exact_mod_cast h1 : ((2 : ℝ) ^ (Nat.log 2 M_B)) ≤ (M_B : ℝ)).trans hMB_hi
    have hlog_le : ((Nat.log 2 M_B : ℕ) : ℝ) * Real.log 2 ≤ 5 * Real.log B := by
      have hl := Real.log_le_log (pow_pos zero_lt_two _) hpow_le
      rwa [Real.log_pow, Real.log_pow] at hl
    have hlog_nat : ((Nat.log 2 M_B : ℕ) : ℝ) ≤ 10 * Real.log B := by
      have h1 : ((Nat.log 2 M_B : ℕ) : ℝ) * (1 / 2) ≤
          ((Nat.log 2 M_B : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2_lo (Nat.cast_nonneg _)
      linarith only [h1, hlog_le]
    dsimp [K_j]; push_cast
    linarith only [hlog_nat, hL]
  -- Cover `omegaZeroSet H ξ ζ` by `S_core` and `K_j` dyadic shells `S_sh j`
  let S_core : Set (ℝ × ℝ) :=
    { η ∈ omegaZeroSet H ξ ζ | |F1RealVec ξ η| ≤ W₀ }
  let S_sh (j : ℕ) : Set (ℝ × ℝ) :=
    { η ∈ omegaZeroSet H ξ ζ |
      W₀ * ((2 : ℝ) ^ j) ≤ |F1RealVec ξ η| ∧ |F1RealVec ξ η| ≤ W₀ * ((2 : ℝ) ^ (j + 1)) }
  have hcov : omegaZeroSet H ξ ζ ⊆ S_core ∪ ⋃ j ∈ Finset.range K_j, S_sh j := by
    intro η hη
    by_cases hle : |F1RealVec ξ η| ≤ W₀
    · exact Or.inl ⟨hη, hle⟩
    · right
      have hgt : W₀ < |F1RealVec ξ η| := lt_of_not_ge hle
      have hrat1 : (1 : ℝ) ≤ |F1RealVec ξ η| / W₀ := (one_le_div hW₀_pos).mpr hgt.le
      have hratM : |F1RealVec ξ η| / W₀ ≤ (M_B : ℝ) :=
        (hF1_hi η hη).trans ((Nat.le_ceil _).trans (by dsimp [M_B]; push_cast; linarith))
      let q : ℕ := Nat.floor (|F1RealVec ξ η| / W₀)
      have hq1 : 1 ≤ q := Nat.floor_pos.mpr hrat1
      have hqM : q ≤ M_B := Nat.floor_le_of_le hratM
      let j : ℕ := Nat.log 2 q
      have hj_lt : j < K_j := Nat.lt_succ_of_le (Nat.log_mono_right hqM)
      have hlo_j : W₀ * ((2 : ℝ) ^ j) ≤ |F1RealVec ξ η| := by
        rw [← le_div_iff₀' hW₀_pos]
        have h2q : ((2 ^ j : ℕ) : ℝ) ≤ (q : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : q ≠ 0)
        push_cast at h2q
        exact h2q.trans (Nat.floor_le (le_trans zero_le_one hrat1))
      have hhi_j : |F1RealVec ξ η| ≤ W₀ * ((2 : ℝ) ^ (j + 1)) := by
        rw [← div_le_iff₀' hW₀_pos]
        have hlt1 : |F1RealVec ξ η| / W₀ < (q : ℝ) + 1 := Nat.lt_floor_add_one _
        have hq2 : (q : ℝ) + 1 ≤ (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) q
        exact hlt1.le.trans hq2
      exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt, hη, hlo_j, hhi_j⟩
  have hcore_vol : volume S_core ≤ ENNReal.ofReal ((8 * H) / (X ^ 2 * Z ^ 2)) := by
    have hsub : S_core ⊆ { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W₀ ∧ realNorm2 η ≤ R₀ } :=
      fun η ⟨hη, hf1⟩ => ⟨hf1, hη_R₀ η hη⟩
    refine (measure_mono hsub).trans ((volume_shear_strip_le hW₀_pos.le hR₀_pos.le hX_pos).trans ?_)
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    dsimp [W₀]
    rw [show 4 * (R₀ / (X * Z ^ 2)) * R₀ = (4 * (R₀ * R₀)) / (X * Z ^ 2) by ring,
        hR₀_sq, div_div]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hX_pos.ne' (pow_ne_zero 2 hZ_pos.ne')) hX_pos.ne')
      (mul_ne_zero (pow_ne_zero 2 hX_pos.ne') (pow_ne_zero 2 hZ_pos.ne'))]
    ring
  have hsh_vol : ∀ j ∈ Finset.range K_j,
      volume (S_sh j) ≤ ENNReal.ofReal ((8 * H) / (X ^ 2 * Z ^ 2)) := by
    intro j _
    let W_j : ℝ := W₀ * ((2 : ℝ) ^ (j + 1))
    let R_j : ℝ := H / (X * (Z ^ 2) * W₀ * ((2 : ℝ) ^ j))
    have hWj_nn : 0 ≤ W_j := by dsimp [W_j]; positivity
    have hRj_nn : 0 ≤ R_j := by dsimp [R_j]; positivity
    have hsub : S_sh j ⊆ { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W_j ∧ realNorm2 η ≤ R_j } := by
      rintro η ⟨hη, hlo, hhi⟩
      refine ⟨hhi, ?_⟩
      change X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| ≤ H at hη
      dsimp [R_j]
      rw [le_div_iff₀ (by positivity)]
      calc realNorm2 η * (X * (Z ^ 2) * W₀ * ((2 : ℝ) ^ j))
          = X * realNorm2 η * Z * ((W₀ * ((2 : ℝ) ^ j)) * Z) := by ring
        _ ≤ X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| :=
            mul_le_mul_of_nonneg_left
              ((mul_le_mul_of_nonneg_right hlo hZ_pos.le).trans (le_max_left _ _))
              (mul_nonneg (mul_nonneg hX_pos.le (realNorm2_nonneg η)) hZ_pos.le)
        _ ≤ H := hη
    refine (measure_mono hsub).trans ((volume_shear_strip_le hWj_nn hRj_nn hX_pos).trans ?_)
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    dsimp [W_j, R_j]
    have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j (by norm_num)
    rw [pow_succ, mul_div_assoc', div_div,
        div_eq_div_iff
          (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hX_pos.ne' (pow_ne_zero 2 hZ_pos.ne'))
            hW₀_pos.ne') h2j_ne) hX_pos.ne')
          (mul_ne_zero (pow_ne_zero 2 hX_pos.ne') (pow_ne_zero 2 hZ_pos.ne'))]
    ring
  have hvol_tot :
      volume (omegaZeroSet H ξ ζ) ≤
        ENNReal.ofReal ((96 * H * Real.log B) / (X ^ 2 * Z ^ 2)) := by
    calc volume (omegaZeroSet H ξ ζ)
        ≤ volume (S_core ∪ ⋃ j ∈ Finset.range K_j, S_sh j) := measure_mono hcov
      _ ≤ volume S_core + volume (⋃ j ∈ Finset.range K_j, S_sh j) := measure_union_le _ _
      _ ≤ ENNReal.ofReal ((8 * H) / (X ^ 2 * Z ^ 2)) +
            ∑ j ∈ Finset.range K_j, volume (S_sh j) :=
          add_le_add hcore_vol (measure_biUnion_finset_le _ _)
      _ ≤ ENNReal.ofReal ((8 * H) / (X ^ 2 * Z ^ 2)) +
            ∑ _j ∈ Finset.range K_j, ENNReal.ofReal ((8 * H) / (X ^ 2 * Z ^ 2)) :=
          add_le_add le_rfl (Finset.sum_le_sum hsh_vol)
      _ = ENNReal.ofReal ((1 + ((K_j : ℕ) : ℝ)) * ((8 * H) / (X ^ 2 * Z ^ 2))) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((96 * H * Real.log B) / (X ^ 2 * Z ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h12 : 1 + ((K_j : ℕ) : ℝ) ≤ 12 * Real.log B := by linarith only [hKj_le, hL]
          calc (1 + ((K_j : ℕ) : ℝ)) * ((8 * H) / (X ^ 2 * Z ^ 2))
              ≤ (12 * Real.log B) * ((8 * H) / (X ^ 2 * Z ^ 2)) :=
                mul_le_mul_of_nonneg_right h12 (by positivity)
            _ = (96 * H * Real.log B) / (X ^ 2 * Z ^ 2) := by rw [mul_div_assoc']; ring
  unfold omegaZeroArea
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hvol_tot

/-- Telescoping sum helper `∑_{j = 1}^{N - 1} (a j - a (j + 1)) = a 1 - a N` for `1 ≤ N`. -/
private lemma sum_Icc_sub_succ_eq {N : ℕ} (hN : 1 ≤ N) (a : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc 1 (N - 1), (a j - a (j + 1))) = a 1 - a N := by
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hN
  clear hN
  induction K with
  | zero =>
    simp
  | succ m ih =>
    have hsub : m + 1 + 1 - 1 = (m + 1 - 1) + 1 := by omega
    rw [hsub]
    have hunion : Finset.Icc 1 ((m + 1 - 1) + 1) =
        insert ((m + 1 - 1) + 1) (Finset.Icc 1 (m + 1 - 1)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (m + 1 - 1) + 1 ∉ Finset.Icc 1 (m + 1 - 1) := by
      simp only [Finset.mem_Icc]; omega
    rw [hunion, Finset.sum_insert hnot, ih]
    have hm1 : (m + 1 - 1) + 1 = m + 1 := by omega
    rw [hm1]; ring

/-- **Total Variation Bound for `n ↦ xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z`**:
Under nondecreasing `S_cut` (`1 ≤ S_cut n`) and monotone `(E₀, c_inv)` (either both nondecreasing
as in Branch 1, or both nonincreasing as in Branch 2), the total variation over `1 ≤ n ≤ N₁`
is at most `(4800 * B * Real.log B) / Z_lo²`. -/
theorem xContZSlice_variation_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo N₁ : ℕ}
    (hX_lo : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_lo : 2 ≤ Z_lo)
    {z : ℤ × ℤ} (hz_lo : Z_lo ≤ MaxNorm2 z) (hz_B : MaxNorm2 z ≤ Nat.floor B)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N₁, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N₁, 0 ≤ c_inv n)
    (hS_ge1 : ∀ n ∈ Finset.Icc 1 N₁, 1 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N₁, 1 ≤ E₀ n + c_inv n * S_cut n)
    (hS_mono : ∀ j ∈ Finset.Icc 1 (N₁ - 1), S_cut j ≤ S_cut (j + 1))
    (hE_dir :
      (∀ j ∈ Finset.Icc 1 (N₁ - 1), E₀ j ≤ E₀ (j + 1) ∧ c_inv j ≤ c_inv (j + 1)) ∨
      (∀ j ∈ Finset.Icc 1 (N₁ - 1), E₀ (j + 1) ≤ E₀ j ∧ c_inv (j + 1) ≤ c_inv j)) :
    (∑ j ∈ Finset.Icc 1 (N₁ - 1),
      |xContZSlice B X_lo X_hi (E₀ (j + 1)) (c_inv (j + 1)) (S_cut (j + 1)) z -
        xContZSlice B X_lo X_hi (E₀ j) (c_inv j) (S_cut j) z|) ≤
      (4800 * B * Real.log B) / ((Z_lo : ℝ) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  by_cases hN2 : 2 ≤ N₁
  · have hN1_pos : 1 ≤ N₁ := by omega
    let H : ℝ := (Nat.floor B : ℝ)
    have hH_pos : 0 < H := by
      have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
      exact Nat.cast_pos.mpr (Nat.floor_pos.mpr this)
    have hH_le_B : H ≤ B := Nat.floor_le hB_pos.le
    let ζ : ℝ × ℝ := intCast2 z
    have hζ_lo : (Z_lo : ℝ) ≤ realNorm2 ζ := by
      dsimp [ζ]; rw [realNorm2_intCast2]; exact_mod_cast hz_lo
    have hζ2 : 2 ≤ realNorm2 ζ := (by exact_mod_cast hZ_lo : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo
    have hζ_hi : realNorm2 ζ ≤ 2 * B := by
      dsimp [ζ]; rw [realNorm2_intCast2]
      exact ((Nat.cast_le.mpr hz_B : (MaxNorm2 z : ℝ) ≤ H).trans hH_le_B).trans (by linarith)
    have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_lo
    have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
    let M_om : ℝ := (96 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
    let D (n : ℕ) : Set (ℝ × ℝ) := contXSliceSet X_lo X_hi (S_cut n) ζ
    let f (n : ℕ) (ξ : ℝ × ℝ) : ℝ := normShavedYArea B H (hypScaleE (E₀ n) (c_inv n) ξ ζ) ξ ζ
    let BoxX : Set (ℝ × ℝ) := Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) ×ˢ Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ)
    have hBox_vol : volume BoxX =
        ENNReal.ofReal (2 * (X_hi : ℝ)) * ENNReal.ofReal (2 * (X_hi : ℝ)) := by
      dsimp [BoxX]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; ring_nf
    have hBox_fin : volume BoxX ≠ ⊤ := by
      rw [hBox_vol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hBox_real : MeasureTheory.volume.real BoxX ≤ 16 * ((X_lo : ℝ) ^ 2) := by
      have hv : MeasureTheory.volume.real BoxX = 4 * ((X_hi : ℝ) ^ 2) := by
        rw [MeasureTheory.measureReal_def, hBox_vol, ENNReal.toReal_mul,
            ENNReal.toReal_ofReal (by positivity)]
        ring
      have hXhi_r : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hXhi_r 2
      linarith only [hv, hsq]
    have hD_sub_Box : ∀ n : ℕ, D n ⊆ BoxX := fun n ξ ⟨_, _, hhi, _⟩ =>
      ⟨abs_le.mp ((le_max_left _ _).trans hhi), abs_le.mp ((le_max_right _ _).trans hhi)⟩
    have hD_meas : ∀ n : ℕ, MeasurableSet (D n) :=
      fun n => measurableSet_contXSliceSet X_lo X_hi (S_cut n) ζ
    have hD_fin : ∀ n : ℕ, volume (D n) ≠ ⊤ :=
      fun n => ne_top_of_le_ne_top hBox_fin (measure_mono (hD_sub_Box n))
    have hD_anti : ∀ j ∈ Finset.Icc 1 (N₁ - 1), D (j + 1) ⊆ D j :=
      fun j hj _ ⟨h1, h2, h3, hs⟩ => ⟨h1, h2, h3, (hS_mono j hj).trans hs⟩
    have hD_sub_D1 : ∀ n ∈ Finset.Icc 1 N₁, D n ⊆ D 1 := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_hi : n ≤ N₁ := (Finset.mem_Icc.mp hn).2
      clear hn
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
      clear hn1
      induction k with
      | zero => exact Set.Subset.rfl
      | succ m ih =>
        have hm_j : m + 1 ∈ Finset.Icc 1 (N₁ - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (hD_anti (m + 1) hm_j).trans (ih (by omega))
    -- On `D 1`, `omegaZeroArea H ξ ζ ≤ M_om` and `volume (omegaZeroSet H ξ ζ) ≠ ⊤`
    have hD1_om : ∀ ξ ∈ D 1,
        volume (omegaZeroSet H ξ ζ) ≠ ⊤ ∧ omegaZeroArea H ξ ζ ≤ M_om := by
      intro ξ ⟨_, hξ_lo, hξ_hi, hs⟩
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 N₁ := Finset.mem_Icc.mpr ⟨le_rfl, hN1_pos⟩
      have hs1 : 1 ≤ |sQuadReal ζ ξ| := (hS_ge1 1 h1_mem).trans hs
      have hs_ne : sQuadReal ζ ξ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hs1; linarith
      have hξ1 : 1 ≤ realNorm2 ξ :=
        (by exact_mod_cast hX_lo : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_lo.le
      have hξ_2B : realNorm2 ξ ≤ 2 * B :=
        (hξ_hi.trans ((Nat.cast_le.mpr hX_B : (X_hi : ℝ) ≤ H).trans hH_le_B)).trans (by linarith)
      refine ⟨volume_omegaZeroSet_ne_top H (by linarith) hs_ne, ?_⟩
      calc omegaZeroArea H ξ ζ
          ≤ (96 * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
            omegaZeroArea_le_div hB hH_pos hξ1 hξ_2B (by linarith) hζ_hi hs1
        _ ≤ M_om :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hH_le_B (by norm_num)) hL_pos.le)
              (by positivity)
              (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_lo.le 2)
                (pow_le_pow_left₀ (by positivity) hζ_lo 2) (by positivity) (by positivity))
    have hf_nn : ∀ n ξ, 0 ≤ f n ξ := fun n ξ => by
      dsimp [f]; unfold normShavedYArea
      split_ifs with hE
      · exact div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE.le
      · exact le_rfl
    have hf_meas : ∀ n : ℕ, Measurable (f n) := fun n =>
      (measurable_normShavedYArea B H).comp
        (((measurable_hypScaleE (E₀ n) (c_inv n)).comp (measurable_id.prodMk measurable_const)).prodMk
          (measurable_id.prodMk measurable_const))
    have hf_int_D1 : ∀ n : ℕ, IntegrableOn (f n) (D 1) volume := fun n => by
      refine Integrable.mono' (integrableOn_const (hs := hD_fin 1) (C := M_om))
        (hf_meas n).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (hD_meas 1)] with ξ hξ
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn n ξ)]
      exact (normShavedYArea_le_omegaZeroArea B H _ ξ ζ (hD1_om ξ hξ).1).trans (hD1_om ξ hξ).2
    -- Decompose each step difference into `∫_{D (j + 1)} (f (j + 1) - f j)` minus `∫_{D j \ D (j + 1)} f j`
    have hstep_le : ∀ j ∈ Finset.Icc 1 (N₁ - 1),
        |xContZSlice B X_lo X_hi (E₀ (j + 1)) (c_inv (j + 1)) (S_cut (j + 1)) z -
          xContZSlice B X_lo X_hi (E₀ j) (c_inv j) (S_cut j) z| ≤
        (∫ ξ in D 1, |f (j + 1) ξ - f j ξ|) +
          M_om * (MeasureTheory.volume.real (D j) - MeasureTheory.volume.real (D (j + 1))) := by
      intro j hj
      obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
      have hj_N1 : j ∈ Finset.Icc 1 N₁ := Finset.mem_Icc.mpr ⟨hj1, by omega⟩
      have hj1_N1 : j + 1 ∈ Finset.Icc 1 N₁ := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hsub_j : D (j + 1) ⊆ D j := hD_anti j hj
      have hDj_D1 : D j ⊆ D 1 := hD_sub_D1 j hj_N1
      have hDj1_D1 : D (j + 1) ⊆ D 1 := hD_sub_D1 (j + 1) hj1_N1
      have hint_j_Dj : IntegrableOn (f j) (D j) volume := (hf_int_D1 j).mono_set hDj_D1
      have hint_j_Dj1 : IntegrableOn (f j) (D (j + 1)) volume := (hf_int_D1 j).mono_set hDj1_D1
      have hint_j1_Dj1 : IntegrableOn (f (j + 1)) (D (j + 1)) volume :=
        (hf_int_D1 (j + 1)).mono_set hDj1_D1
      have hunion_Dj : D (j + 1) ∪ (D j \ D (j + 1)) = D j :=
        Set.union_sdiff_cancel hsub_j
      have hdisj_Dj : Disjoint (D (j + 1)) (D j \ D (j + 1)) := disjoint_sdiff_self_right
      have hsplit_Dj :
          (∫ ξ in D j, f j ξ) =
            (∫ ξ in D (j + 1), f j ξ) + (∫ ξ in D j \ D (j + 1), f j ξ) := by
        conv_lhs => rw [← hunion_Dj]
        exact MeasureTheory.setIntegral_union hdisj_Dj
          ((hD_meas j).diff (hD_meas (j + 1)))
          hint_j_Dj1 (hint_j_Dj.mono_set Set.sdiff_subset)
      have hdiff_eq :
          xContZSlice B X_lo X_hi (E₀ (j + 1)) (c_inv (j + 1)) (S_cut (j + 1)) z -
            xContZSlice B X_lo X_hi (E₀ j) (c_inv j) (S_cut j) z =
          (∫ ξ in D (j + 1), (f (j + 1) ξ - f j ξ)) - (∫ ξ in D j \ D (j + 1), f j ξ) := by
        unfold xContZSlice
        change (∫ ξ in D (j + 1), f (j + 1) ξ) - (∫ ξ in D j, f j ξ) = _
        rw [hsplit_Dj, MeasureTheory.integral_sub hint_j1_Dj1 hint_j_Dj1]; ring
      have hterm1 :
          |(∫ ξ in D (j + 1), (f (j + 1) ξ - f j ξ))| ≤ ∫ ξ in D 1, |f (j + 1) ξ - f j ξ| := by
        have habs_int : IntegrableOn (fun ξ => |f (j + 1) ξ - f j ξ|) (D 1) volume :=
          ((hf_int_D1 (j + 1)).sub (hf_int_D1 j)).norm
        calc |(∫ ξ in D (j + 1), (f (j + 1) ξ - f j ξ))|
            ≤ ∫ ξ in D (j + 1), |f (j + 1) ξ - f j ξ| := by
              simpa only [Real.norm_eq_abs] using
                MeasureTheory.norm_integral_le_integral_norm (fun ξ => f (j + 1) ξ - f j ξ)
          _ ≤ ∫ ξ in D 1, |f (j + 1) ξ - f j ξ| :=
              MeasureTheory.setIntegral_mono_set habs_int
                (Filter.Eventually.of_forall fun _ => abs_nonneg _) hDj1_D1.eventuallyLE
      have hterm2 :
          |(∫ ξ in D j \ D (j + 1), f j ξ)| ≤
            M_om * (MeasureTheory.volume.real (D j) - MeasureTheory.volume.real (D (j + 1))) := by
        have hnn_int : 0 ≤ ∫ ξ in D j \ D (j + 1), f j ξ :=
          MeasureTheory.setIntegral_nonneg ((hD_meas j).diff (hD_meas (j + 1)))
            (fun ξ _ => hf_nn j ξ)
        rw [abs_of_nonneg hnn_int]
        have hsdiff_fin : volume (D j \ D (j + 1)) ≠ ⊤ :=
          ne_top_of_le_ne_top (hD_fin j) (measure_mono Set.sdiff_subset)
        calc (∫ ξ in D j \ D (j + 1), f j ξ)
            ≤ ∫ _ξ in D j \ D (j + 1), M_om :=
              MeasureTheory.setIntegral_mono_on
                (hint_j_Dj.mono_set Set.sdiff_subset)
                (integrableOn_const (hs := hsdiff_fin) (C := M_om))
                ((hD_meas j).diff (hD_meas (j + 1)))
                (fun ξ hξ =>
                  (normShavedYArea_le_omegaZeroArea B H _ ξ ζ
                    (hD1_om ξ (hDj_D1 hξ.1)).1).trans (hD1_om ξ (hDj_D1 hξ.1)).2)
          _ = MeasureTheory.volume.real (D j \ D (j + 1)) * M_om := by
              rw [MeasureTheory.setIntegral_const, smul_eq_mul]
          _ = M_om * (MeasureTheory.volume.real (D j) - MeasureTheory.volume.real (D (j + 1))) := by
              rw [MeasureTheory.measureReal_sdiff hsub_j (hD_meas (j + 1)) (hD_fin j), mul_comm]
      rw [hdiff_eq]
      exact (abs_sub _ _).trans (add_le_add hterm1 hterm2)
    -- Pointwise variation bound on `D 1` via `abs_normShavedYArea_sub_le` + telescoping
    have hpt_var_D1 : ∀ ξ ∈ D 1,
        (∑ j ∈ Finset.Icc 1 (N₁ - 1), |f (j + 1) ξ - f j ξ|) ≤ 2 * M_om := by
      intro ξ hξ
      obtain ⟨hfin_om, hom_le⟩ := hD1_om ξ hξ
      have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 N₁ := Finset.mem_Icc.mpr ⟨le_rfl, hN1_pos⟩
      have hs_D1 : S_cut 1 ≤ |sQuadReal ζ ξ| := hξ.2.2.2
      have hs_ge1 : 1 ≤ |sQuadReal ζ ξ| := (hS_ge1 1 h1_mem).trans hs_D1
      -- Check `0 < hypScaleE (E₀ n) (c_inv n) ξ ζ` on `D 1` for every `1 ≤ n ≤ N₁`!
      -- Notice: `1 ≤ E₀ n + c_inv n * S_cut n`. Wait: what if `S_cut n > |sQuadReal ζ ξ|`?
      -- If `E₀ n ≥ 1` (Branch 1), `hypScaleE ≥ E₀ n ≥ 1 > 0`!
      -- If `E₀ n < 1` (Branch 2, where `E₀ n = 0`), `c_inv n * S_cut n ≥ 1 - E₀ n > 0`, so `c_inv n > 0` and `|sQuadReal ζ ξ| ≥ 1 > 0`, hence `hypScaleE > 0`!
      have hE_pos_D1 : ∀ n ∈ Finset.Icc 1 N₁, 0 < hypScaleE (E₀ n) (c_inv n) ξ ζ := by
        intro n hn
        unfold hypScaleE
        have hE0 := hE₀_nn n hn
        have hc0 := hc_nn n hn
        have hge1 := hE_ge1 n hn
        by_cases hE_pos : 0 < E₀ n
        · have : 0 ≤ c_inv n * |sQuadReal ζ ξ| := mul_nonneg hc0 (abs_nonneg _)
          linarith
        · have hE_zero : E₀ n = 0 := le_antisymm (le_of_not_gt hE_pos) hE0
          have hcS : 1 ≤ c_inv n * S_cut n := by linarith
          have hc_pos : 0 < c_inv n := by
            by_contra hnp
            have hc_z : c_inv n = 0 := le_antisymm (le_of_not_gt hnp) hc0
            rw [hc_z, zero_mul] at hcS; linarith
          have : 0 < c_inv n * |sQuadReal ζ ξ| := mul_pos hc_pos (lt_of_lt_of_le zero_lt_one hs_ge1)
          linarith
      rcases hE_dir with hinc_dir | hdec_dir
      · -- Increasing `E` branch
        have hstep_pt : ∀ j ∈ Finset.Icc 1 (N₁ - 1),
            |f (j + 1) ξ - f j ξ| ≤
              (incShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ -
                incShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ) +
              (decShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ -
                decShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ) := by
          intro j hj
          obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
          obtain ⟨hdE, hdc⟩ := hinc_dir j hj
          have hEj_le : hypScaleE (E₀ j) (c_inv j) ξ ζ ≤
              hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ := by
            unfold hypScaleE
            exact add_le_add hdE (mul_le_mul_of_nonneg_right hdc (abs_nonneg _))
          exact abs_normShavedYArea_sub_le
            (hE_pos_D1 j (Finset.mem_Icc.mpr ⟨hj1, by omega⟩)) hEj_le ξ ζ hfin_om
        calc (∑ j ∈ Finset.Icc 1 (N₁ - 1), |f (j + 1) ξ - f j ξ|)
            ≤ (∑ j ∈ Finset.Icc 1 (N₁ - 1),
                (incShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ -
                  incShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ)) +
              (∑ j ∈ Finset.Icc 1 (N₁ - 1),
                (decShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ -
                  decShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ)) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hstep_pt
          _ = (incShavedYArea B H (hypScaleE (E₀ N₁) (c_inv N₁) ξ ζ) ξ ζ -
                incShavedYArea B H (hypScaleE (E₀ 1) (c_inv 1) ξ ζ) ξ ζ) +
              (decShavedYArea B H (hypScaleE (E₀ 1) (c_inv 1) ξ ζ) ξ ζ -
                decShavedYArea B H (hypScaleE (E₀ N₁) (c_inv N₁) ξ ζ) ξ ζ) := by
              have ht1 := sum_Icc_sub_succ_eq hN1_pos
                (fun n => -incShavedYArea B H (hypScaleE (E₀ n) (c_inv n) ξ ζ) ξ ζ)
              have ht2 := sum_Icc_sub_succ_eq hN1_pos
                (fun n => decShavedYArea B H (hypScaleE (E₀ n) (c_inv n) ξ ζ) ξ ζ)
              have he1 :
                  (∑ j ∈ Finset.Icc 1 (N₁ - 1),
                    (incShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ -
                      incShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ)) =
                  ∑ j ∈ Finset.Icc 1 (N₁ - 1),
                    ((-incShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ) -
                      (-incShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ)) :=
                Finset.sum_congr rfl fun _ _ => by ring
              rw [he1, ht1, ht2]; ring
          _ ≤ omegaZeroArea H ξ ζ + omegaZeroArea H ξ ζ := by
              have h1 := incShavedYArea_le_omegaZeroArea B H
                (hypScaleE (E₀ N₁) (c_inv N₁) ξ ζ) ξ ζ hfin_om
              have h2 : 0 ≤ incShavedYArea B H (hypScaleE (E₀ 1) (c_inv 1) ξ ζ) ξ ζ :=
                MeasureTheory.measureReal_nonneg
              have h3 := decShavedYArea_le_omegaZeroArea B H
                (hypScaleE (E₀ 1) (c_inv 1) ξ ζ) ξ ζ hfin_om
              have h4 : 0 ≤ decShavedYArea B H (hypScaleE (E₀ N₁) (c_inv N₁) ξ ζ) ξ ζ :=
                MeasureTheory.measureReal_nonneg
              linarith
          _ ≤ 2 * M_om := by linarith only [hom_le]
      · -- Decreasing `E` branch
        have hstep_pt : ∀ j ∈ Finset.Icc 1 (N₁ - 1),
            |f (j + 1) ξ - f j ξ| ≤
              (incShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ -
                incShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ) +
              (decShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ -
                decShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ) := by
          intro j hj
          obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
          obtain ⟨hdE, hdc⟩ := hdec_dir j hj
          have hEj_le : hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ ≤
              hypScaleE (E₀ j) (c_inv j) ξ ζ := by
            unfold hypScaleE
            exact add_le_add hdE (mul_le_mul_of_nonneg_right hdc (abs_nonneg _))
          rw [abs_sub_comm]
          exact abs_normShavedYArea_sub_le
            (hE_pos_D1 (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hEj_le ξ ζ hfin_om
        calc (∑ j ∈ Finset.Icc 1 (N₁ - 1), |f (j + 1) ξ - f j ξ|)
            ≤ (∑ j ∈ Finset.Icc 1 (N₁ - 1),
                (incShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ -
                  incShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ)) +
              (∑ j ∈ Finset.Icc 1 (N₁ - 1),
                (decShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ -
                  decShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ)) := by
              rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hstep_pt
          _ = (incShavedYArea B H (hypScaleE (E₀ 1) (c_inv 1) ξ ζ) ξ ζ -
                incShavedYArea B H (hypScaleE (E₀ N₁) (c_inv N₁) ξ ζ) ξ ζ) +
              (decShavedYArea B H (hypScaleE (E₀ N₁) (c_inv N₁) ξ ζ) ξ ζ -
                decShavedYArea B H (hypScaleE (E₀ 1) (c_inv 1) ξ ζ) ξ ζ) := by
              have ht1 := sum_Icc_sub_succ_eq hN1_pos
                (fun n => incShavedYArea B H (hypScaleE (E₀ n) (c_inv n) ξ ζ) ξ ζ)
              have ht2 := sum_Icc_sub_succ_eq hN1_pos
                (fun n => -decShavedYArea B H (hypScaleE (E₀ n) (c_inv n) ξ ζ) ξ ζ)
              have he2 :
                  (∑ j ∈ Finset.Icc 1 (N₁ - 1),
                    (decShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ -
                      decShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ)) =
                  ∑ j ∈ Finset.Icc 1 (N₁ - 1),
                    ((-decShavedYArea B H (hypScaleE (E₀ j) (c_inv j) ξ ζ) ξ ζ) -
                      (-decShavedYArea B H (hypScaleE (E₀ (j + 1)) (c_inv (j + 1)) ξ ζ) ξ ζ)) :=
                Finset.sum_congr rfl fun _ _ => by ring
              rw [ht1, he2, ht2]; ring
          _ ≤ omegaZeroArea H ξ ζ + omegaZeroArea H ξ ζ := by
              have h1 := incShavedYArea_le_omegaZeroArea B H
                (hypScaleE (E₀ 1) (c_inv 1) ξ ζ) ξ ζ hfin_om
              have h2 : 0 ≤ incShavedYArea B H (hypScaleE (E₀ N₁) (c_inv N₁) ξ ζ) ξ ζ :=
                MeasureTheory.measureReal_nonneg
              have h3 := decShavedYArea_le_omegaZeroArea B H
                (hypScaleE (E₀ N₁) (c_inv N₁) ξ ζ) ξ ζ hfin_om
              have h4 : 0 ≤ decShavedYArea B H (hypScaleE (E₀ 1) (c_inv 1) ξ ζ) ξ ζ :=
                MeasureTheory.measureReal_nonneg
              linarith
          _ ≤ 2 * M_om := by linarith only [hom_le]
    -- Combine both sums over `j ∈ Icc 1 (N₁ - 1)`
    have hint_sum_D1 :
        (∑ j ∈ Finset.Icc 1 (N₁ - 1), ∫ ξ in D 1, |f (j + 1) ξ - f j ξ|) ≤
          2 * M_om * MeasureTheory.volume.real (D 1) := by
      have habs_int : ∀ j ∈ Finset.Icc 1 (N₁ - 1),
          IntegrableOn (fun ξ => |f (j + 1) ξ - f j ξ|) (D 1) volume :=
        fun j _ => ((hf_int_D1 (j + 1)).sub (hf_int_D1 j)).norm
      rw [← integral_finsetSum (Finset.Icc 1 (N₁ - 1)) habs_int]
      calc (∫ ξ in D 1, ∑ j ∈ Finset.Icc 1 (N₁ - 1), |f (j + 1) ξ - f j ξ|)
          ≤ ∫ _ξ in D 1, (2 * M_om) :=
            MeasureTheory.setIntegral_mono_on
              (integrable_finsetSum (Finset.Icc 1 (N₁ - 1)) habs_int)
              (integrableOn_const (hs := hD_fin 1) (C := 2 * M_om))
              (hD_meas 1) hpt_var_D1
        _ = 2 * M_om * MeasureTheory.volume.real (D 1) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    have hvol_tel :
        (∑ j ∈ Finset.Icc 1 (N₁ - 1),
          M_om * (MeasureTheory.volume.real (D j) - MeasureTheory.volume.real (D (j + 1)))) ≤
        M_om * MeasureTheory.volume.real (D 1) := by
      rw [← Finset.mul_sum, sum_Icc_sub_succ_eq hN1_pos (fun n => MeasureTheory.volume.real (D n))]
      have hnn : 0 ≤ MeasureTheory.volume.real (D N₁) := MeasureTheory.measureReal_nonneg
      exact mul_le_mul_of_nonneg_left (by linarith) (by dsimp [M_om]; positivity)
    have hD1_vol : MeasureTheory.volume.real (D 1) ≤ 16 * ((X_lo : ℝ) ^ 2) :=
      (MeasureTheory.measureReal_mono (hD_sub_Box 1) hBox_fin).trans hBox_real
    calc (∑ j ∈ Finset.Icc 1 (N₁ - 1), _)
        ≤ (∑ j ∈ Finset.Icc 1 (N₁ - 1), ∫ ξ in D 1, |f (j + 1) ξ - f j ξ|) +
            (∑ j ∈ Finset.Icc 1 (N₁ - 1),
              M_om * (MeasureTheory.volume.real (D j) - MeasureTheory.volume.real (D (j + 1)))) := by
          rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hstep_le
      _ ≤ 2 * M_om * MeasureTheory.volume.real (D 1) +
            M_om * MeasureTheory.volume.real (D 1) := add_le_add hint_sum_D1 hvol_tel
      _ = 3 * M_om * MeasureTheory.volume.real (D 1) := by ring
      _ ≤ 3 * M_om * (16 * ((X_lo : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hD1_vol (by dsimp [M_om]; positivity)
      _ = (4608 * B * Real.log B) / ((Z_lo : ℝ) ^ 2) := by
          dsimp [M_om]
          have hX2_ne : ((X_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hX_pos.ne'
          have hZ2_ne : ((Z_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hZ_pos.ne'
          rw [mul_div_assoc', div_mul_eq_mul_div,
              div_eq_div_iff (mul_ne_zero hX2_ne hZ2_ne) hZ2_ne]
          ring
      _ ≤ (4800 * B * Real.log B) / ((Z_lo : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right
            (by have : 0 ≤ B * Real.log B := (by positivity); linarith)
            (sq_nonneg _)
  · have hempty : Finset.Icc 1 (N₁ - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]
    positivity



/-- **`z`-Shift Lipschitz Perturbation Bound for `xContZSlice`**:
Across any shift `‖z - z₀‖_∞ ≤ Z_lo / (log B)²⁵` with `Z_lo ≤ ‖z₀‖_∞` and `Z_lo ≤ ‖z‖_∞`,
`|xContZSlice z - xContZSlice z₀| ≤ (10^6 * B) / (Z_lo² * (log B)⁶)`. -/
theorem abs_xContZSlice_sub_of_z_shift_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo : ℕ}
    (hX_lo : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_lo : 2 ≤ Z_lo)
    {E₀ c_inv S_cut : ℝ}
    (hE₀_nn : 0 ≤ E₀) (hc_nn : 0 ≤ c_inv)
    (_hS_nn : 0 ≤ S_cut) (hE_ge1 : 1 ≤ E₀ + c_inv * S_cut)
    {z₀ z : ℤ × ℤ}
    (hz₀_lo : Z_lo ≤ MaxNorm2 z₀) (hz_lo : Z_lo ≤ MaxNorm2 z)
    (hshift : realNorm2 (intCast2 z - intCast2 z₀) ≤ (Z_lo : ℝ) / ((Real.log B) ^ 25)) :
    |xContZSlice B X_lo X_hi E₀ c_inv S_cut z -
      xContZSlice B X_lo X_hi E₀ c_inv S_cut z₀| ≤
      ((10 : ℝ) ^ 6 * B) / (((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 6)) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  let L := Real.log B
  let H : ℝ := (Nat.floor B : ℝ)
  have hH_pos : 0 < H := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr this)
  have hH_le_B : H ≤ B := Nat.floor_le hB_pos.le
  have hH_hi : H ≤ 2 * B := hH_le_B.trans (by linarith)
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_lo
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hXhi_r : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
  let ζ₀ : ℝ × ℝ := intCast2 z₀
  let ζ : ℝ × ℝ := intCast2 z
  have hζ₀_lo : (Z_lo : ℝ) ≤ realNorm2 ζ₀ := by
    dsimp [ζ₀]; rw [realNorm2_intCast2]; exact_mod_cast hz₀_lo
  have hζ_lo : (Z_lo : ℝ) ≤ realNorm2 ζ := by
    dsimp [ζ]; rw [realNorm2_intCast2]; exact_mod_cast hz_lo
  have hζ₀_ge2 : 2 ≤ realNorm2 ζ₀ := (by exact_mod_cast hZ_lo : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ₀_lo
  have hζ_ge2 : 2 ≤ realNorm2 ζ := (by exact_mod_cast hZ_lo : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo
  let ε : ℝ := 1 / (L ^ 7)
  let X_min : ℝ := (X_lo : ℝ) / (L ^ 7)
  let S_min : ℝ := (((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) / (L ^ 15)
  let δ_z : ℝ := (Z_lo : ℝ) / (L ^ 25)
  let Δ_S : ℝ := 8 * ((X_lo : ℝ) ^ 2) * δ_z
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_hi : ε ≤ 1 / 16 := by
    dsimp [ε]
    refine div_le_div_of_nonneg_left zero_le_one (by norm_num) ?_
    have h32_7 : (16 : ℝ) ≤ (32 : ℝ) ^ 7 := by norm_num
    exact h32_7.trans (pow_le_pow_left₀ (by norm_num) hL 7)
  have hXm_pos : 0 < X_min := by dsimp [X_min]; positivity
  have hSm_pos : 0 < S_min := by dsimp [S_min]; positivity
  have hδ_pos : 0 < δ_z := by dsimp [δ_z]; positivity
  have hΔ_nn : 0 ≤ Δ_S := by dsimp [Δ_S]; positivity
  let BoxX : Set (ℝ × ℝ) := Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) ×ˢ Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ)
  have hBox_meas : MeasurableSet BoxX := measurableSet_Icc.prod measurableSet_Icc
  have hBox_vol : volume BoxX =
      ENNReal.ofReal (2 * (X_hi : ℝ)) * ENNReal.ofReal (2 * (X_hi : ℝ)) := by
    dsimp [BoxX]; rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; ring_nf
  have hBox_fin : volume BoxX ≠ ⊤ := by
    rw [hBox_vol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have hBox_real : MeasureTheory.volume.real BoxX ≤ 16 * ((X_lo : ℝ) ^ 2) := by
    have hv : MeasureTheory.volume.real BoxX = 4 * ((X_hi : ℝ) ^ 2) := by
      rw [MeasureTheory.measureReal_def, hBox_vol, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (by positivity)]
      ring
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hXhi_r 2
    linarith only [hv, hsq]
  let D₀ : Set (ℝ × ℝ) := contXSliceSet X_lo X_hi S_cut ζ₀
  let D₁ : Set (ℝ × ℝ) := contXSliceSet X_lo X_hi S_cut ζ
  have hD₀_meas : MeasurableSet D₀ := measurableSet_contXSliceSet X_lo X_hi S_cut ζ₀
  have hD₁_meas : MeasurableSet D₁ := measurableSet_contXSliceSet X_lo X_hi S_cut ζ
  have hD₀_sub : D₀ ⊆ BoxX := fun ξ ⟨_, _, hhi, _⟩ =>
    ⟨abs_le.mp ((le_max_left _ _).trans hhi), abs_le.mp ((le_max_right _ _).trans hhi)⟩
  have hD₁_sub : D₁ ⊆ BoxX := fun ξ ⟨_, _, hhi, _⟩ =>
    ⟨abs_le.mp ((le_max_left _ _).trans hhi), abs_le.mp ((le_max_right _ _).trans hhi)⟩
  let g₀ (ξ : ℝ × ℝ) : ℝ := normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ₀) ξ ζ₀
  let g₁ (ξ : ℝ × ℝ) : ℝ := normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ
  let F₀ : (ℝ × ℝ) → ℝ := D₀.indicator g₀
  let F₁ : (ℝ × ℝ) → ℝ := D₁.indicator g₁
  let M_sup : ℝ := (64 * B * L) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  let C_good : ℝ := (8000 * B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * (L ^ 6))
  have hg₀_nn : ∀ ξ, 0 ≤ g₀ ξ := fun ξ => by
    dsimp [g₀]; unfold normShavedYArea; split_ifs with hE
    · exact div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE.le
    · exact le_rfl
  have hg₁_nn : ∀ ξ, 0 ≤ g₁ ξ := fun ξ => by
    dsimp [g₁]; unfold normShavedYArea; split_ifs with hE
    · exact div_nonneg (contShavedYArea_nonneg _ _ _ _ _) hE.le
    · exact le_rfl
  have hF₀_bounds : ∀ ξ, 0 ≤ F₀ ξ ∧ F₀ ξ ≤ M_sup := fun ξ => by
    dsimp [F₀]
    by_cases hξ : ξ ∈ D₀
    · rw [Set.indicator_of_mem hξ]
      refine ⟨hg₀_nn ξ, ?_⟩
      have hξ1 : 1 ≤ realNorm2 ξ :=
        (by exact_mod_cast hX_lo : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ.2.1.le
      calc g₀ ξ ≤ (64 * H * L) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ₀) ^ 2) :=
            normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ₀_ge2
        _ ≤ M_sup :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hH_le_B (by norm_num)) hL_pos.le)
              (by positivity)
              (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ.2.1.le 2)
                (pow_le_pow_left₀ (by positivity) hζ₀_lo 2) (by positivity) (by positivity))
    · rw [Set.indicator_of_notMem hξ]; exact ⟨le_rfl, by dsimp [M_sup]; positivity⟩
  have hF₁_bounds : ∀ ξ, 0 ≤ F₁ ξ ∧ F₁ ξ ≤ M_sup := fun ξ => by
    dsimp [F₁]
    by_cases hξ : ξ ∈ D₁
    · rw [Set.indicator_of_mem hξ]
      refine ⟨hg₁_nn ξ, ?_⟩
      have hξ1 : 1 ≤ realNorm2 ξ :=
        (by exact_mod_cast hX_lo : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ.2.1.le
      calc g₁ ξ ≤ (64 * H * L) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
            normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ_ge2
        _ ≤ M_sup :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hH_le_B (by norm_num)) hL_pos.le)
              (by positivity)
              (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ.2.1.le 2)
                (pow_le_pow_left₀ (by positivity) hζ_lo 2) (by positivity) (by positivity))
    · rw [Set.indicator_of_notMem hξ]; exact ⟨le_rfl, by dsimp [M_sup]; positivity⟩
  have hF₀_int : IntegrableOn F₀ BoxX volume := by
    have hm : Measurable F₀ :=
      ((measurable_normShavedYArea B H).comp
        (((measurable_hypScaleE E₀ c_inv).comp (measurable_id.prodMk measurable_const)).prodMk
          (measurable_id.prodMk measurable_const))).indicator hD₀_meas
    refine Integrable.mono' (integrableOn_const (hs := hBox_fin) (C := M_sup))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBox_meas] with ξ _
    rw [Real.norm_eq_abs, abs_of_nonneg (hF₀_bounds ξ).1]
    exact (hF₀_bounds ξ).2
  have hF₁_int : IntegrableOn F₁ BoxX volume := by
    have hm : Measurable F₁ :=
      ((measurable_normShavedYArea B H).comp
        (((measurable_hypScaleE E₀ c_inv).comp (measurable_id.prodMk measurable_const)).prodMk
          (measurable_id.prodMk measurable_const))).indicator hD₁_meas
    refine Integrable.mono' (integrableOn_const (hs := hBox_fin) (C := M_sup))
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hBox_meas] with ξ _
    rw [Real.norm_eq_abs, abs_of_nonneg (hF₁_bounds ξ).1]
    exact (hF₁_bounds ξ).2
  have hdiff_int_eq :
      xContZSlice B X_lo X_hi E₀ c_inv S_cut z -
        xContZSlice B X_lo X_hi E₀ c_inv S_cut z₀ =
      ∫ ξ in BoxX, (F₁ ξ - F₀ ξ) := by
    have h0 : xContZSlice B X_lo X_hi E₀ c_inv S_cut z₀ = ∫ ξ in BoxX, F₀ ξ := by
      unfold xContZSlice; dsimp [F₀, g₀, D₀]
      rw [MeasureTheory.setIntegral_indicator hD₀_meas, Set.inter_eq_self_of_subset_right hD₀_sub]
    have h1 : xContZSlice B X_lo X_hi E₀ c_inv S_cut z = ∫ ξ in BoxX, F₁ ξ := by
      unfold xContZSlice; dsimp [F₁, g₁, D₁]
      rw [MeasureTheory.setIntegral_indicator hD₁_meas, Set.inter_eq_self_of_subset_right hD₁_sub]
    rw [h0, h1, ← MeasureTheory.integral_sub hF₁_int hF₀_int]
  -- Define the 5 thin bad subsets of `BoxX`
  let Bad_ax1 : Set (ℝ × ℝ) := Set.Icc (-X_min) X_min ×ˢ Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ)
  let Bad_ax2 : Set (ℝ × ℝ) := Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) ×ˢ Set.Icc (-X_min) X_min
  let Bad_s0 : Set (ℝ × ℝ) :=
    { ξ : ℝ × ℝ | realNorm2 ξ ≤ (X_hi : ℝ) ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
      |sQuadReal ζ₀ ξ - 0| ≤ 2 * S_min }
  let Bad_sp : Set (ℝ × ℝ) :=
    { ξ : ℝ × ℝ | realNorm2 ξ ≤ (X_hi : ℝ) ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
      |sQuadReal ζ₀ ξ - S_cut| ≤ Δ_S }
  let Bad_sm : Set (ℝ × ℝ) :=
    { ξ : ℝ × ℝ | realNorm2 ξ ≤ (X_hi : ℝ) ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
      |sQuadReal ζ₀ ξ - (-S_cut)| ≤ Δ_S }
  let Bad : Set (ℝ × ℝ) := Bad_ax1 ∪ Bad_ax2 ∪ Bad_s0 ∪ Bad_sp ∪ Bad_sm
  have hcont_norm : Continuous (realNorm2 : ℝ × ℝ → ℝ) :=
    continuous_fst.abs.max continuous_snd.abs
  have hmeas_strip : ∀ (A Δ : ℝ), MeasurableSet
      { ξ : ℝ × ℝ | realNorm2 ξ ≤ (X_hi : ℝ) ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
        |sQuadReal ζ₀ ξ - A| ≤ Δ } := fun A Δ => by
    have hcsq : Continuous fun ξ : ℝ × ℝ => |sQuadReal ζ₀ ξ - A| := by
      unfold sQuadReal
      exact ((continuous_const.mul (continuous_fst.pow 2)).sub
        (continuous_const.mul (continuous_snd.pow 2)) |>.sub continuous_const).abs
    exact (isClosed_le hcont_norm continuous_const).measurableSet.inter
      ((isClosed_le continuous_const continuous_fst.abs).measurableSet.inter
        ((isClosed_le continuous_const continuous_snd.abs).measurableSet.inter
          (isClosed_le hcsq continuous_const).measurableSet))
  have hBad_meas : MeasurableSet Bad :=
    ((((measurableSet_Icc.prod measurableSet_Icc).union
      (measurableSet_Icc.prod measurableSet_Icc)).union
      (hmeas_strip 0 (2 * S_min))).union
      (hmeas_strip S_cut Δ_S)).union
      (hmeas_strip (-S_cut) Δ_S)
  -- Bound `volume Bad`
  have hBad_vol : MeasureTheory.volume.real (BoxX ∩ Bad) ≤
      (400 * ((X_lo : ℝ) ^ 2)) / (L ^ 7) := by
    have hfin_inter : volume (BoxX ∩ Bad) ≠ ⊤ :=
      ne_top_of_le_ne_top hBox_fin (measure_mono Set.inter_subset_left)
    have h1 : volume Bad_ax1 ≤ ENNReal.ofReal ((16 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) := by
      dsimp [Bad_ax1]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by linarith [hXm_pos])]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [X_min]
      have h2X : (X_hi : ℝ) - -(X_hi : ℝ) ≤ 4 * (X_lo : ℝ) := by linarith only [hXhi_r]
      calc ((((X_lo : ℝ) / (L ^ 7)) - -((X_lo : ℝ) / (L ^ 7))) *
              ((X_hi : ℝ) - -(X_hi : ℝ)))
          ≤ ((2 * (X_lo : ℝ)) / (L ^ 7)) * (4 * (X_lo : ℝ)) := by
            refine mul_le_mul (le_of_eq (by ring)) h2X ?_ (by positivity)
            have : (0 : ℝ) ≤ (X_hi : ℝ) := Nat.cast_nonneg _
            linarith
        _ ≤ (16 * ((X_lo : ℝ) ^ 2)) / (L ^ 7) := by
            rw [div_mul_eq_mul_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have : 0 ≤ (X_lo : ℝ) ^ 2 := sq_nonneg _
            nlinarith only [this]
    have h2 : volume Bad_ax2 ≤ ENNReal.ofReal ((16 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) := by
      dsimp [Bad_ax2]
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
          ← ENNReal.ofReal_mul (by have : (0 : ℝ) ≤ X_hi := Nat.cast_nonneg _; linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      dsimp [X_min]
      have h2X : (X_hi : ℝ) - -(X_hi : ℝ) ≤ 4 * (X_lo : ℝ) := by linarith only [hXhi_r]
      calc (((X_hi : ℝ) - -(X_hi : ℝ)) *
              (((X_lo : ℝ) / (L ^ 7)) - -((X_lo : ℝ) / (L ^ 7))))
          ≤ (4 * (X_lo : ℝ)) * ((2 * (X_lo : ℝ)) / (L ^ 7)) :=
            mul_le_mul h2X (le_of_eq (by ring)) (by have : 0 ≤ (X_lo : ℝ) / (L ^ 7) := (by positivity); linarith) (by positivity)
        _ ≤ (16 * ((X_lo : ℝ) ^ 2)) / (L ^ 7) := by
            rw [mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have : 0 ≤ (X_lo : ℝ) ^ 2 := sq_nonneg _
            nlinarith only [this]
    have hstrip_ofReal : ∀ {A Δ : ℝ} (hΔ0 : 0 ≤ Δ),
        volume { ξ : ℝ × ℝ | realNorm2 ξ ≤ (X_hi : ℝ) ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
          |sQuadReal ζ₀ ξ - A| ≤ Δ } ≤
        ENNReal.ofReal ((8 * (X_hi : ℝ) * Δ) / ((Z_lo : ℝ) * X_min)) := by
      intro A Δ hΔ0
      let S_st := { ξ : ℝ × ℝ | realNorm2 ξ ≤ (X_hi : ℝ) ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
        |sQuadReal ζ₀ ξ - A| ≤ Δ }
      have hsub_st : S_st ⊆ BoxX := fun ξ ⟨hhi, _, _, _⟩ =>
        ⟨abs_le.mp ((le_max_left _ _).trans hhi), abs_le.mp ((le_max_right _ _).trans hhi)⟩
      have hfin_st : volume S_st ≠ ⊤ := ne_top_of_le_ne_top hBox_fin (measure_mono hsub_st)
      have hr := volume_real_quad_sQuad_strip_le (A := A) hZ_pos hXm_pos
        (Nat.cast_nonneg X_hi) hΔ0 hζ₀_lo
      rw [← ENNReal.ofReal_toReal hfin_st]
      exact ENNReal.ofReal_le_ofReal hr
    have h3 : volume Bad_s0 ≤ ENNReal.ofReal ((32 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) := by
      refine (hstrip_ofReal (mul_nonneg zero_le_two hSm_pos.le)).trans (ENNReal.ofReal_le_ofReal ?_)
      have hnum : 8 * (X_hi : ℝ) * (2 * S_min) ≤ 32 * ((X_lo : ℝ) ^ 3) * (Z_lo : ℝ) / (L ^ 15) := by
        dsimp [S_min]
        calc 8 * (X_hi : ℝ) * (2 * ((((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) / (L ^ 15)))
            ≤ 8 * (2 * (X_lo : ℝ)) * (2 * ((((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) / (L ^ 15))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hXhi_r (by norm_num)) (by positivity)
          _ = (32 * ((X_lo : ℝ) ^ 3) * (Z_lo : ℝ)) / (L ^ 15) := by
              ring
      calc (8 * (X_hi : ℝ) * (2 * S_min)) / ((Z_lo : ℝ) * X_min)
          ≤ ((32 * ((X_lo : ℝ) ^ 3) * (Z_lo : ℝ)) / (L ^ 15)) / ((Z_lo : ℝ) * X_min) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (32 * ((X_lo : ℝ) ^ 2)) / (L ^ 8) := by
            dsimp [X_min]
            have h15 : L ^ 15 = (L ^ 8) * (L ^ 7) :=
              (pow_add_eq_r2 (m := 8) (n := 7) (k := 15) (by omega)).symm
            rw [mul_div_assoc', div_div_div_eq,
                div_eq_div_iff
                  (mul_ne_zero (pow_ne_zero 15 hL_pos.ne') (mul_ne_zero hZ_pos.ne' hX_pos.ne'))
                  (pow_ne_zero 8 hL_pos.ne'), h15]
            ring
        _ ≤ (32 * ((X_lo : ℝ) ^ 2)) / (L ^ 7) :=
            div_le_div₀ (by positivity) le_rfl (pow_pos hL_pos 7)
              (pow_le_pow_right₀ (a := L) (by linarith only [hL]) (by omega : 7 ≤ 8))
    have h45 : ∀ A : ℝ,
        volume { ξ : ℝ × ℝ | realNorm2 ξ ≤ (X_hi : ℝ) ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
          |sQuadReal ζ₀ ξ - A| ≤ Δ_S } ≤
        ENNReal.ofReal ((128 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) := fun A => by
      refine (hstrip_ofReal hΔ_nn).trans (ENNReal.ofReal_le_ofReal ?_)
      have hnum : 8 * (X_hi : ℝ) * Δ_S ≤ (128 * ((X_lo : ℝ) ^ 3) * (Z_lo : ℝ)) / (L ^ 25) := by
        dsimp [Δ_S, δ_z]
        calc 8 * (X_hi : ℝ) * (8 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) / (L ^ 25)))
            ≤ 8 * (2 * (X_lo : ℝ)) * (8 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) / (L ^ 25))) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hXhi_r (by norm_num)) (by positivity)
          _ = (128 * ((X_lo : ℝ) ^ 3) * (Z_lo : ℝ)) / (L ^ 25) := by
              ring
      calc (8 * (X_hi : ℝ) * Δ_S) / ((Z_lo : ℝ) * X_min)
          ≤ ((128 * ((X_lo : ℝ) ^ 3) * (Z_lo : ℝ)) / (L ^ 25)) / ((Z_lo : ℝ) * X_min) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (128 * ((X_lo : ℝ) ^ 2)) / (L ^ 18) := by
            dsimp [X_min]
            have h25 : L ^ 25 = (L ^ 18) * (L ^ 7) :=
              (pow_add_eq_r2 (m := 18) (n := 7) (k := 25) (by omega)).symm
            rw [mul_div_assoc', div_div_div_eq,
                div_eq_div_iff
                  (mul_ne_zero (pow_ne_zero 25 hL_pos.ne') (mul_ne_zero hZ_pos.ne' hX_pos.ne'))
                  (pow_ne_zero 18 hL_pos.ne'), h25]
            ring
        _ ≤ (128 * ((X_lo : ℝ) ^ 2)) / (L ^ 7) :=
            div_le_div₀ (by positivity) le_rfl (pow_pos hL_pos 7)
              (pow_le_pow_right₀ (a := L) (by linarith only [hL]) (by omega : 7 ≤ 18))
    have hBad_tot : volume (BoxX ∩ Bad) ≤ ENNReal.ofReal ((400 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) := by
      calc volume (BoxX ∩ Bad) ≤ volume Bad := measure_mono Set.inter_subset_right
        _ ≤ (((volume Bad_ax1 + volume Bad_ax2) + volume Bad_s0) + volume Bad_sp) + volume Bad_sm := by
            dsimp [Bad]
            exact (measure_union_le _ _).trans (add_le_add
              ((measure_union_le _ _).trans (add_le_add
                ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
                le_rfl))
              le_rfl)
        _ ≤ (((ENNReal.ofReal ((16 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) +
                ENNReal.ofReal ((16 * ((X_lo : ℝ) ^ 2)) / (L ^ 7))) +
                ENNReal.ofReal ((32 * ((X_lo : ℝ) ^ 2)) / (L ^ 7))) +
                ENNReal.ofReal ((128 * ((X_lo : ℝ) ^ 2)) / (L ^ 7))) +
                ENNReal.ofReal ((128 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) :=
            add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) (h45 S_cut)) (h45 (-S_cut))
        _ ≤ ENNReal.ofReal ((400 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rw [← add_div, ← add_div, ← add_div, ← add_div]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have : 0 ≤ (X_lo : ℝ) ^ 2 := sq_nonneg _
            linarith only [this]
    rw [MeasureTheory.measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hBad_tot
  -- Pointwise domination on `BoxX`: `|F₁ ξ - F₀ ξ| ≤ C_good + Bad.indicator (fun _ => M_sup) ξ`
  have hpt_dom : ∀ ξ ∈ BoxX,
      |F₁ ξ - F₀ ξ| ≤ C_good + Bad.indicator (fun _ => M_sup) ξ := by
    intro ξ hξ_box
    have hC_nn : 0 ≤ C_good := by dsimp [C_good]; positivity
    have hM_nn : 0 ≤ M_sup := by dsimp [M_sup]; positivity
    by_cases hBad_mem : ξ ∈ Bad
    · rw [Set.indicator_of_mem hBad_mem]
      obtain ⟨h0_nn, h0_hi⟩ := hF₀_bounds ξ
      obtain ⟨h1_nn, h1_hi⟩ := hF₁_bounds ξ
      have habs : |F₁ ξ - F₀ ξ| ≤ M_sup := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    · rw [Set.indicator_of_notMem hBad_mem, add_zero]
      by_cases hD_union : ξ ∈ D₀ ∨ ξ ∈ D₁
      · -- Show `ξ ∈ D₀ ∩ D₁` and apply `abs_normShavedYArea_sub_of_zeta_perturb`
        have hann : 0 < ξ.2 ∧ (X_lo : ℝ) < realNorm2 ξ ∧ realNorm2 ξ ≤ (X_hi : ℝ) := by
          rcases hD_union with h | h <;> exact ⟨h.1, h.2.1, h.2.2.1⟩
        have hξ1 : 1 ≤ realNorm2 ξ :=
          (by exact_mod_cast hX_lo : (1 : ℝ) ≤ (X_lo : ℝ)).trans hann.2.1.le
        have hξ_2X : realNorm2 ξ ≤ 2 * (X_lo : ℝ) := hann.2.2.trans hXhi_r
        have hnot_ax1 : ξ ∉ Bad_ax1 := fun h => hBad_mem (Or.inl (Or.inl (Or.inl (Or.inl h))))
        have hnot_ax2 : ξ ∉ Bad_ax2 := fun h => hBad_mem (Or.inl (Or.inl (Or.inl (Or.inr h))))
        have hnot_s0 : ξ ∉ Bad_s0 := fun h => hBad_mem (Or.inl (Or.inl (Or.inr h)))
        have hnot_sp : ξ ∉ Bad_sp := fun h => hBad_mem (Or.inl (Or.inr h))
        have hnot_sm : ξ ∉ Bad_sm := fun h => hBad_mem (Or.inr h)
        have hXm1 : X_min ≤ |ξ.1| := by
          by_contra hlt
          exact hnot_ax1 ⟨abs_le.mp (le_of_not_ge hlt), hξ_box.2⟩
        have hXm2 : X_min ≤ |ξ.2| := by
          by_contra hlt
          exact hnot_ax2 ⟨hξ_box.1, abs_le.mp (le_of_not_ge hlt)⟩
        have hs0_gt : 2 * S_min < |sQuadReal ζ₀ ξ| := by
          by_contra hle
          exact hnot_s0 ⟨hann.2.2, hXm1, hXm2, by rw [sub_zero]; exact not_lt.mp hle⟩
        have hs_diff : |sQuadReal ζ ξ - sQuadReal ζ₀ ξ| ≤ Δ_S := by
          have heq : sQuadReal ζ ξ - sQuadReal ζ₀ ξ =
              (ζ.2 - ζ₀.2) * (ξ.1 ^ 2) - (ζ.1 - ζ₀.1) * (ξ.2 ^ 2) := by
            unfold sQuadReal; ring
          have hd1 : |ζ.1 - ζ₀.1| ≤ δ_z := (le_max_left _ _).trans hshift
          have hd2 : |ζ.2 - ζ₀.2| ≤ δ_z := (le_max_right _ _).trans hshift
          have hx1 : ξ.1 ^ 2 ≤ (2 * (X_lo : ℝ)) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((le_max_left _ _).trans hξ_2X) 2
          have hx2 : ξ.2 ^ 2 ≤ (2 * (X_lo : ℝ)) ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((le_max_right _ _).trans hξ_2X) 2
          rw [heq]
          calc |(ζ.2 - ζ₀.2) * (ξ.1 ^ 2) - (ζ.1 - ζ₀.1) * (ξ.2 ^ 2)|
              ≤ |(ζ.2 - ζ₀.2) * (ξ.1 ^ 2)| + |(ζ.1 - ζ₀.1) * (ξ.2 ^ 2)| := abs_sub _ _
            _ = |ζ.2 - ζ₀.2| * (ξ.1 ^ 2) + |ζ.1 - ζ₀.1| * (ξ.2 ^ 2) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ξ.1), abs_of_nonneg (sq_nonneg ξ.2)]
            _ ≤ δ_z * ((2 * (X_lo : ℝ)) ^ 2) + δ_z * ((2 * (X_lo : ℝ)) ^ 2) :=
                add_le_add
                  (mul_le_mul hd2 hx1 (sq_nonneg _) hδ_pos.le)
                  (mul_le_mul hd1 hx2 (sq_nonneg _) hδ_pos.le)
            _ = Δ_S := by dsimp [Δ_S]; ring
        have habs_s_diff : |(|sQuadReal ζ ξ| - |sQuadReal ζ₀ ξ|)| ≤ Δ_S :=
          (abs_abs_sub_abs_le_abs_sub _ _).trans hs_diff
        have hnot_near_Scut : Δ_S < |(|sQuadReal ζ₀ ξ| - S_cut)| := by
          by_contra hle
          have hle' : |(|sQuadReal ζ₀ ξ| - S_cut)| ≤ Δ_S := not_lt.mp hle
          rcases le_or_gt 0 (sQuadReal ζ₀ ξ) with hnn | hneg
          · rw [abs_of_nonneg hnn] at hle'
            exact hnot_sp ⟨hann.2.2, hXm1, hXm2, hle'⟩
          · rw [abs_of_neg hneg] at hle'
            have : |sQuadReal ζ₀ ξ - (-S_cut)| ≤ Δ_S := by
              rw [show sQuadReal ζ₀ ξ - (-S_cut) = -(-sQuadReal ζ₀ ξ - S_cut) by ring, abs_neg]
              exact hle'
            exact hnot_sm ⟨hann.2.2, hXm1, hXm2, this⟩
        have hScut_both : S_cut ≤ |sQuadReal ζ₀ ξ| ∧ S_cut ≤ |sQuadReal ζ ξ| := by
          rcases hD_union with h0 | h1
          · refine ⟨h0.2.2.2, ?_⟩
            have hgt : Δ_S < |sQuadReal ζ₀ ξ| - S_cut := by
              rwa [abs_of_nonneg (sub_nonneg.mpr h0.2.2.2)] at hnot_near_Scut
            have hd := (abs_le.mp habs_s_diff).1
            linarith
          · have h0_ge : S_cut ≤ |sQuadReal ζ₀ ξ| := by
              by_contra hlt
              have hlt' : |sQuadReal ζ₀ ξ| < S_cut := not_le.mp hlt
              have hgt : Δ_S < S_cut - |sQuadReal ζ₀ ξ| := by
                have : |(|sQuadReal ζ₀ ξ| - S_cut)| = S_cut - |sQuadReal ζ₀ ξ| := by
                  rw [abs_sub_comm, abs_of_nonneg (by linarith)]
                rwa [this] at hnot_near_Scut
              have hd := (abs_le.mp habs_s_diff).2
              have := h1.2.2.2
              linarith
            exact ⟨h0_ge, h1.2.2.2⟩
        have hmem0 : ξ ∈ D₀ := ⟨hann.1, hann.2.1, hann.2.2, hScut_both.1⟩
        have hmem1 : ξ ∈ D₁ := ⟨hann.1, hann.2.1, hann.2.2, hScut_both.2⟩
        dsimp [F₀, F₁]
        rw [Set.indicator_of_mem hmem0, Set.indicator_of_mem hmem1]
        -- Verify the 4 perturbation hypotheses of `abs_normShavedYArea_sub_of_zeta_perturb`
        have hE_ge : 1 ≤ hypScaleE E₀ c_inv ξ ζ₀ := by
          unfold hypScaleE
          linarith [hE_ge1, mul_le_mul_of_nonneg_left hScut_both.1 hc_nn]
        have hL3_ge : (256 : ℝ) ≤ L ^ 3 := by
          calc (256 : ℝ) ≤ (32 : ℝ) ^ 3 := by norm_num
            _ ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
        have hδ_z_bound : δ_z ≤ (ε / 16) * realNorm2 ζ₀ := by
          have h1 : δ_z ≤ (ε / 16) * (Z_lo : ℝ) := by
            dsimp [δ_z, ε]
            have heq : ((1 / (L ^ 7)) / 16) * (Z_lo : ℝ) = (Z_lo : ℝ) / ((L ^ 7) * 16) := by
              ring
            rw [heq]
            refine div_le_div₀ hZ_pos.le le_rfl (by positivity) ?_
            have h18 : (16 : ℝ) ≤ L ^ 18 :=
              (by norm_num : (16 : ℝ) ≤ 256).trans
                (hL3_ge.trans (pow_le_pow_right₀ (a := L) (by linarith only [hL]) (by omega : 3 ≤ 18)))
            calc (L ^ 7) * 16 ≤ (L ^ 7) * (L ^ 18) :=
                  mul_le_mul_of_nonneg_left h18 (by positivity)
              _ = L ^ 25 := pow_add_eq_r2 (m := 7) (n := 18) (k := 25) (by omega)
          exact h1.trans (mul_le_mul_of_nonneg_left hζ₀_lo (by positivity))
        have hδ_S_bound : ((realNorm2 ξ) ^ 2 * δ_z) / S_min ≤ ε / 64 := by
          have hnum : (realNorm2 ξ) ^ 2 * δ_z ≤ (4 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) / (L ^ 25) := by
            dsimp [δ_z]
            rw [mul_div_assoc']
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hsq := pow_le_pow_left₀ (realNorm2_nonneg ξ) hξ_2X 2
            calc (realNorm2 ξ) ^ 2 * (Z_lo : ℝ)
                ≤ ((2 * (X_lo : ℝ)) ^ 2) * (Z_lo : ℝ) :=
                  mul_le_mul_of_nonneg_right hsq hZ_pos.le
              _ = 4 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ) := by ring
          calc ((realNorm2 ξ) ^ 2 * δ_z) / S_min
              ≤ ((4 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) / (L ^ 25)) / S_min :=
                div_le_div_of_nonneg_right hnum hSm_pos.le
            _ = 4 / (L ^ 10) := by
                dsimp [S_min]
                have h25 : L ^ 25 = (L ^ 10) * (L ^ 15) :=
                  (pow_add_eq_r2 (m := 10) (n := 15) (k := 25) (by omega)).symm
                rw [div_div_div_eq,
                    div_eq_div_iff
                      (mul_ne_zero (pow_ne_zero 25 hL_pos.ne')
                        (mul_ne_zero (pow_ne_zero 2 hX_pos.ne') hZ_pos.ne'))
                      (pow_ne_zero 10 hL_pos.ne'), h25]
                ring
            _ ≤ ε / 64 := by
                dsimp [ε]; rw [div_div]
                rw [div_le_div_iff₀ (pow_pos hL_pos 10) (by positivity)]
                have h10 : L ^ 10 = (L ^ 7) * (L ^ 3) :=
                  (pow_add_eq_r2 (m := 7) (n := 3) (k := 10) (by omega)).symm
                rw [h10]
                have hL7_nn : 0 ≤ L ^ 7 := pow_nonneg hL_pos.le 7
                nlinarith only [hL3_ge, hL7_nn]
        have hE_diff :
            |hypScaleE E₀ c_inv ξ ζ - hypScaleE E₀ c_inv ξ ζ₀| ≤
              (ε / 4) * hypScaleE E₀ c_inv ξ ζ₀ := by
          have heq_E : hypScaleE E₀ c_inv ξ ζ - hypScaleE E₀ c_inv ξ ζ₀ =
              c_inv * (|sQuadReal ζ ξ| - |sQuadReal ζ₀ ξ|) := by
            unfold hypScaleE; ring
          have hΔ_le_s : Δ_S ≤ (ε / 4) * |sQuadReal ζ₀ ξ| := by
            have h1 : Δ_S / S_min = 8 / (L ^ 10) := by
              dsimp [Δ_S, δ_z, S_min]
              have h25 : L ^ 25 = (L ^ 10) * (L ^ 15) :=
                (pow_add_eq_r2 (m := 10) (n := 15) (k := 25) (by omega)).symm
              rw [mul_div_assoc', div_div_div_eq,
                  div_eq_div_iff
                    (mul_ne_zero (pow_ne_zero 25 hL_pos.ne')
                      (mul_ne_zero (pow_ne_zero 2 hX_pos.ne') hZ_pos.ne'))
                    (pow_ne_zero 10 hL_pos.ne'), h25]
              ring
            have h2 : 8 / (L ^ 10) ≤ ε / 4 := by
              dsimp [ε]; rw [div_div]
              rw [div_le_div_iff₀ (pow_pos hL_pos 10) (by positivity)]
              have h10 : L ^ 10 = (L ^ 7) * (L ^ 3) :=
                (pow_add_eq_r2 (m := 7) (n := 3) (k := 10) (by omega)).symm
              rw [h10]
              have hL7_nn : 0 ≤ L ^ 7 := pow_nonneg hL_pos.le 7
              nlinarith only [hL3_ge, hL7_nn]
            have h3 : Δ_S ≤ (ε / 4) * S_min := by
              rw [← div_le_iff₀ hSm_pos, h1]; exact h2
            exact h3.trans (mul_le_mul_of_nonneg_left (by linarith only [hs0_gt, hSm_pos]) (by positivity))
          rw [heq_E, abs_mul, (abs_of_nonneg hc_nn : |c_inv| = _)]
          calc c_inv * |(|sQuadReal ζ ξ| - |sQuadReal ζ₀ ξ|)|
              ≤ c_inv * Δ_S := mul_le_mul_of_nonneg_left habs_s_diff hc_nn
            _ ≤ c_inv * ((ε / 4) * |sQuadReal ζ₀ ξ|) :=
                mul_le_mul_of_nonneg_left hΔ_le_s hc_nn
            _ = (ε / 4) * (c_inv * |sQuadReal ζ₀ ξ|) := by ring
            _ ≤ (ε / 4) * hypScaleE E₀ c_inv ξ ζ₀ := by
                unfold hypScaleE
                exact mul_le_mul_of_nonneg_left (by linarith only [hE₀_nn]) (by positivity)
        have hpert := abs_normShavedYArea_sub_of_zeta_perturb hB hH_pos hH_hi hE_ge hSm_pos
          hξ1 hζ₀_ge2 (by linarith only [hs0_gt, hSm_pos])
          hδ_pos.le hshift hε_pos hε_hi hδ_z_bound hδ_S_bound hE_diff
        refine hpert.trans ?_
        calc (8000 * ε * H * L) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ₀) ^ 2)
            ≤ (8000 * ε * B * L) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) :=
              div_le_div₀ (by positivity)
                (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hH_le_B (by positivity)) hL_pos.le)
                (by positivity)
                (mul_le_mul (pow_le_pow_left₀ (by positivity) hann.2.1.le 2)
                  (pow_le_pow_left₀ (by positivity) hζ₀_lo 2) (by positivity) (by positivity))
          _ = C_good := by
              dsimp [C_good, ε]
              have h7 : L ^ 7 = (L ^ 6) * L := by rw [← pow_succ]
              rw [mul_one_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_div,
                  div_eq_div_iff
                    (mul_ne_zero (pow_ne_zero 7 hL_pos.ne')
                      (mul_ne_zero (pow_ne_zero 2 hX_pos.ne') (pow_ne_zero 2 hZ_pos.ne')))
                    (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hX_pos.ne')
                      (pow_ne_zero 2 hZ_pos.ne')) (pow_ne_zero 6 hL_pos.ne')),
                  h7]
              ring
      · push Not at hD_union
        dsimp [F₀, F₁]
        rw [Set.indicator_of_notMem hD_union.1, Set.indicator_of_notMem hD_union.2,
            sub_zero, abs_zero]
        exact hC_nn
  -- Integrate the dominating bound over `BoxX`
  rw [hdiff_int_eq]
  have hind_int : IntegrableOn (Bad.indicator (fun _ => M_sup)) BoxX volume :=
    (integrableOn_const (hs := hBox_fin) (C := M_sup)).indicator hBad_meas
  calc |(∫ ξ in BoxX, (F₁ ξ - F₀ ξ))|
      ≤ ∫ ξ in BoxX, |F₁ ξ - F₀ ξ| := by
        simpa only [Real.norm_eq_abs] using
          MeasureTheory.norm_integral_le_integral_norm (fun ξ => F₁ ξ - F₀ ξ)
    _ ≤ ∫ ξ in BoxX, (C_good + Bad.indicator (fun _ => M_sup) ξ) :=
        MeasureTheory.setIntegral_mono_on
          ((hF₁_int.sub hF₀_int).norm)
          ((integrableOn_const (hs := hBox_fin) (C := C_good)).add hind_int)
          hBox_meas hpt_dom
    _ = C_good * MeasureTheory.volume.real BoxX +
          M_sup * MeasureTheory.volume.real (BoxX ∩ Bad) := by
        rw [MeasureTheory.integral_add (integrableOn_const (hs := hBox_fin) (C := C_good)) hind_int,
            MeasureTheory.setIntegral_const, smul_eq_mul,
            MeasureTheory.setIntegral_indicator hBad_meas,
            MeasureTheory.setIntegral_const, smul_eq_mul]
        ring
    _ ≤ C_good * (16 * ((X_lo : ℝ) ^ 2)) +
          M_sup * ((400 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) :=
        add_le_add
          (mul_le_mul_of_nonneg_left hBox_real (by dsimp [C_good]; positivity))
          (mul_le_mul_of_nonneg_left hBad_vol (by dsimp [M_sup]; positivity))
    _ = (153600 * B) / (((Z_lo : ℝ) ^ 2) * (L ^ 6)) := by
        dsimp [C_good, M_sup]
        have hX2_ne : ((X_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hX_pos.ne'
        have hZ2_ne : ((Z_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hZ_pos.ne'
        have hL6_ne : (L ^ 6) ≠ 0 := pow_ne_zero 6 hL_pos.ne'
        have hL7 : L ^ 7 = (L ^ 6) * L := by rw [← pow_succ]
        have ht1 :
            ((8000 * B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) * (L ^ 6))) *
              (16 * ((X_lo : ℝ) ^ 2)) =
            (128000 * B) / (((Z_lo : ℝ) ^ 2) * (L ^ 6)) := by
          rw [div_mul_eq_mul_div,
              div_eq_div_iff
                (mul_ne_zero (mul_ne_zero hX2_ne hZ2_ne) hL6_ne)
                (mul_ne_zero hZ2_ne hL6_ne)]
          ring
        have ht2 :
            ((64 * B * L) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))) *
              ((400 * ((X_lo : ℝ) ^ 2)) / (L ^ 7)) =
            (25600 * B) / (((Z_lo : ℝ) ^ 2) * (L ^ 6)) := by
          rw [div_mul_div_comm,
              div_eq_div_iff
                (mul_ne_zero (mul_ne_zero hX2_ne hZ2_ne) (pow_ne_zero 7 hL_pos.ne'))
                (mul_ne_zero hZ2_ne hL6_ne),
              hL7]
          ring
        rw [ht1, ht2, ← add_div]; ring
    _ ≤ ((10 : ℝ) ^ 6 * B) / (((Z_lo : ℝ) ^ 2) * (L ^ 6)) :=
        div_le_div_of_nonneg_right
          (by linarith only [hB_pos])
          (by positivity)

end TruthMines.FanoThreefold43Manin

end
