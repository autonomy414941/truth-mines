module

public import TruthMines.Results.FanoThreefold43Manin.XZRegime2Assembly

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

open scoped BigOperators Classical
open MeasureTheory

@[expose] public noncomputable section

namespace TruthMines.Results.FanoThreefold43Manin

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


/-! ## Section 4: Principal `u = 1` Shifted `z`-Grid Evaluation (Step R2-5) -/

/-- Global `O(B log B)` upper bound and nonnegativity for `contHypInt`. -/
lemma contHypInt_bounds {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi : ℕ}
    (hX_lo : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_lo : 2 ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (E₀ c_inv S_cut : ℝ) :
    0 ≤ contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut ∧
      contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut ≤ 16384 * B * Real.log B := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  let H : ℝ := (Nat.floor B : ℝ)
  have hH_pos : 0 < H := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr this)
  have hH_le_B : H ≤ B := Nat.floor_le hB_pos.le
  have hH_hi : H ≤ 2 * B := hH_le_B.trans (by linarith)
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_lo
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  let D_tot : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_cut ≤ |sQuadReal p.2 p.1| }
  have hS_meas : MeasurableSet { p : (ℝ × ℝ) × (ℝ × ℝ) | S_cut ≤ |sQuadReal p.2 p.1| } := by
    have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |sQuadReal p.2 p.1|) := by
      unfold sQuadReal
      have hx1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 := continuous_fst.comp continuous_fst
      have hx2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 := continuous_snd.comp continuous_fst
      have hz1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1 := continuous_fst.comp continuous_snd
      have hz2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2 := continuous_snd.comp continuous_snd
      exact ((hz2.mul (hx1.pow 2)).sub (hz1.mul (hx2.pow 2))).abs
    exact isClosed_le continuous_const hcont |>.measurableSet
  have hD_meas : MeasurableSet D_tot :=
    (measurableSet_contDyadXZBox X_lo X_hi Z_lo Z_hi).inter hS_meas
  refine ⟨MeasureTheory.setIntegral_nonneg hD_meas (fun _ _ => normShavedYArea_nonneg _ _ _ _ _), ?_⟩
  let BoxXZ : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    contHalfPlaneAnnulus X_lo X_hi ×ˢ contHalfPlaneAnnulus Z_lo Z_hi
  have hD_sub : D_tot ⊆ BoxXZ := fun ⟨ξ, ζ⟩ ⟨⟨hξ2, hζ2, hξ_lo, hξ_hi, hζ_lo, hζ_hi⟩, _⟩ =>
    ⟨⟨hξ2, hξ_lo, hξ_hi⟩, ⟨hζ2, hζ_lo, hζ_hi⟩⟩
  obtain ⟨hXann_fin, hXann_vol⟩ := volume_contHalfPlaneAnnulus_ne_top_and_le X_lo X_hi
  obtain ⟨hZann_fin, hZann_vol⟩ := volume_contHalfPlaneAnnulus_ne_top_and_le Z_lo Z_hi
  have hBox_vol_eq : volume BoxXZ =
      volume (contHalfPlaneAnnulus X_lo X_hi) * volume (contHalfPlaneAnnulus Z_lo Z_hi) := by
    dsimp [BoxXZ]; rw [Measure.volume_eq_prod, Measure.prod_prod]
  have hBox_fin : volume BoxXZ ≠ ⊤ := by
    rw [hBox_vol_eq]; exact ENNReal.mul_ne_top hXann_fin hZann_fin
  have hD_fin : volume D_tot ≠ ⊤ := ne_top_of_le_ne_top hBox_fin (measure_mono hD_sub)
  let M_sup : ℝ := (64 * B * Real.log B) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  have hpt : ∀ p ∈ D_tot,
      normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2 ≤ M_sup := by
    rintro ⟨ξ, ζ⟩ ⟨⟨_, _, hξ_lo, _, hζ_lo, _⟩, _⟩
    have hξ1 : 1 ≤ realNorm2 ξ := (by exact_mod_cast hX_lo : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_lo.le
    have hζ2 : 2 ≤ realNorm2 ζ := (by exact_mod_cast hZ_lo : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo.le
    calc normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ
        ≤ (64 * H * Real.log B) / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
          normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2
      _ ≤ M_sup :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hH_le_B (by norm_num)) hL_pos.le)
            (by positivity)
            (mul_le_mul (pow_le_pow_left₀ (by positivity) hξ_lo.le 2)
              (pow_le_pow_left₀ (by positivity) hζ_lo.le 2) (by positivity) (by positivity))
  have hf_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2) :=
    (measurable_normShavedYArea B H).comp
      ((measurable_hypScaleE E₀ c_inv).prodMk measurable_id)
  have hInt : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2) D_tot volume := by
    refine Integrable.mono' (integrableOn_const (hs := hD_fin) (C := M_sup))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_meas] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (normShavedYArea_nonneg _ _ _ _ _)]
    exact hpt p hp
  have hBox_real_le : MeasureTheory.volume.real BoxXZ ≤
      256 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) := by
    have hXr : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
    have hZr : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
    have hX_vol : MeasureTheory.volume.real (contHalfPlaneAnnulus X_lo X_hi) ≤
        16 * ((X_lo : ℝ) ^ 2) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hXr 2
      linarith only [hXann_vol, hsq]
    have hZ_vol : MeasureTheory.volume.real (contHalfPlaneAnnulus Z_lo Z_hi) ≤
        16 * ((Z_lo : ℝ) ^ 2) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hZr 2
      linarith only [hZann_vol, hsq]
    have hv : MeasureTheory.volume.real BoxXZ =
        MeasureTheory.volume.real (contHalfPlaneAnnulus X_lo X_hi) *
          MeasureTheory.volume.real (contHalfPlaneAnnulus Z_lo Z_hi) := by
      rw [MeasureTheory.measureReal_def, MeasureTheory.measureReal_def,
          MeasureTheory.measureReal_def, hBox_vol_eq, ENNReal.toReal_mul]
    rw [hv]
    calc MeasureTheory.volume.real (contHalfPlaneAnnulus X_lo X_hi) *
            MeasureTheory.volume.real (contHalfPlaneAnnulus Z_lo Z_hi)
        ≤ (16 * ((X_lo : ℝ) ^ 2)) * (16 * ((Z_lo : ℝ) ^ 2)) :=
          mul_le_mul hX_vol hZ_vol MeasureTheory.measureReal_nonneg (by positivity)
      _ = 256 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2) := by ring
  unfold contHypInt
  change (∫ p in D_tot, normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2) ≤ _
  calc (∫ p in D_tot, normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2)
      ≤ ∫ _p in D_tot, M_sup :=
        MeasureTheory.setIntegral_mono_on hInt (integrableOn_const (hs := hD_fin) (C := M_sup))
          hD_meas hpt
    _ = MeasureTheory.volume.real D_tot * M_sup := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ ≤ (256 * ((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2)) * M_sup :=
        mul_le_mul_of_nonneg_right
          ((MeasureTheory.measureReal_mono hD_sub hBox_fin).trans hBox_real_le)
          (by dsimp [M_sup]; positivity)
    _ = 16384 * B * Real.log B := by
        dsimp [M_sup]
        have hX2_ne : ((X_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hX_pos.ne'
        have hZ2_ne : ((Z_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hZ_pos.ne'
        rw [mul_div_assoc', div_eq_iff (mul_ne_zero hX2_ne hZ2_ne)]
        ring

/-- Helper: Fubini integrability of `ξ ↦ ∫ ζ in contZSliceSet Z_lo Z_hi S_cut ξ, normShavedYArea ...`
on `contHalfPlaneAnnulus X_lo X_hi`. -/
private lemma integrableOn_zSliceInt {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi : ℕ} (hX_lo : 1 ≤ X_lo) (hZ_lo : 2 ≤ Z_lo)
    (E₀ c_inv S_cut : ℝ) :
    IntegrableOn
      (fun ξ : ℝ × ℝ =>
        ∫ ζ in contZSliceSet Z_lo Z_hi S_cut ξ,
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ ζ) ξ ζ)
      (contHalfPlaneAnnulus X_lo X_hi) volume := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  let H : ℝ := (Nat.floor B : ℝ)
  have hH_pos : 0 < H := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr this)
  have hH_hi : H ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
  let D_tot : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_cut ≤ |sQuadReal p.2 p.1| }
  have hS_meas : MeasurableSet { p : (ℝ × ℝ) × (ℝ × ℝ) | S_cut ≤ |sQuadReal p.2 p.1| } := by
    have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |sQuadReal p.2 p.1|) := by
      unfold sQuadReal
      have hx1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 := continuous_fst.comp continuous_fst
      have hx2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 := continuous_snd.comp continuous_fst
      have hz1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1 := continuous_fst.comp continuous_snd
      have hz2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2 := continuous_snd.comp continuous_snd
      exact ((hz2.mul (hx1.pow 2)).sub (hz1.mul (hx2.pow 2))).abs
    exact isClosed_le continuous_const hcont |>.measurableSet
  have hD_meas : MeasurableSet D_tot :=
    (measurableSet_contDyadXZBox X_lo X_hi Z_lo Z_hi).inter hS_meas
  have hD_sub : D_tot ⊆ contHalfPlaneAnnulus X_lo X_hi ×ˢ contHalfPlaneAnnulus Z_lo Z_hi :=
    fun ⟨ξ, ζ⟩ ⟨⟨hξ2, hζ2, hξ_lo, hξ_hi, hζ_lo, hζ_hi⟩, _⟩ =>
      ⟨⟨hξ2, hξ_lo, hξ_hi⟩, ⟨hζ2, hζ_lo, hζ_hi⟩⟩
  have hD_fin : volume D_tot ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hD_sub)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_contHalfPlaneAnnulus_ne_top_and_le X_lo X_hi).1
      (volume_contHalfPlaneAnnulus_ne_top_and_le Z_lo Z_hi).1
  have hf_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2) :=
    (measurable_normShavedYArea B H).comp
      ((measurable_hypScaleE E₀ c_inv).prodMk measurable_id)
  let M_cap : ℝ := 64 * H * Real.log B
  have hInt_on : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2) D_tot volume := by
    refine Integrable.mono' (integrableOn_const (hs := hD_fin) (C := M_cap))
      hf_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hD_meas] with ⟨ξ, ζ⟩ ⟨⟨_, _, hξ_lo, _, hζ_lo, _⟩, _⟩
    have hξ1 : 1 ≤ realNorm2 ξ := (by exact_mod_cast hX_lo : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ_lo.le
    have hζ2_ge : 2 ≤ realNorm2 ζ := (by exact_mod_cast hZ_lo : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo.le
    rw [Real.norm_eq_abs, abs_of_nonneg (normShavedYArea_nonneg _ _ _ _ _)]
    calc normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ
        ≤ M_cap / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
          normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2_ge
      _ ≤ M_cap / 1 := div_le_div_of_nonneg_left (by dsimp [M_cap]; positivity) zero_lt_one
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hξ1)
            (one_le_pow₀ (by linarith : (1 : ℝ) ≤ realNorm2 ζ)))
      _ = M_cap := div_one _
  have hInt_prod : Integrable
      (D_tot.indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hD_meas).mpr hInt_on
  have hleft : IntegrableOn
      (fun ξ : ℝ × ℝ =>
        ∫ ζ : ℝ × ℝ,
          (D_tot.indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
            normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2)) (ξ, ζ))
      (contHalfPlaneAnnulus X_lo X_hi) volume :=
    hInt_prod.integral_prod_left.integrableOn
  refine hleft.congr_fun (fun ξ hξ => ?_) (measurableSet_contHalfPlaneAnnulus X_lo X_hi)
  rw [← MeasureTheory.integral_indicator (measurableSet_contZSliceSet Z_lo Z_hi S_cut ξ)]
  refine congrArg (fun fn : (ℝ × ℝ) → ℝ => ∫ ζ, fn ζ) (funext fun ζ => ?_)
  have hiff : (ξ, ζ) ∈ D_tot ↔ ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ := by
    obtain ⟨h1, h2, h3⟩ := hξ
    simp only [D_tot, contDyadXZBox, contZSliceSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
    tauto
  by_cases hζ : ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ
  · rw [Set.indicator_of_mem (hiff.mpr hζ), Set.indicator_of_mem hζ]
  · rw [Set.indicator_of_notMem (mt hiff.mp hζ), Set.indicator_of_notMem hζ]

/-- Pointwise rewrite of `if z ∈ discZAnnulus Z_lo Z_hi then xContZSlice z else 0`
as an outer integral over `ξ ∈ contHalfPlaneAnnulus X_lo X_hi`. -/
private lemma xContZSlice_ite_eq_setIntegral_annulus {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi : ℕ} (hX_lo : 1 ≤ X_lo) (hZ_lo : 2 ≤ Z_lo)
    (E₀ c_inv S_cut : ℝ) (z : ℤ × ℤ) :
    IntegrableOn
      (fun ξ : ℝ × ℝ =>
        if intCast2 z ∈ contZSliceSet Z_lo Z_hi S_cut ξ then
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ (intCast2 z)) ξ (intCast2 z)
        else 0)
      (contHalfPlaneAnnulus X_lo X_hi) volume ∧
    (if z ∈ discZAnnulus Z_lo Z_hi then xContZSlice B X_lo X_hi E₀ c_inv S_cut z else 0) =
      ∫ ξ in contHalfPlaneAnnulus X_lo X_hi,
        (if intCast2 z ∈ contZSliceSet Z_lo Z_hi S_cut ξ then
          normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv ξ (intCast2 z)) ξ (intCast2 z)
        else 0) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  let H : ℝ := (Nat.floor B : ℝ)
  have hH_pos : 0 < H := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr this)
  have hH_hi : H ≤ 2 * B := (Nat.floor_le hB_pos.le).trans (by linarith)
  let ζ : ℝ × ℝ := intCast2 z
  have hann_iff :
      z ∈ discZAnnulus Z_lo Z_hi ↔
        (0 < ζ.2 ∧ (Z_lo : ℝ) < realNorm2 ζ ∧ realNorm2 ζ ≤ (Z_hi : ℝ)) := by
    unfold discZAnnulus
    rw [Finset.mem_filter, mem_intBox2_iff]
    dsimp [ζ]; rw [realNorm2_intCast2]
    constructor
    · rintro ⟨_, h2, hlo, hhi⟩
      exact ⟨by exact_mod_cast h2, by exact_mod_cast hlo, by exact_mod_cast hhi⟩
    · rintro ⟨h2, hlo, hhi⟩
      have hhi_n : MaxNorm2 z ≤ Z_hi := by exact_mod_cast hhi
      exact ⟨hhi_n, by exact_mod_cast h2, by exact_mod_cast hlo, hhi_n⟩
  by_cases hz : z ∈ discZAnnulus Z_lo Z_hi
  · obtain ⟨hζ2, hζ_lo, hζ_hi⟩ := hann_iff.mp hz
    let S_set : Set (ℝ × ℝ) := { ξ : ℝ × ℝ | S_cut ≤ |sQuadReal ζ ξ| }
    have hS_meas : MeasurableSet S_set := by
      have hc : Continuous fun ξ : ℝ × ℝ => |sQuadReal ζ ξ| := by
        unfold sQuadReal
        exact ((continuous_const.mul (continuous_fst.pow 2)).sub
          (continuous_const.mul (continuous_snd.pow 2))).abs
      exact isClosed_le continuous_const hc |>.measurableSet
    have hfn_eq :
        (fun ξ : ℝ × ℝ =>
          if ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ then
            normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ
          else 0) =
        S_set.indicator (fun ξ : ℝ × ℝ => normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ) := by
      ext ξ
      have hiff : ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ ↔ ξ ∈ S_set := by
        unfold contZSliceSet S_set
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => h.2.2.2, fun hs => ⟨hζ2, hζ_lo, hζ_hi, hs⟩⟩
      by_cases hs : ξ ∈ S_set
      · have hmem : ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ := hiff.mpr hs
        simp only [hmem, ↓reduceIte, Set.indicator_of_mem hs]
      · have hnmem : ζ ∉ contZSliceSet Z_lo Z_hi S_cut ξ := mt hiff.mp hs
        simp only [hnmem, ↓reduceIte, Set.indicator_of_notMem hs]
    have hg_int : IntegrableOn
        (fun ξ : ℝ × ℝ => normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ)
        (contHalfPlaneAnnulus X_lo X_hi) volume := by
      have hm : Measurable (fun ξ : ℝ × ℝ => normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ) :=
        (measurable_normShavedYArea B H).comp
          (((measurable_hypScaleE E₀ c_inv).comp (measurable_id.prodMk measurable_const)).prodMk
            (measurable_id.prodMk measurable_const))
      let M_cap : ℝ := 64 * H * Real.log B
      refine Integrable.mono'
        (integrableOn_const (hs := (volume_contHalfPlaneAnnulus_ne_top_and_le X_lo X_hi).1) (C := M_cap))
        hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (measurableSet_contHalfPlaneAnnulus X_lo X_hi)] with ξ hξ
      have hξ1 : 1 ≤ realNorm2 ξ := (by exact_mod_cast hX_lo : (1 : ℝ) ≤ (X_lo : ℝ)).trans hξ.2.1.le
      have hζ2_ge : 2 ≤ realNorm2 ζ := (by exact_mod_cast hZ_lo : (2 : ℝ) ≤ (Z_lo : ℝ)).trans hζ_lo.le
      rw [Real.norm_eq_abs, abs_of_nonneg (normShavedYArea_nonneg _ _ _ _ _)]
      calc normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ
          ≤ M_cap / ((realNorm2 ξ) ^ 2 * (realNorm2 ζ) ^ 2) :=
            normShavedYArea_le_div hB hH_pos hH_hi _ hξ1 hζ2_ge
        _ ≤ M_cap / 1 := div_le_div_of_nonneg_left (by dsimp [M_cap]; positivity) zero_lt_one
            (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hξ1)
              (one_le_pow₀ (by linarith : (1 : ℝ) ≤ realNorm2 ζ)))
        _ = M_cap := div_one _
    simp only [hz, ↓reduceIte]
    rw [hfn_eq]
    refine ⟨hg_int.indicator hS_meas, ?_⟩
    rw [MeasureTheory.setIntegral_indicator hS_meas]
    have hinter : contHalfPlaneAnnulus X_lo X_hi ∩ S_set = contXSliceSet X_lo X_hi S_cut ζ := by
      ext ξ
      simp only [contHalfPlaneAnnulus, S_set, contXSliceSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
      tauto
    rw [hinter]; rfl
  · have hfn_zero :
        (fun ξ : ℝ × ℝ =>
          if ζ ∈ contZSliceSet Z_lo Z_hi S_cut ξ then
            normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ
          else 0) = fun _ => (0 : ℝ) := by
      ext ξ
      have hnmem : ζ ∉ contZSliceSet Z_lo Z_hi S_cut ξ :=
        fun hmem => hz (hann_iff.mpr ⟨hmem.1, hmem.2.1, hmem.2.2.1⟩)
      simp only [hnmem, ↓reduceIte]
    simp only [hz, ↓reduceIte]
    rw [hfn_zero, MeasureTheory.integral_zero]
    exact ⟨MeasureTheory.integrableOn_zero, rfl⟩

/-- Shifted `z`-grid (`s₀ + ℓ • z''`) sum of `xContZSlice` converges to `(1 / ℓ²) * contHypInt`
up to `(2560000 * B) / (ℓ² * (log B)²)` for every `1 ≤ ℓ ≤ (log B)⁶⁰` and `MaxNorm2 s₀ < ℓ`. -/
private lemma abs_shifted_xContZSlice_sum_sub_contHypInt_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    {E₀ c_inv S_cut : ℝ} (hE₀_nn : 0 ≤ E₀) (hc_nn : 0 ≤ c_inv)
    (hS_nn : 0 ≤ S_cut) (hE_ge1 : 1 ≤ E₀ + c_inv * S_cut)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (hℓ_hi : (ℓ : ℝ) ≤ (Real.log B) ^ 60)
    {s₀ : ℤ × ℤ} (hs₀ : MaxNorm2 s₀ < ℓ) :
    |(∑ z'' ∈ (intBox2 Z_hi).filter (fun z'' =>
          (s₀.1 + (ℓ : ℤ) * z''.1, s₀.2 + (ℓ : ℤ) * z''.2) ∈ discZAnnulus Z_lo Z_hi),
        xContZSlice B X_lo X_hi E₀ c_inv S_cut
          (s₀.1 + (ℓ : ℤ) * z''.1, s₀.2 + (ℓ : ℤ) * z''.2)) -
      (1 / ((ℓ : ℝ) ^ 2)) * contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut| ≤
      (2560000 * B) / (((ℓ : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  let H : ℝ := (Nat.floor B : ℝ)
  have hH_pos : 0 < H := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr this)
  have hH_le_B : H ≤ B := Nat.floor_le hB_pos.le
  have hH_hi : H ≤ 2 * B := hH_le_B.trans (by linarith)
  have hX_ge1 : 1 ≤ X_lo := by
    refine le_trans ?_ hX_cut; unfold X_cut
    exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
  have hZ_ge2 : 2 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.le_floor (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_ge1
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  let z_sh (z'' : ℤ × ℤ) : ℤ × ℤ := (s₀.1 + (ℓ : ℤ) * z''.1, s₀.2 + (ℓ : ℤ) * z''.2)
  have hz_cast : ∀ z'' : ℤ × ℤ,
      intCast2 (z_sh z'') = intCast2 s₀ + (ℓ : ℝ) • intCast2 z'' := fun z'' => by
    unfold intCast2 z_sh
    ext <;> dsimp <;> push_cast <;> ring
  let g_pt (z'' : ℤ × ℤ) (ξ : ℝ × ℝ) : ℝ :=
    if intCast2 (z_sh z'') ∈ contZSliceSet Z_lo Z_hi S_cut ξ then
      normShavedYArea B H (hypScaleE E₀ c_inv ξ (intCast2 (z_sh z''))) ξ (intCast2 (z_sh z''))
    else 0
  let discZSum (ξ : ℝ × ℝ) : ℝ := ∑ z'' ∈ intBox2 Z_hi, g_pt z'' ξ
  let zSliceInt (ξ : ℝ × ℝ) : ℝ :=
    ∫ ζ in contZSliceSet Z_lo Z_hi S_cut ξ,
      normShavedYArea B H (hypScaleE E₀ c_inv ξ ζ) ξ ζ
  have hg_int : ∀ z'' ∈ intBox2 Z_hi,
      IntegrableOn (g_pt z'') (contHalfPlaneAnnulus X_lo X_hi) volume :=
    fun z'' _ => (xContZSlice_ite_eq_setIntegral_annulus hB hX_ge1 hZ_ge2 E₀ c_inv S_cut (z_sh z'')).1
  have hdisc_int : IntegrableOn discZSum (contHalfPlaneAnnulus X_lo X_hi) volume :=
    integrable_finsetSum (intBox2 Z_hi) hg_int
  have hzInt_int : IntegrableOn zSliceInt (contHalfPlaneAnnulus X_lo X_hi) volume :=
    integrableOn_zSliceInt hB hX_ge1 hZ_ge2 E₀ c_inv S_cut
  have hlhs_eq :
      (∑ z'' ∈ (intBox2 Z_hi).filter (fun z'' => z_sh z'' ∈ discZAnnulus Z_lo Z_hi),
        xContZSlice B X_lo X_hi E₀ c_inv S_cut (z_sh z'')) =
      ∫ ξ in contHalfPlaneAnnulus X_lo X_hi, discZSum ξ := by
    rw [Finset.sum_filter]
    have h1 :
        (∑ z'' ∈ intBox2 Z_hi,
          if z_sh z'' ∈ discZAnnulus Z_lo Z_hi then
            xContZSlice B X_lo X_hi E₀ c_inv S_cut (z_sh z'')
          else 0) =
        ∑ z'' ∈ intBox2 Z_hi, ∫ ξ in contHalfPlaneAnnulus X_lo X_hi, g_pt z'' ξ :=
      Finset.sum_congr rfl fun z'' _ =>
        (xContZSlice_ite_eq_setIntegral_annulus hB hX_ge1 hZ_ge2 E₀ c_inv S_cut (z_sh z'')).2
    rw [h1, ← integral_finsetSum (intBox2 Z_hi) hg_int]
  have hrhs_eq :
      (1 / ((ℓ : ℝ) ^ 2)) * contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut =
      ∫ ξ in contHalfPlaneAnnulus X_lo X_hi, (1 / ((ℓ : ℝ) ^ 2)) * zSliceInt ξ := by
    rw [contHypInt_eq_iterated_z hB hX_ge1 hZ_ge2 E₀ c_inv S_cut,
        ← MeasureTheory.integral_const_mul]
  obtain ⟨hbas, hdet, hu_pos, hu_le_2w, hcoerc⟩ := unitSublatticeBasis_props
  have hwell : (1 / 2 : ℝ) * (ℓ : ℝ) * ((MaxNorm2 (1, 0) : ℝ) + (MaxNorm2 (0, 1) : ℝ)) ≤
      (Z_lo : ℝ) / (512 * (Real.log B) ^ 6) := by
    have hm10 : MaxNorm2 (1, 0) = 1 := by simp [MaxNorm2]
    have hm01 : MaxNorm2 (0, 1) = 1 := by simp [MaxNorm2]
    rw [hm10, hm01, Nat.cast_one]
    have hZ_lo_r : 16 * ((Real.log B) ^ 160) ≤ (Z_lo : ℝ) := by
      have h1 : 16 * ((Real.log B) ^ 160) ≤ (Z_cut B : ℝ) := by
        unfold Z_cut
        have h1 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
        have hlt := Nat.lt_floor_add_one (32 * ((Real.log B) ^ 160))
        linarith
      exact h1.trans (by exact_mod_cast hZ_cut)
    have h160 : (Real.log B) ^ 160 = ((Real.log B) ^ 154) * ((Real.log B) ^ 6) :=
      (pow_add_eq_r2 (m := 154) (n := 6) (k := 160) (by omega)).symm
    have h61 : ((Real.log B) ^ 60) * (32 : ℝ) ≤ (Real.log B) ^ 154 := by
      calc ((Real.log B) ^ 60) * (32 : ℝ)
          ≤ ((Real.log B) ^ 60) * Real.log B :=
            mul_le_mul_of_nonneg_left hL (by positivity)
        _ = (Real.log B) ^ 61 := (pow_succ _ 60).symm
        _ ≤ (Real.log B) ^ 154 :=
            pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 61 ≤ 154)
    calc (1 / 2 : ℝ) * (ℓ : ℝ) * (1 + 1) = (ℓ : ℝ) := by ring
      _ ≤ (Real.log B) ^ 60 := hℓ_hi
      _ ≤ ((Real.log B) ^ 154) / 32 := (le_div_iff₀ (by norm_num)).mpr h61
      _ = (16 * ((Real.log B) ^ 160)) / (512 * ((Real.log B) ^ 6)) := by
          rw [h160, div_eq_div_iff (by norm_num) (mul_ne_zero (by norm_num) (pow_ne_zero 6 hL_pos.ne'))]
          ring
      _ ≤ (Z_lo : ℝ) / (512 * ((Real.log B) ^ 6)) :=
          div_le_div_of_nonneg_right hZ_lo_r (by positivity)
  let C_err : ℝ := (160000 * B) / (((ℓ : ℝ) ^ 2) * ((X_lo : ℝ) ^ 2) * ((Real.log B) ^ 2))
  have hpt_err : ∀ ξ ∈ contHalfPlaneAnnulus X_lo X_hi,
      |discZSum ξ - (1 / ((ℓ : ℝ) ^ 2)) * zSliceInt ξ| ≤ C_err := by
    intro ξ ⟨_, hξ_lo, hξ_hi⟩
    have hdisc_eq :
        discZSum ξ =
          ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
              (intCast2 s₀ + (ℓ : ℝ) • intCast2 z') ∈ contZSliceSet Z_lo Z_hi S_cut ξ ∧
                ((1 : ℕ) : ℤ) ∣ F1Int (1, 0) z'),
            normShavedYArea B H
              (hypScaleE E₀ c_inv ξ (intCast2 s₀ + (ℓ : ℝ) • intCast2 z'))
              ξ (intCast2 s₀ + (ℓ : ℝ) • intCast2 z') := by
      dsimp [discZSum, g_pt]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z' _ => ?_
      rw [hz_cast z']
      by_cases hmem : (intCast2 s₀ + (ℓ : ℝ) • intCast2 z') ∈ contZSliceSet Z_lo Z_hi S_cut ξ <;>
        simp only [hmem, one_dvd, and_self, false_and, ↓reduceIte]
    have h1_mul : (1 : ℝ) / (((1 : ℕ) : ℝ) * ((ℓ : ℝ) ^ 2)) = 1 / ((ℓ : ℝ) ^ 2) := by simp
    have hsub := abs_zSublattice_sum_sub_integral_le hB hH_pos hH_hi
      hX_cut hX_hi hZ_cut hZ_le hZ_hi hE₀_nn hc_nn hS_nn hE_ge1
      hξ_lo.le hξ_hi le_rfl hℓ hs₀ hbas hdet hu_pos hu_le_2w hcoerc hwell
    rw [← hdisc_eq, h1_mul] at hsub
    refine hsub.trans ?_
    dsimp [C_err]
    rw [Nat.cast_one, one_mul]
    exact div_le_div_of_nonneg_right (by linarith only [hH_le_B]) (by positivity)
  obtain ⟨hXann_fin, hXann_vol⟩ := volume_contHalfPlaneAnnulus_ne_top_and_le X_lo X_hi
  have hX_vol : MeasureTheory.volume.real (contHalfPlaneAnnulus X_lo X_hi) ≤
      16 * ((X_lo : ℝ) ^ 2) := by
    have hXr : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hXr 2
    linarith only [hXann_vol, hsq]
  change |(∑ z'' ∈ (intBox2 Z_hi).filter (fun z'' => z_sh z'' ∈ discZAnnulus Z_lo Z_hi),
      xContZSlice B X_lo X_hi E₀ c_inv S_cut (z_sh z'')) -
    (1 / ((ℓ : ℝ) ^ 2)) * contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut| ≤ _
  have hdiff_int : IntegrableOn
      (fun ξ => discZSum ξ - (1 / ((ℓ : ℝ) ^ 2)) * zSliceInt ξ)
      (contHalfPlaneAnnulus X_lo X_hi) volume :=
    hdisc_int.sub (hzInt_int.const_mul (1 / ((ℓ : ℝ) ^ 2)))
  have habs_int : IntegrableOn
      (fun ξ => |discZSum ξ - (1 / ((ℓ : ℝ) ^ 2)) * zSliceInt ξ|)
      (contHalfPlaneAnnulus X_lo X_hi) volume := by
    have h := hdiff_int.norm
    simpa only [IntegrableOn, Real.norm_eq_abs] using h
  rw [hlhs_eq, hrhs_eq, ← MeasureTheory.integral_sub hdisc_int (hzInt_int.const_mul _)]
  calc |(∫ ξ in contHalfPlaneAnnulus X_lo X_hi, (discZSum ξ - (1 / ((ℓ : ℝ) ^ 2)) * zSliceInt ξ))|
      ≤ ∫ ξ in contHalfPlaneAnnulus X_lo X_hi,
          |discZSum ξ - (1 / ((ℓ : ℝ) ^ 2)) * zSliceInt ξ| := by
        have h := MeasureTheory.norm_integral_le_integral_norm
          (μ := volume.restrict (contHalfPlaneAnnulus X_lo X_hi))
          (fun ξ => discZSum ξ - (1 / ((ℓ : ℝ) ^ 2)) * zSliceInt ξ)
        rw [Real.norm_eq_abs] at h
        simpa only [Real.norm_eq_abs] using h
    _ ≤ ∫ _ξ in contHalfPlaneAnnulus X_lo X_hi, C_err :=
        MeasureTheory.setIntegral_mono_on habs_int
          (integrableOn_const (hs := hXann_fin) (C := C_err))
          (measurableSet_contHalfPlaneAnnulus X_lo X_hi) hpt_err
    _ = MeasureTheory.volume.real (contHalfPlaneAnnulus X_lo X_hi) * C_err := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
    _ ≤ (16 * ((X_lo : ℝ) ^ 2)) * C_err :=
        mul_le_mul_of_nonneg_right hX_vol (by dsimp [C_err]; positivity)
    _ = (2560000 * B) / (((ℓ : ℝ) ^ 2) * ((Real.log B) ^ 2)) := by
        dsimp [C_err]
        have hX2_ne : ((X_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hX_pos.ne'
        have hℓ2_ne : ((ℓ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hℓ_pos.ne'
        have hL2_ne : ((Real.log B) ^ 2) ≠ 0 := pow_ne_zero 2 hL_pos.ne'
        rw [mul_div_assoc',
            div_eq_div_iff (mul_ne_zero (mul_ne_zero hℓ2_ne hX2_ne) hL2_ne)
              (mul_ne_zero hℓ2_ne hL2_ne)]
        ring

/-- Exact residue-class decomposition modulo `m₂` for `ℓ_z • z₁` over `discZAnnulus Z_lo Z_hi`
(valid for every `1 ≤ m₂`, `1 ≤ ℓ_z`, `1 ≤ Z_hi`). -/
private lemma sum_smul_modQuadWeight_eq_sum_period_shifted
    {Z_lo Z_hi m₂ ℓ_z : ℕ} (hZ_hi : 1 ≤ Z_hi) (hm₂ : 1 ≤ m₂) (hℓ_z : 1 ≤ ℓ_z)
    (F : (ℤ × ℤ) → ℝ) :
    (∑ z₁ ∈ (intBox2 Z_hi).filter (fun z₁ =>
          (((ℓ_z : ℤ) * z₁.1, (ℓ_z : ℤ) * z₁.2)) ∈ discZAnnulus Z_lo Z_hi),
        modQuadWeight m₂ (((ℓ_z : ℤ) * z₁.1, (ℓ_z : ℤ) * z₁.2)) *
          F (((ℓ_z : ℤ) * z₁.1, (ℓ_z : ℤ) * z₁.2))) =
      ∑ r ∈ Finset.range m₂ ×ˢ Finset.range m₂,
        modQuadWeight m₂ (((ℓ_z : ℤ) * (r.1 : ℤ), (ℓ_z : ℤ) * (r.2 : ℤ))) *
          ∑ z'' ∈ (intBox2 Z_hi).filter (fun z'' =>
              ((((ℓ_z * r.1 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * z''.1,
                ((ℓ_z * r.2 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * z''.2)) ∈
                discZAnnulus Z_lo Z_hi),
            F ((((ℓ_z * r.1 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * z''.1,
                ((ℓ_z * r.2 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * z''.2)) := by
  let R_box : Finset (ℕ × ℕ) := Finset.range m₂ ×ˢ Finset.range m₂
  let S_lhs : Finset (ℤ × ℤ) :=
    (intBox2 Z_hi).filter (fun z₁ =>
      (((ℓ_z : ℤ) * z₁.1, (ℓ_z : ℤ) * z₁.2)) ∈ discZAnnulus Z_lo Z_hi)
  let pt_sh (rz : (ℕ × ℕ) × (ℤ × ℤ)) : ℤ × ℤ :=
    ((((ℓ_z * rz.1.1 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * rz.2.1,
      ((ℓ_z * rz.1.2 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * rz.2.2))
  let S_rhs : Finset ((ℕ × ℕ) × (ℤ × ℤ)) :=
    (R_box ×ˢ intBox2 Z_hi).filter (fun rz => pt_sh rz ∈ discZAnnulus Z_lo Z_hi)
  let Ψ (rz : (ℕ × ℕ) × (ℤ × ℤ)) : ℤ × ℤ :=
    ((m₂ : ℤ) * rz.2.1 + (rz.1.1 : ℤ), (m₂ : ℤ) * rz.2.2 + (rz.1.2 : ℤ))
  have hpt_eq : ∀ rz : (ℕ × ℕ) × (ℤ × ℤ),
      (((ℓ_z : ℤ) * (Ψ rz).1, (ℓ_z : ℤ) * (Ψ rz).2)) = pt_sh rz := fun rz => by
    dsimp [Ψ, pt_sh]; ext <;> dsimp <;> ring
  have hm₂_z : (1 : ℤ) ≤ (m₂ : ℤ) := by exact_mod_cast hm₂
  have hZhi_z : (1 : ℤ) ≤ (Z_hi : ℤ) := by exact_mod_cast hZ_hi
  have hrhs_collapse :
      (∑ r ∈ R_box,
        modQuadWeight m₂ (((ℓ_z : ℤ) * (r.1 : ℤ), (ℓ_z : ℤ) * (r.2 : ℤ))) *
          ∑ z'' ∈ (intBox2 Z_hi).filter (fun z'' => pt_sh (r, z'') ∈ discZAnnulus Z_lo Z_hi),
            F (pt_sh (r, z''))) =
      ∑ rz ∈ S_rhs,
        modQuadWeight m₂ (((ℓ_z : ℤ) * (rz.1.1 : ℤ), (ℓ_z : ℤ) * (rz.1.2 : ℤ))) *
          F (pt_sh rz) := by
    dsimp [S_rhs]
    conv_rhs => rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z'' _ => ?_
    split_ifs <;> ring
  rw [hrhs_collapse]
  symm
  refine Finset.sum_bij (fun rz _ => Ψ rz) ?_ ?_ ?_ ?_
  · intro rz hrz
    obtain ⟨_, hann⟩ := Finset.mem_filter.mp hrz
    rw [← hpt_eq rz] at hann
    have hz_hi : MaxNorm2 (((ℓ_z : ℤ) * (Ψ rz).1, (ℓ_z : ℤ) * (Ψ rz).2)) ≤ Z_hi :=
      (Finset.mem_filter.mp hann).2.2.2
    have hbox : Ψ rz ∈ intBox2 Z_hi := by
      rw [mem_intBox2_iff]
      have h1 : (Ψ rz).1.natAbs ≤ Z_hi := by
        calc (Ψ rz).1.natAbs ≤ ℓ_z * (Ψ rz).1.natAbs := Nat.le_mul_of_pos_left _ hℓ_z
          _ = ((ℓ_z : ℤ) * (Ψ rz).1).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
          _ ≤ Z_hi := (le_max_left _ _).trans hz_hi
      have h2 : (Ψ rz).2.natAbs ≤ Z_hi := by
        calc (Ψ rz).2.natAbs ≤ ℓ_z * (Ψ rz).2.natAbs := Nat.le_mul_of_pos_left _ hℓ_z
          _ = ((ℓ_z : ℤ) * (Ψ rz).2).natAbs := by rw [Int.natAbs_mul, Int.natAbs_natCast]
          _ ≤ Z_hi := (le_max_right _ _).trans hz_hi
      exact max_le h1 h2
    exact Finset.mem_filter.mpr ⟨hbox, hann⟩
  · intro a ha b hb heq
    have ha_r := (Finset.mem_product.mp (Finset.mem_filter.mp ha).1).1
    have hb_r := (Finset.mem_product.mp (Finset.mem_filter.mp hb).1).1
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp ha_r
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp hb_r
    have ha1_lt : (a.1.1 : ℤ) < (m₂ : ℤ) := by exact_mod_cast Finset.mem_range.mp ha1
    have ha2_lt : (a.1.2 : ℤ) < (m₂ : ℤ) := by exact_mod_cast Finset.mem_range.mp ha2
    have hb1_lt : (b.1.1 : ℤ) < (m₂ : ℤ) := by exact_mod_cast Finset.mem_range.mp hb1
    have hb2_lt : (b.1.2 : ℤ) < (m₂ : ℤ) := by exact_mod_cast Finset.mem_range.mp hb2
    have hcoord : ∀ (q₁ q₂ : ℤ) (r₁ r₂ : ℕ),
        (r₁ : ℤ) < (m₂ : ℤ) → (r₂ : ℤ) < (m₂ : ℤ) →
        (m₂ : ℤ) * q₁ + (r₁ : ℤ) = (m₂ : ℤ) * q₂ + (r₂ : ℤ) → q₁ = q₂ ∧ r₁ = r₂ := by
      intro q₁ q₂ r₁ r₂ hr1 hr2 hlin
      have hr1_nn : (0 : ℤ) ≤ (r₁ : ℤ) := Nat.cast_nonneg _
      have hr2_nn : (0 : ℤ) ≤ (r₂ : ℤ) := Nat.cast_nonneg _
      have hq : q₁ = q₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hle : q₁ + 1 ≤ q₂ := by omega
          have hm : (m₂ : ℤ) * (q₁ + 1) ≤ (m₂ : ℤ) * q₂ :=
            mul_le_mul_of_nonneg_left hle (by linarith)
          linarith
        · have hle : q₂ + 1 ≤ q₁ := by omega
          have hm : (m₂ : ℤ) * (q₂ + 1) ≤ (m₂ : ℤ) * q₁ :=
            mul_le_mul_of_nonneg_left hle (by linarith)
          linarith
      subst hq
      have hr_eq : (r₁ : ℤ) = (r₂ : ℤ) := by linarith
      exact ⟨rfl, by exact_mod_cast hr_eq⟩
    obtain ⟨hq1, hr1⟩ := hcoord a.2.1 b.2.1 a.1.1 b.1.1 ha1_lt hb1_lt (congrArg Prod.fst heq)
    obtain ⟨hq2, hr2⟩ := hcoord a.2.2 b.2.2 a.1.2 b.1.2 ha2_lt hb2_lt (congrArg Prod.snd heq)
    exact Prod.ext (Prod.ext hr1 hr2) (Prod.ext hq1 hq2)
  · intro z₁ hz₁
    obtain ⟨hz_box, hann⟩ := Finset.mem_filter.mp hz₁
    have hz_norm := mem_intBox2_iff.mp hz_box
    let rz : (ℕ × ℕ) × (ℤ × ℤ) :=
      ((intModNat m₂ z₁.1, intModNat m₂ z₁.2), (z₁.1 / (m₂ : ℤ), z₁.2 / (m₂ : ℤ)))
    have hdecomp : ∀ x : ℤ, (m₂ : ℤ) * (x / (m₂ : ℤ)) + (intModNat m₂ x : ℤ) = x := fun x => by
      unfold intModNat
      rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by omega)), add_comm]
      exact Int.emod_add_mul_ediv x (m₂ : ℤ)
    have hΨ_eq : Ψ rz = z₁ := Prod.ext (hdecomp z₁.1) (hdecomp z₁.2)
    have hq_norm : ∀ x : ℤ, x.natAbs ≤ Z_hi → (x / (m₂ : ℤ)).natAbs ≤ Z_hi := by
      intro x hx
      have hx_lo : -(Z_hi : ℤ) ≤ x := by omega
      have hx_hi : x ≤ (Z_hi : ℤ) := by omega
      have hd := hdecomp x
      have hr_nn : (0 : ℤ) ≤ (intModNat m₂ x : ℤ) := Nat.cast_nonneg _
      have hr_lt : (intModNat m₂ x : ℤ) < (m₂ : ℤ) := by exact_mod_cast intModNat_lt hm₂ x
      have hprod_nn : (0 : ℤ) ≤ ((m₂ : ℤ) - 1) * ((Z_hi : ℤ) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hq_hi : x / (m₂ : ℤ) ≤ (Z_hi : ℤ) := by
        have hm_le : (m₂ : ℤ) * (x / (m₂ : ℤ)) ≤ (m₂ : ℤ) * (Z_hi : ℤ) := by
          have : (Z_hi : ℤ) ≤ (m₂ : ℤ) * (Z_hi : ℤ) := by nlinarith only [hm₂_z, hZhi_z]
          linarith
        by_contra hgt
        have : (Z_hi : ℤ) + 1 ≤ x / (m₂ : ℤ) := by omega
        have : (m₂ : ℤ) * ((Z_hi : ℤ) + 1) ≤ (m₂ : ℤ) * (x / (m₂ : ℤ)) :=
          mul_le_mul_of_nonneg_left this (by linarith)
        linarith
      have hq_lo : -(Z_hi : ℤ) ≤ x / (m₂ : ℤ) := by
        have hm_ge : (m₂ : ℤ) * (-(Z_hi : ℤ)) ≤ (m₂ : ℤ) * (x / (m₂ : ℤ)) := by
          nlinarith only [hd, hx_lo, hr_lt, hprod_nn]
        by_contra hlt
        have : x / (m₂ : ℤ) ≤ -(Z_hi : ℤ) - 1 := by omega
        have : (m₂ : ℤ) * (x / (m₂ : ℤ)) ≤ (m₂ : ℤ) * (-(Z_hi : ℤ) - 1) :=
          mul_le_mul_of_nonneg_left this (by linarith)
        linarith
      omega
    have hrz_mem : rz ∈ S_rhs := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · exact Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (intModNat_lt hm₂ z₁.1),
           Finset.mem_range.mpr (intModNat_lt hm₂ z₁.2)⟩
      · rw [mem_intBox2_iff]
        exact max_le (hq_norm z₁.1 ((le_max_left _ _).trans hz_norm))
          (hq_norm z₁.2 ((le_max_right _ _).trans hz_norm))
      · rw [← hpt_eq rz, hΨ_eq]
        exact hann
    exact ⟨rz, hrz_mem, hΨ_eq⟩
  · intro rz _
    rw [hpt_eq rz]
    congr 1
    symm
    refine modQuadWeight_periodic hm₂ ?_ ?_
    · dsimp [pt_sh]
      exact ⟨(ℓ_z : ℤ) * rz.2.1, by ring⟩
    · dsimp [pt_sh]
      exact ⟨(ℓ_z : ℤ) * rz.2.2, by ring⟩

/-- Single-`ℓ_z` shifted `z`-grid approximation inside Step R2-5 (`1 ≤ ℓ_z ≤ (log B)²⁴`,
`1 ≤ m₂ ≤ (log B)³⁶`, handling both `Nat.Coprime ℓ_z m₂` and `¬ Nat.Coprime ℓ_z m₂`). -/
private lemma abs_regime2_principal_ell_step_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi m₂ ℓ_z : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hm₂ : 1 ≤ m₂) (hm₂_hi : (m₂ : ℝ) ≤ (Real.log B) ^ 36)
    (hℓ1 : 1 ≤ ℓ_z) (hℓ_hi : (ℓ_z : ℝ) ≤ (Real.log B) ^ 24)
    {E₀ c_inv S_cut : ℝ} (hE₀_nn : 0 ≤ E₀) (hc_nn : 0 ≤ c_inv)
    (hS_nn : 0 ≤ S_cut) (hE_ge1 : 1 ≤ E₀ + c_inv * S_cut)
    (hP_hi : (∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))) ≤ 1) :
    |(ArithmeticFunction.moebius ℓ_z : ℝ) *
        (∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
            (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
          modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
            xContZSlice B X_lo X_hi E₀ c_inv S_cut (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))) -
      (if Nat.Coprime ℓ_z m₂ then (ArithmeticFunction.moebius ℓ_z : ℝ) / ((ℓ_z : ℝ) ^ 2) else 0) *
        (((∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))) / (m₂ : ℝ)) *
          contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut)| ≤
      ((2560000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2))) * (1 / ((ℓ_z : ℝ) ^ 2)) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hZ_ge1 : 1 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); linarith)
  have hZhi_ge1 : 1 ≤ Z_hi := le_trans hZ_ge1 hZ_le
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂
  have hℓ_pos : (0 : ℝ) < (ℓ_z : ℝ) := by exact_mod_cast hℓ1
  split_ifs with hcop
  · have hℓm_ge1 : 1 ≤ ℓ_z * m₂ := Nat.mul_pos hℓ1 hm₂
    have hℓm_hi : ((ℓ_z * m₂ : ℕ) : ℝ) ≤ (Real.log B) ^ 60 := by
      push_cast
      calc (ℓ_z : ℝ) * (m₂ : ℝ)
          ≤ ((Real.log B) ^ 24) * ((Real.log B) ^ 36) :=
            mul_le_mul hℓ_hi hm₂_hi (Nat.cast_nonneg _) (by positivity)
        _ = (Real.log B) ^ 60 := pow_add_eq_r2 (m := 24) (n := 36) (k := 60) (by omega)
    have hper_eq :=
      sum_smul_modQuadWeight_eq_sum_period_shifted (Z_lo := Z_lo) hZhi_ge1 hm₂ hℓ1
        (xContZSlice B X_lo X_hi E₀ c_inv S_cut)
    have hr_sum := sum_modQuadWeight_smul_period_eq hm₂ hcop
    set P_m2 : ℝ := ∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))
    set I_cont : ℝ := contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut
    have hmain_id :
        (1 / ((ℓ_z : ℝ) ^ 2)) * ((P_m2 / (m₂ : ℝ)) * I_cont) =
          ∑ r ∈ Finset.range m₂ ×ˢ Finset.range m₂,
            modQuadWeight m₂ (((ℓ_z : ℤ) * (r.1 : ℤ), (ℓ_z : ℤ) * (r.2 : ℤ))) *
              ((1 / (((ℓ_z * m₂ : ℕ) : ℝ) ^ 2)) * I_cont) := by
      rw [← Finset.sum_mul, hr_sum]
      push_cast
      have hℓ2_ne : ((ℓ_z : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hℓ_pos.ne'
      have hm2_ne : ((m₂ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hm₂_pos.ne'
      rw [mul_pow, one_div_mul_eq_div, div_mul_eq_mul_div, div_div,
          one_div_mul_eq_div, mul_div_assoc',
          div_eq_div_iff (mul_ne_zero hm₂_pos.ne' hℓ2_ne) (mul_ne_zero hℓ2_ne hm2_ne)]
      ring
    have hr_pt : ∀ r ∈ Finset.range m₂ ×ˢ Finset.range m₂,
        |modQuadWeight m₂ (((ℓ_z : ℤ) * (r.1 : ℤ), (ℓ_z : ℤ) * (r.2 : ℤ))) *
            (∑ z'' ∈ (intBox2 Z_hi).filter (fun z'' =>
                ((((ℓ_z * r.1 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * z''.1,
                  ((ℓ_z * r.2 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * z''.2)) ∈
                  discZAnnulus Z_lo Z_hi),
              xContZSlice B X_lo X_hi E₀ c_inv S_cut
                ((((ℓ_z * r.1 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * z''.1,
                  ((ℓ_z * r.2 : ℕ) : ℤ) + ((ℓ_z * m₂ : ℕ) : ℤ) * z''.2))) -
          modQuadWeight m₂ (((ℓ_z : ℤ) * (r.1 : ℤ), (ℓ_z : ℤ) * (r.2 : ℤ))) *
            ((1 / (((ℓ_z * m₂ : ℕ) : ℝ) ^ 2)) * I_cont)| ≤
        modQuadWeight m₂ (((ℓ_z : ℤ) * (r.1 : ℤ), (ℓ_z : ℤ) * (r.2 : ℤ))) *
          ((2560000 * B) / ((((ℓ_z * m₂ : ℕ) : ℝ) ^ 2) * ((Real.log B) ^ 2))) := by
      intro r hr
      obtain ⟨hr1, hr2⟩ := Finset.mem_product.mp hr
      let s₀ : ℤ × ℤ := (((ℓ_z * r.1 : ℕ) : ℤ), ((ℓ_z * r.2 : ℕ) : ℤ))
      have hs₀_lt : MaxNorm2 s₀ < ℓ_z * m₂ := by
        dsimp [s₀]; unfold MaxNorm2
        exact max_lt (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr1) hℓ1)
          (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hr2) hℓ1)
      have hsh := abs_shifted_xContZSlice_sum_sub_contHypInt_le hB hX_cut hX_hi hZ_cut hZ_le hZ_hi
        hE₀_nn hc_nn hS_nn hE_ge1 hℓm_ge1 hℓm_hi hs₀_lt
      dsimp [s₀] at hsh
      rw [← mul_sub, abs_mul,
          (abs_of_nonneg (modQuadWeight_nonneg m₂ _) : |modQuadWeight m₂ _| = _)]
      exact mul_le_mul_of_nonneg_left hsh (modQuadWeight_nonneg m₂ _)
    have hG_diff :
        |(∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
              (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
            modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
              xContZSlice B X_lo X_hi E₀ c_inv S_cut (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))) -
          (1 / ((ℓ_z : ℝ) ^ 2)) * ((P_m2 / (m₂ : ℝ)) * I_cont)| ≤
          ((2560000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2))) * (1 / ((ℓ_z : ℝ) ^ 2)) := by
      rw [hper_eq, hmain_id, ← Finset.sum_sub_distrib]
      calc |(∑ r ∈ Finset.range m₂ ×ˢ Finset.range m₂, _)|
          ≤ ∑ r ∈ Finset.range m₂ ×ˢ Finset.range m₂,
              modQuadWeight m₂ (((ℓ_z : ℤ) * (r.1 : ℤ), (ℓ_z : ℤ) * (r.2 : ℤ))) *
                ((2560000 * B) / ((((ℓ_z * m₂ : ℕ) : ℝ) ^ 2) * ((Real.log B) ^ 2))) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hr_pt)
        _ = ((m₂ : ℝ) * P_m2) *
              ((2560000 * B) / ((((ℓ_z * m₂ : ℕ) : ℝ) ^ 2) * ((Real.log B) ^ 2))) := by
            rw [← Finset.sum_mul, hr_sum]
        _ ≤ ((m₂ : ℝ) * 1) *
              ((2560000 * B) / ((((ℓ_z * m₂ : ℕ) : ℝ) ^ 2) * ((Real.log B) ^ 2))) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hP_hi hm₂_pos.le) (by positivity)
        _ = ((2560000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2))) * (1 / ((ℓ_z : ℝ) ^ 2)) := by
            push_cast
            have hℓ2_ne : ((ℓ_z : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hℓ_pos.ne'
            have hm2_ne : ((m₂ : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hm₂_pos.ne'
            have hL2_ne : ((Real.log B) ^ 2) ≠ 0 := pow_ne_zero 2 hL_pos.ne'
            rw [mul_pow, mul_div_assoc', div_mul_div_comm,
                div_eq_div_iff
                  (mul_ne_zero (mul_ne_zero hℓ2_ne hm2_ne) hL2_ne)
                  (mul_ne_zero (mul_ne_zero hm₂_pos.ne' hL2_ne) hℓ2_ne)]
            ring
    set G_val := ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
        (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
      modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
        xContZSlice B X_lo X_hi E₀ c_inv S_cut (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))
    have hfac :
        (ArithmeticFunction.moebius ℓ_z : ℝ) * G_val -
          ((ArithmeticFunction.moebius ℓ_z : ℝ) / ((ℓ_z : ℝ) ^ 2)) * ((P_m2 / (m₂ : ℝ)) * I_cont) =
        (ArithmeticFunction.moebius ℓ_z : ℝ) *
          (G_val - (1 / ((ℓ_z : ℝ) ^ 2)) * ((P_m2 / (m₂ : ℝ)) * I_cont)) := by ring
    rw [hfac, abs_mul]
    calc |(ArithmeticFunction.moebius ℓ_z : ℝ)| *
            |G_val - (1 / ((ℓ_z : ℝ) ^ 2)) * ((P_m2 / (m₂ : ℝ)) * I_cont)|
        ≤ 1 * (((2560000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2))) * (1 / ((ℓ_z : ℝ) ^ 2))) :=
          mul_le_mul (abs_moebius_cast_le_one ℓ_z) hG_diff (abs_nonneg _) zero_le_one
      _ = ((2560000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2))) * (1 / ((ℓ_z : ℝ) ^ 2)) := one_mul _
  · simp only [zero_mul, sub_zero]
    have hzero : ∀ z' : ℤ × ℤ,
        modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) = 0 :=
      modQuadWeight_smul_eq_zero_of_not_coprime hm₂ hcop
    simp only [hzero, zero_mul, Finset.sum_const_zero, mul_zero, abs_zero]
    positivity

/-- **Step R2-5 (Principal `u = 1` Shifted `z`-Grid Evaluation)**:
For every `1 ≤ m₂ ≤ (log B)³⁶`, the `modQuadWeight m₂`-weighted discrete `z`-sum of `xContZSlice`
over `canonNonSqZFinset Z_lo Z_hi` converges to `(primLatConst / m₂) * contHypInt` up to
`(6000000 * B) / (m₂ * (log B)²)`. -/
theorem abs_regime2_principal_modQuad_sub_contHypInt_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi m₂ : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hm₂ : 1 ≤ m₂) (hm₂_hi : (m₂ : ℝ) ≤ (Real.log B) ^ 36)
    {E₀ c_inv S_cut : ℝ} (hE₀_nn : 0 ≤ E₀) (hc_nn : 0 ≤ c_inv)
    (hS_nn : 0 ≤ S_cut) (hE_ge1 : 1 ≤ E₀ + c_inv * S_cut) :
    |(∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
        modQuadWeight m₂ z * xContZSlice B X_lo X_hi E₀ c_inv S_cut z) -
      (primLatConst / (m₂ : ℝ)) * contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut| ≤
      (6000000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hX_ge1 : 1 ≤ X_lo := by
    refine le_trans ?_ hX_cut; unfold X_cut
    exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
  have hZ_lo_r : 16 * ((Real.log B) ^ 160) ≤ (Z_lo : ℝ) := by
    have h1 : 16 * ((Real.log B) ^ 160) ≤ (Z_cut B : ℝ) := by
      unfold Z_cut
      have h1 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
      have hlt := Nat.lt_floor_add_one (32 * ((Real.log B) ^ 160))
      linarith
    exact h1.trans (by exact_mod_cast hZ_cut)
  have hZ_ge2 : 2 ≤ Z_lo := by
    have : (2 : ℝ) ≤ (Z_lo : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 16 * 1).trans
        ((mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by norm_num)).trans hZ_lo_r)
    exact_mod_cast this
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by exact_mod_cast hm₂
  let L_z : ℕ := L_z_r2 B
  obtain ⟨hLz_ge1, hLz_lo, hLz_hi⟩ :
      1 ≤ L_z ∧ ((Real.log B) ^ 24) / 2 ≤ (L_z : ℝ) ∧ (L_z : ℝ) ≤ (Real.log B) ^ 24 :=
    floor_log_pow_bounds hB (by omega : 1 ≤ 24)
  have hLz_pos : (0 : ℝ) < (L_z : ℝ) := by exact_mod_cast hLz_ge1
  have hLz_le_Zhi : L_z ≤ Z_hi := by
    have hr : (L_z : ℝ) ≤ (Z_hi : ℝ) := by
      calc (L_z : ℝ) ≤ (Real.log B) ^ 24 := hLz_hi
        _ ≤ 1 * ((Real.log B) ^ 160) := by
            rw [one_mul]
            exact pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 24 ≤ 160)
        _ ≤ 16 * ((Real.log B) ^ 160) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ ≤ (Z_lo : ℝ) := hZ_lo_r
        _ ≤ (Z_hi : ℝ) := by exact_mod_cast hZ_le
    exact_mod_cast hr
  let f (z : ℤ × ℤ) : ℝ := xContZSlice B X_lo X_hi E₀ c_inv S_cut z
  let F_sup : ℝ := (1024 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)
  have hF_nn : 0 ≤ F_sup := by dsimp [F_sup]; positivity
  have hf_disc : ∀ z ∈ discZAnnulus Z_lo Z_hi, |f z| ≤ F_sup := by
    intro z hz
    have hz_lo : Z_lo ≤ MaxNorm2 z := (Finset.mem_filter.mp hz).2.2.1.le
    obtain ⟨h0, hhi⟩ := xContZSlice_bounds hB hX_ge1 hX_hi hZ_ge2 E₀ c_inv S_cut hz_lo
    dsimp [f, F_sup]; rw [abs_of_nonneg h0]; exact hhi
  have hf_can : ∀ z ∈ canonAnnulusFinset Z_lo Z_hi, |f z| ≤ F_sup := by
    intro z hz
    rw [canonAnnulus_eq_filter_discZAnnulus (by omega) Z_hi] at hz
    exact hf_disc z (Finset.mem_filter.mp hz).1
  let I_cont : ℝ := contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut
  obtain ⟨hI_nn, hI_hi⟩ := contHypInt_bounds hB hX_ge1 hX_hi hZ_ge2 hZ_hi E₀ c_inv S_cut
  let P_m2 : ℝ := ∏ p ∈ m₂.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))
  have hP_bounds : 0 ≤ P_m2 ∧ P_m2 ≤ 1 := by
    have hfac : ∀ p ∈ m₂.primeFactors, 0 ≤ 1 - 1 / ((p : ℝ) ^ 2) ∧ 1 - 1 / ((p : ℝ) ^ 2) ≤ 1 := by
      intro p hp
      have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have h1 : 1 / ((p : ℝ) ^ 2) ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by linarith)) (sq_nonneg _)
      have h0 : (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) := by positivity
      exact ⟨by linarith, by linarith⟩
    refine ⟨Finset.prod_nonneg fun p hp => (hfac p hp).1, ?_⟩
    dsimp [P_m2]
    have hind : ∀ s : Finset ℕ, (∀ p ∈ s, 0 ≤ 1 - 1 / ((p : ℝ) ^ 2) ∧ 1 - 1 / ((p : ℝ) ^ 2) ≤ 1) →
        (∏ p ∈ s, (1 - 1 / ((p : ℝ) ^ 2))) ≤ 1 := by
      intro s
      refine Finset.induction_on s (fun _ => le_rfl) fun p t hpt ih hst => ?_
      rw [Finset.prod_insert hpt]
      have hp_b := hst p (Finset.mem_insert_self p t)
      have ht_b : ∀ q ∈ t, 0 ≤ 1 - 1 / ((q : ℝ) ^ 2) ∧ 1 - 1 / ((q : ℝ) ^ 2) ≤ 1 :=
        fun q hq => hst q (Finset.mem_insert_of_mem hq)
      have ht_nn : 0 ≤ ∏ q ∈ t, (1 - 1 / ((q : ℝ) ^ 2)) :=
        Finset.prod_nonneg fun q hq => (ht_b q hq).1
      exact (mul_le_mul hp_b.2 (ih ht_b) ht_nn zero_le_one).trans (by norm_num)
    exact hind m₂.primeFactors hfac
  let S_nsq : ℝ := ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight m₂ z * f z
  let S_can : ℝ := ∑ z ∈ canonAnnulusFinset Z_lo Z_hi, modQuadWeight m₂ z * f z
  let G_inner (ℓ_z : ℕ) : ℝ :=
    ∑ z' ∈ (intBox2 Z_hi).filter (fun z' =>
        (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) ∈ discZAnnulus Z_lo Z_hi),
      modQuadWeight m₂ (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2)) *
        f (((ℓ_z : ℤ) * z'.1, (ℓ_z : ℤ) * z'.2))
  let S_head : ℝ := ∑ ℓ_z ∈ Finset.Icc 1 L_z, (ArithmeticFunction.moebius ℓ_z : ℝ) * G_inner ℓ_z
  let S_tail : ℝ := ∑ ℓ_z ∈ Finset.Icc (L_z + 1) Z_hi, (ArithmeticFunction.moebius ℓ_z : ℝ) * G_inner ℓ_z
  let S_mid : ℝ :=
    (∑ ℓ_z ∈ Finset.Icc 1 L_z,
      if Nat.Coprime ℓ_z m₂ then (ArithmeticFunction.moebius ℓ_z : ℝ) / ((ℓ_z : ℝ) ^ 2) else 0) *
      ((P_m2 / (m₂ : ℝ)) * I_cont)
  -- 1. `IsSquare` restoration
  have herr_sq : |S_nsq - S_can| ≤ (128 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) := by
    have h1 := abs_sum_canonNonSq_sub_canonAnnulus_le (by omega) hm₂ f hF_nn hf_can
    have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
    have h2 : (m₂ : ℝ) * (Z_hi : ℝ) * F_sup ≤
        (2048 * B * ((Real.log B) ^ 37)) / (Z_lo : ℝ) := by
      dsimp [F_sup]
      calc (m₂ : ℝ) * (Z_hi : ℝ) * ((1024 * B * Real.log B) / ((Z_lo : ℝ) ^ 2))
          ≤ ((Real.log B) ^ 36) * (2 * (Z_lo : ℝ)) *
              ((1024 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)) :=
            mul_le_mul (mul_le_mul hm₂_hi hZhi_r (Nat.cast_nonneg _) (by positivity))
              le_rfl (by positivity) (by positivity)
        _ = (2048 * B * ((Real.log B) ^ 37)) / (Z_lo : ℝ) := by
            have h37 : (Real.log B) ^ 37 = ((Real.log B) ^ 36) * Real.log B := pow_succ _ 36
            rw [h37, mul_div_assoc',
                div_eq_div_iff (pow_ne_zero 2 hZ_pos.ne') hZ_pos.ne']
            ring
    have h3 : (2048 * B * ((Real.log B) ^ 37)) / (Z_lo : ℝ) ≤
        (128 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) := by
      rw [div_le_div_iff₀ hZ_pos (mul_pos hm₂_pos (pow_pos hL_pos 2))]
      have h75 : ((Real.log B) ^ 37) * (m₂ : ℝ) * ((Real.log B) ^ 2) ≤ (Real.log B) ^ 75 := by
        calc ((Real.log B) ^ 37) * (m₂ : ℝ) * ((Real.log B) ^ 2)
            ≤ ((Real.log B) ^ 37) * ((Real.log B) ^ 36) * ((Real.log B) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hm₂_hi (by positivity)) (by positivity)
          _ = (Real.log B) ^ 75 := by
              rw [pow_add_eq_r2 (m := 37) (n := 36) (k := 73) (by omega),
                  pow_add_eq_r2 (m := 73) (n := 2) (k := 75) (by omega)]
      have h160 : (Real.log B) ^ 75 ≤ (Real.log B) ^ 160 :=
        pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 75 ≤ 160)
      calc 2048 * B * ((Real.log B) ^ 37) * ((m₂ : ℝ) * ((Real.log B) ^ 2))
          = (2048 * B) * (((Real.log B) ^ 37) * (m₂ : ℝ) * ((Real.log B) ^ 2)) := by ring
        _ ≤ (2048 * B) * ((Real.log B) ^ 160) :=
            mul_le_mul_of_nonneg_left (h75.trans h160) (by positivity)
        _ = (128 * B) * (16 * ((Real.log B) ^ 160)) := by ring
        _ ≤ 128 * B * (Z_lo : ℝ) := by
            have := mul_le_mul_of_nonneg_left hZ_lo_r (by positivity : 0 ≤ 128 * B)
            linarith only [this]
    exact h1.trans (h2.trans h3)
  -- 2. Möbius decomposition & tail `ℓ_z > L_z`
  have hcan_split : S_can = S_head + S_tail := by
    dsimp [S_can, S_head, S_tail, G_inner]
    rw [sum_canonAnnulus_eq_sum_moebius_smul (by omega) Z_hi (fun z => modQuadWeight m₂ z * f z)]
    have hunion : Finset.Icc 1 L_z ∪ Finset.Icc (L_z + 1) Z_hi = Finset.Icc 1 Z_hi := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 1 L_z) (Finset.Icc (L_z + 1) Z_hi) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
    rw [← hunion, Finset.sum_union hdisj]
  have herr_tail : |S_tail| ≤ (73728 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) := by
    have hLz80 : (L_z : ℝ) ≤ (Real.log B) ^ 80 :=
      hLz_hi.trans (pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 24 ≤ 80))
    have h1 := abs_moebius_tail_modQuadWeight_le hB hF_nn hZ_cut hZ_hi hm₂ hm₂_hi hLz_ge1 hLz80 f hf_disc
    refine h1.trans ?_
    have hnum_eq : 36 * ((Z_lo : ℝ) ^ 2) * F_sup = 36864 * B * Real.log B := by
      dsimp [F_sup]
      rw [mul_div_assoc', div_eq_iff (pow_ne_zero 2 hZ_pos.ne')]
      ring
    rw [hnum_eq]
    calc (36864 * B * Real.log B) / ((L_z : ℝ) * (m₂ : ℝ))
        ≤ (36864 * B * Real.log B) / ((((Real.log B) ^ 24) / 2) * (m₂ : ℝ)) :=
          div_le_div₀ (by positivity) le_rfl (by positivity)
            (mul_le_mul_of_nonneg_right hLz_lo hm₂_pos.le)
      _ = (73728 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 23)) := by
          have h24 : (Real.log B) ^ 24 = ((Real.log B) ^ 23) * Real.log B := pow_succ _ 23
          rw [div_mul_eq_mul_div, div_div_eq_mul_div,
              div_eq_div_iff
                (mul_ne_zero (pow_ne_zero 24 hL_pos.ne') hm₂_pos.ne')
                (mul_ne_zero hm₂_pos.ne' (pow_ne_zero 23 hL_pos.ne')),
              h24]
          ring
      _ ≤ (73728 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) :=
          div_le_div₀ (by positivity) le_rfl (by positivity)
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 2 ≤ 23))
              hm₂_pos.le)
  -- 3. Head `1 ≤ ℓ_z ≤ L_z`: shifted `z`-grid approximation
  have herr_head : |S_head - S_mid| ≤ (5120000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) := by
    have hpt_ℓ : ∀ ℓ_z ∈ Finset.Icc 1 L_z,
        |(ArithmeticFunction.moebius ℓ_z : ℝ) * G_inner ℓ_z -
          (if Nat.Coprime ℓ_z m₂ then (ArithmeticFunction.moebius ℓ_z : ℝ) / ((ℓ_z : ℝ) ^ 2) else 0) *
            ((P_m2 / (m₂ : ℝ)) * I_cont)| ≤
          ((2560000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2))) * (1 / ((ℓ_z : ℝ) ^ 2)) := by
      intro ℓ_z hℓ
      obtain ⟨hℓ1, hℓ_hi_L⟩ := Finset.mem_Icc.mp hℓ
      have hℓ24 : (ℓ_z : ℝ) ≤ (Real.log B) ^ 24 :=
        (by exact_mod_cast hℓ_hi_L : (ℓ_z : ℝ) ≤ (L_z : ℝ)).trans hLz_hi
      exact abs_regime2_principal_ell_step_le hB hX_cut hX_hi hZ_cut hZ_le hZ_hi
        hm₂ hm₂_hi hℓ1 hℓ24 hE₀_nn hc_nn hS_nn hE_ge1 hP_bounds.2
    dsimp [S_head, S_mid]
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc |(∑ ℓ_z ∈ Finset.Icc 1 L_z, _)|
        ≤ ∑ ℓ_z ∈ Finset.Icc 1 L_z,
            ((2560000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2))) * (1 / ((ℓ_z : ℝ) ^ 2)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_ℓ)
      _ = ((2560000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2))) *
            (∑ ℓ_z ∈ Finset.Icc 1 L_z, (1 : ℝ) / ((ℓ_z : ℝ) ^ 2)) := by
          rw [← Finset.mul_sum]
      _ ≤ ((2560000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2))) * 2 :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_le_two L_z) (by positivity)
      _ = (5120000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) := by ring
  -- 4. Complete coprime Möbius series `1 ≤ ℓ_z ≤ L_z` -> `∞`
  have herr_ser :
      |S_mid - (primLatConst / (m₂ : ℝ)) * I_cont| ≤
        (32768 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) := by
    have hprim_eq : (primLatConst / (m₂ : ℝ)) * I_cont =
        (∑' ℓ : ℕ, if Nat.Coprime ℓ m₂ then primLatTerm ℓ else 0) * ((P_m2 / (m₂ : ℝ)) * I_cont) := by
      have hp := prod_one_sub_inv_sq_mul_tsum_coprime_eq hm₂
      dsimp [P_m2]
      rw [← hp]; ring
    dsimp [S_mid]
    rw [hprim_eq, ← sub_mul, abs_mul, abs_sub_comm]
    have hPI_nn : 0 ≤ (P_m2 / (m₂ : ℝ)) * I_cont :=
      mul_nonneg (div_nonneg hP_bounds.1 hm₂_pos.le) hI_nn
    rw [(abs_of_nonneg hPI_nn : |(P_m2 / (m₂ : ℝ)) * I_cont| = _)]
    have hPI_le : (P_m2 / (m₂ : ℝ)) * I_cont ≤ (16384 * B * Real.log B) / (m₂ : ℝ) := by
      calc (P_m2 / (m₂ : ℝ)) * I_cont
          ≤ (1 / (m₂ : ℝ)) * (16384 * B * Real.log B) :=
            mul_le_mul (div_le_div_of_nonneg_right hP_bounds.2 hm₂_pos.le) hI_hi
              hI_nn (by positivity)
        _ = (16384 * B * Real.log B) / (m₂ : ℝ) := one_div_mul_eq_div _ _
    calc |(∑' ℓ : ℕ, if Nat.Coprime ℓ m₂ then primLatTerm ℓ else 0) -
            (∑ ℓ_z ∈ Finset.Icc 1 L_z,
              if Nat.Coprime ℓ_z m₂ then
                (ArithmeticFunction.moebius ℓ_z : ℝ) / ((ℓ_z : ℝ) ^ 2)
              else 0)| * ((P_m2 / (m₂ : ℝ)) * I_cont)
        ≤ (1 / (L_z : ℝ)) * ((16384 * B * Real.log B) / (m₂ : ℝ)) :=
          mul_le_mul (abs_tsum_coprime_sub_sum_le m₂ hLz_ge1) hPI_le hPI_nn (by positivity)
      _ ≤ (1 / (((Real.log B) ^ 24) / 2)) * ((16384 * B * Real.log B) / (m₂ : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (div_le_div₀ zero_le_one le_rfl (by positivity) hLz_lo) (by positivity)
      _ = (32768 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 23)) := by
          have h24 : (Real.log B) ^ 24 = ((Real.log B) ^ 23) * Real.log B := pow_succ _ 23
          rw [one_div_div, div_mul_div_comm,
              div_eq_div_iff
                (mul_ne_zero (pow_ne_zero 24 hL_pos.ne') hm₂_pos.ne')
                (mul_ne_zero hm₂_pos.ne' (pow_ne_zero 23 hL_pos.ne')),
              h24]
          ring
      _ ≤ (32768 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) :=
          div_le_div₀ (by positivity) le_rfl (by positivity)
            (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 2 ≤ 23))
              hm₂_pos.le)
  -- Assemble all 4 steps
  change |S_nsq - (primLatConst / (m₂ : ℝ)) * I_cont| ≤ _
  have h4way : S_nsq - (primLatConst / (m₂ : ℝ)) * I_cont =
      (S_nsq - S_can) + S_tail + (S_head - S_mid) + (S_mid - (primLatConst / (m₂ : ℝ)) * I_cont) := by
    rw [hcan_split]; ring
  rw [h4way]
  calc |(((S_nsq - S_can) + S_tail) + (S_head - S_mid)) +
          (S_mid - (primLatConst / (m₂ : ℝ)) * I_cont)|
      ≤ |((S_nsq - S_can) + S_tail) + (S_head - S_mid)| +
          |S_mid - (primLatConst / (m₂ : ℝ)) * I_cont| := abs_add_le _ _
    _ ≤ (|(S_nsq - S_can) + S_tail| + |S_head - S_mid|) +
          |S_mid - (primLatConst / (m₂ : ℝ)) * I_cont| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ |S_nsq - S_can| + |S_tail| + |S_head - S_mid| +
          |S_mid - (primLatConst / (m₂ : ℝ)) * I_cont| := by
        linarith [abs_add_le (S_nsq - S_can) S_tail]
    _ ≤ (128 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) +
          (73728 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) +
          (5120000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) +
          (32768 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) :=
        add_le_add (add_le_add (add_le_add herr_sq herr_tail) herr_head) herr_ser
    _ ≤ (6000000 * B) / ((m₂ : ℝ) * ((Real.log B) ^ 2)) := by
        rw [← add_div, ← add_div, ← add_div]
        exact div_le_div_of_nonneg_right (by linarith only [hB_pos]) (by positivity)


/-! ## Section 5: Dirichlet Sieve Convolution, Regime 2 Assembly & Unified Hyperbola Theorem -/

/-- Squarefree Dirichlet convolution coefficient `(-1)^{ω(d)} / ∏_{p ∣ d} (p + 1)`
expanding `∏_{p ∣ m} (p / (p + 1)) = ∑_{d ∣ m} sieveDirichletCoeff d`. -/
def sieveDirichletCoeff (d : ℕ) : ℝ :=
  if d ≠ 0 ∧ Squarefree d then
    ((-1 : ℝ) ^ d.primeFactors.card) / (∏ p ∈ d.primeFactors, ((p : ℝ) + 1))
  else 0

/-- Helper: Any nonzero squarefree integer equals the product of its prime factors. -/
lemma prod_primeFactors_of_ne_zero_squarefree :
    ∀ {d : ℕ}, d ≠ 0 → Squarefree d → ∏ p ∈ d.primeFactors, p = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd0 hsqf
    by_cases hd1 : d = 1
    · subst hd1; simp
    · have hd2 : 2 ≤ d := by omega
      let q := d.minFac
      have hq_pr : q.Prime := Nat.minFac_prime hd1
      have hq_dvd : q ∣ d := Nat.minFac_dvd d
      let k := d / q
      have hd_eq : q * k = d := Nat.mul_div_cancel' hq_dvd
      have hk0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hd_eq; exact hd0 hd_eq.symm
      have hk_lt : k < d := Nat.div_lt_self (by omega) hq_pr.one_lt
      have hnot_q_k : ¬ (q ∣ k) := by
        intro hqk
        obtain ⟨r, hr⟩ := hqk
        have hqq : q * q ∣ d := ⟨r, by rw [← hd_eq, hr]; ring⟩
        exact hq_pr.not_isUnit (hsqf q hqq)
      have hcop : Nat.Coprime q k := hq_pr.coprime_iff_not_dvd.mpr hnot_q_k
      have hk_sqf : Squarefree k := hsqf.squarefree_of_dvd ⟨q, by rw [mul_comm]; exact hd_eq.symm⟩
      have hdisj : Disjoint ({q} : Finset ℕ) k.primeFactors := by
        rw [Finset.disjoint_singleton_left]
        intro hmem
        exact hnot_q_k (Nat.mem_primeFactors.mp hmem).2.1
      rw [← hd_eq, hcop.primeFactors_mul, hq_pr.primeFactors,
          Finset.prod_union hdisj, Finset.prod_singleton, ih k hk_lt hk0 hk_sqf]

lemma abs_sieveDirichletCoeff_le {d : ℕ} (hd : 1 ≤ d) :
    |sieveDirichletCoeff d| ≤ 1 / (d : ℝ) := by
  unfold sieveDirichletCoeff
  split_ifs with h
  · obtain ⟨hd0, hsqf⟩ := h
    have hprod_pos : 0 < ∏ p ∈ d.primeFactors, ((p : ℝ) + 1) :=
      Finset.prod_pos fun _ _ => by positivity
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hprod_pos]
    refine div_le_div₀ zero_le_one le_rfl (by exact_mod_cast hd) ?_
    have hd_eq : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
      rw [← Nat.cast_prod, prod_primeFactors_of_ne_zero_squarefree hd0 hsqf]
    rw [hd_eq]
    have hle_prod : ∀ S : Finset ℕ, (∏ p ∈ S, (p : ℝ)) ≤ ∏ p ∈ S, ((p : ℝ) + 1) := by
      intro S
      refine Finset.induction_on S le_rfl fun p t hpt ih => ?_
      rw [Finset.prod_insert hpt, Finset.prod_insert hpt]
      exact mul_le_mul (by linarith) ih (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (by positivity)
    exact hle_prod d.primeFactors
  · rw [abs_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg d)

/-- Helper: Product of primes in a `Finset` `T` is nonzero, squarefree, has `primeFactors = T`,
and divides `m` whenever every `p ∈ T` is a prime dividing `m`. -/
lemma prod_primes_props {m : ℕ} :
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ∣ m) →
      (∏ p ∈ T, p) ≠ 0 ∧
      Squarefree (∏ p ∈ T, p) ∧
      (∏ p ∈ T, p).primeFactors = T ∧
      (∏ p ∈ T, p) ∣ m := by
  intro T
  refine Finset.induction_on T ?_ ?_
  · intro _
    simp [Nat.primeFactors_one]
  · intro q s hqs ih hmem
    obtain ⟨hq_pr, hq_dvd⟩ := hmem q (Finset.mem_insert_self q s)
    have hs_mem : ∀ p ∈ s, p.Prime ∧ p ∣ m :=
      fun p hp => hmem p (Finset.mem_insert_of_mem hp)
    obtain ⟨hs0, hs_sqf, hs_pf, hs_dvd⟩ := ih hs_mem
    have hcop : Nat.Coprime q (∏ p ∈ s, p) := by
      rw [hq_pr.coprime_iff_not_dvd]
      intro hdvd
      have hpf_mem : q ∈ (∏ p ∈ s, p).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, hs0⟩
      rw [hs_pf] at hpf_mem
      exact hqs hpf_mem
    rw [Finset.prod_insert hqs]
    refine ⟨mul_ne_zero hq_pr.ne_zero hs0, ?_, ?_, hcop.mul_dvd_of_dvd_of_dvd hq_dvd hs_dvd⟩
    · exact (Nat.squarefree_mul hcop).mpr ⟨hq_pr.squarefree, hs_sqf⟩
    · rw [hcop.primeFactors_mul, hq_pr.primeFactors, hs_pf, Finset.singleton_union]

/-- Exact finite Dirichlet expansion `∏_{p ∣ m} (p / (p + 1)) = ∑_{d ∣ m} sieveDirichletCoeff d`. -/
lemma prod_primeFactors_div_add_one_eq_sum_divisors {m : ℕ} (hm : 1 ≤ m) :
    (∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) =
      ∑ d ∈ m.divisors, sieveDirichletCoeff d := by
  have hpow : ∀ S : Finset ℕ,
      (∏ p ∈ S, ((p : ℝ) / ((p : ℝ) + 1))) =
        ∑ T ∈ S.powerset, ((-1 : ℝ) ^ T.card) / (∏ p ∈ T, ((p : ℝ) + 1)) := by
    intro S
    refine Finset.induction_on S ?_ ?_
    · simp
    · intro q s hqs ih
      have hq1 : ((q : ℝ) + 1) ≠ 0 := by positivity
      have hfrac : (q : ℝ) / ((q : ℝ) + 1) = 1 + ((-1 : ℝ) / ((q : ℝ) + 1)) := by
        rw [one_add_div hq1]; ring
      have hdisj_ps : Disjoint s.powerset (s.powerset.image (insert q)) :=
        Finset.disjoint_left.mpr fun T hT1 hT2 => by
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hT2
          exact hqs (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self q A))
      rw [Finset.prod_insert hqs, ih, hfrac, add_mul, one_mul, Finset.powerset_insert,
          Finset.sum_union hdisj_ps]
      congr 1
      rw [Finset.sum_image (fun a ha b hb h => by
        have hqa : q ∉ a := fun h' => hqs (Finset.mem_powerset.mp (Finset.mem_coe.mp ha) h')
        have hqb : q ∉ b := fun h' => hqs (Finset.mem_powerset.mp (Finset.mem_coe.mp hb) h')
        have h1 : (insert q a).erase q = a := Finset.erase_insert hqa
        have h2 : (insert q b).erase q = b := Finset.erase_insert hqb
        rw [← h1, ← h2, h]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun T hT => ?_
      have hqT : q ∉ T := fun h => hqs (Finset.mem_powerset.mp hT h)
      rw [Finset.card_insert_of_notMem hqT, Finset.prod_insert hqT, pow_succ', div_mul_div_comm]
  rw [hpow m.primeFactors]
  have hfilt :
      (∑ d ∈ m.divisors, sieveDirichletCoeff d) =
        ∑ d ∈ m.divisors.filter Squarefree, sieveDirichletCoeff d := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold sieveDirichletCoeff
    by_cases h : Squarefree d <;> simp [h]
  rw [hfilt]
  refine Finset.sum_bij (fun T _ => ∏ p ∈ T, p) ?_ ?_ ?_ ?_
  · intro T hT
    have hmem : ∀ p ∈ T, p.Prime ∧ p ∣ m := fun p hp => by
      have hp' := Finset.mem_powerset.mp hT hp
      exact ⟨(Nat.mem_primeFactors.mp hp').1, (Nat.mem_primeFactors.mp hp').2.1⟩
    obtain ⟨_, hsqf, _, hdvd⟩ := prod_primes_props T hmem
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, by omega⟩, hsqf⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have hm1 : ∀ p ∈ T₁, p.Prime ∧ p ∣ m := fun p hp => by
      have hp' := Finset.mem_powerset.mp hT₁ hp
      exact ⟨(Nat.mem_primeFactors.mp hp').1, (Nat.mem_primeFactors.mp hp').2.1⟩
    have hm2 : ∀ p ∈ T₂, p.Prime ∧ p ∣ m := fun p hp => by
      have hp' := Finset.mem_powerset.mp hT₂ hp
      exact ⟨(Nat.mem_primeFactors.mp hp').1, (Nat.mem_primeFactors.mp hp').2.1⟩
    have hp1 := (prod_primes_props T₁ hm1).2.2.1
    have hp2 := (prod_primes_props T₂ hm2).2.2.1
    rw [← hp1, ← hp2, heq]
  · intro d hd
    obtain ⟨hd_div, hsqf⟩ := Finset.mem_filter.mp hd
    obtain ⟨hdvd, _⟩ := Nat.mem_divisors.mp hd_div
    have hd0 : d ≠ 0 := by intro h0; rw [h0] at hdvd; simp at hdvd; omega
    refine ⟨d.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_,
      prod_primeFactors_of_ne_zero_squarefree hd0 hsqf⟩
    obtain ⟨hp_pr, hp_d, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hp_pr, dvd_trans hp_d hdvd, by omega⟩
  · intro T hT
    have hmem : ∀ p ∈ T, p.Prime ∧ p ∣ m := fun p hp => by
      have hp' := Finset.mem_powerset.mp hT hp
      exact ⟨(Nat.mem_primeFactors.mp hp').1, (Nat.mem_primeFactors.mp hp').2.1⟩
    obtain ⟨hd0, hsqf, hpf, _⟩ := prod_primes_props T hmem
    unfold sieveDirichletCoeff
    split_ifs with hc
    · rw [hpf]
    · exfalso; exact hc ⟨hd0, hsqf⟩

/-- Head (`1 ≤ d ≤ ⌊(log B)⁴⁵⌋₊`) of the Dirichlet-expanded non-principal Regime 2 sum. -/
private lemma abs_regime2_nonPrincipal_dirichlet_head_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n)
    (hS_mono : ∀ j ∈ Finset.Icc 1 (N_max - 1), S_cut j ≤ S_cut (j + 1))
    (hE_dir :
      (∀ j ∈ Finset.Icc 1 (N_max - 1), E₀ j ≤ E₀ (j + 1) ∧ c_inv j ≤ c_inv (j + 1)) ∨
      (∀ j ∈ Finset.Icc 1 (N_max - 1), E₀ (j + 1) ≤ E₀ j ∧ c_inv (j + 1) ≤ c_inv j)) :
    let D_cut := Nat.floor ((Real.log B) ^ 45)
    let W (n : ℕ) (z : ℤ × ℤ) := xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z
    let Q_np (m n : ℕ) :=
      (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z m * W n z) -
        (if sqfullPart m ≤ M₂_cut B then
          ((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
            ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart m) z * W n z
        else 0)
    |(∑ n ∈ Finset.Icc 1 N_max,
        (primLatConst *
          ∑ d ∈ (M₀ * n).divisors.filter (fun d => d ≤ D_cut), sieveDirichletCoeff d) *
          Q_np (M₀ * n) n)| ≤
      (((10 : ℝ) ^ 20 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) := by
  intro D_cut W Q_np
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  obtain ⟨hD_ge1, _, hD_hi⟩ :
      1 ≤ D_cut ∧ ((Real.log B) ^ 45) / 2 ≤ (D_cut : ℝ) ∧ (D_cut : ℝ) ≤ (Real.log B) ^ 45 :=
    floor_log_pow_bounds hB (by omega : 1 ≤ 45)
  have hX_ge1 : 1 ≤ X_lo := by
    refine le_trans ?_ hX_cut; unfold X_cut
    exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
  have hZ_ge2 : 2 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.le_floor (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  -- Helper: monotone sequences on `Icc 1 N_max` remain monotone along `k ↦ q * k` (`1 ≤ q`)
  have hS_mono_le : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ N_max → S_cut a ≤ S_cut b := by
    intro a b ha1 hab hbN
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction t with
    | zero => exact le_rfl
    | succ m ih =>
      exact (ih (by omega)).trans (hS_mono (a + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hE_dir_sub : ∀ (q : ℕ), 1 ≤ q → q * (N_max / q) ≤ N_max →
      (∀ j ∈ Finset.Icc 1 (N_max / q - 1),
        E₀ (q * j) ≤ E₀ (q * (j + 1)) ∧ c_inv (q * j) ≤ c_inv (q * (j + 1))) ∨
      (∀ j ∈ Finset.Icc 1 (N_max / q - 1),
        E₀ (q * (j + 1)) ≤ E₀ (q * j) ∧ c_inv (q * (j + 1)) ≤ c_inv (q * j)) := by
    intro q hq1 hqN
    rcases hE_dir with hinc | hdec
    · left
      have hstep : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ N_max → E₀ a ≤ E₀ b ∧ c_inv a ≤ c_inv b := by
        intro a b ha1 hab hbN
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction t with
        | zero => exact ⟨le_rfl, le_rfl⟩
        | succ m ih =>
          have hj := hinc (a + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact ⟨(ih (by omega)).1.trans hj.1, (ih (by omega)).2.trans hj.2⟩
      intro j hj
      obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
      have h1 : 1 ≤ q * j := Nat.mul_pos hq1 hj1
      have h2 : q * j ≤ q * (j + 1) := Nat.mul_le_mul_left q (by omega)
      have h3 : q * (j + 1) ≤ N_max := (Nat.mul_le_mul_left q (by omega : j + 1 ≤ N_max / q)).trans hqN
      exact hstep h1 h2 h3
    · right
      have hstep : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → b ≤ N_max → E₀ b ≤ E₀ a ∧ c_inv b ≤ c_inv a := by
        intro a b ha1 hab hbN
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hab
        clear hab
        induction t with
        | zero => exact ⟨le_rfl, le_rfl⟩
        | succ m ih =>
          have hj := hdec (a + m) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
          exact ⟨hj.1.trans (ih (by omega)).1, hj.2.trans (ih (by omega)).2⟩
      intro j hj
      obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
      have h1 : 1 ≤ q * j := Nat.mul_pos hq1 hj1
      have h2 : q * j ≤ q * (j + 1) := Nat.mul_le_mul_left q (by omega)
      have h3 : q * (j + 1) ≤ N_max := (Nat.mul_le_mul_left q (by omega : j + 1 ≤ N_max / q)).trans hqN
      exact hstep h1 h2 h3
  -- Swap `n` and `d ∈ Icc 1 D_cut`
  have hswap :
      (∑ n ∈ Finset.Icc 1 N_max,
        (primLatConst *
          ∑ d ∈ (M₀ * n).divisors.filter (fun d => d ≤ D_cut), sieveDirichletCoeff d) *
          Q_np (M₀ * n) n) =
      primLatConst * ∑ d ∈ Finset.Icc 1 D_cut,
        sieveDirichletCoeff d *
          ∑ n ∈ (Finset.Icc 1 N_max).filter (fun n => d ∣ M₀ * n), Q_np (M₀ * n) n := by
    have hn_eq : ∀ n ∈ Finset.Icc 1 N_max,
        (∑ d ∈ (M₀ * n).divisors.filter (fun d => d ≤ D_cut), sieveDirichletCoeff d) =
          ∑ d ∈ Finset.Icc 1 D_cut, if d ∣ M₀ * n then sieveDirichletCoeff d else 0 := by
      intro n hn
      have hm_pos : 1 ≤ M₀ * n := Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn).1
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdvd, _⟩, hle⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hdvd hm_pos, hle⟩, hdvd⟩
      · rintro ⟨⟨_, hle⟩, hdvd⟩
        exact ⟨⟨hdvd, by omega⟩, hle⟩
    calc (∑ n ∈ Finset.Icc 1 N_max,
            (primLatConst *
              ∑ d ∈ (M₀ * n).divisors.filter (fun d => d ≤ D_cut), sieveDirichletCoeff d) *
              Q_np (M₀ * n) n)
        = primLatConst * ∑ n ∈ Finset.Icc 1 N_max,
            (∑ d ∈ Finset.Icc 1 D_cut, if d ∣ M₀ * n then sieveDirichletCoeff d else 0) *
              Q_np (M₀ * n) n := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n hn => by rw [hn_eq n hn]; ring
      _ = primLatConst * ∑ d ∈ Finset.Icc 1 D_cut,
            sieveDirichletCoeff d *
              ∑ n ∈ (Finset.Icc 1 N_max).filter (fun n => d ∣ M₀ * n), Q_np (M₀ * n) n := by
          congr 1
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ => by split_ifs <;> ring
  -- Bound the inner `n`-sum for each `d ∈ Icc 1 D_cut` via `abs_regime2_quadWeight_nonPrincipal_le`
  let W_sup : ℝ := (1024 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)
  let W_var : ℝ := (4800 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)
  let W_lip : ℝ := ((10 : ℝ) ^ 6 * B) / (((Z_lo : ℝ) ^ 2) * ((Real.log B) ^ 6))
  have hd_inner : ∀ d ∈ Finset.Icc 1 D_cut,
      |(∑ n ∈ (Finset.Icc 1 N_max).filter (fun n => d ∣ M₀ * n), Q_np (M₀ * n) n)| ≤
        (((10 : ℝ) ^ 17 * divisorsPow16Const) * B) / ((Real.log B) ^ 3) := by
    intro d hd
    obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd
    let g := Nat.gcd M₀ d
    have hg_pos : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₀ d) hM₀
    let q := d / g
    have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_right M₀ d)) hg_pos
    have hq_le_d : q ≤ d := Nat.div_le_self d g
    let M₁ := M₀ * q
    let N₁ := N_max / q
    have hM₁_ge1 : 1 ≤ M₁ := Nat.mul_pos hM₀ hq_pos
    have hM₁_hi : (M₁ : ℝ) ≤ (Real.log B) ^ 120 := by
      dsimp [M₁]; push_cast
      have hqr : (q : ℝ) ≤ (Real.log B) ^ 45 :=
        (by exact_mod_cast (hq_le_d.trans hd_hi) : (q : ℝ) ≤ (D_cut : ℝ)).trans hD_hi
      calc (M₀ : ℝ) * (q : ℝ) ≤ ((Real.log B) ^ 40) * ((Real.log B) ^ 45) :=
            mul_le_mul hM₀_hi hqr (Nat.cast_nonneg _) (by positivity)
        _ = (Real.log B) ^ 85 := pow_add_eq_r2 (m := 40) (n := 45) (k := 85) (by omega)
        _ ≤ (Real.log B) ^ 120 :=
            pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 85 ≤ 120)
    have hN₁_hyp : N₁ ≤ hypNMax X_hi Z_hi M₁ := by
      unfold hypNMax
      rw [Nat.le_sqrt, Nat.le_div_iff_mul_le hM₁_ge1]
      have hqN : q * N₁ ≤ hypNMax X_hi Z_hi M₀ := (Nat.mul_div_le N_max q).trans hN_max
      have hs : ((hypNMax X_hi Z_hi M₀) * (hypNMax X_hi Z_hi M₀)) * M₀ ≤ 2 * X_hi ^ 2 * Z_hi :=
        (Nat.le_div_iff_mul_le hM₀).mp (Nat.sqrt_le _)
      calc (N₁ * N₁) * M₁ = (N₁ * N₁ * q) * M₀ := by dsimp [M₁]; ring
        _ ≤ (N₁ * N₁ * (q * q)) * M₀ :=
            Nat.mul_le_mul_right M₀ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left q hq_pos))
        _ = ((q * N₁) * (q * N₁)) * M₀ := by ring
        _ ≤ ((hypNMax X_hi Z_hi M₀) * (hypNMax X_hi Z_hi M₀)) * M₀ :=
            Nat.mul_le_mul_right M₀ (Nat.mul_le_mul hqN hqN)
        _ ≤ 2 * X_hi ^ 2 * Z_hi := hs
    have hdvd_iff : ∀ n : ℕ, d ∣ M₀ * n ↔ q ∣ n := by
      intro n
      have hcop : Nat.Coprime (M₀ / g) q := Nat.coprime_div_gcd_div_gcd hg_pos
      have hd_eq : g * q = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right M₀ d)
      have hM_eq : g * (M₀ / g) = M₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left M₀ d)
      constructor
      · intro h
        have h' : g * q ∣ g * ((M₀ / g) * n) := by
          rw [← mul_assoc, hM_eq, hd_eq]; exact h
        exact hcop.symm.dvd_of_dvd_mul_left ((Nat.mul_dvd_mul_iff_left hg_pos).mp h')
      · rintro ⟨k, rfl⟩
        refine ⟨(M₀ / g) * k, ?_⟩
        calc M₀ * (q * k) = (g * (M₀ / g)) * (q * k) := by rw [hM_eq]
          _ = (g * q) * ((M₀ / g) * k) := by ring
          _ = d * ((M₀ / g) * k) := by rw [hd_eq]
    have hbij :
        (∑ n ∈ (Finset.Icc 1 N_max).filter (fun n => d ∣ M₀ * n), Q_np (M₀ * n) n) =
          ∑ n' ∈ Finset.Icc 1 N₁, Q_np (M₁ * n') (q * n') := by
      symm
      refine Finset.sum_bij (fun n' _ => q * n') ?_ ?_ ?_ ?_
      · intro n' hn'
        obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn'
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hq_pos hn1,
            (Nat.mul_le_mul_left q hn_hi).trans (Nat.mul_div_le N_max q)⟩,
           (hdvd_iff (q * n')).mpr ⟨n', rfl⟩⟩
      · intro a _ b _ heq
        exact Nat.eq_of_mul_eq_mul_left hq_pos heq
      · intro n hn
        obtain ⟨hn_icc, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn_icc
        obtain ⟨n', rfl⟩ := (hdvd_iff n).mp hdvd
        have hn'_pos : 1 ≤ n' := by
          by_contra h0; have : n' = 0 := by omega
          rw [this, mul_zero] at hn1; omega
        have hn'_hi : n' ≤ N₁ := (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [mul_comm]; exact hn_hi)
        exact ⟨n', Finset.mem_Icc.mpr ⟨hn'_pos, hn'_hi⟩, rfl⟩
      · intro n' _
        have hm_eq : M₁ * n' = M₀ * (q * n') := by dsimp [M₁]; ring
        rw [hm_eq]
    rw [hbij]
    have hqn_mem : ∀ n' ∈ Finset.Icc 1 N₁, q * n' ∈ Finset.Icc 1 N_max := fun n' hn' => by
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn'
      exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hq_pos h1,
        (Nat.mul_le_mul_left q h2).trans (Nat.mul_div_le N_max q)⟩
    have hWs : ∀ n' ∈ Finset.Icc 1 N₁, ∀ z ∈ discZAnnulus Z_lo Z_hi, |W (q * n') z| ≤ W_sup := by
      intro n' _ z hz
      have hz_lo : Z_lo ≤ MaxNorm2 z := (Finset.mem_filter.mp hz).2.2.1.le
      obtain ⟨h0, hhi⟩ := xContZSlice_bounds hB hX_ge1 hX_hi hZ_ge2 _ _ _ hz_lo
      dsimp [W, W_sup]; rw [abs_of_nonneg h0]; exact hhi
    have hWv : ∀ z ∈ canonNonSqZFinset Z_lo Z_hi,
        (∑ j ∈ Finset.Icc 1 (N₁ - 1), |W (q * (j + 1)) z - W (q * j) z|) ≤ W_var := by
      intro z hz
      obtain ⟨hz_box, _, _, _, _, hz_lo, hz_hi, _⟩ := canonNonSqZFinset_props (by omega) hz
      have hz_B : MaxNorm2 z ≤ Nat.floor B := hz_hi.trans hZ_B
      exact xContZSlice_variation_le hB hX_ge1 hX_hi hX_B hZ_ge2 hz_lo.le hz_B
        (fun n' hn' => hE₀_nn _ (hqn_mem n' hn'))
        (fun n' hn' => hc_nn _ (hqn_mem n' hn'))
        (fun n' hn' => hS_ge1 _ (hqn_mem n' hn'))
        (fun n' hn' => hE_ge1 _ (hqn_mem n' hn'))
        (fun j hj => by
          obtain ⟨hj1, hj_hi⟩ := Finset.mem_Icc.mp hj
          exact hS_mono_le (Nat.mul_pos hq_pos hj1)
            (Nat.mul_le_mul_left q (by omega))
            ((Nat.mul_le_mul_left q (by omega : j + 1 ≤ N₁)).trans (Nat.mul_div_le N_max q)))
        (hE_dir_sub q hq_pos (Nat.mul_div_le N_max q))
    have hWl : ∀ n' ∈ Finset.Icc 1 N₁, ∀ z₀ ∈ discZAnnulus Z_lo Z_hi, ∀ z ∈ discZAnnulus Z_lo Z_hi,
        z.1 = z₀.1 → |(z.2 : ℝ) - (z₀.2 : ℝ)| ≤ (Z_lo : ℝ) / ((Real.log B) ^ 25) →
        |W (q * n') z - W (q * n') z₀| ≤ W_lip := by
      intro n' hn' z₀ hz₀ z hz h1Eq h2Diff
      have hm := hqn_mem n' hn'
      have hz₀_lo : Z_lo ≤ MaxNorm2 z₀ := (Finset.mem_filter.mp hz₀).2.2.1.le
      have hz_lo : Z_lo ≤ MaxNorm2 z := (Finset.mem_filter.mp hz).2.2.1.le
      have hsh : realNorm2 (intCast2 z - intCast2 z₀) ≤ (Z_lo : ℝ) / ((Real.log B) ^ 25) := by
        unfold realNorm2 intCast2
        dsimp
        rw [h1Eq, sub_self, abs_zero]
        exact max_le (by positivity) h2Diff
      exact abs_xContZSlice_sub_of_z_shift_le hB hX_ge1 hX_hi hZ_ge2
        (hE₀_nn _ hm) (hc_nn _ hm) (le_trans zero_le_one (hS_ge1 _ hm)) (hE_ge1 _ hm)
        hz₀_lo hz_lo hsh
    have hnp := abs_regime2_quadWeight_nonPrincipal_le hB
      (by dsimp [W_sup]; positivity) (by dsimp [W_var]; positivity) (by dsimp [W_lip]; positivity)
      hX_B hZ_cut hZ_hi hZ_B hM₁_ge1 hM₁_hi hN₁_hyp (fun n' z => W (q * n') z) hWs hWv hWl
    refine hnp.trans ?_
    have hZ2_ne : ((Z_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hZ_pos.ne'
    have ht1 :
        (((10 : ℝ) ^ 12 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var)) /
          ((Real.log B) ^ 6)) ≤
        (((10 : ℝ) ^ 16 * divisorsPow16Const) * B) / ((Real.log B) ^ 3) := by
      have heq :
          (((10 : ℝ) ^ 12 * divisorsPow16Const * ((Z_lo : ℝ) ^ 2) * (W_sup + W_var)) /
            ((Real.log B) ^ 6)) =
          ((5824 * (10 : ℝ) ^ 12 * divisorsPow16Const) * B) / ((Real.log B) ^ 5) := by
        dsimp [W_sup, W_var]
        have h6 : (Real.log B) ^ 6 = ((Real.log B) ^ 5) * Real.log B := pow_succ _ 5
        rw [← add_div, mul_div_assoc', div_div,
            div_eq_div_iff (mul_ne_zero hZ2_ne (pow_ne_zero 6 hL_pos.ne'))
              (pow_ne_zero 5 hL_pos.ne'), h6]
        ring
      rw [heq]
      refine div_le_div₀ (mul_nonneg (mul_nonneg (by positivity) hC16_nn) hB_pos.le)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hC16_nn) hB_pos.le)
        (pow_pos hL_pos 3)
        (pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 3 ≤ 5))
    have ht2 :
        ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) ≤
        (((10 : ℝ) ^ 16 * divisorsPow16Const) * B) / ((Real.log B) ^ 3) := by
      have heq :
          ((10 : ℝ) ^ 6 * ((Real.log B) ^ 3) * ((Z_lo : ℝ) ^ 2) * W_lip) =
          ((10 : ℝ) ^ 12 * B) / ((Real.log B) ^ 3) := by
        dsimp [W_lip]
        have h6 : (Real.log B) ^ 6 = ((Real.log B) ^ 3) * ((Real.log B) ^ 3) :=
          (pow_add_eq_r2 (m := 3) (n := 3) (k := 6) (by omega)).symm
        rw [mul_div_assoc',
            div_eq_div_iff (mul_ne_zero hZ2_ne (pow_ne_zero 6 hL_pos.ne'))
              (pow_ne_zero 3 hL_pos.ne'), h6]
        ring
      rw [heq]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      calc (10 : ℝ) ^ 12 * B ≤ ((10 : ℝ) ^ 16 * 1) * B :=
            mul_le_mul_of_nonneg_right (by norm_num) hB_pos.le
        _ ≤ ((10 : ℝ) ^ 16 * divisorsPow16Const) * B :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hC16 (by positivity)) hB_pos.le
    calc _ ≤ (((10 : ℝ) ^ 16 * divisorsPow16Const) * B) / ((Real.log B) ^ 3) +
              (((10 : ℝ) ^ 16 * divisorsPow16Const) * B) / ((Real.log B) ^ 3) :=
          add_le_add ht1 ht2
      _ ≤ (((10 : ℝ) ^ 17 * divisorsPow16Const) * B) / ((Real.log B) ^ 3) := by
          rw [← add_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h2_10 : 2 * (10 : ℝ) ^ 16 ≤ (10 : ℝ) ^ 17 := by norm_num
          nlinarith only [h2_10, hC16_nn, hB_pos]
  -- Sum over `1 ≤ d ≤ D_cut`
  have hharm_D : (∑ d ∈ Finset.Icc 1 D_cut, (1 : ℝ) / (d : ℝ)) ≤ 46 * Real.log B := by
    have h1 := sum_inv_Icc_le_one_add_log hD_ge1
    have hlogD : Real.log (D_cut : ℝ) ≤ 45 * Real.log B := by
      calc Real.log (D_cut : ℝ) ≤ Real.log ((Real.log B) ^ 45) :=
            Real.log_le_log (by exact_mod_cast hD_ge1) hD_hi
        _ = 45 * Real.log (Real.log B) := Real.log_pow _ 45
        _ ≤ 45 * Real.log B :=
            mul_le_mul_of_nonneg_left (Real.log_le_self hL_pos.le) (by norm_num)
    linarith only [h1, hlogD, hL]
  rw [hswap, abs_mul, (abs_of_nonneg primLatConst_bounds.1 : |primLatConst| = _)]
  calc primLatConst *
          |(∑ d ∈ Finset.Icc 1 D_cut,
              sieveDirichletCoeff d *
                ∑ n ∈ (Finset.Icc 1 N_max).filter (fun n => d ∣ M₀ * n), Q_np (M₀ * n) n)|
      ≤ 2 * (∑ d ∈ Finset.Icc 1 D_cut,
              (1 / (d : ℝ)) *
                ((((10 : ℝ) ^ 17 * divisorsPow16Const) * B) / ((Real.log B) ^ 3))) := by
        refine mul_le_mul primLatConst_bounds.2
          ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hd => ?_))
          (abs_nonneg _) zero_le_two
        rw [abs_mul]
        exact mul_le_mul (abs_sieveDirichletCoeff_le (Finset.mem_Icc.mp hd).1) (hd_inner d hd)
          (abs_nonneg _) (by positivity)
    _ = 2 * (∑ d ∈ Finset.Icc 1 D_cut, (1 : ℝ) / (d : ℝ)) *
          ((((10 : ℝ) ^ 17 * divisorsPow16Const) * B) / ((Real.log B) ^ 3)) := by
        rw [← Finset.sum_mul, ← mul_assoc]
    _ ≤ 2 * (46 * Real.log B) *
          ((((10 : ℝ) ^ 17 * divisorsPow16Const) * B) / ((Real.log B) ^ 3)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hharm_D zero_le_two)
          (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hC16_nn) hB_pos.le) (by positivity))
    _ = ((92 * (10 : ℝ) ^ 17 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) := by
        have h3 : (Real.log B) ^ 3 = ((Real.log B) ^ 2) * Real.log B := pow_succ _ 2
        rw [mul_div_assoc',
            div_eq_div_iff (pow_ne_zero 3 hL_pos.ne') (pow_ne_zero 2 hL_pos.ne'), h3]
        ring
    _ ≤ (((10 : ℝ) ^ 20 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by norm_num) hC16_nn) hB_pos.le)
          (sq_nonneg _)

/-- Tail (`d > ⌊(log B)⁴⁵⌋₊`) of the Dirichlet-expanded non-principal Regime 2 sum. -/
private lemma abs_regime2_nonPrincipal_dirichlet_tail_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_lo : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    (E₀ c_inv S_cut : ℕ → ℝ) :
    let D_cut := Nat.floor ((Real.log B) ^ 45)
    let W (n : ℕ) (z : ℤ × ℤ) := xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z
    let Q_np (m n : ℕ) :=
      (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z m * W n z) -
        (if sqfullPart m ≤ M₂_cut B then
          ((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
            ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart m) z * W n z
        else 0)
    |(∑ n ∈ Finset.Icc 1 N_max,
        (primLatConst *
          ∑ d ∈ (M₀ * n).divisors.filter (fun d => D_cut < d), sieveDirichletCoeff d) *
          Q_np (M₀ * n) n)| ≤
      (((10 : ℝ) ^ 40 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) := by
  intro D_cut W Q_np
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  obtain ⟨hD_ge1, hD_lo, _⟩ :
      1 ≤ D_cut ∧ ((Real.log B) ^ 45) / 2 ≤ (D_cut : ℝ) ∧ (D_cut : ℝ) ≤ (Real.log B) ^ 45 :=
    floor_log_pow_bounds hB (by omega : 1 ≤ 45)
  have hD_pos : (0 : ℝ) < (D_cut : ℝ) := by exact_mod_cast hD_ge1
  have hZ_lo_r : 16 * ((Real.log B) ^ 160) ≤ (Z_lo : ℝ) := by
    have h1 : 16 * ((Real.log B) ^ 160) ≤ (Z_cut B : ℝ) := by
      unfold Z_cut
      have h1 : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith)
      have hlt := Nat.lt_floor_add_one (32 * ((Real.log B) ^ 160))
      linarith
    exact h1.trans (by exact_mod_cast hZ_cut)
  have hZ_ge2 : 2 ≤ Z_lo := by
    have : (2 : ℝ) ≤ (Z_lo : ℝ) :=
      (by norm_num : (2 : ℝ) ≤ 16 * 1).trans
        ((mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith)) (by norm_num)).trans hZ_lo_r)
    exact_mod_cast this
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast (by omega : 0 < Z_lo)
  rcases eq_zero_or_pos N_max with rfl | hN_pos
  · simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, abs_zero]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) hC16_nn) hB_pos.le) (sq_nonneg _)
  · let M_max : ℕ := 2 * (Nat.floor B + 1) ^ 3
    have hMmax_pos : 1 ≤ M_max := Nat.succ_le_of_lt (by dsimp [M_max]; positivity)
    have hMn_le : ∀ n ∈ Finset.Icc 1 N_max, M₀ * n ≤ M_max := by
      intro n hn
      obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hsq : (n * n) * M₀ ≤ 2 * X_hi ^ 2 * Z_hi :=
        (Nat.le_div_iff_mul_le hM₀).mp (Nat.le_sqrt.mp (hn_hi.trans hN_max))
      calc M₀ * n ≤ M₀ * (n * n) := Nat.mul_le_mul_left M₀ (Nat.le_mul_of_pos_left n hn1)
        _ = (n * n) * M₀ := mul_comm _ _
        _ ≤ 2 * X_hi ^ 2 * Z_hi := hsq
        _ ≤ 2 * (Nat.floor B) ^ 2 * Nat.floor B :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hX_B 2)) hZ_B
        _ ≤ M_max := by
            dsimp [M_max]
            have h1 : Nat.floor B ≤ Nat.floor B + 1 := Nat.le_succ _
            calc 2 * (Nat.floor B) ^ 2 * Nat.floor B
                ≤ 2 * (Nat.floor B + 1) ^ 2 * (Nat.floor B + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 2)) h1
              _ = 2 * (Nat.floor B + 1) ^ 3 := by ring
    have hlogM : 1 + Real.log (M_max : ℝ) ≤ 5 * Real.log B := by
      have h1 : (Nat.floor B + 1 : ℝ) ≤ 2 * B := by
        have hb1 : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
        have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
        linarith
      have hM_le : (M_max : ℝ) ≤ 16 * (B ^ 3) := by
        dsimp [M_max]
        calc ((2 * (Nat.floor B + 1) ^ 3 : ℕ) : ℝ)
            = 2 * (((Nat.floor B : ℝ) + 1) ^ 3) := by push_cast; ring
          _ ≤ 2 * ((2 * B) ^ 3) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) zero_le_two
          _ = 16 * (B ^ 3) := by ring
      have hlog16 : Real.log 16 ≤ 4 := by
        have : (16 : ℝ) ≤ Real.exp 4 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 :=
            (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two he2 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
          _ = 4 := Real.log_exp 4
      have hl : Real.log (M_max : ℝ) ≤ 4 + 3 * Real.log B := by
        calc Real.log (M_max : ℝ) ≤ Real.log (16 * (B ^ 3)) :=
              Real.log_le_log (by exact_mod_cast hMmax_pos) hM_le
          _ = Real.log 16 + Real.log (B ^ 3) :=
              Real.log_mul (by norm_num) (pow_ne_zero 3 hB_pos.ne')
          _ = Real.log 16 + 3 * Real.log B := by rw [Real.log_pow]; ring
          _ ≤ 4 + 3 * Real.log B := by linarith only [hlog16]
      linarith only [hl, hL]
    let F_sup : ℝ := (1024 * B * Real.log B) / ((Z_lo : ℝ) ^ 2)
    have hS_box : canonNonSqZFinset Z_lo Z_hi ⊆ intBox2 Z_hi := fun z hz =>
      (canonNonSqZFinset_props (by omega) hz).1
    have hS_prim : ∀ z ∈ canonNonSqZFinset Z_lo Z_hi,
        Int.gcd z.1 z.2 = 1 ∧ z.1 ≠ 0 ∧ z.2 ≠ 0 := fun z hz => by
      obtain ⟨_, _, hc, h1, h2, _, _, _⟩ := canonNonSqZFinset_props (by omega) hz
      exact ⟨hc, h1, h2⟩
    have hZhi_r : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
    have hpt_n : ∀ n ∈ Finset.Icc 1 N_max,
        |(primLatConst *
            ∑ d ∈ (M₀ * n).divisors.filter (fun d => D_cut < d), sieveDirichletCoeff d) *
            Q_np (M₀ * n) n| ≤
          ((108000 * B * Real.log B) / (D_cut : ℝ)) *
            (((((M₀ * n).divisors.card : ℕ) : ℝ) ^ 5) / ((M₀ * n : ℕ) : ℝ)) := by
      intro n hn
      set m := M₀ * n
      have hm1 : 1 ≤ m := Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hτ_ge1 : (1 : ℝ) ≤ ((m.divisors.card : ℕ) : ℝ) := by
        have : 1 ≤ m.divisors.card := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
        exact_mod_cast this
      have hd_tail :
          |(∑ d ∈ m.divisors.filter (fun d => D_cut < d), sieveDirichletCoeff d)| ≤
            ((m.divisors.card : ℕ) : ℝ) / (D_cut : ℝ) := by
        calc |(∑ d ∈ m.divisors.filter (fun d => D_cut < d), sieveDirichletCoeff d)|
            ≤ ∑ d ∈ m.divisors.filter (fun d => D_cut < d), |sieveDirichletCoeff d| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _d ∈ m.divisors.filter (fun d => D_cut < d), (1 : ℝ) / (D_cut : ℝ) := by
              refine Finset.sum_le_sum fun d hd => ?_
              have hd_gt : D_cut < d := (Finset.mem_filter.mp hd).2
              exact (abs_sieveDirichletCoeff_le (by omega)).trans
                (div_le_div₀ zero_le_one le_rfl hD_pos (by exact_mod_cast hd_gt.le))
          _ ≤ (((m.divisors.card : ℕ) : ℝ)) * (1 / (D_cut : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast Finset.card_filter_le m.divisors _) (by positivity)
          _ = ((m.divisors.card : ℕ) : ℝ) / (D_cut : ℝ) := mul_one_div _ _
      have hW_le : ∀ z ∈ canonNonSqZFinset Z_lo Z_hi, 0 ≤ W n z ∧ W n z ≤ F_sup := fun z hz => by
        have hz_lo : Z_lo ≤ MaxNorm2 z := (canonNonSqZFinset_props (by omega) hz).2.2.2.2.2.1.le
        exact xContZSlice_bounds hB hX_lo hX_hi hZ_ge2 _ _ _ hz_lo
      have hQ1 :
          |(∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z m * W n z)| ≤
            (16384 * B * Real.log B * (((m.divisors.card : ℕ) : ℝ) ^ 4)) / (m : ℝ) := by
        have hnn : 0 ≤ ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z m * W n z :=
          Finset.sum_nonneg fun z hz =>
            mul_nonneg (quadSublatListWeight_nonneg _) (hW_le z hz).1
        rw [abs_of_nonneg hnn]
        calc (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z m * W n z)
            ≤ (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z m) * F_sup := by
              rw [Finset.sum_mul]
              exact Finset.sum_le_sum fun z hz =>
                mul_le_mul_of_nonneg_left (hW_le z hz).2 (quadSublatListWeight_nonneg _)
          _ ≤ ((4 * ((Z_hi : ℝ) ^ 2) * (((m.divisors.card : ℕ) : ℝ) ^ 4)) / (m : ℝ)) * F_sup :=
              mul_le_mul_of_nonneg_right
                (sum_zBox_quadSublatWeight_le hm1 Z_hi hS_box hS_prim)
                (by dsimp [F_sup]; positivity)
          _ ≤ ((16 * ((Z_lo : ℝ) ^ 2) * (((m.divisors.card : ℕ) : ℝ) ^ 4)) / (m : ℝ)) * F_sup := by
              have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hZhi_r 2
              exact mul_le_mul_of_nonneg_right
                (div_le_div_of_nonneg_right
                  (mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity))
                  hm_pos.le)
                (by dsimp [F_sup]; positivity)
          _ = (16384 * B * Real.log B * (((m.divisors.card : ℕ) : ℝ) ^ 4)) / (m : ℝ) := by
              dsimp [F_sup]
              have hZ2_ne : ((Z_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hZ_pos.ne'
              rw [div_mul_div_comm,
                  div_eq_div_iff (mul_ne_zero hm_pos.ne' hZ2_ne) hm_pos.ne']
              ring
      have hQ2 :
          |(if sqfullPart m ≤ M₂_cut B then
              ((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
                ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart m) z * W n z
            else 0)| ≤
            (36864 * B * Real.log B * (((m.divisors.card : ℕ) : ℝ) ^ 4)) / (m : ℝ) := by
        split_ifs with hcut
        · obtain ⟨hu1, hf1, hmul_uf, _, _, _⟩ := sqfreeUnitary_sqfullPart_props hm1
          have hu_pos : (0 : ℝ) < (sqfreeUnitary m : ℝ) := by exact_mod_cast hu1
          have hf_pos : (0 : ℝ) < (sqfullPart m : ℝ) := by exact_mod_cast hf1
          have hnn : 0 ≤ ((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
              ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart m) z * W n z :=
            mul_nonneg (by positivity) (Finset.sum_nonneg fun z hz =>
              mul_nonneg (modQuadWeight_nonneg _ z) (hW_le z hz).1)
          rw [abs_of_nonneg hnn]
          have hbox_le :
              (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart m) z) ≤
                (36 * ((Z_lo : ℝ) ^ 2)) / (sqfullPart m : ℝ) := by
            have h1 :
                (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart m) z) ≤
                  ∑ z' ∈ intBox2 Z_hi, modQuadWeight (sqfullPart m) (((1 : ℕ) : ℤ) * z'.1, ((1 : ℕ) : ℤ) * z'.2) := by
              simp only [Nat.cast_one, one_mul]
              exact Finset.sum_le_sum_of_subset_of_nonneg hS_box (fun _ _ _ => modQuadWeight_nonneg _ _)
            have h2 := sum_intBox2_modQuadWeight_smul_le hf1 (Nat.coprime_one_left _) Z_hi
            have hf_le_Z : (sqfullPart m : ℝ) ≤ (Z_lo : ℝ) := by
              have hM2_le : (M₂_cut B : ℝ) ≤ (Real.log B) ^ 36 := Nat.floor_le (by positivity)
              calc (sqfullPart m : ℝ) ≤ (M₂_cut B : ℝ) := by exact_mod_cast hcut
                _ ≤ (Real.log B) ^ 36 := hM2_le
                _ ≤ 16 * ((Real.log B) ^ 160) :=
                    (pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL])
                      (by omega : 36 ≤ 160)).trans
                      (by have : 0 ≤ (Real.log B) ^ 160 := (by positivity); linarith)
                _ ≤ (Z_lo : ℝ) := hZ_lo_r
            have hdiv_le : ((Z_hi / sqfullPart m + 1 : ℕ) : ℝ) ≤ (3 * (Z_lo : ℝ)) / (sqfullPart m : ℝ) := by
              push_cast
              have hq : ((Z_hi / sqfullPart m : ℕ) : ℝ) ≤ (2 * (Z_lo : ℝ)) / (sqfullPart m : ℝ) := by
                rw [le_div_iff₀ hf_pos]
                have hn : (Z_hi / sqfullPart m) * sqfullPart m ≤ Z_hi := Nat.div_mul_le_self _ _
                exact (by exact_mod_cast hn : ((Z_hi / sqfullPart m : ℕ) : ℝ) * (sqfullPart m : ℝ) ≤ (Z_hi : ℝ)).trans hZhi_r
              have h1_div : (1 : ℝ) ≤ (Z_lo : ℝ) / (sqfullPart m : ℝ) := (one_le_div hf_pos).mpr hf_le_Z
              calc ((Z_hi / sqfullPart m : ℕ) : ℝ) + 1
                  ≤ (2 * (Z_lo : ℝ)) / (sqfullPart m : ℝ) + (Z_lo : ℝ) / (sqfullPart m : ℝ) :=
                    add_le_add hq h1_div
                _ = (3 * (Z_lo : ℝ)) / (sqfullPart m : ℝ) := by rw [← add_div]; ring
            refine (h1.trans h2).trans ?_
            calc 4 * ((((Z_hi / sqfullPart m + 1 : ℕ) : ℝ) ^ 2)) * (sqfullPart m : ℝ)
                ≤ 4 * (((3 * (Z_lo : ℝ)) / (sqfullPart m : ℝ)) ^ 2) * (sqfullPart m : ℝ) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hdiv_le 2) (by norm_num))
                    hf_pos.le
              _ = (36 * ((Z_lo : ℝ) ^ 2)) / (sqfullPart m : ℝ) := by
                  rw [div_pow, mul_div_assoc', div_mul_eq_mul_div,
                      div_eq_div_iff (pow_ne_zero 2 hf_pos.ne') hf_pos.ne']
                  ring
          have hm_eq : (sqfreeUnitary m : ℝ) * (sqfullPart m : ℝ) = (m : ℝ) := by exact_mod_cast hmul_uf
          calc ((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
                  (∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart m) z * W n z)
              ≤ ((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
                  ((∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart m) z) * F_sup) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [Finset.sum_mul]
                exact Finset.sum_le_sum fun z hz =>
                  mul_le_mul_of_nonneg_left (hW_le z hz).2 (modQuadWeight_nonneg _ z)
            _ ≤ ((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
                  (((36 * ((Z_lo : ℝ) ^ 2)) / (sqfullPart m : ℝ)) * F_sup) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hbox_le (by dsimp [F_sup]; positivity))
                  (by positivity)
            _ = (36864 * B * Real.log B) / (m : ℝ) := by
                dsimp [F_sup]
                have hZ2_ne : ((Z_lo : ℝ) ^ 2) ≠ 0 := pow_ne_zero 2 hZ_pos.ne'
                rw [← hm_eq, div_mul_div_comm, div_mul_div_comm,
                    div_eq_div_iff
                      (mul_ne_zero hu_pos.ne' (mul_ne_zero hf_pos.ne' hZ2_ne))
                      (mul_ne_zero hu_pos.ne' hf_pos.ne')]
                ring
            _ ≤ (36864 * B * Real.log B * (((m.divisors.card : ℕ) : ℝ) ^ 4)) / (m : ℝ) := by
                have hτ4 : (1 : ℝ) ≤ (((m.divisors.card : ℕ) : ℝ) ^ 4) := one_le_pow₀ hτ_ge1
                exact div_le_div_of_nonneg_right
                  (le_mul_of_one_le_right (by positivity) hτ4) hm_pos.le
        · rw [abs_zero]; positivity
      have hQ_np_le :
          |Q_np m n| ≤ (54000 * B * Real.log B * (((m.divisors.card : ℕ) : ℝ) ^ 4)) / (m : ℝ) := by
        dsimp [Q_np]
        refine (abs_sub _ _).trans ((add_le_add hQ1 hQ2).trans ?_)
        rw [← add_div]
        refine div_le_div_of_nonneg_right ?_ hm_pos.le
        have : 0 ≤ B * Real.log B * (((m.divisors.card : ℕ) : ℝ) ^ 4) := by positivity
        linarith only [this]
      rw [abs_mul, abs_mul, (abs_of_nonneg primLatConst_bounds.1 : |primLatConst| = _)]
      calc primLatConst *
              |(∑ d ∈ m.divisors.filter (fun d => D_cut < d), sieveDirichletCoeff d)| *
              |Q_np m n|
          ≤ 2 * (((m.divisors.card : ℕ) : ℝ) / (D_cut : ℝ)) *
              ((54000 * B * Real.log B * (((m.divisors.card : ℕ) : ℝ) ^ 4)) / (m : ℝ)) :=
            mul_le_mul
              (mul_le_mul primLatConst_bounds.2 hd_tail (abs_nonneg _) zero_le_two)
              hQ_np_le (abs_nonneg _) (by positivity)
        _ = ((108000 * B * Real.log B) / (D_cut : ℝ)) *
              (((((m.divisors.card : ℕ) : ℝ) ^ 5) / (m : ℝ))) := by
            have hlhs :
                2 * (((m.divisors.card : ℕ) : ℝ) / (D_cut : ℝ)) *
                  ((54000 * B * Real.log B * (((m.divisors.card : ℕ) : ℝ) ^ 4)) / (m : ℝ)) =
                (2 * ((m.divisors.card : ℕ) : ℝ) *
                  (54000 * B * Real.log B * (((m.divisors.card : ℕ) : ℝ) ^ 4))) /
                  ((D_cut : ℝ) * (m : ℝ)) := by
              rw [mul_div_assoc', mul_div_assoc', div_mul_eq_mul_div, div_div]
            have hrhs :
                ((108000 * B * Real.log B) / (D_cut : ℝ)) *
                  (((((m.divisors.card : ℕ) : ℝ) ^ 5) / (m : ℝ))) =
                ((108000 * B * Real.log B) * (((m.divisors.card : ℕ) : ℝ) ^ 5)) /
                  ((D_cut : ℝ) * (m : ℝ)) := div_mul_div_comm _ _ _ _
            rw [hlhs, hrhs]; congr 1; ring
    -- Map `n ↦ M₀ * n` injectively into `Finset.Icc 1 M_max`
    have hsum_m :
        (∑ n ∈ Finset.Icc 1 N_max,
          (((((M₀ * n).divisors.card : ℕ) : ℝ) ^ 5) / ((M₀ * n : ℕ) : ℝ))) ≤
        (5 * Real.log B) ^ 32 := by
      let φ (n : ℕ) : ℕ := M₀ * n
      have hinj : Set.InjOn φ (Finset.Icc 1 N_max : Set ℕ) :=
        fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hM₀ h
      have hsub : (Finset.Icc 1 N_max).image φ ⊆ Finset.Icc 1 M_max := by
        intro m hm
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
        exact Finset.mem_Icc.mpr ⟨Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn).1, hMn_le n hn⟩
      calc (∑ n ∈ Finset.Icc 1 N_max,
              (((((M₀ * n).divisors.card : ℕ) : ℝ) ^ 5) / ((M₀ * n : ℕ) : ℝ)))
          = ∑ m ∈ (Finset.Icc 1 N_max).image φ, ((((m.divisors.card : ℕ) : ℝ) ^ 5) / (m : ℝ)) :=
            (Finset.sum_image (f := fun m : ℕ => (((m.divisors.card : ℕ) : ℝ) ^ 5) / (m : ℝ))
              (fun x hx y hy h => hinj hx hy h)).symm
        _ ≤ ∑ m ∈ Finset.Icc 1 M_max, ((((m.divisors.card : ℕ) : ℝ) ^ 5) / (m : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (1 + Real.log (M_max : ℝ)) ^ 32 := by
            simpa using sum_divisors_pow_div_Icc_le 5 hMmax_pos
        _ ≤ (5 * Real.log B) ^ 32 := by
            have hnn : 0 ≤ 1 + Real.log (M_max : ℝ) := by
              have : (1 : ℝ) ≤ (M_max : ℝ) := by exact_mod_cast hMmax_pos
              linarith [Real.log_nonneg this]
            exact pow_le_pow_left₀ hnn hlogM 32
    calc |(∑ n ∈ Finset.Icc 1 N_max, _)|
        ≤ ∑ n ∈ Finset.Icc 1 N_max,
            ((108000 * B * Real.log B) / (D_cut : ℝ)) *
              (((((M₀ * n).divisors.card : ℕ) : ℝ) ^ 5) / ((M₀ * n : ℕ) : ℝ)) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_n)
      _ = ((108000 * B * Real.log B) / (D_cut : ℝ)) *
            (∑ n ∈ Finset.Icc 1 N_max,
              (((((M₀ * n).divisors.card : ℕ) : ℝ) ^ 5) / ((M₀ * n : ℕ) : ℝ))) := by
          rw [← Finset.mul_sum]
      _ ≤ ((108000 * B * Real.log B) / (((Real.log B) ^ 45) / 2)) * ((5 * Real.log B) ^ 32) :=
          mul_le_mul
            (div_le_div₀ (by positivity) le_rfl (by positivity) hD_lo)
            hsum_m (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = ((216000 * (5 : ℝ) ^ 32) * B) / ((Real.log B) ^ 12) := by
          have h45 : (Real.log B) ^ 45 = ((Real.log B) ^ 12) * ((Real.log B) ^ 32) * Real.log B := by
            ring
          rw [mul_pow, div_div_eq_mul_div, div_mul_eq_mul_div,
              div_eq_div_iff (pow_ne_zero 45 hL_pos.ne') (pow_ne_zero 12 hL_pos.ne'), h45]
          ring
      _ ≤ (((10 : ℝ) ^ 40 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) := by
          refine div_le_div₀ (mul_nonneg (mul_nonneg (by positivity) hC16_nn) hB_pos.le) ?_
            (pow_pos hL_pos 2)
            (pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 2 ≤ 12))
          have h5_10 : 216000 * (5 : ℝ) ^ 32 ≤ (10 : ℝ) ^ 40 * 1 := by norm_num
          calc (216000 * (5 : ℝ) ^ 32) * B
              ≤ ((10 : ℝ) ^ 40 * 1) * B := mul_le_mul_of_nonneg_right h5_10 hB_pos.le
            _ ≤ ((10 : ℝ) ^ 40 * divisorsPow16Const) * B :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hC16 (by positivity)) hB_pos.le

/-- Principal (`u = 1`, `sqfullPart (M₀ * n) ≤ M₂_cut B`) sum minus full continuous hyperbola sum. -/
private lemma abs_regime2_principal_sum_sub_cont_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        ((primLatConst * ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
          (if sqfullPart (M₀ * n) ≤ M₂_cut B then
            ((1 : ℝ) / (sqfreeUnitary (M₀ * n) : ℝ)) *
              ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                modQuadWeight (sqfullPart (M₀ * n)) z *
                  xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z
          else 0) -
          xzLocalDensity (M₀ * n) *
            contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)))| ≤
      (60000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        (((10 : ℝ) ^ 8 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hlogM₀_nn : 0 ≤ Real.log (M₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₀)
  have hX_ge1 : 1 ≤ X_lo := by
    refine le_trans ?_ hX_cut; unfold X_cut
    exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
  have hZ_ge2 : 2 ≤ Z_lo := by
    refine le_trans ?_ hZ_cut; unfold Z_cut
    exact Nat.le_floor (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); push_cast; linarith)
  rcases eq_zero_or_pos N_max with rfl | hN_pos
  · simp only [Finset.Icc_eq_empty (by omega : ¬ (1 ≤ 0)), Finset.sum_empty, abs_zero]
    exact add_nonneg
      (div_nonneg (by nlinarith only [hB_pos, hlogM₀_nn]) (by positivity))
      (div_nonneg (mul_nonneg (mul_nonneg (by positivity) hC16_nn) hB_pos.le) (sq_nonneg _))
  · let M_max : ℕ := 2 * (Nat.floor B + 1) ^ 3
    have hMmax_pos : 1 ≤ M_max := Nat.succ_le_of_lt (by dsimp [M_max]; positivity)
    have hMn_le : ∀ n ∈ Finset.Icc 1 N_max, M₀ * n ≤ M_max := by
      intro n hn
      obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn
      have hsq : (n * n) * M₀ ≤ 2 * X_hi ^ 2 * Z_hi :=
        (Nat.le_div_iff_mul_le hM₀).mp (Nat.le_sqrt.mp (hn_hi.trans hN_max))
      calc M₀ * n ≤ M₀ * (n * n) := Nat.mul_le_mul_left M₀ (Nat.le_mul_of_pos_left n hn1)
        _ = (n * n) * M₀ := mul_comm _ _
        _ ≤ 2 * X_hi ^ 2 * Z_hi := hsq
        _ ≤ 2 * (Nat.floor B) ^ 2 * Nat.floor B :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hX_B 2)) hZ_B
        _ ≤ M_max := by
            dsimp [M_max]
            have h1 : Nat.floor B ≤ Nat.floor B + 1 := Nat.le_succ _
            calc 2 * (Nat.floor B) ^ 2 * Nat.floor B
                ≤ 2 * (Nat.floor B + 1) ^ 2 * (Nat.floor B + 1) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h1 2)) h1
              _ = 2 * (Nat.floor B + 1) ^ 3 := by ring
    have hlogM : 1 + Real.log (M_max : ℝ) ≤ 5 * Real.log B := by
      have h1 : (Nat.floor B + 1 : ℝ) ≤ 2 * B := by
        have hb1 : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
        have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
        linarith
      have hM_le : (M_max : ℝ) ≤ 16 * (B ^ 3) := by
        dsimp [M_max]
        calc ((2 * (Nat.floor B + 1) ^ 3 : ℕ) : ℝ)
            = 2 * (((Nat.floor B : ℝ) + 1) ^ 3) := by push_cast; ring
          _ ≤ 2 * ((2 * B) ^ 3) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h1 3) zero_le_two
          _ = 16 * (B ^ 3) := by ring
      have hlog16 : Real.log 16 ≤ 4 := by
        have : (16 : ℝ) ≤ Real.exp 4 := by
          have he2 : (2 : ℝ) ≤ Real.exp 1 :=
            (by norm_num : (2 : ℝ) ≤ 1 + 1).trans (Real.add_one_le_exp 1)
          calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
            _ ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ zero_le_two he2 4
            _ = Real.exp 4 := by rw [← Real.exp_nat_mul]; norm_num
        calc Real.log 16 ≤ Real.log (Real.exp 4) := Real.log_le_log (by norm_num) this
          _ = 4 := Real.log_exp 4
      have hl : Real.log (M_max : ℝ) ≤ 4 + 3 * Real.log B := by
        calc Real.log (M_max : ℝ) ≤ Real.log (16 * (B ^ 3)) :=
              Real.log_le_log (by exact_mod_cast hMmax_pos) hM_le
          _ = Real.log 16 + Real.log (B ^ 3) :=
              Real.log_mul (by norm_num) (pow_ne_zero 3 hB_pos.ne')
          _ = Real.log 16 + 3 * Real.log B := by rw [Real.log_pow]; ring
          _ ≤ 4 + 3 * Real.log B := by linarith only [hlog16]
      linarith only [hl, hL]
    have hP_le1 : ∀ m : ℕ, 0 ≤ ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1)) ∧
        (∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) ≤ 1 := by
      intro m
      refine ⟨Finset.prod_nonneg fun _ _ => by positivity, ?_⟩
      refine Finset.induction_on m.primeFactors le_rfl fun p s hps ih => ?_
      rw [Finset.prod_insert hps]
      have hp1 : (p : ℝ) / ((p : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      have hs_nn : 0 ≤ ∏ q ∈ s, ((q : ℝ) / ((q : ℝ) + 1)) :=
        Finset.prod_nonneg fun _ _ => by positivity
      exact (mul_le_mul hp1 ih hs_nn zero_le_one).trans (by norm_num)
    let term (n : ℕ) : ℝ :=
      (primLatConst * ∏ p ∈ (M₀ * n).primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
        (if sqfullPart (M₀ * n) ≤ M₂_cut B then
          ((1 : ℝ) / (sqfreeUnitary (M₀ * n) : ℝ)) *
            ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
              modQuadWeight (sqfullPart (M₀ * n)) z *
                xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z
        else 0) -
        xzLocalDensity (M₀ * n) * contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)
    let N_head := (Finset.Icc 1 N_max).filter (fun n => sqfullPart (M₀ * n) ≤ M₂_cut B)
    let N_tail := (Finset.Icc 1 N_max).filter (fun n => ¬ (sqfullPart (M₀ * n) ≤ M₂_cut B))
    have hsplit : (∑ n ∈ Finset.Icc 1 N_max, term n) =
        (∑ n ∈ N_head, term n) + (∑ n ∈ N_tail, term n) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N_max)
        (fun n => sqfullPart (M₀ * n) ≤ M₂_cut B) term).symm
    -- Head (`sqfullPart (M₀ * n) ≤ M₂_cut B`)
    have hhead_le :
        |(∑ n ∈ N_head, term n)| ≤
          (60000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) := by
      have hpt : ∀ n ∈ N_head,
          |term n| ≤ ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) * (1 / (n : ℝ)) := by
        intro n hn
        obtain ⟨hn_icc, hcut⟩ := Finset.mem_filter.mp hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn_icc).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        set m := M₀ * n
        have hm1 : 1 ≤ m := Nat.mul_pos hM₀ hn1
        have hm0 : m ≠ 0 := by omega
        obtain ⟨hu1, hf1, hmul_uf, _, _, _⟩ := sqfreeUnitary_sqfullPart_props hm1
        have hu_pos : (0 : ℝ) < (sqfreeUnitary m : ℝ) := by exact_mod_cast hu1
        have hf_pos : (0 : ℝ) < (sqfullPart m : ℝ) := by exact_mod_cast hf1
        have hf_hi : (sqfullPart m : ℝ) ≤ (Real.log B) ^ 36 :=
          (by exact_mod_cast hcut : (sqfullPart m : ℝ) ≤ (M₂_cut B : ℝ)).trans
            (Nat.floor_le (by positivity))
        have hm_eq : (sqfreeUnitary m : ℝ) * (sqfullPart m : ℝ) = (M₀ : ℝ) * (n : ℝ) := by
          have : sqfreeUnitary m * sqfullPart m = M₀ * n := hmul_uf
          exact_mod_cast this
        have hdens_eq :
            xzLocalDensity m =
              (primLatConst * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
                ((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
                (primLatConst / (sqfullPart m : ℝ)) := by
          unfold xzLocalDensity
          simp only [hm0, ↓reduceIte]
          have hm_cast : (m : ℝ) = (sqfreeUnitary m : ℝ) * (sqfullPart m : ℝ) := by
            exact_mod_cast hmul_uf.symm
          rw [hm_cast, div_mul_eq_mul_div, mul_one_div, div_mul_div_comm]
          ring
        dsimp [term]
        change |(primLatConst * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            (if sqfullPart m ≤ M₂_cut B then _ else 0) -
          xzLocalDensity m * contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)| ≤ _
        simp only [hcut, ↓reduceIte]
        rw [hdens_eq]
        set α_m := primLatConst * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))
        have hα_nn : 0 ≤ α_m := mul_nonneg primLatConst_bounds.1 (hP_le1 m).1
        have hα_le2 : α_m ≤ 2 :=
          (mul_le_mul primLatConst_bounds.2 (hP_le1 m).2 (hP_le1 m).1 zero_le_two).trans (by norm_num)
        have hfac :
            α_m * (((1 : ℝ) / (sqfreeUnitary m : ℝ)) *
                ∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                  modQuadWeight (sqfullPart m) z *
                    xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z) -
              (α_m * ((1 : ℝ) / (sqfreeUnitary m : ℝ)) * (primLatConst / (sqfullPart m : ℝ))) *
                contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n) =
            (α_m * ((1 : ℝ) / (sqfreeUnitary m : ℝ))) *
              ((∑ z ∈ canonNonSqZFinset Z_lo Z_hi,
                  modQuadWeight (sqfullPart m) z *
                    xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z) -
                (primLatConst / (sqfullPart m : ℝ)) *
                  contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)) := by ring
        rw [hfac, abs_mul, (abs_of_nonneg (mul_nonneg hα_nn (by positivity)) :
          |α_m * ((1 : ℝ) / (sqfreeUnitary m : ℝ))| = _)]
        have hstep := abs_regime2_principal_modQuad_sub_contHypInt_le hB
          hX_cut hX_hi hZ_cut hZ_le hZ_hi hf1 hf_hi
          (hE₀_nn n hn_icc) (hc_nn n hn_icc) (hS_nn n hn_icc) (hE_ge1 n hn_icc)
        calc (α_m * ((1 : ℝ) / (sqfreeUnitary m : ℝ))) * _
            ≤ (2 * ((1 : ℝ) / (sqfreeUnitary m : ℝ))) *
                ((6000000 * B) / ((sqfullPart m : ℝ) * ((Real.log B) ^ 2))) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hα_le2 (by positivity))
                hstep (abs_nonneg _) (by positivity)
          _ = ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) * (1 / (n : ℝ)) := by
              have hL2_ne : ((Real.log B) ^ 2) ≠ 0 := pow_ne_zero 2 hL_pos.ne'
              rw [mul_one_div, div_mul_div_comm, ← mul_assoc (sqfreeUnitary m : ℝ), hm_eq,
                  div_mul_div_comm,
                  div_eq_div_iff
                    (mul_ne_zero (mul_ne_zero hM₀_pos.ne' hn_pos.ne') hL2_ne)
                    (mul_ne_zero (mul_ne_zero hM₀_pos.ne' hL2_ne) hn_pos.ne')]
              ring
      have hharm_N : (∑ n ∈ Finset.Icc 1 N_max, (1 : ℝ) / (n : ℝ)) ≤ 5 * Real.log B := by
        have h1 := sum_inv_Icc_le_one_add_log hN_pos
        have hN_le_M : (N_max : ℝ) ≤ (M_max : ℝ) := by
          have hn : N_max ≤ M₀ * N_max := Nat.le_mul_of_pos_left N_max hM₀
          exact_mod_cast hn.trans (hMn_le N_max (Finset.mem_Icc.mpr ⟨hN_pos, le_rfl⟩))
        have hln := Real.log_le_log (by exact_mod_cast hN_pos) hN_le_M
        linarith only [h1, hln, hlogM]
      have hsub_head : N_head ⊆ Finset.Icc 1 N_max := Finset.filter_subset _ _
      calc |(∑ n ∈ N_head, term n)|
          ≤ ∑ n ∈ N_head, ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) * (1 / (n : ℝ)) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt)
        _ ≤ ∑ n ∈ Finset.Icc 1 N_max,
              ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) * (1 / (n : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_head (fun _ _ _ => by positivity)
        _ = ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) *
              (∑ n ∈ Finset.Icc 1 N_max, (1 : ℝ) / (n : ℝ)) := by
            rw [← Finset.mul_sum]
        _ ≤ ((12000000 * B) / ((M₀ : ℝ) * ((Real.log B) ^ 2))) * (5 * Real.log B) :=
            mul_le_mul_of_nonneg_left hharm_N (by positivity)
        _ = (60000000 * B) / ((M₀ : ℝ) * Real.log B) := by
            rw [sq, div_mul_eq_mul_div,
                div_eq_div_iff
                  (mul_ne_zero hM₀_pos.ne' (mul_ne_zero hL_pos.ne' hL_pos.ne'))
                  (mul_ne_zero hM₀_pos.ne' hL_pos.ne')]
            ring
        _ ≤ (60000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) :=
            div_le_div_of_nonneg_right (by nlinarith only [hB_pos, hlogM₀_nn]) (by positivity)
    -- Tail (`M₂_cut B < sqfullPart (M₀ * n)`)
    have htail_le :
        |(∑ n ∈ N_tail, term n)| ≤
          (((10 : ℝ) ^ 8 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) := by
      let ψ : ℕ → ℕ × ℕ := fun n => (sqfullPart (M₀ * n), sqfreeUnitary (M₀ * n))
      let Grid_tail : Finset (ℕ × ℕ) :=
        ((Finset.Icc (M₂_cut B + 1) M_max).filter IsSquarefullNat) ×ˢ Finset.Icc 1 M_max
      have hψ_inj : Set.InjOn ψ (N_tail : Set ℕ) := by
        intro n₁ h₁ n₂ h₂ heq
        have hm1 : 1 ≤ M₀ * n₁ := Nat.mul_pos hM₀ (Finset.mem_Icc.mp (Finset.mem_filter.mp h₁).1).1
        have hm2 : 1 ≤ M₀ * n₂ := Nat.mul_pos hM₀ (Finset.mem_Icc.mp (Finset.mem_filter.mp h₂).1).1
        have hmul1 := (sqfreeUnitary_sqfullPart_props hm1).2.2.1
        have hmul2 := (sqfreeUnitary_sqfullPart_props hm2).2.2.1
        have ha : sqfullPart (M₀ * n₁) = sqfullPart (M₀ * n₂) := congrArg Prod.fst heq
        have hb : sqfreeUnitary (M₀ * n₁) = sqfreeUnitary (M₀ * n₂) := congrArg Prod.snd heq
        exact Nat.eq_of_mul_eq_mul_left hM₀ (by rw [← hmul1, ← hmul2, ha, hb])
      have hψ_sub : N_tail.image ψ ⊆ Grid_tail := by
        intro p hp
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
        obtain ⟨hn_icc, hnot_le⟩ := Finset.mem_filter.mp hn
        have hm1 : 1 ≤ M₀ * n := Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn_icc).1
        obtain ⟨hu1, hf1, hmul, _, _, _⟩ := sqfreeUnitary_sqfullPart_props hm1
        have hMn : M₀ * n ≤ M_max := hMn_le n hn_icc
        exact Finset.mem_product.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.lt_of_not_le hnot_le),
            (Nat.le_mul_of_pos_left _ hu1).trans (hmul.trans_le hMn)⟩,
            isSquarefullNat_sqfullPart hm1⟩,
           Finset.mem_Icc.mpr ⟨hu1, (Nat.le_mul_of_pos_right _ hf1).trans (hmul.trans_le hMn)⟩⟩
      have hpt_tail : ∀ n ∈ N_tail,
          |term n| ≤ (65536 * B * Real.log B) *
            (((((ψ n).1.divisors.card : ℕ) : ℝ) ^ 4) / ((ψ n).1 : ℝ)) *
            (1 / ((ψ n).2 : ℝ)) := by
        intro n hn
        obtain ⟨hn_icc, hnot_le⟩ := Finset.mem_filter.mp hn
        set m := M₀ * n
        have hm1 : 1 ≤ m := Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn_icc).1
        have hm0 : m ≠ 0 := by omega
        obtain ⟨hu1, hf1, hmul_uf, _, _, _⟩ := sqfreeUnitary_sqfullPart_props hm1
        have hu_pos : (0 : ℝ) < (sqfreeUnitary m : ℝ) := by exact_mod_cast hu1
        have hf_pos : (0 : ℝ) < (sqfullPart m : ℝ) := by exact_mod_cast hf1
        obtain ⟨hI0, hI_hi⟩ := contHypInt_bounds hB hX_ge1 hX_hi hZ_ge2 hZ_hi (E₀ n) (c_inv n) (S_cut n)
        have hdens_le : 0 ≤ xzLocalDensity m ∧ xzLocalDensity m ≤ 4 / (m : ℝ) := by
          unfold xzLocalDensity
          simp only [hm0, ↓reduceIte]
          have hp2 : primLatConst ^ 2 ≤ 4 := by
            have := primLatConst_bounds; nlinarith
          refine ⟨mul_nonneg (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _)) (hP_le1 m).1, ?_⟩
          calc (primLatConst ^ 2 / (m : ℝ)) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))
              ≤ (4 / (m : ℝ)) * 1 :=
                mul_le_mul (div_le_div_of_nonneg_right hp2 (Nat.cast_nonneg _))
                  (hP_le1 m).2 (hP_le1 m).1 (by positivity)
            _ = 4 / (m : ℝ) := mul_one _
        have hτ4 : (1 : ℝ) ≤ ((((sqfullPart m).divisors.card : ℕ) : ℝ) ^ 4) := by
          have : 1 ≤ (sqfullPart m).divisors.card :=
            Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
          exact one_le_pow₀ (by exact_mod_cast this)
        dsimp [term]
        change |(primLatConst * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))) *
            (if sqfullPart m ≤ M₂_cut B then _ else 0) -
          xzLocalDensity m * contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)| ≤ _
        simp only [hnot_le, ↓reduceIte, mul_zero, zero_sub, abs_neg]
        rw [abs_of_nonneg (mul_nonneg hdens_le.1 hI0)]
        have hm_cast : (m : ℝ) = ((ψ n).1 : ℝ) * ((ψ n).2 : ℝ) := by
          dsimp [ψ]; rw [mul_comm]; exact_mod_cast hmul_uf.symm
        calc xzLocalDensity m * contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)
            ≤ (4 / (m : ℝ)) * (16384 * B * Real.log B) :=
              mul_le_mul hdens_le.2 hI_hi hI0 (by positivity)
          _ = (65536 * B * Real.log B) * (1 / ((ψ n).1 : ℝ)) * (1 / ((ψ n).2 : ℝ)) := by
              rw [hm_cast]
              dsimp [ψ]
              rw [div_mul_eq_mul_div, mul_one_div, mul_one_div, div_div,
                  div_eq_div_iff
                    (mul_ne_zero hf_pos.ne' hu_pos.ne')
                    (mul_ne_zero hf_pos.ne' hu_pos.ne')]
              ring
          _ ≤ (65536 * B * Real.log B) *
                (((((ψ n).1.divisors.card : ℕ) : ℝ) ^ 4) / ((ψ n).1 : ℝ)) *
                (1 / ((ψ n).2 : ℝ)) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_right hτ4 (Nat.cast_nonneg _)) (by positivity))
                (by positivity)
      have hq4_M2 : (Real.log B) ^ 9 ≤ Real.sqrt (Real.sqrt ((M₂_cut B + 1 : ℕ) : ℝ)) := by
        set q := Real.sqrt (Real.sqrt ((M₂_cut B + 1 : ℕ) : ℝ))
        have hq4 : q ^ 4 = ((M₂_cut B + 1 : ℕ) : ℝ) := by
          have : q ^ 4 = (q ^ 2) ^ 2 := by ring
          dsimp [q]
          rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
        have hl4 : ((Real.log B) ^ 9) ^ 4 ≤ q ^ 4 := by
          have h36 : ((Real.log B) ^ 9) ^ 4 = (Real.log B) ^ 36 := by ring
          rw [h36, hq4]; unfold M₂_cut; push_cast
          exact (Nat.lt_floor_add_one ((Real.log B) ^ 36)).le
        by_contra hgt
        exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
          (by omega : 4 ≠ 0)).not_ge hl4
      have hm₂_sum :
          (∑ m₂ ∈ (Finset.Icc (M₂_cut B + 1) M_max).filter IsSquarefullNat,
              (((m₂.divisors.card : ℕ) : ℝ) ^ 4) / (m₂ : ℝ)) ≤
            (15 * divisorsPow16Const) / ((Real.log B) ^ 8) := by
        have h1 := sum_sqfull_divisors_pow4_div_le (M := M₂_cut B + 1) (N := M_max)
          (by omega) hMmax_pos
        calc (∑ m₂ ∈ (Finset.Icc (M₂_cut B + 1) M_max).filter IsSquarefullNat,
                (((m₂.divisors.card : ℕ) : ℝ) ^ 4) / (m₂ : ℝ))
            ≤ (3 * divisorsPow16Const * (1 + Real.log (M_max : ℝ))) /
                Real.sqrt (Real.sqrt ((M₂_cut B + 1 : ℕ) : ℝ)) := h1
          _ ≤ (3 * divisorsPow16Const * (5 * Real.log B)) / ((Real.log B) ^ 9) :=
              div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hC16_nn) (by positivity))
                (mul_le_mul_of_nonneg_left hlogM (mul_nonneg (by norm_num) hC16_nn))
                (pow_pos hL_pos 9) hq4_M2
          _ = (15 * divisorsPow16Const) / ((Real.log B) ^ 8) := by
              have h9 : (Real.log B) ^ 9 = ((Real.log B) ^ 8) * Real.log B := pow_succ _ 8
              rw [h9, div_eq_div_iff
                (mul_ne_zero (pow_ne_zero 8 hL_pos.ne') hL_pos.ne')
                (pow_ne_zero 8 hL_pos.ne')]
              ring
      have hm₁_sum :
          (∑ m₁ ∈ Finset.Icc 1 M_max, (1 : ℝ) / (m₁ : ℝ)) ≤ 5 * Real.log B :=
        (sum_inv_Icc_le_one_add_log hMmax_pos).trans hlogM
      let g_grid (p : ℕ × ℕ) : ℝ :=
        (65536 * B * Real.log B) *
          ((((p.1.divisors.card : ℕ) : ℝ) ^ 4) / (p.1 : ℝ)) * (1 / (p.2 : ℝ))
      calc |(∑ n ∈ N_tail, term n)|
          ≤ ∑ n ∈ N_tail, g_grid (ψ n) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_tail)
        _ = ∑ p ∈ N_tail.image ψ, g_grid p :=
            (Finset.sum_image (f := g_grid) (fun x hx y hy h => hψ_inj hx hy h)).symm
        _ ≤ ∑ p ∈ Grid_tail, g_grid p :=
            Finset.sum_le_sum_of_subset_of_nonneg hψ_sub (fun _ _ _ => by dsimp [g_grid]; positivity)
        _ = (65536 * B * Real.log B) *
              (∑ m₂ ∈ (Finset.Icc (M₂_cut B + 1) M_max).filter IsSquarefullNat,
                (((m₂.divisors.card : ℕ) : ℝ) ^ 4) / (m₂ : ℝ)) *
              (∑ m₁ ∈ Finset.Icc 1 M_max, (1 : ℝ) / (m₁ : ℝ)) := by
            dsimp [Grid_tail, g_grid]
            rw [Finset.sum_product]
            simp_rw [← Finset.mul_sum]
            rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
        _ ≤ (65536 * B * Real.log B) *
              ((15 * divisorsPow16Const) / ((Real.log B) ^ 8)) * (5 * Real.log B) :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left hm₂_sum (by positivity))
              hm₁_sum
              (Finset.sum_nonneg fun _ _ => by positivity)
              (mul_nonneg (by positivity)
                (div_nonneg (mul_nonneg (by norm_num) hC16_nn) (by positivity)))
        _ = ((4915200 * divisorsPow16Const) * B) / ((Real.log B) ^ 6) := by
            have h8 : (Real.log B) ^ 8 = ((Real.log B) ^ 6) * Real.log B * Real.log B := by
              ring
            rw [mul_div_assoc', div_mul_eq_mul_div,
                div_eq_div_iff (pow_ne_zero 8 hL_pos.ne') (pow_ne_zero 6 hL_pos.ne'), h8]
            ring
        _ ≤ (((10 : ℝ) ^ 8 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) :=
            div_le_div₀ (mul_nonneg (mul_nonneg (by positivity) hC16_nn) hB_pos.le)
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num) hC16_nn) hB_pos.le)
              (pow_pos hL_pos 2)
              (pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 2 ≤ 6))
    change |(∑ n ∈ Finset.Icc 1 N_max, term n)| ≤ _
    rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add hhead_le htail_le)

/-- **Regime 2 (`Z_lo < X_lo`) Dyadic Hyperbola Sum-to-Integral Theorem**:
On every active Regime 2 dyadic box with monotone `S_cut` and monotone `(E₀, c_inv)`,
`∑_{n=1}^{N_max} discHypTerm` converges to `∑_{n=1}^{N_max} xzLocalDensity (M₀ * n) * contHypInt`. -/
theorem abs_discHypSum_sub_cont_of_z_lt_x {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_le : X_lo ≤ X_hi) (hX_hi : X_hi ≤ 2 * X_lo)
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hZ_B : Z_hi ≤ Nat.floor B)
    (hZX : Z_lo < X_lo)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n)
    (hS_mono : ∀ j ∈ Finset.Icc 1 (N_max - 1), S_cut j ≤ S_cut (j + 1))
    (hE_dir :
      (∀ j ∈ Finset.Icc 1 (N_max - 1), E₀ j ≤ E₀ (j + 1) ∧ c_inv j ≤ c_inv (j + 1)) ∨
      (∀ j ∈ Finset.Icc 1 (N_max - 1), E₀ (j + 1) ≤ E₀ j ∧ c_inv (j + 1) ≤ c_inv j)) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        (discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n) -
         xzLocalDensity (M₀ * n) *
          contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)))| ≤
      (270000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        ((10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hL_pos : 0 < Real.log B := by linarith
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  have hC16_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one hC16
  have hC16_le3 : divisorsPow16Const ≤ divisorsPow16Const ^ 3 := by
    have h2 : divisorsPow16Const ≤ divisorsPow16Const ^ 2 := by nlinarith only [hC16]
    nlinarith only [hC16, h2]
  have hX_ge1 : 1 ≤ X_lo := by
    refine le_trans ?_ hX_cut; unfold X_cut
    exact Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
  have hS_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ S_cut n :=
    fun n hn => le_trans zero_le_one (hS_ge1 n hn)
  -- 1. Inner `x`-sublattice reduction (`XZRegime2Inner` + `hQuadAvg`)
  let C_avg : ℝ := (10 : ℝ) ^ 12 * divisorsPow16Const
  have hCavg_nn : 0 ≤ C_avg := mul_nonneg (by positivity) hC16_nn
  have hinner := abs_regime2_discHyp_sub_quadWeight_slice_le hB hCavg_nn
    hX_cut hX_le hX_hi hX_B hZ_cut hZ_le hZ_hi hZ_B hZX
    hM₀ hM₀_hi hN_max hE₀_nn hc_nn hS_nn hE_ge1
    (fun M₁ N₁ h1 h2 h3 => sum_Icc_zNsq_quadSublatWeight_le hB hX_B hZ_cut hZ_hi hZ_B h1 h2 h3)
  let D_cut := Nat.floor ((Real.log B) ^ 45)
  let W (n : ℕ) (z : ℤ × ℤ) := xContZSlice B X_lo X_hi (E₀ n) (c_inv n) (S_cut n) z
  let Q_full (n : ℕ) := ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, quadSublatWeight z (M₀ * n) * W n z
  let Q_prin (n : ℕ) :=
    if sqfullPart (M₀ * n) ≤ M₂_cut B then
      ((1 : ℝ) / (sqfreeUnitary (M₀ * n) : ℝ)) *
        ∑ z ∈ canonNonSqZFinset Z_lo Z_hi, modQuadWeight (sqfullPart (M₀ * n)) z * W n z
    else 0
  let α (m : ℕ) := primLatConst * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) + 1))
  let S_disc := ∑ n ∈ Finset.Icc 1 N_max,
    discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n)
  let S_qfull := ∑ n ∈ Finset.Icc 1 N_max, α (M₀ * n) * Q_full n
  let S_np_head := ∑ n ∈ Finset.Icc 1 N_max,
    (primLatConst *
      ∑ d ∈ (M₀ * n).divisors.filter (fun d => d ≤ D_cut), sieveDirichletCoeff d) *
      (Q_full n - Q_prin n)
  let S_np_tail := ∑ n ∈ Finset.Icc 1 N_max,
    (primLatConst *
      ∑ d ∈ (M₀ * n).divisors.filter (fun d => D_cut < d), sieveDirichletCoeff d) *
      (Q_full n - Q_prin n)
  let S_prin := ∑ n ∈ Finset.Icc 1 N_max, α (M₀ * n) * Q_prin n
  let S_cont := ∑ n ∈ Finset.Icc 1 N_max,
    xzLocalDensity (M₀ * n) * contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)
  have hqfull_decomp : S_qfull = S_np_head + S_np_tail + S_prin := by
    dsimp [S_qfull, S_np_head, S_np_tail, S_prin]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hm1 : 1 ≤ M₀ * n := Nat.mul_pos hM₀ (Finset.mem_Icc.mp hn).1
    have hdir : α (M₀ * n) =
        (primLatConst *
          ∑ d ∈ (M₀ * n).divisors.filter (fun d => d ≤ D_cut), sieveDirichletCoeff d) +
        (primLatConst *
          ∑ d ∈ (M₀ * n).divisors.filter (fun d => D_cut < d), sieveDirichletCoeff d) := by
      dsimp [α]
      rw [prod_primeFactors_div_add_one_eq_sum_divisors hm1, ← mul_add]
      congr 1
      have hnot :
          (M₀ * n).divisors.filter (fun d => ¬ (d ≤ D_cut)) =
            (M₀ * n).divisors.filter (fun d => D_cut < d) :=
        Finset.filter_congr fun _ _ => not_le
      rw [← hnot]
      exact (Finset.sum_filter_add_sum_filter_not (M₀ * n).divisors
        (fun d => d ≤ D_cut) sieveDirichletCoeff).symm
    conv_lhs => rw [show Q_full n = (Q_full n - Q_prin n) + Q_prin n by ring, mul_add]
    rw [hdir]; ring
  have herr_inner :
      |S_disc - S_qfull| ≤
        (204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
          ((2 * (10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3)) * B) / ((Real.log B) ^ 2) := by
    have h1 : |S_disc - S_qfull| ≤
        (204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
          ((((10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3) + 26000000 * C_avg) * B) /
            ((Real.log B) ^ 5)) := by
      dsimp [S_disc, S_qfull, α, Q_full, W]
      rw [← Finset.sum_sub_distrib]
      exact hinner
    refine h1.trans (add_le_add le_rfl ?_)
    have hnum_le :
        ((10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3) + 26000000 * C_avg) * B ≤
          (2 * (10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3)) * B := by
      dsimp [C_avg]
      refine mul_le_mul_of_nonneg_right ?_ hB_pos.le
      have h26 : 26000000 * (10 : ℝ) ^ 12 ≤ (10 : ℝ) ^ 147 := by norm_num
      have hc : 26000000 * ((10 : ℝ) ^ 12 * divisorsPow16Const) ≤
          (10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3) := by
        rw [← mul_assoc]
        exact mul_le_mul h26 hC16_le3 hC16_nn (by positivity)
      linarith only [hc]
    exact div_le_div₀
      (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hC16_nn 3)) hB_pos.le)
      hnum_le (pow_pos hL_pos 2)
      (pow_le_pow_right₀ (a := Real.log B) (by linarith only [hL]) (by omega : 2 ≤ 5))
  have herr_np_head := abs_regime2_nonPrincipal_dirichlet_head_le hB
    hX_cut hX_hi hX_B hZ_cut hZ_hi hZ_B hM₀ hM₀_hi hN_max
    hE₀_nn hc_nn hS_ge1 hE_ge1 hS_mono hE_dir
  have herr_np_tail := abs_regime2_nonPrincipal_dirichlet_tail_le hB
    hX_ge1 hX_hi hX_B hZ_cut hZ_hi hZ_B hM₀ hN_max E₀ c_inv S_cut
  have herr_prin :
      |S_prin - S_cont| ≤
        (60000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
          (((10 : ℝ) ^ 8 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) := by
    dsimp [S_prin, S_cont, α, Q_prin, W]
    rw [← Finset.sum_sub_distrib]
    exact abs_regime2_principal_sum_sub_cont_le hB
      hX_cut hX_hi hX_B hZ_cut hZ_le hZ_hi hZ_B hM₀ hN_max
      hE₀_nn hc_nn hS_nn hE_ge1
  rw [Finset.sum_sub_distrib]
  change |S_disc - S_cont| ≤ _
  have h4way : S_disc - S_cont =
      (S_disc - S_qfull) + S_np_head + S_np_tail + (S_prin - S_cont) := by
    rw [hqfull_decomp]; ring
  rw [h4way]
  have htri :
      |(S_disc - S_qfull) + S_np_head + S_np_tail + (S_prin - S_cont)| ≤
        |S_disc - S_qfull| + |S_np_head| + |S_np_tail| + |S_prin - S_cont| := by
    calc |(((S_disc - S_qfull) + S_np_head) + S_np_tail) + (S_prin - S_cont)|
        ≤ |((S_disc - S_qfull) + S_np_head) + S_np_tail| + |S_prin - S_cont| := abs_add_le _ _
      _ ≤ (|(S_disc - S_qfull) + S_np_head| + |S_np_tail|) + |S_prin - S_cont| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ ≤ |S_disc - S_qfull| + |S_np_head| + |S_np_tail| + |S_prin - S_cont| := by
          linarith [abs_add_le (S_disc - S_qfull) S_np_head]
  refine htri.trans ((add_le_add (add_le_add (add_le_add herr_inner herr_np_head) herr_np_tail) herr_prin).trans ?_)
  have hlogM_nn : 0 ≤ 1 + Real.log (M₀ : ℝ) := by
    have : 0 ≤ Real.log (M₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₀)
    linarith
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
  have hA :
      (204800000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        (60000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) ≤
      (270000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have : 0 ≤ B * (1 + Real.log (M₀ : ℝ)) := mul_nonneg hB_pos.le hlogM_nn
    linarith only [this]
  have hB_err :
      ((2 * (10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3)) * B) / ((Real.log B) ^ 2) +
        (((10 : ℝ) ^ 20 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) +
        (((10 : ℝ) ^ 40 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) +
        (((10 : ℝ) ^ 8 * divisorsPow16Const) * B) / ((Real.log B) ^ 2) ≤
      ((10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 2) := by
    rw [← add_div, ← add_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : ((10 : ℝ) ^ 20 * divisorsPow16Const) ≤ (10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3) :=
      mul_le_mul (by norm_num) hC16_le3 hC16_nn (by positivity)
    have h2 : ((10 : ℝ) ^ 40 * divisorsPow16Const) ≤ (10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3) :=
      mul_le_mul (by norm_num) hC16_le3 hC16_nn (by positivity)
    have h3 : ((10 : ℝ) ^ 8 * divisorsPow16Const) ≤ (10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3) :=
      mul_le_mul (by norm_num) hC16_le3 hC16_nn (by positivity)
    have h5 : (5 : ℝ) * ((10 : ℝ) ^ 147) ≤ (10 : ℝ) ^ 152 := by norm_num
    have hsum :
        (2 * (10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3)) +
          ((10 : ℝ) ^ 20 * divisorsPow16Const) +
          ((10 : ℝ) ^ 40 * divisorsPow16Const) +
          ((10 : ℝ) ^ 8 * divisorsPow16Const) ≤
        (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) := by
      calc (2 * (10 : ℝ) ^ 147 * (divisorsPow16Const ^ 3)) +
              ((10 : ℝ) ^ 20 * divisorsPow16Const) +
              ((10 : ℝ) ^ 40 * divisorsPow16Const) +
              ((10 : ℝ) ^ 8 * divisorsPow16Const)
          ≤ (5 * (10 : ℝ) ^ 147) * (divisorsPow16Const ^ 3) := by
            linarith only [h1, h2, h3]
        _ ≤ ((10 : ℝ) ^ 152) * (divisorsPow16Const ^ 3) :=
            mul_le_mul_of_nonneg_right h5 (pow_nonneg hC16_nn 3)
    have hmul := mul_le_mul_of_nonneg_right hsum hB_pos.le
    linarith only [hmul]
  linarith only [hA, hB_err]

/-- **Unconditional Unified Dyadic Hyperbola Sum-to-Integral Theorem (`Regime 1 ∪ Regime 2`)**:
Dispatches `X_lo ≤ Z_lo` (`XZRegimeAssembly.abs_discHypSum_sub_cont_of_x_le_z`) and
`Z_lo < X_lo` (`abs_discHypSum_sub_cont_of_z_lt_x`) to prove uniform convergence on every
active dyadic box `(X_lo, X_hi] × (Z_lo, Z_hi]`. -/
theorem abs_discHypSum_sub_cont_le {B : ℝ} (hB : Real.exp 32 ≤ B)
    {X_lo X_hi Z_lo Z_hi M₀ N_max : ℕ}
    (hX_cut : X_cut B ≤ X_lo) (hX_le : X_lo ≤ X_hi) (hX_hi : X_hi ≤ 2 * X_lo)
    (hX_B : X_hi ≤ Nat.floor B)
    (hZ_cut : Z_cut B ≤ Z_lo) (hZ_le : Z_lo ≤ Z_hi) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    (hZ_B : Z_hi ≤ Nat.floor B)
    (hM₀ : 1 ≤ M₀) (hM₀_hi : (M₀ : ℝ) ≤ (Real.log B) ^ 40)
    (hN_max : N_max ≤ hypNMax X_hi Z_hi M₀)
    {E₀ c_inv S_cut : ℕ → ℝ}
    (hE₀_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ E₀ n)
    (hc_nn : ∀ n ∈ Finset.Icc 1 N_max, 0 ≤ c_inv n)
    (hS_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ S_cut n)
    (hE_ge1 : ∀ n ∈ Finset.Icc 1 N_max, 1 ≤ E₀ n + c_inv n * S_cut n)
    (hS_mono : ∀ j ∈ Finset.Icc 1 (N_max - 1), S_cut j ≤ S_cut (j + 1))
    (hE_dir :
      (∀ j ∈ Finset.Icc 1 (N_max - 1), E₀ j ≤ E₀ (j + 1) ∧ c_inv j ≤ c_inv (j + 1)) ∨
      (∀ j ∈ Finset.Icc 1 (N_max - 1), E₀ (j + 1) ≤ E₀ j ∧ c_inv (j + 1) ≤ c_inv j)) :
    |(∑ n ∈ Finset.Icc 1 N_max,
        (discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * n) (E₀ n) (c_inv n) (S_cut n) -
         xzLocalDensity (M₀ * n) *
          contHypInt B X_lo X_hi Z_lo Z_hi (E₀ n) (c_inv n) (S_cut n)))| ≤
      (270000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) +
        ((10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / ((Real.log B) ^ 2) := by
  rcases le_or_gt X_lo Z_lo with hXZ | hZX
  · have h1 := abs_discHypSum_sub_cont_of_x_le_z hB
      hX_cut hX_le hX_hi hX_B hZ_cut hZ_le hZ_hi hZ_B hXZ
      hM₀ hM₀_hi hN_max hE₀_nn hc_nn hS_ge1 hE_ge1
    refine h1.trans (add_le_add ?_ ?_)
    · have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
      have hlogM_nn : 0 ≤ 1 + Real.log (M₀ : ℝ) := by
        have : 0 ≤ Real.log (M₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hM₀)
        linarith
      refine div_le_div_of_nonneg_right ?_ (by
        have hL : 32 ≤ Real.log B := by
          rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
        have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀
        positivity)
      have : 0 ≤ B * (1 + Real.log (M₀ : ℝ)) := mul_nonneg hB_pos.le hlogM_nn
      linarith only [this]
    · have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
      have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
      have hC23 : divisorsPow16Const ^ 2 ≤ divisorsPow16Const ^ 3 := by
        have hnn : 0 ≤ divisorsPow16Const ^ 2 := sq_nonneg _
        calc divisorsPow16Const ^ 2 = (divisorsPow16Const ^ 2) * 1 := (mul_one _).symm
          _ ≤ (divisorsPow16Const ^ 2) * divisorsPow16Const :=
              mul_le_mul_of_nonneg_left hC16 hnn
          _ = divisorsPow16Const ^ 3 := (pow_succ _ 2).symm
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hC23 (by positivity)) hB_pos.le)
        (sq_nonneg _)
  · exact abs_discHypSum_sub_cont_of_z_lt_x hB
      hX_cut hX_le hX_hi hX_B hZ_cut hZ_le hZ_hi hZ_B hZX
      hM₀ hM₀_hi hN_max hE₀_nn hc_nn hS_ge1 hE_ge1 hS_mono hE_dir

end TruthMines.Results.FanoThreefold43Manin

end
