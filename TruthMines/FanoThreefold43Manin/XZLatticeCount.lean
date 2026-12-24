import TruthMines.FanoThreefold43Manin.XZRegime2Main
import TruthMines.FanoThreefold43Manin.PeyreConstant

/-!
# Dyadic `(x, z)` Hyperbola Recombination, `3`-State Sieve & `eulerProductAdic` Convergence

Combines `YFiberIntegral.abs_openTriples_sub_yTruncArea_sum_le`,
`XZHyperbola.dyad_yTruncArea_sum_eq_hyperbola`, and the unified Regime 1 / Regime 2 hyperbola
lattice-to-integral theorem `XZRegime2Main.abs_discHypSum_sub_cont_le` to prove:

`∃ C > 0, ∀ B ≥ exp 32,
  |#(openTriplesFinset B) - eulerProductAdic * shavedConeIntegral B| ≤
    C * B * (log B)² * (log log B)²`.

1. **Section 1 (`omegaZeroArea_le_q4`, `setIntegral_contDyadXZBox_omegaZeroArea_le`)**:
   Sharp `|s|`-adaptive fourth-root bound on the unshaved fiber area `omegaZeroArea H ξ ζ`
   and `16^r`-shell integration proving `∫_{(contDyadXZBox) ∩ {1 ≤ |s|}} omegaZeroArea H = O(H)`
   with **zero** `log B` factor per dyadic box (`O(B (log B)²)` globally on `shavedXZDomain B`).
2. **Section 2 (`abs_contHypBranches_sub_yScaleIntegral_le`)**:
   1D Euler–Maclaurin recombination of Continuous Branch 1 (`E = d'_y q_d n'`) and Continuous
   Branch 2 (`E = |s| / (k q_d n')`) into `yScaleIntegral B ξ ζ`.
3. **Section 3 (`abs_sieve_triple_sum_sub_eulerProductAdic_le` & `abs_openTriples_sub_eulerProduct_cone_le`)**:
   Finite `N`-smooth squarefree `(k, g, d)` cube factorization into `∏_{p ≤ N} localEulerFactor p`
   and `N → ∞` passage to `eulerProductAdic * shavedConeIntegral B`.
-/

open scoped BigOperators Classical ENNReal
open Filter MeasureTheory

noncomputable section

namespace TruthMines.FanoThreefold43Manin

/-! ## Section 1: Sharp `|s|`-Adaptive `omegaZeroArea` Bound & `O(H)` Dyadic Box Integral -/

/-- Joint measurability of `(ξ, ζ) ↦ omegaZeroArea H ξ ζ`. -/
lemma measurable_omegaZeroArea (H : ℝ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => omegaZeroArea H p.1 p.2 := by
  let S_joint : Set (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) :=
    { q | realNorm2 q.1.1 * realNorm2 q.2 * realNorm2 q.1.2 *
        max (|F1RealVec q.1.1 q.2| * realNorm2 q.1.2)
          |F2RealVec q.1.1 q.1.2 q.2| ≤ H }
  have hc_ξ1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.1.1 :=
    continuous_fst.comp (continuous_fst.comp continuous_fst)
  have hc_ξ2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.1.2 :=
    continuous_snd.comp (continuous_fst.comp continuous_fst)
  have hc_ζ1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.2.1 :=
    continuous_fst.comp (continuous_snd.comp continuous_fst)
  have hc_ζ2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.1.2.2 :=
    continuous_snd.comp (continuous_snd.comp continuous_fst)
  have hc_η1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.2.1 :=
    continuous_fst.comp continuous_snd
  have hc_η2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => q.2.2 :=
    continuous_snd.comp continuous_snd
  have hc_nξ : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => realNorm2 q.1.1 :=
    hc_ξ1.abs.max hc_ξ2.abs
  have hc_nζ : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => realNorm2 q.1.2 :=
    hc_ζ1.abs.max hc_ζ2.abs
  have hc_nη : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => realNorm2 q.2 :=
    hc_η1.abs.max hc_η2.abs
  have hc_F1 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) => |F1RealVec q.1.1 q.2| :=
    ((hc_ξ1.mul hc_η2).sub (hc_ξ2.mul hc_η1)).abs
  have hc_F2 : Continuous fun q : ((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ) =>
      |F2RealVec q.1.1 q.1.2 q.2| :=
    (((hc_ξ1.mul hc_η1).mul hc_ζ2).sub ((hc_ξ2.mul hc_η2).mul hc_ζ1)).abs
  have hmeas_S : MeasurableSet S_joint :=
    (isClosed_le (((hc_nξ.mul hc_nη).mul hc_nζ).mul ((hc_F1.mul hc_nζ).max hc_F2))
      continuous_const).measurableSet
  have hmeas_vol :
      Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        ∫⁻ η : ℝ × ℝ, S_joint.indicator
          (1 : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) → ℝ≥0∞) (p, η) ∂volume :=
    (measurable_const.indicator hmeas_S).lintegral_prod_right'
  have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => omegaZeroArea H p.1 p.2) =
      fun p => (∫⁻ η : ℝ × ℝ, S_joint.indicator
        (1 : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) → ℝ≥0∞) (p, η) ∂volume).toReal := by
    ext p
    have hind : (fun η : ℝ × ℝ => S_joint.indicator
        (1 : (((ℝ × ℝ) × (ℝ × ℝ)) × (ℝ × ℝ)) → ℝ≥0∞) (p, η)) =
        (omegaZeroSet H p.1 p.2).indicator (1 : (ℝ × ℝ) → ℝ≥0∞) := by
      ext η
      by_cases h : η ∈ omegaZeroSet H p.1 p.2
      · have hj : (p, η) ∈ S_joint := h
        simp [h, hj]
      · have hj : (p, η) ∉ S_joint := h
        simp [h, hj]
    unfold omegaZeroArea
    rw [MeasureTheory.measureReal_def, hind,
        MeasureTheory.lintegral_indicator_one (measurableSet_omegaZeroSet H p.1 p.2)]
  rw [heq]
  exact hmeas_vol.ennreal_toReal

private lemma measurable_omegaZeroArea_left (H : ℝ) (ζ : ℝ × ℝ) :
    Measurable fun ξ : ℝ × ℝ => omegaZeroArea H ξ ζ := by
  have hpair : Continuous fun ξ : ℝ × ℝ => (ξ, ζ) :=
    Continuous.prodMk continuous_id continuous_const
  intro s hs
  exact hpair.measurable (measurable_omegaZeroArea H hs)

lemma omegaZeroArea_nonneg (H : ℝ) (ξ ζ : ℝ × ℝ) : 0 ≤ omegaZeroArea H ξ ζ := by
  unfold omegaZeroArea
  exact MeasureTheory.measureReal_nonneg

private lemma integrableOn_const_of_ne_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} (hs_fin : μ s ≠ ⊤) (c : ℝ) :
    IntegrableOn (fun _ => c) s μ :=
  integrableOn_const (hs := hs_fin) (C := c)

private lemma integrableOn_of_measurable_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {s : Set α} {f : α → ℝ} {M : ℝ}
    (hs_meas : MeasurableSet s) (hs_fin : μ s ≠ ⊤)
    (hf_meas : Measurable f) (hf_nn : ∀ x ∈ s, 0 ≤ f x) (hf_le : ∀ x ∈ s, f x ≤ M) :
    IntegrableOn f s μ := by
  refine Integrable.mono' (integrableOn_const_of_ne_top hs_fin M)
    hf_meas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs_meas] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (hf_nn x hx)]
  exact hf_le x hx

/-- Elementary power-exponential bound `((k : ℝ) / 4) ^ 4 ≤ (2 : ℝ) ^ k` for all `k : ℕ`. -/
private lemma pow4_div_four_le_two_pow (k : ℕ) :
    (((k : ℝ) / 4) ^ 4) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rcases lt_or_ge n 6 with hlt | hge
    · interval_cases n <;> (push_cast; norm_num)
    · have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hge
      have hstep : (((n + 1 : ℕ) : ℝ) / 4) ^ 4 ≤ 2 * (((n : ℝ) / 4) ^ 4) := by
        push_cast
        have h1 : (n : ℝ) + 1 ≤ (7 / 6 : ℝ) * (n : ℝ) := by linarith
        calc (((n : ℝ) + 1) / 4) ^ 4
            ≤ (((7 / 6 : ℝ) * (n : ℝ)) / 4) ^ 4 :=
              pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right h1 (by norm_num)) 4
          _ = ((2401 / 1296 : ℝ) / 2) * (2 * (((n : ℝ) / 4) ^ 4)) := by ring
          _ ≤ 1 * (2 * (((n : ℝ) / 4) ^ 4)) :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = 2 * (((n : ℝ) / 4) ^ 4) := one_mul _
      calc (((n + 1 : ℕ) : ℝ) / 4) ^ 4
          ≤ 2 * (((n : ℝ) / 4) ^ 4) := hstep
        _ ≤ 2 * ((2 : ℝ) ^ n) := mul_le_mul_of_nonneg_left ih zero_le_two
        _ = (2 : ℝ) ^ (n + 1) := by rw [pow_succ']

/-- Helper: Sheared strip `{ η | |F₁(ξ, η)| ≤ W ∧ ‖η‖_∞ ≤ R }` has 2D volume at most
`ENNReal.ofReal ((4 * W * R) / ‖ξ‖_∞)`. -/
private lemma volume_shear_strip_le_lc {W R : ℝ} (hW : 0 ≤ W) (_hR : 0 ≤ R)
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
      dsimp [L₁, Box]; rw [Set.mem_preimage, shearLin_apply]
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
      dsimp [L₂, Box]; rw [Set.mem_preimage, shearLin_apply]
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

/-- **Sharp `|s|`-Adaptive Fourth-Root Bound on `omegaZeroArea H ξ ζ`**:
Valid for all `H > 0`, `‖ξ‖_∞ > 0`, `‖ζ‖_∞ > 0`, and `|sQuadReal ζ ξ| > 0`, with **no** `log B`
factor at generic `(ξ, ζ)` where `|sQuadReal ζ ξ| ≍ ‖ξ‖_∞² ‖ζ‖_∞`:
`omegaZeroArea H ξ ζ ≤ (160 * H * ((4 * ‖ξ‖² * ‖ζ‖) / |sQuadReal ζ ξ|)^{1/4}) / (‖ξ‖² * ‖ζ‖²)`. -/
theorem omegaZeroArea_le_q4 {H : ℝ} (hH_pos : 0 < H)
    {ξ ζ : ℝ × ℝ} (hX_pos : 0 < realNorm2 ξ) (hZ_pos : 0 < realNorm2 ζ)
    (hS_pos : 0 < |sQuadReal ζ ξ|) :
    omegaZeroArea H ξ ζ ≤
      (160 * H *
        Real.sqrt (Real.sqrt ((4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ) / |sQuadReal ζ ξ|))) /
        (((realNorm2 ξ) ^ 2) * ((realNorm2 ζ) ^ 2)) := by
  let X := realNorm2 ξ
  let Z := realNorm2 ζ
  let S := |sQuadReal ζ ξ|
  let R_s : ℝ := Real.sqrt ((2 * H) / (Z * S))
  let W_s : ℝ := Real.sqrt ((H * S) / (2 * (X ^ 2) * (Z ^ 3)))
  have hRs_pos : 0 < R_s := Real.sqrt_pos.mpr (by positivity)
  have hWs_pos : 0 < W_s := Real.sqrt_pos.mpr (by positivity)
  have hRs_sq : R_s ^ 2 = (2 * H) / (Z * S) := Real.sq_sqrt (by positivity)
  have hWs_sq : W_s ^ 2 = (H * S) / (2 * (X ^ 2) * (Z ^ 3)) := Real.sq_sqrt (by positivity)
  have hRW_prod : W_s * R_s = H / (X * (Z ^ 2)) := by
    have hsq : (W_s * R_s) ^ 2 = (H / (X * (Z ^ 2))) ^ 2 := by
      have hden1 : 2 * X ^ 2 * Z ^ 3 * (Z * S) ≠ 0 := by positivity
      have hden2 : (X * Z ^ 2) ^ 2 ≠ 0 := by positivity
      rw [mul_pow, hWs_sq, hRs_sq, div_pow, div_mul_div_comm, div_eq_div_iff hden1 hden2]
      ring
    have ha : 0 ≤ W_s * R_s := by positivity
    have hb : 0 ≤ H / (X * (Z ^ 2)) := by positivity
    nlinarith only [hsq, ha, hb]
  have hRW_rat : (2 * X * R_s) / W_s = (4 * (X ^ 2) * Z) / S := by
    have hsq : ((2 * X * R_s) / W_s) ^ 2 = ((4 * (X ^ 2) * Z) / S) ^ 2 := by
      have hden1 : Z * S * (H * S) ≠ 0 := by positivity
      have hden2 : S ^ 2 ≠ 0 := by positivity
      rw [div_pow, mul_pow, hRs_sq, hWs_sq, div_pow, mul_div_assoc', div_div_div_eq,
          div_eq_div_iff hden1 hden2]
      ring
    have ha : 0 ≤ (2 * X * R_s) / W_s := by positivity
    have hb : 0 ≤ (4 * (X ^ 2) * Z) / S := by positivity
    nlinarith only [hsq, ha, hb]
  have hS_le : S ≤ 2 * Z * (X ^ 2) := abs_sQuadReal_le ζ ξ
  have hrat_ge2 : (2 : ℝ) ≤ (4 * (X ^ 2) * Z) / S := by
    rw [le_div_iff₀ hS_pos]
    linarith only [hS_le]
  have hq4_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt ((4 * (X ^ 2) * Z) / S)) := by
    have h1 : (1 : ℝ) ≤ Real.sqrt ((4 * (X ^ 2) * Z) / S) := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by linarith only [hrat_ge2])
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h1
  -- Pointwise bounds on `η ∈ omegaZeroSet H ξ ζ`
  have hη_Rs : ∀ η ∈ omegaZeroSet H ξ ζ, realNorm2 η ≤ R_s := by
    intro η hη
    change X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| ≤ H at hη
    have hη_nn := realNorm2_nonneg η
    have hcram := realNorm2_mul_abs_sQuadReal_le ξ ζ η
    have hsq : (realNorm2 η) ^ 2 ≤ R_s ^ 2 := by
      rw [hRs_sq, le_div_iff₀ (mul_pos hZ_pos hS_pos)]
      calc (realNorm2 η) ^ 2 * (Z * S)
          = (realNorm2 η * Z) * (realNorm2 η * S) := by ring
        _ ≤ (realNorm2 η * Z) * (2 * X * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) :=
            mul_le_mul_of_nonneg_left hcram (mul_nonneg hη_nn hZ_pos.le)
        _ = 2 * (X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η|) := by ring
        _ ≤ 2 * H := mul_le_mul_of_nonneg_left hη zero_le_two
    nlinarith only [hsq, hη_nn, hRs_pos]
  have hF1_rat : ∀ η ∈ omegaZeroSet H ξ ζ, |F1RealVec ξ η| / W_s ≤ (4 * (X ^ 2) * Z) / S := by
    intro η hη
    have h1 := abs_F1RealVec_le ξ η
    have h2 : |F1RealVec ξ η| ≤ 2 * X * R_s :=
      h1.trans (mul_le_mul_of_nonneg_left (hη_Rs η hη) (by positivity))
    calc |F1RealVec ξ η| / W_s ≤ (2 * X * R_s) / W_s :=
          div_le_div_of_nonneg_right h2 hWs_pos.le
      _ = (4 * (X ^ 2) * Z) / S := hRW_rat
  let M_s : ℕ := Nat.ceil ((4 * (X ^ 2) * Z) / S) + 1
  let K_j : ℕ := Nat.log 2 M_s + 1
  have hKj_le : ((K_j : ℕ) : ℝ) ≤
      12 * Real.sqrt (Real.sqrt ((4 * (X ^ 2) * Z) / S)) := by
    have hMs_pos : 1 ≤ M_s := Nat.le_add_left 1 _
    have hMs_hi : (M_s : ℝ) ≤ 3 * ((4 * (X ^ 2) * Z) / S) := by
      have hc : ((Nat.ceil ((4 * (X ^ 2) * Z) / S) : ℕ) : ℝ) < (4 * (X ^ 2) * Z) / S + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      dsimp [M_s]; push_cast
      linarith only [hc, hrat_ge2]
    set q := Real.sqrt (Real.sqrt ((4 * (X ^ 2) * Z) / S))
    have hq4 : q ^ 4 = (4 * (X ^ 2) * Z) / S := by
      have : q ^ 4 = (q ^ 2) ^ 2 := by ring
      dsimp [q]; rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
    have hlog_pow : (((Nat.log 2 M_s : ℕ) : ℝ) / 4) ^ 4 ≤ (2 * q) ^ 4 := by
      have h1 := pow4_div_four_le_two_pow (Nat.log 2 M_s)
      have h2 : ((2 : ℝ) ^ (Nat.log 2 M_s)) ≤ (M_s : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : M_s ≠ 0)
      calc (((Nat.log 2 M_s : ℕ) : ℝ) / 4) ^ 4
          ≤ (2 : ℝ) ^ (Nat.log 2 M_s) := h1
        _ ≤ (M_s : ℝ) := h2
        _ ≤ 3 * ((4 * (X ^ 2) * Z) / S) := hMs_hi
        _ ≤ 16 * ((4 * (X ^ 2) * Z) / S) :=
            mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = (2 * q) ^ 4 := by rw [mul_pow, hq4]; ring
    have hlog_le : ((Nat.log 2 M_s : ℕ) : ℝ) / 4 ≤ 2 * q := by
      by_contra hgt
      exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity)
        (by omega : 4 ≠ 0)).not_ge hlog_pow
    dsimp [K_j]; push_cast
    linarith only [hlog_le, hq4_ge1]
  -- Cover `omegaZeroSet H ξ ζ` by `S_core` (`|F₁| ≤ W_s`) and `K_j` dyadic shells
  let S_core : Set (ℝ × ℝ) := { η ∈ omegaZeroSet H ξ ζ | |F1RealVec ξ η| ≤ W_s }
  let S_sh (j : ℕ) : Set (ℝ × ℝ) :=
    { η ∈ omegaZeroSet H ξ ζ |
      ((2 : ℝ) ^ j) * W_s < |F1RealVec ξ η| ∧ |F1RealVec ξ η| ≤ ((2 : ℝ) ^ (j + 1)) * W_s }
  have hcov : omegaZeroSet H ξ ζ ⊆ S_core ∪ ⋃ j ∈ Finset.range K_j, S_sh j := by
    intro η hη
    by_cases hle : |F1RealVec ξ η| ≤ W_s
    · exact Or.inl ⟨hη, hle⟩
    · refine Or.inr (Set.mem_iUnion₂.mpr ?_)
      have hgt : W_s < |F1RealVec ξ η| := not_le.mp hle
      let r : ℝ := |F1RealVec ξ η| / W_s
      have hr_gt1 : 1 < r := (one_lt_div hWs_pos).mpr hgt
      let n : ℕ := Nat.floor r
      have hn_pos : 1 ≤ n := Nat.floor_pos.mpr hr_gt1.le
      have hn_lt_Ms : n < M_s := by
        have h1 : (n : ℝ) ≤ (4 * (X ^ 2) * Z) / S := (Nat.floor_le (by positivity)).trans (hF1_rat η hη)
        have h2 : (4 * (X ^ 2) * Z) / S ≤ ((Nat.ceil ((4 * (X ^ 2) * Z) / S) : ℕ) : ℝ) :=
          Nat.le_ceil _
        have h3 : n ≤ Nat.ceil ((4 * (X ^ 2) * Z) / S) := by exact_mod_cast h1.trans h2
        dsimp [M_s]; omega
      let j : ℕ := Nat.log 2 n
      have hj_lt : j < K_j := by
        dsimp [j, K_j]
        exact Nat.lt_succ_of_le (Nat.log_mono_right hn_lt_Ms.le)
      have hpow_lo : ((2 : ℝ) ^ j) ≤ r := by
        have h1 : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
        exact (by exact_mod_cast h1 : ((2 : ℝ) ^ j) ≤ (n : ℝ)).trans (Nat.floor_le (by positivity))
      have hpow_hi : r < (2 : ℝ) ^ (j + 1) := by
        have h1 : n + 1 ≤ 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
        exact (Nat.lt_floor_add_one r).trans_le (by exact_mod_cast h1)
      rcases eq_or_lt_of_le hpow_lo with heq | hlt
      · have hj_pos : 1 ≤ j := by
          by_contra hj0
          have hj_eq : j = 0 := by omega
          rw [hj_eq, pow_zero] at heq
          linarith only [heq, hr_gt1]
        refine ⟨j - 1, Finset.mem_range.mpr (by omega), hη, ?_, ?_⟩
        · have hsub1 : (j - 1) + 1 = j := by omega
          have hlt2 : ((2 : ℝ) ^ (j - 1)) < r := by
            calc ((2 : ℝ) ^ (j - 1))
                < 2 * ((2 : ℝ) ^ (j - 1)) := by
                  have : (0 : ℝ) < (2 : ℝ) ^ (j - 1) := by positivity
                  linarith only [this]
              _ = (2 : ℝ) ^ ((j - 1) + 1) := (pow_succ' _ _).symm
              _ = (2 : ℝ) ^ j := by rw [hsub1]
              _ = r := heq
          exact (lt_div_iff₀ hWs_pos).mp hlt2
        · have hsub1 : (j - 1) + 1 = j := by omega
          rw [hsub1]
          exact (div_le_iff₀ hWs_pos).mp heq.symm.le
      · exact ⟨j, Finset.mem_range.mpr hj_lt, hη,
          (lt_div_iff₀ hWs_pos).mp hlt, (div_le_iff₀ hWs_pos).mp hpow_hi.le⟩
  have hvol_core : volume S_core ≤ ENNReal.ofReal ((4 * H) / ((X ^ 2) * (Z ^ 2))) := by
    have hsub : S_core ⊆ { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W_s ∧ realNorm2 η ≤ R_s } :=
      fun η ⟨h1, h2⟩ => ⟨h2, hη_Rs η h1⟩
    calc volume S_core
        ≤ volume { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W_s ∧ realNorm2 η ≤ R_s } := measure_mono hsub
      _ ≤ ENNReal.ofReal ((4 * W_s * R_s) / X) :=
          volume_shear_strip_le_lc hWs_pos.le hRs_pos.le hX_pos
      _ = ENNReal.ofReal ((4 * H) / ((X ^ 2) * (Z ^ 2))) := by
          congr 1
          rw [mul_assoc 4 W_s R_s, hRW_prod, mul_div_assoc', div_div,
              div_eq_div_iff
                (mul_ne_zero (mul_ne_zero hX_pos.ne' (pow_ne_zero 2 hZ_pos.ne')) hX_pos.ne')
                (mul_ne_zero (pow_ne_zero 2 hX_pos.ne') (pow_ne_zero 2 hZ_pos.ne'))]
          ring
  have hvol_sh : ∀ j : ℕ, volume (S_sh j) ≤ ENNReal.ofReal ((8 * H) / ((X ^ 2) * (Z ^ 2))) := by
    intro j
    let W_hi : ℝ := ((2 : ℝ) ^ (j + 1)) * W_s
    let R_j : ℝ := H / (X * (Z ^ 2) * (((2 : ℝ) ^ j) * W_s))
    have hsub : S_sh j ⊆ { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W_hi ∧ realNorm2 η ≤ R_j } := by
      intro η ⟨hη, hlo, hhi⟩
      refine ⟨hhi, ?_⟩
      change X * realNorm2 η * Z * max (|F1RealVec ξ η| * Z) |F2RealVec ξ ζ η| ≤ H at hη
      have h1 : X * realNorm2 η * Z * (|F1RealVec ξ η| * Z) ≤ H :=
        (mul_le_mul_of_nonneg_left (le_max_left _ _)
          (mul_nonneg (mul_nonneg hX_pos.le (realNorm2_nonneg η)) hZ_pos.le)).trans hη
      have h2 : realNorm2 η * (X * (Z ^ 2) * (((2 : ℝ) ^ j) * W_s)) ≤ H := by
        calc realNorm2 η * (X * (Z ^ 2) * (((2 : ℝ) ^ j) * W_s))
            = X * realNorm2 η * (Z ^ 2) * (((2 : ℝ) ^ j) * W_s) := by ring
          _ ≤ X * realNorm2 η * (Z ^ 2) * |F1RealVec ξ η| :=
              mul_le_mul_of_nonneg_left hlo.le
                (mul_nonneg (mul_nonneg hX_pos.le (realNorm2_nonneg η)) (sq_nonneg Z))
          _ = X * realNorm2 η * Z * (|F1RealVec ξ η| * Z) := by ring
          _ ≤ H := h1
      exact (le_div_iff₀ (by positivity)).mpr h2
    calc volume (S_sh j)
        ≤ volume { η : ℝ × ℝ | |F1RealVec ξ η| ≤ W_hi ∧ realNorm2 η ≤ R_j } := measure_mono hsub
      _ ≤ ENNReal.ofReal ((4 * W_hi * R_j) / X) :=
          volume_shear_strip_le_lc (by dsimp [W_hi]; positivity) (by dsimp [R_j]; positivity) hX_pos
      _ = ENNReal.ofReal ((8 * H) / ((X ^ 2) * (Z ^ 2))) := by
          congr 1
          dsimp [W_hi, R_j]
          have h2j_ne : ((2 : ℝ) ^ j) ≠ 0 := pow_ne_zero j two_ne_zero
          rw [pow_succ', mul_div_assoc', div_div,
              div_eq_div_iff
                (mul_ne_zero
                  (mul_ne_zero (mul_ne_zero hX_pos.ne' (pow_ne_zero 2 hZ_pos.ne'))
                    (mul_ne_zero h2j_ne hWs_pos.ne'))
                  hX_pos.ne')
                (mul_ne_zero (pow_ne_zero 2 hX_pos.ne') (pow_ne_zero 2 hZ_pos.ne'))]
          ring
  set q := Real.sqrt (Real.sqrt ((4 * (X ^ 2) * Z) / S))
  have htot : volume (omegaZeroSet H ξ ζ) ≤
      ENNReal.ofReal ((160 * H * q) / ((X ^ 2) * (Z ^ 2))) := by
    calc volume (omegaZeroSet H ξ ζ)
        ≤ volume (S_core ∪ ⋃ j ∈ Finset.range K_j, S_sh j) := measure_mono hcov
      _ ≤ volume S_core + ∑ j ∈ Finset.range K_j, volume (S_sh j) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_biUnion_finset_le _ _))
      _ ≤ ENNReal.ofReal ((4 * H) / ((X ^ 2) * (Z ^ 2))) +
            ∑ _j ∈ Finset.range K_j, ENNReal.ofReal ((8 * H) / ((X ^ 2) * (Z ^ 2))) :=
          add_le_add hvol_core (Finset.sum_le_sum fun j _ => hvol_sh j)
      _ = ENNReal.ofReal (((4 + 8 * (K_j : ℝ)) * H) / ((X ^ 2) * (Z ^ 2))) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast,
              ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((160 * H * q) / ((X ^ 2) * (Z ^ 2))) := by
          refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ (by positivity))
          have hlin : 4 + 8 * (K_j : ℝ) ≤ 160 * q := by linarith only [hKj_le, hq4_ge1]
          calc (4 + 8 * (K_j : ℝ)) * H ≤ (160 * q) * H :=
                mul_le_mul_of_nonneg_right hlin hH_pos.le
            _ = 160 * H * q := by ring
  unfold omegaZeroArea
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot

private lemma sum_range_inv_two_pow_le (R : ℕ) :
    (∑ r ∈ Finset.range R, (1 : ℝ) / ((2 : ℝ) ^ r)) ≤ 2 := by
  have htel : ∀ n : ℕ,
      (∑ r ∈ Finset.range n, (1 : ℝ) / ((2 : ℝ) ^ r)) = 2 - 2 / ((2 : ℝ) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      have h2m : ((2 : ℝ) ^ m) ≠ 0 := pow_ne_zero m two_ne_zero
      field_simp [h2m]; ring
  rw [htel R]
  have : (0 : ℝ) ≤ 2 / ((2 : ℝ) ^ R) := by positivity
  linarith

private def sQuadShell (X_lo X_hi : ℕ) (S_min S_top : ℝ) (ζ : ℝ × ℝ) (r : ℕ) : Set (ℝ × ℝ) :=
  { ξ ∈ contXSliceSet X_lo X_hi S_min ζ |
    S_top / ((16 : ℝ) ^ (r + 1)) < |sQuadReal ζ ξ| ∧
      |sQuadReal ζ ξ| ≤ S_top / ((16 : ℝ) ^ r) }

private lemma measurableSet_sQuadShell (X_lo X_hi : ℕ) (S_min S_top : ℝ) (ζ : ℝ × ℝ) (r : ℕ) :
    MeasurableSet (sQuadShell X_lo X_hi S_min S_top ζ r) := by
  have hc : Continuous fun ξ : ℝ × ℝ => |sQuadReal ζ ξ| := by
    unfold sQuadReal
    exact ((continuous_const.mul (continuous_fst.pow 2)).sub
      (continuous_const.mul (continuous_snd.pow 2))).abs
  exact (measurableSet_contXSliceSet X_lo X_hi S_min ζ).inter
    ((isOpen_lt continuous_const hc).measurableSet.inter
      (isClosed_le hc continuous_const).measurableSet)

private lemma volume_real_sQuadShell_le {S_min : ℝ}
    {X_lo X_hi Z_lo : ℕ}
    (hX_lo : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo) (hZ_lo : 1 ≤ Z_lo)
    {ζ : ℝ × ℝ} (hζ_lo : (Z_lo : ℝ) < realNorm2 ζ) (r : ℕ) :
    MeasureTheory.volume.real
      (sQuadShell X_lo X_hi S_min (32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) ζ r) ≤
        (576 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r) := by
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_lo
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast hZ_lo
  have hXr : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
  let S_top : ℝ := 32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)
  let X_min : ℝ := (X_lo : ℝ) / ((4 : ℝ) ^ r)
  have hXm_pos : 0 < X_min := by dsimp [X_min]; positivity
  let Ax1 : Set (ℝ × ℝ) := Set.Icc (-X_min) X_min ×ˢ Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ)
  let Ax2 : Set (ℝ × ℝ) := Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) ×ˢ Set.Icc (-X_min) X_min
  let Quad_r : Set (ℝ × ℝ) :=
    { ξ : ℝ × ℝ | realNorm2 ξ ≤ (X_hi : ℝ) ∧ X_min ≤ |ξ.1| ∧ X_min ≤ |ξ.2| ∧
      |sQuadReal ζ ξ - 0| ≤ S_top / ((16 : ℝ) ^ r) }
  have hSh_sub : sQuadShell X_lo X_hi S_min S_top ζ r ⊆ Ax1 ∪ Ax2 ∪ Quad_r := by
    intro ξ ⟨⟨_, _, hhi, _⟩, _, hs_hi⟩
    have hb1 : ξ.1 ∈ Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) :=
      abs_le.mp ((le_max_left _ _).trans hhi)
    have hb2 : ξ.2 ∈ Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) :=
      abs_le.mp ((le_max_right _ _).trans hhi)
    by_cases h1 : |ξ.1| < X_min
    · exact Or.inl (Or.inl ⟨abs_le.mp h1.le, hb2⟩)
    · by_cases h2 : |ξ.2| < X_min
      · exact Or.inl (Or.inr ⟨hb1, abs_le.mp h2.le⟩)
      · exact Or.inr ⟨hhi, not_lt.mp h1, not_lt.mp h2, by rw [sub_zero]; exact hs_hi⟩
  have hv1 : volume Ax1 ≤ ENNReal.ofReal ((32 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r)) := by
    dsimp [Ax1, X_min]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by have : 0 ≤ (X_lo : ℝ) / ((4 : ℝ) ^ r) := (by positivity); linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2X : (X_hi : ℝ) - -(X_hi : ℝ) ≤ 4 * (X_lo : ℝ) := by linarith only [hXr]
    calc (((X_lo : ℝ) / ((4 : ℝ) ^ r) - -((X_lo : ℝ) / ((4 : ℝ) ^ r))) *
            ((X_hi : ℝ) - -(X_hi : ℝ)))
        ≤ ((2 * (X_lo : ℝ)) / ((4 : ℝ) ^ r)) * (4 * (X_lo : ℝ)) :=
          mul_le_mul (le_of_eq (by ring)) h2X
            (by have : (0 : ℝ) ≤ X_hi := Nat.cast_nonneg _; linarith) (by positivity)
      _ ≤ (32 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r) := by
          rw [div_mul_eq_mul_div]
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ (X_lo : ℝ) ^ 2 := sq_nonneg _
          linarith only [this]
  have hv2 : volume Ax2 ≤ ENNReal.ofReal ((32 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r)) := by
    dsimp [Ax2, X_min]
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
        ← ENNReal.ofReal_mul (by have : (0 : ℝ) ≤ X_hi := Nat.cast_nonneg _; linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2X : (X_hi : ℝ) - -(X_hi : ℝ) ≤ 4 * (X_lo : ℝ) := by linarith only [hXr]
    calc (((X_hi : ℝ) - -(X_hi : ℝ)) *
            ((X_lo : ℝ) / ((4 : ℝ) ^ r) - -((X_lo : ℝ) / ((4 : ℝ) ^ r))))
        ≤ (4 * (X_lo : ℝ)) * ((2 * (X_lo : ℝ)) / ((4 : ℝ) ^ r)) :=
          mul_le_mul h2X (le_of_eq (by ring))
            (by have : 0 ≤ (X_lo : ℝ) / ((4 : ℝ) ^ r) := (by positivity); linarith)
            (by positivity)
      _ ≤ (32 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r) := by
          rw [mul_div_assoc']
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have : 0 ≤ (X_lo : ℝ) ^ 2 := sq_nonneg _
          linarith only [this]
  have hv3 : volume Quad_r ≤ ENNReal.ofReal ((512 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r)) := by
    have hsub_box : Quad_r ⊆
        Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) ×ˢ Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) :=
      fun ξ ⟨hhi, _, _, _⟩ =>
        ⟨abs_le.mp ((le_max_left _ _).trans hhi), abs_le.mp ((le_max_right _ _).trans hhi)⟩
    have hbox_f : volume (Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ) ×ˢ Set.Icc (-(X_hi : ℝ)) (X_hi : ℝ)) ≠ ⊤ := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
    have hfin_q : volume Quad_r ≠ ⊤ := ne_top_of_le_ne_top hbox_f (measure_mono hsub_box)
    have hvr := volume_real_quad_sQuad_strip_le (A := 0) hZ_pos hXm_pos
      (Nat.cast_nonneg X_hi) (by dsimp [S_top]; positivity : 0 ≤ S_top / ((16 : ℝ) ^ r)) hζ_lo.le
    rw [← ENNReal.ofReal_toReal hfin_q]
    refine (ENNReal.ofReal_le_ofReal hvr).trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [S_top, X_min]
    have h16_4 : (16 : ℝ) ^ r = ((4 : ℝ) ^ r) * ((4 : ℝ) ^ r) := by
      rw [← mul_pow]; norm_num
    calc (8 * (X_hi : ℝ) * ((32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) / ((16 : ℝ) ^ r))) /
            ((Z_lo : ℝ) * ((X_lo : ℝ) / ((4 : ℝ) ^ r)))
        ≤ (8 * (2 * (X_lo : ℝ)) * ((32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) / ((16 : ℝ) ^ r))) /
            ((Z_lo : ℝ) * ((X_lo : ℝ) / ((4 : ℝ) ^ r))) :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hXr (by norm_num)) (by positivity))
            (by positivity)
      _ = (512 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r) := by
          have hden1 : ((4 : ℝ) ^ r * (4 : ℝ) ^ r) * ((Z_lo : ℝ) * (X_lo : ℝ)) ≠ 0 := by positivity
          have hden2 : ((4 : ℝ) ^ r) ≠ 0 := by positivity
          rw [h16_4, mul_div_assoc', mul_div_assoc' (Z_lo : ℝ), div_div_div_eq,
              div_eq_div_iff hden1 hden2]
          ring
  have htot_r : volume (sQuadShell X_lo X_hi S_min S_top ζ r) ≤
      ENNReal.ofReal ((576 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r)) := by
    calc volume (sQuadShell X_lo X_hi S_min S_top ζ r)
        ≤ volume (Ax1 ∪ Ax2 ∪ Quad_r) := measure_mono hSh_sub
      _ ≤ (volume Ax1 + volume Ax2) + volume Quad_r :=
          (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)
      _ ≤ (ENNReal.ofReal ((32 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r)) +
            ENNReal.ofReal ((32 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r))) +
            ENNReal.ofReal ((512 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r)) :=
          add_le_add (add_le_add hv1 hv2) hv3
      _ = ENNReal.ofReal ((576 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r)) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
  rw [MeasureTheory.measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) htot_r

private lemma omegaZeroArea_le_sum_sQuadShell {H S_min : ℝ}
    (hH_pos : 0 < H) (hSm_pos : 0 < S_min)
    {X_lo X_hi Z_lo Z_hi : ℕ}
    (hX_lo : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_lo : 1 ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    {ζ : ℝ × ℝ} (hζ : ζ ∈ contHalfPlaneAnnulus Z_lo Z_hi)
    {ξ : ℝ × ℝ} (hξ : ξ ∈ contXSliceSet X_lo X_hi S_min ζ) :
    omegaZeroArea H ξ ζ ≤
      ∑ r ∈ Finset.range
          (Nat.log 16 (Nat.ceil ((32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) / S_min) + 1) + 1),
        (sQuadShell X_lo X_hi S_min (32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)) ζ r).indicator
          (fun _ => (160 * H * ((2 : ℝ) ^ (r + 1))) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))) ξ := by
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_lo
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast hZ_lo
  have hXr : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
  have hZr : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
  obtain ⟨_, hζ_lo, hζ_hi⟩ := hζ
  have ⟨_, hξ_lo, hξ_hi, hs_ge⟩ := hξ
  set S_top : ℝ := 32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)
  have hStop_pos : 0 < S_top := by positivity
  set M_sh : ℕ := Nat.ceil (S_top / S_min) + 1
  set R_max : ℕ := Nat.log 16 M_sh + 1
  have hs_pos : 0 < |sQuadReal ζ ξ| := lt_of_lt_of_le hSm_pos hs_ge
  have hnum_le : 4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ ≤ S_top := by
    have hx2 := pow_le_pow_left₀ (realNorm2_nonneg ξ) (hξ_hi.trans hXr) 2
    have hz1 := hζ_hi.trans hZr
    calc 4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ
        ≤ 4 * ((2 * (X_lo : ℝ)) ^ 2) * (2 * (Z_lo : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx2 (by norm_num)) hz1
            (lt_of_lt_of_le hZ_pos hζ_lo.le).le (by positivity)
      _ = S_top := by dsimp [S_top]; ring
  have hs_le_Stop : |sQuadReal ζ ξ| ≤ S_top := by
    calc |sQuadReal ζ ξ| ≤ 2 * realNorm2 ζ * ((realNorm2 ξ) ^ 2) := abs_sQuadReal_le ζ ξ
      _ ≤ 4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ := by
          have : 0 ≤ ((realNorm2 ξ) ^ 2) * realNorm2 ζ :=
            mul_nonneg (sq_nonneg _) (realNorm2_nonneg ζ)
          linarith only [this]
      _ ≤ S_top := hnum_le
  let u_rat : ℝ := S_top / |sQuadReal ζ ξ|
  have hu_ge1 : 1 ≤ u_rat := (one_le_div hs_pos).mpr hs_le_Stop
  let n : ℕ := Nat.floor u_rat
  have hn_pos : 1 ≤ n := Nat.floor_pos.mpr hu_ge1
  have hn_le_Msh : n ≤ M_sh := by
    have h1 : (n : ℝ) ≤ S_top / S_min :=
      (Nat.floor_le (by positivity)).trans
        (div_le_div_of_nonneg_left hStop_pos.le hSm_pos hs_ge)
    have h2 : n ≤ Nat.ceil (S_top / S_min) := by
      exact_mod_cast h1.trans (Nat.le_ceil _)
    omega
  let r₀ : ℕ := Nat.log 16 n
  have hr₀_mem : r₀ ∈ Finset.range R_max :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hn_le_Msh))
  have h16_lo : ((16 : ℝ) ^ r₀) ≤ u_rat := by
    have h1 : 16 ^ r₀ ≤ n := Nat.pow_log_le_self 16 (by omega)
    exact (by exact_mod_cast h1 : ((16 : ℝ) ^ r₀) ≤ (n : ℝ)).trans
      (Nat.floor_le (by positivity))
  have h16_hi : u_rat < (16 : ℝ) ^ (r₀ + 1) := by
    have h1 : n + 1 ≤ 16 ^ (r₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) n
    exact (Nat.lt_floor_add_one u_rat).trans_le (by exact_mod_cast h1)
  have hξ_Sh : ξ ∈ sQuadShell X_lo X_hi S_min S_top ζ r₀ := by
    refine ⟨hξ, ?_, ?_⟩
    · rw [div_lt_iff₀ (by positivity), mul_comm]
      exact (div_lt_iff₀ hs_pos).mp h16_hi
    · rw [le_div_iff₀ (by positivity), mul_comm]
      exact (le_div_iff₀ hs_pos).mp h16_lo
  have hq_r₀ :
      Real.sqrt (Real.sqrt ((4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ) / |sQuadReal ζ ξ|)) ≤
        (2 : ℝ) ^ (r₀ + 1) := by
    have hrat_le : (4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ) / |sQuadReal ζ ξ| ≤
        ((2 : ℝ) ^ (r₀ + 1)) ^ 4 := by
      have h16_eq : (16 : ℝ) ^ (r₀ + 1) = ((2 : ℝ) ^ (r₀ + 1)) ^ 4 := by
        rw [← pow_mul, mul_comm (r₀ + 1) 4, pow_mul]; norm_num
      calc (4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ) / |sQuadReal ζ ξ|
          ≤ S_top / |sQuadReal ζ ξ| := div_le_div_of_nonneg_right hnum_le hs_pos.le
        _ ≤ (16 : ℝ) ^ (r₀ + 1) := h16_hi.le
        _ = ((2 : ℝ) ^ (r₀ + 1)) ^ 4 := h16_eq
    have h4_eq : Real.sqrt (Real.sqrt (((2 : ℝ) ^ (r₀ + 1)) ^ 4)) = (2 : ℝ) ^ (r₀ + 1) := by
      have : (((2 : ℝ) ^ (r₀ + 1)) ^ 4) = ((((2 : ℝ) ^ (r₀ + 1)) ^ 2) ^ 2) := by ring
      rw [this, Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity)]
    calc Real.sqrt (Real.sqrt ((4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ) / |sQuadReal ζ ξ|))
        ≤ Real.sqrt (Real.sqrt (((2 : ℝ) ^ (r₀ + 1)) ^ 4)) :=
          Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hrat_le)
      _ = (2 : ℝ) ^ (r₀ + 1) := h4_eq
  let c_sh (r : ℕ) : ℝ :=
    (160 * H * ((2 : ℝ) ^ (r + 1))) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  have hom_le : omegaZeroArea H ξ ζ ≤ c_sh r₀ := by
    calc omegaZeroArea H ξ ζ
        ≤ (160 * H * Real.sqrt (Real.sqrt ((4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ) / |sQuadReal ζ ξ|))) /
            (((realNorm2 ξ) ^ 2) * ((realNorm2 ζ) ^ 2)) :=
          omegaZeroArea_le_q4 hH_pos (lt_of_lt_of_le hX_pos hξ_lo.le)
            (lt_of_lt_of_le hZ_pos hζ_lo.le) hs_pos
      _ ≤ c_sh r₀ :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left hq_r₀ (by positivity))
            (by positivity)
            (mul_le_mul (pow_le_pow_left₀ hX_pos.le hξ_lo.le 2)
              (pow_le_pow_left₀ hZ_pos.le hζ_lo.le 2) (by positivity) (by positivity))
  calc omegaZeroArea H ξ ζ
      ≤ (sQuadShell X_lo X_hi S_min S_top ζ r₀).indicator (fun _ => c_sh r₀) ξ := by
          rw [Set.indicator_of_mem hξ_Sh]; exact hom_le
    _ ≤ ∑ r ∈ Finset.range R_max,
          (sQuadShell X_lo X_hi S_min S_top ζ r).indicator (fun _ => c_sh r) ξ :=
        Finset.single_le_sum
          (f := fun r => (sQuadShell X_lo X_hi S_min S_top ζ r).indicator (fun _ => c_sh r) ξ)
          (fun r _ => Set.indicator_apply_nonneg (fun _ => by dsimp [c_sh]; positivity))
          hr₀_mem

/-- Uniform `16^r`-shell bound on the inner `ξ`-slice integral of `omegaZeroArea H ξ ζ`
over `contXSliceSet X_lo X_hi S_min ζ` for `ζ ∈ contHalfPlaneAnnulus Z_lo Z_hi`:
`∫ ξ in contXSliceSet X_lo X_hi S_min ζ, omegaZeroArea H ξ ζ ≤ (368640 * H) / Z_lo²`. -/
private lemma setIntegral_contXSliceSet_omegaZeroArea_le {H S_min : ℝ}
    (hH_pos : 0 < H) (hSm_pos : 0 < S_min)
    {X_lo X_hi Z_lo Z_hi : ℕ}
    (hX_lo : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_lo : 1 ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo)
    {ζ : ℝ × ℝ} (hζ : ζ ∈ contHalfPlaneAnnulus Z_lo Z_hi)
    (hDx_int : IntegrableOn (fun ξ : ℝ × ℝ => omegaZeroArea H ξ ζ)
      (contXSliceSet X_lo X_hi S_min ζ) volume) :
    (∫ ξ in contXSliceSet X_lo X_hi S_min ζ, omegaZeroArea H ξ ζ) ≤
      (368640 * H) / ((Z_lo : ℝ) ^ 2) := by
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_lo
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast hZ_lo
  set S_top : ℝ := 32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)
  set R_max : ℕ := Nat.log 16 (Nat.ceil (S_top / S_min) + 1) + 1
  let D_x : Set (ℝ × ℝ) := contXSliceSet X_lo X_hi S_min ζ
  have hDx_meas : MeasurableSet D_x := measurableSet_contXSliceSet X_lo X_hi S_min ζ
  have hDx_fin : volume D_x ≠ ⊤ :=
    ne_top_of_le_ne_top (volume_contHalfPlaneAnnulus_ne_top_and_le X_lo X_hi).1
      (measure_mono (fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩))
  let c_sh (r : ℕ) : ℝ :=
    (160 * H * ((2 : ℝ) ^ (r + 1))) / (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
  have hSh_int : ∀ r ∈ Finset.range R_max,
      IntegrableOn ((sQuadShell X_lo X_hi S_min S_top ζ r).indicator (fun _ => c_sh r)) D_x volume :=
    fun r _ => (integrableOn_const_of_ne_top hDx_fin (c_sh r)).indicator
      (measurableSet_sQuadShell X_lo X_hi S_min S_top ζ r)
  calc (∫ ξ in D_x, omegaZeroArea H ξ ζ)
      ≤ ∫ ξ in D_x,
          ∑ r ∈ Finset.range R_max,
            (sQuadShell X_lo X_hi S_min S_top ζ r).indicator (fun _ => c_sh r) ξ :=
        MeasureTheory.setIntegral_mono_on hDx_int
          (integrable_finsetSum (Finset.range R_max) hSh_int) hDx_meas
          (fun _ hξ =>
            omegaZeroArea_le_sum_sQuadShell hH_pos hSm_pos hX_lo hX_hi hZ_lo hZ_hi hζ hξ)
    _ = ∑ r ∈ Finset.range R_max,
          c_sh r * MeasureTheory.volume.real (sQuadShell X_lo X_hi S_min S_top ζ r) := by
        rw [integral_finsetSum (Finset.range R_max) hSh_int]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hinter : D_x ∩ sQuadShell X_lo X_hi S_min S_top ζ r =
            sQuadShell X_lo X_hi S_min S_top ζ r :=
          Set.inter_eq_self_of_subset_right (fun _ h => h.1)
        rw [MeasureTheory.setIntegral_indicator (measurableSet_sQuadShell X_lo X_hi S_min S_top ζ r),
            hinter, MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ r ∈ Finset.range R_max,
          ((184320 * H) / ((Z_lo : ℝ) ^ 2)) * ((1 : ℝ) / ((2 : ℝ) ^ r)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        calc c_sh r * MeasureTheory.volume.real (sQuadShell X_lo X_hi S_min S_top ζ r)
            ≤ c_sh r * ((576 * ((X_lo : ℝ) ^ 2)) / ((4 : ℝ) ^ r)) :=
              mul_le_mul_of_nonneg_left
                (volume_real_sQuadShell_le hX_lo hX_hi hZ_lo hζ.2.1 r)
                (by dsimp [c_sh]; positivity)
          _ = ((184320 * H) / ((Z_lo : ℝ) ^ 2)) * ((1 : ℝ) / ((2 : ℝ) ^ r)) := by
              dsimp [c_sh]
              have h4_2 : (4 : ℝ) ^ r = ((2 : ℝ) ^ r) * ((2 : ℝ) ^ r) := by
                rw [← mul_pow]; norm_num
              have hden1 : ((X_lo : ℝ) ^ 2 * (Z_lo : ℝ) ^ 2) * ((2 : ℝ) ^ r * (2 : ℝ) ^ r) ≠ 0 := by positivity
              have hden2 : (Z_lo : ℝ) ^ 2 * (2 : ℝ) ^ r ≠ 0 := by positivity
              rw [pow_succ', h4_2, div_mul_div_comm, div_mul_div_comm,
                  div_eq_div_iff hden1 hden2]
              ring
    _ = ((184320 * H) / ((Z_lo : ℝ) ^ 2)) *
          (∑ r ∈ Finset.range R_max, (1 : ℝ) / ((2 : ℝ) ^ r)) := by
        rw [← Finset.mul_sum]
    _ ≤ ((184320 * H) / ((Z_lo : ℝ) ^ 2)) * 2 :=
        mul_le_mul_of_nonneg_left (sum_range_inv_two_pow_le R_max) (by positivity)
    _ = (368640 * H) / ((Z_lo : ℝ) ^ 2) := by ring

private lemma fubini_contDyadXZBox_omegaZeroArea {H S_min : ℝ}
    {X_lo X_hi Z_lo Z_hi : ℕ}
    (hInt_on : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => omegaZeroArea H p.1 p.2)
      ((contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_min ≤ |sQuadReal p.2 p.1| }) volume) :
    ((∫ p in (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_min ≤ |sQuadReal p.2 p.1| },
        omegaZeroArea H p.1 p.2) =
      ∫ ζ in contHalfPlaneAnnulus Z_lo Z_hi,
        ∫ ξ in contXSliceSet X_lo X_hi S_min ζ, omegaZeroArea H ξ ζ) ∧
    IntegrableOn
      (fun ζ : ℝ × ℝ => ∫ ξ in contXSliceSet X_lo X_hi S_min ζ, omegaZeroArea H ξ ζ)
      (contHalfPlaneAnnulus Z_lo Z_hi) volume := by
  let D_tot : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_min ≤ |sQuadReal p.2 p.1| }
  have hS_meas : MeasurableSet { p : (ℝ × ℝ) × (ℝ × ℝ) | S_min ≤ |sQuadReal p.2 p.1| } := by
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
  have hInt_ind : Integrable
      (D_tot.indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) => omegaZeroArea H p.1 p.2))
      (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (integrable_indicator_iff hD_meas).mpr hInt_on
  have hslice_eq : ∀ ζ ∈ contHalfPlaneAnnulus Z_lo Z_hi,
      (∫ ξ : ℝ × ℝ,
          (D_tot.indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) => omegaZeroArea H p.1 p.2)) (ξ, ζ)) =
        ∫ ξ in contXSliceSet X_lo X_hi S_min ζ, omegaZeroArea H ξ ζ := by
    intro ζ hζ
    rw [← MeasureTheory.integral_indicator (measurableSet_contXSliceSet X_lo X_hi S_min ζ)]
    refine congrArg (fun fn : (ℝ × ℝ) → ℝ => ∫ ξ, fn ξ) (funext fun ξ => ?_)
    have hiff : (ξ, ζ) ∈ D_tot ↔ ξ ∈ contXSliceSet X_lo X_hi S_min ζ :=
      ⟨fun ⟨⟨hx1, _, hx2, hx3, _, _⟩, hs⟩ => ⟨hx1, hx2, hx3, hs⟩,
       fun ⟨hx1, hx2, hx3, hs⟩ => ⟨⟨hx1, hζ.1, hx2, hx3, hζ.2.1, hζ.2.2⟩, hs⟩⟩
    by_cases hξ : ξ ∈ contXSliceSet X_lo X_hi S_min ζ
    · rw [Set.indicator_of_mem (hiff.mpr hξ), Set.indicator_of_mem hξ]
    · rw [Set.indicator_of_notMem (mt hiff.mp hξ), Set.indicator_of_notMem hξ]
  refine ⟨?_, ?_⟩
  · change (∫ p in D_tot, omegaZeroArea H p.1 p.2) = _
    rw [← MeasureTheory.integral_indicator hD_meas, Measure.volume_eq_prod,
        MeasureTheory.integral_prod_symm _ hInt_ind,
        ← MeasureTheory.integral_indicator (measurableSet_contHalfPlaneAnnulus Z_lo Z_hi)]
    refine congrArg (fun fn : (ℝ × ℝ) → ℝ => ∫ ζ, fn ζ) (funext fun ζ => ?_)
    by_cases hζ : ζ ∈ contHalfPlaneAnnulus Z_lo Z_hi
    · rw [Set.indicator_of_mem hζ, hslice_eq ζ hζ]
    · rw [Set.indicator_of_notMem hζ]
      have hzero : (fun ξ : ℝ × ℝ =>
          (D_tot.indicator (fun p : (ℝ × ℝ) × (ℝ × ℝ) => omegaZeroArea H p.1 p.2)) (ξ, ζ)) =
          fun _ => (0 : ℝ) := by
        ext ξ
        exact Set.indicator_of_notMem
          (fun (hmem : (ξ, ζ) ∈ D_tot) => hζ ⟨hmem.1.2.1, hmem.1.2.2.2.2.1, hmem.1.2.2.2.2.2⟩) _
      rw [hzero, MeasureTheory.integral_zero]
  · exact hInt_ind.integral_prod_right.integrableOn.congr_fun
      (fun ζ hζ => hslice_eq ζ hζ) (measurableSet_contHalfPlaneAnnulus Z_lo Z_hi)

/-- **Scale-Free `O(H)` Bound on `∫ omegaZeroArea` Over Any Dyadic `(ξ, ζ)` Box**:
For **every** `S_min > 0`, `1 ≤ X_lo`, `X_hi ≤ 2 * X_lo`, `1 ≤ Z_lo`, `Z_hi ≤ 2 * Z_lo`, and `H > 0`,
`∫ p in (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_min ≤ |sQuadReal p.2 p.1| },
  omegaZeroArea H p.1 p.2 ≤ 10^7 * H` (independent of `S_min`, `X_lo`, `Z_lo`, and `log B`!). -/
theorem setIntegral_contDyadXZBox_omegaZeroArea_le {H S_min : ℝ}
    (hH_pos : 0 < H) (hSm_pos : 0 < S_min)
    {X_lo X_hi Z_lo Z_hi : ℕ}
    (hX_lo : 1 ≤ X_lo) (hX_hi : X_hi ≤ 2 * X_lo)
    (hZ_lo : 1 ≤ Z_lo) (hZ_hi : Z_hi ≤ 2 * Z_lo) :
    (∫ p in (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_min ≤ |sQuadReal p.2 p.1| },
      omegaZeroArea H p.1 p.2) ≤ (10 : ℝ) ^ 7 * H := by
  have hX_pos : (0 : ℝ) < (X_lo : ℝ) := by exact_mod_cast hX_lo
  have hZ_pos : (0 : ℝ) < (Z_lo : ℝ) := by exact_mod_cast hZ_lo
  have hXr : (X_hi : ℝ) ≤ 2 * (X_lo : ℝ) := by exact_mod_cast hX_hi
  have hZr : (Z_hi : ℝ) ≤ 2 * (Z_lo : ℝ) := by exact_mod_cast hZ_hi
  let S_top : ℝ := 32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ)
  have hStop_pos : 0 < S_top := by dsimp [S_top]; positivity
  let D_tot : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
    (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩ { p | S_min ≤ |sQuadReal p.2 p.1| }
  by_cases hle_top : S_min ≤ S_top
  · have hS_meas : MeasurableSet { p : (ℝ × ℝ) × (ℝ × ℝ) | S_min ≤ |sQuadReal p.2 p.1| } := by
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
    obtain ⟨hXann_fin, _⟩ := volume_contHalfPlaneAnnulus_ne_top_and_le X_lo X_hi
    obtain ⟨hZann_fin, hZann_vol⟩ := volume_contHalfPlaneAnnulus_ne_top_and_le Z_lo Z_hi
    have hD_fin : volume D_tot ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (measure_mono hD_sub)
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top hXann_fin hZann_fin
    let M_cap : ℝ := (160 * H * Real.sqrt (Real.sqrt (S_top / S_min))) /
      (((X_lo : ℝ) ^ 2) * ((Z_lo : ℝ) ^ 2))
    have hpt_cap : ∀ p ∈ D_tot, omegaZeroArea H p.1 p.2 ≤ M_cap := by
      rintro ⟨ξ, ζ⟩ ⟨⟨_, _, hξ_lo, hξ_hi, hζ_lo, hζ_hi⟩, hs_ge⟩
      have hξ_pos : 0 < realNorm2 ξ := lt_of_lt_of_le hX_pos hξ_lo.le
      have hζ_pos : 0 < realNorm2 ζ := lt_of_lt_of_le hZ_pos hζ_lo.le
      have hs_pos : 0 < |sQuadReal ζ ξ| := lt_of_lt_of_le hSm_pos hs_ge
      have hnum_le : 4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ ≤ S_top := by
        dsimp [S_top]
        have hx2 := pow_le_pow_left₀ (realNorm2_nonneg ξ) (hξ_hi.trans hXr) 2
        have hz1 := hζ_hi.trans hZr
        calc 4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ
            ≤ 4 * ((2 * (X_lo : ℝ)) ^ 2) * (2 * (Z_lo : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hx2 (by norm_num)) hz1
                hζ_pos.le (by positivity)
          _ = 32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ) := by ring
      have hq_le : Real.sqrt (Real.sqrt ((4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ) / |sQuadReal ζ ξ|)) ≤
          Real.sqrt (Real.sqrt (S_top / S_min)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (div_le_div₀ hStop_pos.le hnum_le hSm_pos hs_ge))
      calc omegaZeroArea H ξ ζ
          ≤ (160 * H * Real.sqrt (Real.sqrt ((4 * ((realNorm2 ξ) ^ 2) * realNorm2 ζ) / |sQuadReal ζ ξ|))) /
              (((realNorm2 ξ) ^ 2) * ((realNorm2 ζ) ^ 2)) :=
            omegaZeroArea_le_q4 hH_pos hξ_pos hζ_pos hs_pos
        _ ≤ M_cap :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hq_le (by positivity))
              (by positivity)
              (mul_le_mul (pow_le_pow_left₀ hX_pos.le hξ_lo.le 2)
                (pow_le_pow_left₀ hZ_pos.le hζ_lo.le 2) (by positivity) (by positivity))
    have hInt_on : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => omegaZeroArea H p.1 p.2) D_tot volume :=
      integrableOn_of_measurable_le hD_meas hD_fin (measurable_omegaZeroArea H)
        (fun p _ => omegaZeroArea_nonneg H p.1 p.2) hpt_cap
    obtain ⟨hfub, hZ_int⟩ := fubini_contDyadXZBox_omegaZeroArea hInt_on
    have hZ_vol : MeasureTheory.volume.real (contHalfPlaneAnnulus Z_lo Z_hi) ≤
        16 * ((Z_lo : ℝ) ^ 2) := by
      have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hZr 2
      linarith only [hZann_vol, hsq]
    have hslice_pt : ∀ ζ ∈ contHalfPlaneAnnulus Z_lo Z_hi,
        (∫ ξ in contXSliceSet X_lo X_hi S_min ζ, omegaZeroArea H ξ ζ) ≤
          (368640 * H) / ((Z_lo : ℝ) ^ 2) := by
      intro ζ hζ
      have hDx_fin : volume (contXSliceSet X_lo X_hi S_min ζ) ≠ ⊤ :=
        ne_top_of_le_ne_top hXann_fin
          (measure_mono (fun _ ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩))
      have hm_slice : Measurable (fun ξ : ℝ × ℝ => omegaZeroArea H ξ ζ) :=
        measurable_omegaZeroArea_left H ζ
      have hcap_slice : ∀ ξ ∈ contXSliceSet X_lo X_hi S_min ζ, omegaZeroArea H ξ ζ ≤ M_cap := by
        rintro ξ ⟨hx1, hx2, hx3, hs⟩
        exact hpt_cap (ξ, ζ) ⟨⟨hx1, hζ.1, hx2, hx3, hζ.2.1, hζ.2.2⟩, hs⟩
      have hDx_int : IntegrableOn (fun ξ : ℝ × ℝ => omegaZeroArea H ξ ζ)
          (contXSliceSet X_lo X_hi S_min ζ) volume :=
        integrableOn_of_measurable_le
          (measurableSet_contXSliceSet X_lo X_hi S_min ζ) hDx_fin hm_slice
          (fun ξ _ => omegaZeroArea_nonneg H ξ ζ) hcap_slice
      exact setIntegral_contXSliceSet_omegaZeroArea_le hH_pos hSm_pos hX_lo hX_hi
        hZ_lo hZ_hi hζ hDx_int
    rw [hfub]
    calc (∫ ζ in contHalfPlaneAnnulus Z_lo Z_hi,
            ∫ ξ in contXSliceSet X_lo X_hi S_min ζ, omegaZeroArea H ξ ζ)
        ≤ ∫ _ζ in contHalfPlaneAnnulus Z_lo Z_hi, ((368640 * H) / ((Z_lo : ℝ) ^ 2)) :=
          MeasureTheory.setIntegral_mono_on hZ_int
            (integrableOn_const_of_ne_top hZann_fin ((368640 * H) / ((Z_lo : ℝ) ^ 2)))
            (measurableSet_contHalfPlaneAnnulus Z_lo Z_hi) hslice_pt
      _ = MeasureTheory.volume.real (contHalfPlaneAnnulus Z_lo Z_hi) *
            ((368640 * H) / ((Z_lo : ℝ) ^ 2)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul]
      _ ≤ (16 * ((Z_lo : ℝ) ^ 2)) * ((368640 * H) / ((Z_lo : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_right hZ_vol (by positivity)
      _ = 5898240 * H := by
          rw [mul_div_assoc', div_eq_iff (pow_ne_zero 2 hZ_pos.ne')]; ring
      _ ≤ (10 : ℝ) ^ 7 * H :=
          mul_le_mul_of_nonneg_right (by norm_num) hH_pos.le
  · -- `S_top < S_min`: domain `D_tot` is empty
    have hempty : D_tot = ∅ := by
      ext ⟨ξ, ζ⟩
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨_, _, _, hξ_hi, _, hζ_hi⟩, hs_ge⟩
      change S_min ≤ |sQuadReal ζ ξ| at hs_ge
      have hx2 := pow_le_pow_left₀ (realNorm2_nonneg ξ) (hξ_hi.trans hXr) 2
      have hz1 := hζ_hi.trans hZr
      have hs_le : |sQuadReal ζ ξ| ≤ S_top := by
        dsimp [S_top]
        calc |sQuadReal ζ ξ| ≤ 2 * realNorm2 ζ * ((realNorm2 ξ) ^ 2) := abs_sQuadReal_le ζ ξ
          _ ≤ 2 * (2 * (Z_lo : ℝ)) * ((2 * (X_lo : ℝ)) ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hz1 zero_le_two) hx2
                (sq_nonneg _) (by positivity)
          _ = 16 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ) := by ring
          _ ≤ 32 * ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ) := by
              have : 0 ≤ ((X_lo : ℝ) ^ 2) * (Z_lo : ℝ) := by positivity
              linarith only [this]
      linarith
    change (∫ p in D_tot, omegaZeroArea H p.1 p.2) ≤ _
    rw [hempty, MeasureTheory.setIntegral_empty]
    positivity

/-- Global `O(B (log B)²)` integral of `(if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea ⌊B⌋₊ p.1 p.2 else 0)`
over `shavedXZDomain B` (summing the `O(B)` dyadic box bound over `(dyadSteps B)² ≤ 64 (log B)²` boxes). -/
theorem setIntegral_shavedXZDomain_omegaZeroArea_le {B : ℝ} (hB : Real.exp 32 ≤ B) :
    IntegrableOn
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea (Nat.floor B : ℝ) p.1 p.2 else 0)
      (shavedXZDomain B) volume ∧
    (∫ p in shavedXZDomain B,
        (if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea (Nat.floor B : ℝ) p.1 p.2 else 0)) ≤
      (10 : ℝ) ^ 9 * B * ((Real.log B) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  let H : ℝ := (Nat.floor B : ℝ)
  have hH_pos : 0 < H := by
    have : (1 : ℝ) ≤ B := le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
    exact Nat.cast_pos.mpr (Nat.floor_pos.mpr this)
  have hH_le_B : H ≤ B := Nat.floor_le hB_pos.le
  let S_ge1 : Set ((ℝ × ℝ) × (ℝ × ℝ)) := { p | 1 ≤ |sQuadReal p.2 p.1| }
  have hS_meas : MeasurableSet S_ge1 := by
    have hcont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => |sQuadReal p.2 p.1|) := by
      unfold sQuadReal
      have hx1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 := continuous_fst.comp continuous_fst
      have hx2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 := continuous_snd.comp continuous_fst
      have hz1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1 := continuous_fst.comp continuous_snd
      have hz2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2 := continuous_snd.comp continuous_snd
      exact ((hz2.mul (hx1.pow 2)).sub (hz1.mul (hx2.pow 2))).abs
    exact isClosed_le continuous_const hcont |>.measurableSet
  let fn (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
    if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea H p.1 p.2 else 0
  have hfn_eq : fn = S_ge1.indicator (fun p => omegaZeroArea H p.1 p.2) := by
    ext p; dsimp [fn, S_ge1]
    by_cases h : 1 ≤ |sQuadReal p.2 p.1|
    · simp only [h, ↓reduceIte]
      exact (Set.indicator_of_mem (s := S_ge1) (f := fun p => omegaZeroArea H p.1 p.2) h).symm
    · simp only [h, ↓reduceIte]
      exact (Set.indicator_of_notMem (s := S_ge1) (f := fun p => omegaZeroArea H p.1 p.2) h).symm
  have hfn_meas : Measurable fn := by
    rw [hfn_eq]; exact (measurable_omegaZeroArea H).indicator hS_meas
  have hdom_meas : MeasurableSet (shavedXZDomain B) := by
    rw [← biUnion_contDyadXZBox_eq_shavedXZDomain hB]
    exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_contDyadXZBox _ _ _ _)
  have hdom_sub : shavedXZDomain B ⊆
      contHalfPlaneAnnulus (X_cut B) (Nat.floor B) ×ˢ contHalfPlaneAnnulus (Z_cut B) (Nat.floor B) :=
    fun ⟨ξ, ζ⟩ ⟨hξ2, hζ2, hξ_lo, hξ_hi, hζ_lo, hζ_hi⟩ =>
      ⟨⟨hξ2, hξ_lo, hξ_hi⟩, ⟨hζ2, hζ_lo, hζ_hi⟩⟩
  have hdom_fin : volume (shavedXZDomain B) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hdom_sub)
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top
      (volume_contHalfPlaneAnnulus_ne_top_and_le (X_cut B) (Nat.floor B)).1
      (volume_contHalfPlaneAnnulus_ne_top_and_le (Z_cut B) (Nat.floor B)).1
  have hfn_int : IntegrableOn fn (shavedXZDomain B) volume := by
    let M_cap : ℝ := 96 * H * Real.log B
    refine Integrable.mono' (integrableOn_const_of_ne_top hdom_fin M_cap)
      hfn_meas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hdom_meas] with ⟨ξ, ζ⟩ ⟨_, _, hξ_lo, hξ_hi, hζ_lo, hζ_hi⟩
    dsimp [fn]
    split_ifs with hs1
    · rw [abs_of_nonneg (omegaZeroArea_nonneg H ξ ζ)]
      have hX1 : (1 : ℝ) ≤ realNorm2 ξ := by
        have hL : 32 ≤ Real.log B := by
          rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
        have : 1 ≤ X_cut B := Nat.floor_pos.mpr
          (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith)
        exact (by exact_mod_cast this : (1 : ℝ) ≤ (X_cut B : ℝ)).trans hξ_lo.le
      have hZ1 : (1 : ℝ) ≤ realNorm2 ζ := by
        have hL : 32 ≤ Real.log B := by
          rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
        have : 1 ≤ Z_cut B := Nat.floor_pos.mpr
          (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); linarith)
        exact (by exact_mod_cast this : (1 : ℝ) ≤ (Z_cut B : ℝ)).trans hζ_lo.le
      calc omegaZeroArea H ξ ζ
          ≤ M_cap / (((realNorm2 ξ) ^ 2) * ((realNorm2 ζ) ^ 2)) :=
            omegaZeroArea_le_div hB hH_pos hX1 (hξ_hi.trans (hH_le_B.trans (by linarith)))
              hZ1 (hζ_hi.trans (hH_le_B.trans (by linarith))) hs1
        _ ≤ M_cap / 1 := by
            have hL : 32 ≤ Real.log B := by
              rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
            exact div_le_div_of_nonneg_left (by dsimp [M_cap]; positivity) zero_lt_one
              (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hX1) (one_le_pow₀ hZ1))
        _ = M_cap := div_one _
    · rw [abs_zero]
      have hL : 32 ≤ Real.log B := by
        rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
      dsimp [M_cap]; positivity
  refine ⟨hfn_int, ?_⟩
  change (∫ p in shavedXZDomain B, fn p) ≤ _
  rw [setIntegral_shavedXZDomain_eq_sum_dyad hB hfn_int]
  have hbox_pt : ∀ jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B),
      (∫ p in contDyadXZBox (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
          (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)), fn p) ≤ (10 : ℝ) ^ 7 * B := by
    intro jk _
    set X_lo := xDyadPt B jk.1
    set X_hi := xDyadPt B (jk.1 + 1)
    set Z_lo := zDyadPt B jk.2
    set Z_hi := zDyadPt B (jk.2 + 1)
    by_cases hact : X_lo < X_hi ∧ Z_lo < Z_hi
    · obtain ⟨hX_cut, hX_hi, _⟩ := xDyadPt_step_props B hact.1
      obtain ⟨hZ_cut, hZ_hi, _⟩ := zDyadPt_step_props B hact.2
      have hL : 32 ≤ Real.log B := by
        rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
      have hX1 : 1 ≤ X_lo := le_trans
        (Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 100 := one_le_pow₀ (by linarith); linarith))
        hX_cut
      have hZ1 : 1 ≤ Z_lo := le_trans
        (Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ (Real.log B) ^ 160 := one_le_pow₀ (by linarith); linarith))
        hZ_cut
      rw [hfn_eq, MeasureTheory.setIntegral_indicator hS_meas]
      exact (setIntegral_contDyadXZBox_omegaZeroArea_le hH_pos zero_lt_one hX1 hX_hi hZ1 hZ_hi).trans
        (mul_le_mul_of_nonneg_left hH_le_B (by positivity))
    · have hempty : contDyadXZBox X_lo X_hi Z_lo Z_hi = ∅ := by
        ext ⟨ξ, ζ⟩
        simp only [contDyadXZBox, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hx1, hx2, hz1, hz2⟩
        have hx_lt : X_lo < X_hi := by exact_mod_cast (lt_of_lt_of_le hx1 hx2)
        have hz_lt : Z_lo < Z_hi := by exact_mod_cast (lt_of_lt_of_le hz1 hz2)
        exact hact ⟨hx_lt, hz_lt⟩
      rw [hempty, MeasureTheory.setIntegral_empty]
      positivity
  have hsteps := dyadSteps_le_eight_log hB
  calc (∑ jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B), _)
      ≤ ∑ _jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B), ((10 : ℝ) ^ 7 * B) :=
        Finset.sum_le_sum hbox_pt
    _ = (((dyadSteps B : ℝ) ^ 2) * ((10 : ℝ) ^ 7 * B)) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
    _ ≤ (((8 * Real.log B) ^ 2) * ((10 : ℝ) ^ 7 * B)) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Nat.cast_nonneg _) hsteps 2) (by positivity)
    _ = (64 * (10 : ℝ) ^ 7) * B * ((Real.log B) ^ 2) := by ring
    _ ≤ (10 : ℝ) ^ 9 * B * ((Real.log B) ^ 2) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) hB_pos.le) (sq_nonneg _)

end TruthMines.FanoThreefold43Manin

end
