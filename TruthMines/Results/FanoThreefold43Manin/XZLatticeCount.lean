module

public import TruthMines.Results.FanoThreefold43Manin.XZRegime2Main
public import TruthMines.Results.FanoThreefold43Manin.PeyreConstant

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

@[expose] public noncomputable section

namespace TruthMines.Results.FanoThreefold43Manin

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

def sQuadShell (X_lo X_hi : ℕ) (S_min S_top : ℝ) (ζ : ℝ × ℝ) (r : ℕ) : Set (ℝ × ℝ) :=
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


/-! ## Section 2: 1D `E`-Log-Grid Euler–Maclaurin Recombination into `yScaleIntegral` -/

private lemma setIntegral_Icc_inv_eq_log {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ E in Set.Icc a b, (1 : ℝ) / E) = Real.log (b / a) := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  simp only [one_div]
  rw [integral_inv_of_pos ha hb]

private lemma integrableOn_Icc_inv {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun E : ℝ => (1 : ℝ) / E) (Set.Icc a b) volume := by
  have hfin : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact integrableOn_of_measurable_le measurableSet_Icc hfin
    (measurable_const.div measurable_id)
    (fun E hE => div_nonneg zero_le_one (ha.trans_le hE.1).le)
    (fun E hE => div_le_div_of_nonneg_left zero_le_one ha hE.1)

private lemma abs_inv_sub_log_succ_div_le {n : ℕ} (hn : 1 ≤ n) :
    |(1 : ℝ) / (n : ℝ) - Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))| ≤ 1 / ((n : ℝ) ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have h1 := Real.log_le_sub_one_of_pos (div_pos hn1_pos hn_pos)
  have h1_eq : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = (1 : ℝ) / (n : ℝ) := by
    push_cast; field_simp [hn_pos.ne']; ring
  rw [h1_eq] at h1
  have h2 := Real.log_le_sub_one_of_pos (div_pos hn_pos hn1_pos)
  have hlog_neg :
      Real.log ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) =
        -Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) := by
    rw [Real.log_div hn_pos.ne' hn1_pos.ne', Real.log_div hn1_pos.ne' hn_pos.ne']
    ring
  have h2_eq : (n : ℝ) / ((n + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((n + 1 : ℕ) : ℝ)) := by
    push_cast; field_simp [hn1_pos.ne']; ring
  rw [hlog_neg, h2_eq] at h2
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  have hdiff : (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((n : ℝ) ^ 2) := by
    have heq : (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) =
        1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hn_pos.ne', hn1_pos.ne']; ring
    rw [heq]
    refine div_le_div_of_nonneg_left zero_le_one (sq_pos_of_pos hn_pos) ?_
    have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith only [hn_pos, this]
  linarith

private lemma measurable_scaleIntegrand (B H : ℝ) (ξ ζ : ℝ × ℝ) :
    Measurable fun E : ℝ => normShavedYArea B H E ξ ζ / E := by
  have h1 : Measurable fun E : ℝ => normShavedYArea B H E ξ ζ := by
    have hpair : Continuous fun E : ℝ => (E, (ξ, ζ)) :=
      Continuous.prodMk continuous_id continuous_const
    intro s hs
    exact hpair.measurable (measurable_normShavedYArea B H hs)
  exact h1.div measurable_id

private lemma integrableOn_Icc_scaleIntegrand (B H : ℝ) {a b : ℝ} (ha : 0 < a)
    {ξ ζ : ℝ × ℝ} (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤) :
    IntegrableOn (fun E : ℝ => normShavedYArea B H E ξ ζ / E) (Set.Icc a b) volume := by
  have hfin_icc : volume (Set.Icc a b) ≠ ⊤ := by
    rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
  exact integrableOn_of_measurable_le measurableSet_Icc hfin_icc
    (measurable_scaleIntegrand B H ξ ζ)
    (fun E hE => div_nonneg (normShavedYArea_nonneg B H E ξ ζ) (ha.trans_le hE.1).le)
    (fun E hE => div_le_div₀ (omegaZeroArea_nonneg H ξ ζ)
      (normShavedYArea_le_omegaZeroArea B H E ξ ζ hfin) ha hE.1)

private lemma intervalIntegrable_scaleIntegrand (B H : ℝ)
    {ξ ζ : ℝ × ℝ} (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable (fun E : ℝ => normShavedYArea B H E ξ ζ / E) volume a b := by
  have hmin : 0 < min a b := lt_min ha hb
  have hsub : Set.uIcc a b ⊆ Set.Icc (min a b) (max a b) :=
    Set.uIcc_subset_Icc ⟨min_le_left a b, le_max_left a b⟩ ⟨min_le_right a b, le_max_right a b⟩
  exact ((integrableOn_Icc_scaleIntegrand B H hmin hfin).mono_set hsub).intervalIntegrable

private lemma abs_intervalIntegral_scaleIntegrand_le (B H : ℝ)
    {ξ ζ : ℝ × ℝ} (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |(∫ E in a..b, normShavedYArea B H E ξ ζ / E)| ≤
      omegaZeroArea H ξ ζ * |Real.log (b / a)| := by
  have hord : ∀ {u v : ℝ}, 0 < u → u ≤ v →
      0 ≤ (∫ E in u..v, normShavedYArea B H E ξ ζ / E) ∧
        (∫ E in u..v, normShavedYArea B H E ξ ζ / E) ≤
          omegaZeroArea H ξ ζ * Real.log (v / u) := by
    intro u v hu huv
    rw [intervalIntegral.integral_of_le huv, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine ⟨MeasureTheory.setIntegral_nonneg measurableSet_Icc
        (fun E hE => div_nonneg (normShavedYArea_nonneg B H E ξ ζ) (hu.trans_le hE.1).le), ?_⟩
    calc (∫ E in Set.Icc u v, normShavedYArea B H E ξ ζ / E)
        ≤ ∫ E in Set.Icc u v, omegaZeroArea H ξ ζ * ((1 : ℝ) / E) :=
          MeasureTheory.setIntegral_mono_on
            (integrableOn_Icc_scaleIntegrand B H hu hfin)
            ((integrableOn_Icc_inv hu).const_mul (omegaZeroArea H ξ ζ))
            measurableSet_Icc
            (fun E hE => by
              rw [mul_one_div]
              exact div_le_div_of_nonneg_right
                (normShavedYArea_le_omegaZeroArea B H E ξ ζ hfin)
                (hu.trans_le hE.1).le)
      _ = omegaZeroArea H ξ ζ * Real.log (v / u) := by
          rw [MeasureTheory.integral_const_mul, setIntegral_Icc_inv_eq_log hu huv]
  rcases le_total a b with hab | hba
  · obtain ⟨hnn, hhi⟩ := hord ha hab
    have hrat_ge1 : 1 ≤ b / a := (one_le_div ha).mpr hab
    rw [abs_of_nonneg hnn, abs_of_nonneg (Real.log_nonneg hrat_ge1)]
    exact hhi
  · obtain ⟨hnn, hhi⟩ := hord hb hba
    have hrat_ge1 : 1 ≤ a / b := (one_le_div hb).mpr hba
    have hlog_neg : Real.log (b / a) = -Real.log (a / b) := by
      rw [Real.log_div hb.ne' ha.ne', Real.log_div ha.ne' hb.ne']; ring
    rw [intervalIntegral.integral_symm b a, abs_neg, abs_of_nonneg hnn,
        hlog_neg, abs_neg, abs_of_nonneg (Real.log_nonneg hrat_ge1)]
    exact hhi

/-- Telescoping sum of adjacent `intervalIntegral`s along any positive sequence `u : ℕ → ℝ`. -/
private lemma sum_Icc_intervalIntegral_eq {f : ℝ → ℝ} {u : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hint : ∀ n ∈ Finset.Icc 1 N, IntervalIntegrable f volume (u n) (u (n + 1))) :
    (∑ n ∈ Finset.Icc 1 N, ∫ E in (u n)..(u (n + 1)), f E) = ∫ E in (u 1)..(u (N + 1)), f E := by
  have hchain : ∀ m : ℕ,
      (∀ n ∈ Finset.Icc 1 (m + 1), IntervalIntegrable f volume (u n) (u (n + 1))) →
        IntervalIntegrable f volume (u 1) (u (m + 1 + 1)) := by
    intro m
    induction m with
    | zero => intro hm; exact hm 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
    | succ j ihj =>
      intro hm
      exact (ihj (fun n hn => hm n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
        (Finset.mem_Icc.mp hn).2.trans (Nat.le_succ _)⟩))).trans
        (hm (j + 1 + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  clear hN
  induction m with
  | zero => simp
  | succ k ih =>
    have hk_hint : ∀ n ∈ Finset.Icc 1 (k + 1), IntervalIntegrable f volume (u n) (u (n + 1)) :=
      fun n hn => hint n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
        (Finset.mem_Icc.mp hn).2.trans (Nat.le_succ _)⟩)
    have hsplit : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (k + 1 + 1) ∉ Finset.Icc 1 (k + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot, ih hk_hint, add_comm]
    exact intervalIntegral.integral_add_adjacent_intervals (hchain k hk_hint)
      (hint (k + 1 + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))

/-- Telescoping sum of `(inc (u (n + 1)) - inc (u n)) + (dec (u n) - dec (u (n + 1)))` along an
increasing sequence `0 < u 1 ≤ u 2 ≤ ...`, bounded by `2 * omegaZeroArea H ξ ζ`. -/
private lemma sum_Icc_variation_le {B H : ℝ} {ξ ζ : ℝ × ℝ}
    (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤)
    {u : ℕ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hu_pos : 0 < u 1) (hu_mono : ∀ n ∈ Finset.Icc 1 N, u n ≤ u (n + 1)) :
    (∑ n ∈ Finset.Icc 1 N,
        ((incShavedYArea B H (u (n + 1)) ξ ζ - incShavedYArea B H (u n) ξ ζ) +
         (decShavedYArea B H (u n) ξ ζ - decShavedYArea B H (u (n + 1)) ξ ζ))) ≤
      2 * omegaZeroArea H ξ ζ := by
  have htel : ∀ m : ℕ, (∀ n ∈ Finset.Icc 1 (m + 1), u n ≤ u (n + 1)) →
      (∑ n ∈ Finset.Icc 1 (m + 1),
        ((incShavedYArea B H (u (n + 1)) ξ ζ - incShavedYArea B H (u n) ξ ζ) +
         (decShavedYArea B H (u n) ξ ζ - decShavedYArea B H (u (n + 1)) ξ ζ))) =
      (incShavedYArea B H (u (m + 1 + 1)) ξ ζ - incShavedYArea B H (u 1) ξ ζ) +
        (decShavedYArea B H (u 1) ξ ζ - decShavedYArea B H (u (m + 1 + 1)) ξ ζ) := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ k ih =>
      intro hm
      have hsplit : Finset.Icc 1 (k + 1 + 1) = insert (k + 1 + 1) (Finset.Icc 1 (k + 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : (k + 1 + 1) ∉ Finset.Icc 1 (k + 1) := by simp
      rw [hsplit, Finset.sum_insert hnot,
          ih (fun n hn => hm n (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1,
            (Finset.mem_Icc.mp hn).2.trans (Nat.le_succ _)⟩))]
      ring
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, N = m + 1 := ⟨N - 1, by omega⟩
  rw [htel m hu_mono]
  have hinc_nn : 0 ≤ incShavedYArea B H (u 1) ξ ζ := by
    unfold incShavedYArea; exact MeasureTheory.measureReal_nonneg
  have hdec_nn : 0 ≤ decShavedYArea B H (u (m + 1 + 1)) ξ ζ := by
    unfold decShavedYArea; exact MeasureTheory.measureReal_nonneg
  have hinc_hi := incShavedYArea_le_omegaZeroArea B H (u (m + 1 + 1)) ξ ζ hfin
  have hdec_hi := decShavedYArea_le_omegaZeroArea B H (u 1) ξ ζ hfin
  have _ := hu_pos
  linarith only [hinc_nn, hdec_nn, hinc_hi, hdec_hi]

/-- Branch 1 log-grid sum-to-integral bound:
for `0 < A` and `1 ≤ N₁`,
`|(∑_{n=1}^{N₁} (1 / n) * f(A * n)) - ∫_{A..(A * (N₁ + 1))} f(E) / E dE| ≤ 4 * omegaZeroArea H ξ ζ`. -/
private lemma abs_branch1_sum_sub_intervalIntegral_le {B H A : ℝ} (hA : 0 < A)
    {ξ ζ : ℝ × ℝ} (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤)
    {N₁ : ℕ} (hN₁ : 1 ≤ N₁) :
    |(∑ n ∈ Finset.Icc 1 N₁, (1 / (n : ℝ)) * normShavedYArea B H (A * (n : ℝ)) ξ ζ) -
      (∫ E in A..(A * ((N₁ + 1 : ℕ) : ℝ)), normShavedYArea B H E ξ ζ / E)| ≤
      4 * omegaZeroArea H ξ ζ := by
  let u (n : ℕ) : ℝ := A * (n : ℝ)
  have hu1 : u 1 = A := by dsimp [u]; ring
  have hsum_int :
      (∫ E in A..(A * ((N₁ + 1 : ℕ) : ℝ)), normShavedYArea B H E ξ ζ / E) =
        ∑ n ∈ Finset.Icc 1 N₁, ∫ E in (u n)..(u (n + 1)), normShavedYArea B H E ξ ζ / E := by
    have hhead : A = u 1 := hu1.symm
    have htail : A * ((N₁ + 1 : ℕ) : ℝ) = u (N₁ + 1) := rfl
    rw [htail, hhead]
    exact (sum_Icc_intervalIntegral_eq hN₁ fun n hn => by
      have hn1 := (Finset.mem_Icc.mp hn).1
      have hpos1 : 0 < u n := mul_pos hA (by exact_mod_cast hn1)
      have hpos2 : 0 < u (n + 1) := mul_pos hA (by positivity)
      exact intervalIntegrable_scaleIntegrand B H hfin hpos1 hpos2).symm
  rw [hsum_int, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Icc 1 N₁,
      |(1 / (n : ℝ)) * normShavedYArea B H (u n) ξ ζ -
        (∫ E in (u n)..(u (n + 1)), normShavedYArea B H E ξ ζ / E)| ≤
      (1 / ((n : ℝ) ^ 2)) * omegaZeroArea H ξ ζ +
        ((incShavedYArea B H (u (n + 1)) ξ ζ - incShavedYArea B H (u n) ξ ζ) +
         (decShavedYArea B H (u n) ξ ζ - decShavedYArea B H (u (n + 1)) ξ ζ)) := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hun_pos : 0 < u n := mul_pos hA hn_pos
    have hun_le : u n ≤ u (n + 1) := by
      dsimp [u]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hA.le
    let fn := normShavedYArea B H (u n) ξ ζ
    let Var := (incShavedYArea B H (u (n + 1)) ξ ζ - incShavedYArea B H (u n) ξ ζ) +
      (decShavedYArea B H (u n) ξ ζ - decShavedYArea B H (u (n + 1)) ξ ζ)
    have hconst_int :
        (∫ E in (u n)..(u (n + 1)), fn * ((1 : ℝ) / E)) =
          Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * fn := by
      rw [intervalIntegral.integral_of_le hun_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.integral_const_mul, setIntegral_Icc_inv_eq_log hun_pos hun_le]
      have hrat : u (n + 1) / u n = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
        dsimp [u]; rw [mul_div_mul_left _ _ hA.ne']
      rw [hrat, mul_comm]
    have hdecomp :
        (1 / (n : ℝ)) * fn - (∫ E in (u n)..(u (n + 1)), normShavedYArea B H E ξ ζ / E) =
          ((1 / (n : ℝ)) - Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))) * fn +
            ((∫ E in (u n)..(u (n + 1)), fn * ((1 : ℝ) / E)) -
             (∫ E in (u n)..(u (n + 1)), normShavedYArea B H E ξ ζ / E)) := by
      rw [hconst_int]; ring
    rw [hdecomp]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (normShavedYArea_nonneg B H (u n) ξ ζ)]
      exact mul_le_mul (abs_inv_sub_log_succ_div_le hn1)
        (normShavedYArea_le_omegaZeroArea B H (u n) ξ ζ hfin)
        (normShavedYArea_nonneg B H (u n) ξ ζ) (by positivity)
    · rw [intervalIntegral.integral_of_le hun_le, intervalIntegral.integral_of_le hun_le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_sub
            ((integrableOn_Icc_inv hun_pos).const_mul fn)
            (integrableOn_Icc_scaleIntegrand B H hun_pos hfin)]
      have hfin_icc : volume (Set.Icc (u n) (u (n + 1))) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hpt_var : ∀ E ∈ Set.Icc (u n) (u (n + 1)),
          ‖fn * ((1 : ℝ) / E) - normShavedYArea B H E ξ ζ / E‖ ≤ Var / (u n) := by
        intro E ⟨hE_lo, hE_hi⟩
        have hE_pos : 0 < E := lt_of_lt_of_le hun_pos hE_lo
        rw [Real.norm_eq_abs, mul_one_div, ← sub_div, abs_div, abs_of_pos hE_pos, abs_sub_comm]
        have hf_var : |normShavedYArea B H E ξ ζ - fn| ≤ Var := by
          calc |normShavedYArea B H E ξ ζ - normShavedYArea B H (u n) ξ ζ|
              ≤ (incShavedYArea B H E ξ ζ - incShavedYArea B H (u n) ξ ζ) +
                  (decShavedYArea B H (u n) ξ ζ - decShavedYArea B H E ξ ζ) :=
                abs_normShavedYArea_sub_le hun_pos hE_lo ξ ζ hfin
            _ ≤ Var := by
                dsimp [Var]
                have h1 := incShavedYArea_mono (B := B) hE_pos hE_hi ξ ζ hfin
                have h2 := decShavedYArea_anti (B := B) hE_hi ξ ζ hfin
                linarith only [h1, h2]
        exact div_le_div₀ (le_trans (abs_nonneg _) hf_var) hf_var hun_pos hE_lo
      have hint_le :
          ‖∫ E in Set.Icc (u n) (u (n + 1)),
              (fn * ((1 : ℝ) / E) - normShavedYArea B H E ξ ζ / E)‖ ≤
            ∫ _E in Set.Icc (u n) (u (n + 1)), (Var / u n) := by
        refine (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.setIntegral_mono_on
            (((integrableOn_Icc_inv hun_pos).const_mul fn).sub
              (integrableOn_Icc_scaleIntegrand B H hun_pos hfin)).norm
            (integrableOn_const_of_ne_top hfin_icc (Var / u n))
            measurableSet_Icc hpt_var)
      rw [Real.norm_eq_abs] at hint_le
      refine hint_le.trans ?_
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hun_le]
      have hlen : u (n + 1) - u n = A := by dsimp [u]; push_cast; ring
      rw [hlen]
      have hVar_nn : 0 ≤ Var := by
        dsimp [Var]
        have h1 := incShavedYArea_mono (B := B) hun_pos hun_le ξ ζ hfin
        have h2 := decShavedYArea_anti (B := B) hun_le ξ ζ hfin
        linarith only [h1, h2]
      calc A * (Var / u n) = Var / (n : ℝ) := by
            dsimp [u]; field_simp [hA.ne', hn_pos.ne']
        _ ≤ Var / 1 := div_le_div_of_nonneg_left hVar_nn zero_lt_one (by exact_mod_cast hn1)
        _ = Var := div_one _
  calc |(∑ n ∈ Finset.Icc 1 N₁,
          ((1 / (n : ℝ)) * normShavedYArea B H (u n) ξ ζ -
            ∫ E in (u n)..(u (n + 1)), normShavedYArea B H E ξ ζ / E))|
      ≤ ∑ n ∈ Finset.Icc 1 N₁,
          |(1 / (n : ℝ)) * normShavedYArea B H (u n) ξ ζ -
            ∫ E in (u n)..(u (n + 1)), normShavedYArea B H E ξ ζ / E| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N₁,
          ((1 / ((n : ℝ) ^ 2)) * omegaZeroArea H ξ ζ +
            ((incShavedYArea B H (u (n + 1)) ξ ζ - incShavedYArea B H (u n) ξ ζ) +
             (decShavedYArea B H (u n) ξ ζ - decShavedYArea B H (u (n + 1)) ξ ζ))) :=
        Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Icc 1 N₁, (1 : ℝ) / ((n : ℝ) ^ 2)) * omegaZeroArea H ξ ζ +
          ∑ n ∈ Finset.Icc 1 N₁,
            ((incShavedYArea B H (u (n + 1)) ξ ζ - incShavedYArea B H (u n) ξ ζ) +
             (decShavedYArea B H (u n) ξ ζ - decShavedYArea B H (u (n + 1)) ξ ζ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ 2 * omegaZeroArea H ξ ζ + 2 * omegaZeroArea H ξ ζ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le_two N₁) (omegaZeroArea_nonneg H ξ ζ))
          (sum_Icc_variation_le hfin hN₁ (by rw [hu1]; exact hA) fun n _ => by
            dsimp [u]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hA.le)
    _ = 4 * omegaZeroArea H ξ ζ := by ring

/-- Branch 2 reciprocal log-grid sum-to-integral bound:
for `0 < C`, `0 < S`, and `1 ≤ N₁`,
`|(∑_{n=1}^{N₁} (1 / n) * f(S / (C * n))) - ∫_{(S / (C * (N₁ + 1)))..(S / C)} f(E) / E dE| ≤
  4 * omegaZeroArea H ξ ζ`. -/
private lemma abs_branch2_sum_sub_intervalIntegral_le {B H C S : ℝ}
    (hC : 0 < C) (hS : 0 < S)
    {ξ ζ : ℝ × ℝ} (hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤)
    {N₁ : ℕ} (hN₁ : 1 ≤ N₁) :
    |(∑ n ∈ Finset.Icc 1 N₁, (1 / (n : ℝ)) * normShavedYArea B H (S / (C * (n : ℝ))) ξ ζ) -
      (∫ E in (S / (C * ((N₁ + 1 : ℕ) : ℝ)))..(S / C), normShavedYArea B H E ξ ζ / E)| ≤
      4 * omegaZeroArea H ξ ζ := by
  let v (n : ℕ) : ℝ := S / (C * (n : ℝ))
  have hv1 : v 1 = S / C := by dsimp [v]; ring
  have hsum_int :
      (∫ E in (S / (C * ((N₁ + 1 : ℕ) : ℝ)))..(S / C), normShavedYArea B H E ξ ζ / E) =
        ∑ n ∈ Finset.Icc 1 N₁, ∫ E in (v (n + 1))..(v n), normShavedYArea B H E ξ ζ / E := by
    have hrev :
        (∑ n ∈ Finset.Icc 1 N₁, ∫ E in (v n)..(v (n + 1)), normShavedYArea B H E ξ ζ / E) =
          ∫ E in (v 1)..(v (N₁ + 1)), normShavedYArea B H E ξ ζ / E :=
      sum_Icc_intervalIntegral_eq hN₁ fun n hn => by
        have hn1 := (Finset.mem_Icc.mp hn).1
        have hp1 : 0 < v n := div_pos hS (mul_pos hC (by exact_mod_cast hn1))
        have hp2 : 0 < v (n + 1) := div_pos hS (mul_pos hC (by positivity))
        exact intervalIntegrable_scaleIntegrand B H hfin hp1 hp2
    have hneg_sum :
        (∑ n ∈ Finset.Icc 1 N₁, ∫ E in (v (n + 1))..(v n), normShavedYArea B H E ξ ζ / E) =
          -(∑ n ∈ Finset.Icc 1 N₁, ∫ E in (v n)..(v (n + 1)), normShavedYArea B H E ξ ζ / E) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun n _ => intervalIntegral.integral_symm (v n) (v (n + 1))
    rw [hneg_sum, hrev, hv1, intervalIntegral.integral_symm (S / C) (v (N₁ + 1))]
  rw [hsum_int, ← Finset.sum_sub_distrib]
  have hterm : ∀ n ∈ Finset.Icc 1 N₁,
      |(1 / (n : ℝ)) * normShavedYArea B H (v n) ξ ζ -
        (∫ E in (v (n + 1))..(v n), normShavedYArea B H E ξ ζ / E)| ≤
      (1 / ((n : ℝ) ^ 2)) * omegaZeroArea H ξ ζ +
        ((incShavedYArea B H (v n) ξ ζ - incShavedYArea B H (v (n + 1)) ξ ζ) +
         (decShavedYArea B H (v (n + 1)) ξ ζ - decShavedYArea B H (v n) ξ ζ)) := by
    intro n hn
    have hn1 := (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hvn1_pos : 0 < v (n + 1) := div_pos hS (mul_pos hC hn1_pos)
    have hvn_le : v (n + 1) ≤ v n := by
      dsimp [v]
      exact div_le_div_of_nonneg_left hS.le (mul_pos hC hn_pos)
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ n) hC.le)
    let fn := normShavedYArea B H (v n) ξ ζ
    let Var := (incShavedYArea B H (v n) ξ ζ - incShavedYArea B H (v (n + 1)) ξ ζ) +
      (decShavedYArea B H (v (n + 1)) ξ ζ - decShavedYArea B H (v n) ξ ζ)
    have hconst_int :
        (∫ E in (v (n + 1))..(v n), fn * ((1 : ℝ) / E)) =
          Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ)) * fn := by
      rw [intervalIntegral.integral_of_le hvn_le, ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          MeasureTheory.integral_const_mul, setIntegral_Icc_inv_eq_log hvn1_pos hvn_le]
      have hrat : v n / v (n + 1) = ((n + 1 : ℕ) : ℝ) / (n : ℝ) := by
        dsimp [v]; field_simp [hS.ne', hC.ne', hn_pos.ne', hn1_pos.ne']
      rw [hrat, mul_comm]
    have hdecomp :
        (1 / (n : ℝ)) * fn - (∫ E in (v (n + 1))..(v n), normShavedYArea B H E ξ ζ / E) =
          ((1 / (n : ℝ)) - Real.log (((n + 1 : ℕ) : ℝ) / (n : ℝ))) * fn +
            ((∫ E in (v (n + 1))..(v n), fn * ((1 : ℝ) / E)) -
             (∫ E in (v (n + 1))..(v n), normShavedYArea B H E ξ ζ / E)) := by
      rw [hconst_int]; ring
    rw [hdecomp]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg (normShavedYArea_nonneg B H (v n) ξ ζ)]
      exact mul_le_mul (abs_inv_sub_log_succ_div_le hn1)
        (normShavedYArea_le_omegaZeroArea B H (v n) ξ ζ hfin)
        (normShavedYArea_nonneg B H (v n) ξ ζ) (by positivity)
    · rw [intervalIntegral.integral_of_le hvn_le, intervalIntegral.integral_of_le hvn_le,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_Icc_eq_integral_Ioc,
          ← MeasureTheory.integral_sub
            ((integrableOn_Icc_inv hvn1_pos).const_mul fn)
            (integrableOn_Icc_scaleIntegrand B H hvn1_pos hfin)]
      have hfin_icc : volume (Set.Icc (v (n + 1)) (v n)) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hpt_var : ∀ E ∈ Set.Icc (v (n + 1)) (v n),
          ‖fn * ((1 : ℝ) / E) - normShavedYArea B H E ξ ζ / E‖ ≤ Var / (v (n + 1)) := by
        intro E ⟨hE_lo, hE_hi⟩
        have hE_pos : 0 < E := lt_of_lt_of_le hvn1_pos hE_lo
        rw [Real.norm_eq_abs, mul_one_div, ← sub_div, abs_div, abs_of_pos hE_pos]
        have hf_var : |fn - normShavedYArea B H E ξ ζ| ≤ Var := by
          calc |normShavedYArea B H (v n) ξ ζ - normShavedYArea B H E ξ ζ|
              ≤ (incShavedYArea B H (v n) ξ ζ - incShavedYArea B H E ξ ζ) +
                  (decShavedYArea B H E ξ ζ - decShavedYArea B H (v n) ξ ζ) :=
                abs_normShavedYArea_sub_le hE_pos hE_hi ξ ζ hfin
            _ ≤ Var := by
                dsimp [Var]
                have h1 := incShavedYArea_mono (B := B) hvn1_pos hE_lo ξ ζ hfin
                have h2 := decShavedYArea_anti (B := B) hE_lo ξ ζ hfin
                linarith only [h1, h2]
        exact div_le_div₀ (le_trans (abs_nonneg _) hf_var) hf_var hvn1_pos hE_lo
      have hint_le :
          ‖∫ E in Set.Icc (v (n + 1)) (v n),
              (fn * ((1 : ℝ) / E) - normShavedYArea B H E ξ ζ / E)‖ ≤
            ∫ _E in Set.Icc (v (n + 1)) (v n), (Var / v (n + 1)) :=
        (MeasureTheory.norm_integral_le_integral_norm _).trans
          (MeasureTheory.setIntegral_mono_on
            (((integrableOn_Icc_inv hvn1_pos).const_mul fn).sub
              (integrableOn_Icc_scaleIntegrand B H hvn1_pos hfin)).norm
            (integrableOn_const_of_ne_top hfin_icc (Var / v (n + 1)))
            measurableSet_Icc hpt_var)
      rw [Real.norm_eq_abs] at hint_le
      refine hint_le.trans ?_
      rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le hvn_le]
      have hVar_nn : 0 ≤ Var := by
        dsimp [Var]
        have h1 := incShavedYArea_mono (B := B) hvn1_pos hvn_le ξ ζ hfin
        have h2 := decShavedYArea_anti (B := B) hvn_le ξ ζ hfin
        linarith only [h1, h2]
      have hratio : (v n - v (n + 1)) * (Var / v (n + 1)) = Var / (n : ℝ) := by
        dsimp [v]; push_cast; field_simp [hS.ne', hC.ne', hn_pos.ne', hn1_pos.ne']; ring
      rw [hratio]
      calc Var / (n : ℝ) ≤ Var / 1 :=
            div_le_div_of_nonneg_left hVar_nn zero_lt_one (by exact_mod_cast hn1)
        _ = Var := div_one _
  -- Reindex variation sum in increasing order `w j = v (N₁ + 2 - j)` to telescope
  have hvar_sum_le :
      (∑ n ∈ Finset.Icc 1 N₁,
        ((incShavedYArea B H (v n) ξ ζ - incShavedYArea B H (v (n + 1)) ξ ζ) +
         (decShavedYArea B H (v (n + 1)) ξ ζ - decShavedYArea B H (v n) ξ ζ))) ≤
      2 * omegaZeroArea H ξ ζ := by
    let w (j : ℕ) : ℝ := v (N₁ + 2 - j)
    have hbij :
        (∑ n ∈ Finset.Icc 1 N₁,
          ((incShavedYArea B H (v n) ξ ζ - incShavedYArea B H (v (n + 1)) ξ ζ) +
           (decShavedYArea B H (v (n + 1)) ξ ζ - decShavedYArea B H (v n) ξ ζ))) =
        ∑ j ∈ Finset.Icc 1 N₁,
          ((incShavedYArea B H (w (j + 1)) ξ ζ - incShavedYArea B H (w j) ξ ζ) +
           (decShavedYArea B H (w j) ξ ζ - decShavedYArea B H (w (j + 1)) ξ ζ)) := by
      refine Finset.sum_bij (fun n _ => N₁ + 1 - n) ?_ ?_ ?_ ?_
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro a ha b hb heq
        obtain ⟨_, ha2⟩ := Finset.mem_Icc.mp ha
        obtain ⟨_, hb2⟩ := Finset.mem_Icc.mp hb
        omega
      · intro j hj
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
        exact ⟨N₁ + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        have heq1 : N₁ + 2 - (N₁ + 1 - n) = n + 1 := by omega
        have heq2 : N₁ + 2 - (N₁ + 1 - n + 1) = n := by omega
        dsimp [w]; rw [heq1, heq2]
    rw [hbij]
    refine sum_Icc_variation_le hfin hN₁ ?_ ?_
    · dsimp [w]; exact div_pos hS (mul_pos hC (by exact_mod_cast (by omega : 1 ≤ N₁ + 2 - 1)))
    · intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      dsimp [w, v]
      have hp : 1 ≤ N₁ + 2 - (j + 1) := by omega
      exact div_le_div_of_nonneg_left hS.le (mul_pos hC (by exact_mod_cast hp))
        (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : N₁ + 2 - (j + 1) ≤ N₁ + 2 - j)) hC.le)
  calc |(∑ n ∈ Finset.Icc 1 N₁,
          ((1 / (n : ℝ)) * normShavedYArea B H (v n) ξ ζ -
            ∫ E in (v (n + 1))..(v n), normShavedYArea B H E ξ ζ / E))|
      ≤ ∑ n ∈ Finset.Icc 1 N₁,
          |(1 / (n : ℝ)) * normShavedYArea B H (v n) ξ ζ -
            ∫ E in (v (n + 1))..(v n), normShavedYArea B H E ξ ζ / E| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N₁,
          ((1 / ((n : ℝ) ^ 2)) * omegaZeroArea H ξ ζ +
            ((incShavedYArea B H (v n) ξ ζ - incShavedYArea B H (v (n + 1)) ξ ζ) +
             (decShavedYArea B H (v (n + 1)) ξ ζ - decShavedYArea B H (v n) ξ ζ))) :=
        Finset.sum_le_sum hterm
    _ = (∑ n ∈ Finset.Icc 1 N₁, (1 : ℝ) / ((n : ℝ) ^ 2)) * omegaZeroArea H ξ ζ +
          ∑ n ∈ Finset.Icc 1 N₁,
            ((incShavedYArea B H (v n) ξ ζ - incShavedYArea B H (v (n + 1)) ξ ζ) +
             (decShavedYArea B H (v (n + 1)) ξ ζ - decShavedYArea B H (v n) ξ ζ)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ ≤ 2 * omegaZeroArea H ξ ζ + 2 * omegaZeroArea H ξ ζ :=
        add_le_add
          (mul_le_mul_of_nonneg_right (sum_inv_sq_Icc_le_two N₁) (omegaZeroArea_nonneg H ξ ζ))
          hvar_sum_le
    _ = 4 * omegaZeroArea H ξ ζ := by ring

/-- **Pointwise 1D `E`-Log-Grid Recombination Theorem**:
At any `(ξ, ζ)` with `0 < ‖ζ‖_∞` and any `(k, g, d)` (`1 ≤ k, g, d`), with `d' = dyPrime k g`,
`M₀ = hypM0 k g`, `q_d = d / gcd(M₀, d)`, and any cap `N_cap` satisfying
`|sQuadReal ζ ξ| < M₀ * (q_d * (N_cap + 1))²`, the combined Continuous Branch 1 (`E = d' q_d n'`)
and Continuous Branch 2 (`E = |s| / (k q_d n')`) sums match `yScaleIntegral B ξ ζ` up to
`(13 + 2 * log(lcm(lcm(k, g), d))) * (if 1 ≤ |sQuadReal ζ ξ| then omegaZeroArea ⌊B⌋₊ ξ ζ else 0)`. -/
theorem abs_contHypBranches_sub_yScaleIntegral_le (B : ℝ)
    {ξ ζ : ℝ × ℝ} (hZ_pos : 0 < realNorm2 ζ)
    {k g d N_cap : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) (hd : 1 ≤ d)
    (hcap : |sQuadReal ζ ξ| <
      ((hypM0 k g * ((d / Nat.gcd (hypM0 k g) d) * (N_cap + 1)) ^ 2 : ℕ) : ℝ)) :
    let H := (Nat.floor B : ℝ)
    let d' := dyPrime k g
    let M₀ := hypM0 k g
    let q_d := d / Nat.gcd M₀ d
    let S := |sQuadReal ζ ξ|
    let L := Nat.lcm (Nat.lcm k g) d
    |(∑ n' ∈ Finset.Icc 1 N_cap,
        if ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ S then
          (1 / (n' : ℝ)) * normShavedYArea B H (((d' * q_d * n' : ℕ) : ℝ)) ξ ζ
        else 0) +
      (∑ n' ∈ Finset.Icc 1 N_cap,
        if ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S then
          (1 / (n' : ℝ)) * normShavedYArea B H (S / (((k * q_d * n' : ℕ) : ℝ))) ξ ζ
        else 0) -
      yScaleIntegral B ξ ζ| ≤
      (13 + 2 * Real.log (L : ℝ)) *
        (if 1 ≤ S then omegaZeroArea H ξ ζ else 0) := by
  intro H d' M₀ q_d S L
  have hd'_pos : 1 ≤ d' := dyPrime_pos hk hg
  have hM₀_pos : 1 ≤ M₀ := hypM0_pos hk hg
  have hgcd_pos : 1 ≤ Nat.gcd M₀ d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₀ d) hM₀_pos
  have hqd_pos : 1 ≤ q_d := Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_right M₀ d)) hgcd_pos
  -- Show `M₀ * q_d = L = lcm(lcm(k, g), d)` and `q_d ≤ L`
  have hM₀_eq_lcm : M₀ = Nat.lcm k g := by
    have hgk : Nat.gcd g k * M₀ = g * k := by
      dsimp [M₀, hypM0, dyPrime]
      rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left g k)]
    have hlcm : Nat.gcd g k * Nat.lcm g k = g * k := Nat.gcd_mul_lcm g k
    have hgcd_gk : 1 ≤ Nat.gcd g k := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left g k) hg
    rw [Nat.lcm_comm k g]
    exact Nat.eq_of_mul_eq_mul_left hgcd_gk (hgk.trans hlcm.symm)
  have hMqd_eq_L : M₀ * q_d = L := by
    have hmd : Nat.gcd M₀ d * (M₀ * q_d) = M₀ * d := by
      dsimp [q_d]
      calc Nat.gcd M₀ d * (M₀ * (d / Nat.gcd M₀ d))
          = M₀ * (Nat.gcd M₀ d * (d / Nat.gcd M₀ d)) := by ring
        _ = M₀ * d := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right M₀ d)]
    have hlcm : Nat.gcd M₀ d * Nat.lcm M₀ d = M₀ * d := Nat.gcd_mul_lcm M₀ d
    have heq : M₀ * q_d = Nat.lcm M₀ d :=
      Nat.eq_of_mul_eq_mul_left hgcd_pos (hmd.trans hlcm.symm)
    rw [heq, hM₀_eq_lcm]
  have hL_pos : 1 ≤ L := by rw [← hMqd_eq_L]; exact Nat.mul_pos hM₀_pos hqd_pos
  have hqd_le_L : q_d ≤ L := by
    rw [← hMqd_eq_L]; exact Nat.le_mul_of_pos_left q_d hM₀_pos
  let A : ℝ := ((d' * q_d : ℕ) : ℝ)
  let C : ℝ := ((k * q_d : ℕ) : ℝ)
  have hA_ge1 : (1 : ℝ) ≤ A := by
    dsimp [A]; exact Nat.one_le_cast.mpr (Nat.mul_pos hd'_pos hqd_pos)
  have hC_ge1 : (1 : ℝ) ≤ C := by
    dsimp [C]; exact Nat.one_le_cast.mpr (Nat.mul_pos hk hqd_pos)
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one hC_ge1
  have hAC_eq : A * C = ((M₀ * q_d ^ 2 : ℕ) : ℝ) := by
    dsimp [A, C, M₀, hypM0]; push_cast; ring
  have hAC_le_L2 : A * C ≤ ((L : ℝ) ^ 2) := by
    rw [hAC_eq]
    have hnat : M₀ * q_d ^ 2 ≤ L ^ 2 := by
      calc M₀ * q_d ^ 2 = (M₀ * q_d) * q_d := by ring
        _ = L * q_d := by rw [hMqd_eq_L]
        _ ≤ L * L := Nat.mul_le_mul_left L hqd_le_L
        _ = L ^ 2 := (sq L).symm
    exact_mod_cast hnat
  have hlogAC_le : Real.log (A * C) ≤ 2 * Real.log (L : ℝ) := by
    have hL_r : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
    calc Real.log (A * C) ≤ Real.log ((L : ℝ) ^ 2) :=
          Real.log_le_log (mul_pos hA_pos hC_pos) hAC_le_L2
      _ = 2 * Real.log (L : ℝ) := by rw [Real.log_pow]; norm_num
  by_cases hs1 : 1 ≤ S
  · simp only [hs1, ↓reduceIte]
    have hS_pos : 0 < S := lt_of_lt_of_le zero_lt_one hs1
    have hs_ne : sQuadReal ζ ξ ≠ 0 := fun h0 => by
      have : S = 0 := by dsimp [S]; rw [h0, abs_zero]
      linarith
    have hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤ :=
      volume_omegaZeroSet_ne_top H hZ_pos hs_ne
    -- Rewrite `yScaleIntegral B ξ ζ` as `∫ E in 1..S, normShavedYArea B H E ξ ζ / E`
    have hyScale_eq :
        yScaleIntegral B ξ ζ = ∫ E in (1 : ℝ)..S, normShavedYArea B H E ξ ζ / E := by
      unfold yScaleIntegral
      change (∫ E in Set.Icc (1 : ℝ) S, contShavedYArea B H E ξ ζ / E ^ 2) = _
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hs1]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun E hE => ?_
      have hE_pos : 0 < E := lt_trans zero_lt_one hE.1
      unfold normShavedYArea
      simp only [hE_pos, ↓reduceIte, div_div, sq]
    let Mq2 : ℕ := M₀ * q_d ^ 2
    have hMq2_pos : 1 ≤ Mq2 := Nat.mul_pos hM₀_pos (Nat.pow_pos hqd_pos)
    let N₁ : ℕ := Nat.sqrt (Nat.floor S / Mq2)
    have hN₁_le_cap : N₁ ≤ N_cap := by
      by_contra hgt
      have hle1 : N_cap + 1 ≤ N₁ := by omega
      have hsq : (N_cap + 1) * (N_cap + 1) ≤ Nat.floor S / Mq2 :=
        (Nat.mul_le_mul hle1 hle1).trans (Nat.sqrt_le _)
      have hmul : (N_cap + 1) * (N_cap + 1) * Mq2 ≤ Nat.floor S :=
        (Nat.le_div_iff_mul_le hMq2_pos).mp hsq
      have hnat_eq : (N_cap + 1) * (N_cap + 1) * Mq2 = M₀ * (q_d * (N_cap + 1)) ^ 2 := by
        dsimp [Mq2]; ring
      rw [hnat_eq] at hmul
      have hr : ((M₀ * (q_d * (N_cap + 1)) ^ 2 : ℕ) : ℝ) ≤ S :=
        (by exact_mod_cast hmul : ((M₀ * (q_d * (N_cap + 1)) ^ 2 : ℕ) : ℝ) ≤ (Nat.floor S : ℝ)).trans
          (Nat.floor_le hS_pos.le)
      exact not_lt_of_ge hr hcap
    -- Characterize Branch 1 filter `M₀ * (q_d * n')^2 ≤ S ↔ n' ≤ N₁`
    have hbr1_iff : ∀ n' : ℕ,
        ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ S ↔ n' ≤ N₁ := by
      intro n'
      have hnat : M₀ * (q_d * n') ^ 2 = n' * n' * Mq2 := by dsimp [Mq2]; ring
      rw [← Nat.le_floor_iff hS_pos.le, hnat, ← Nat.le_div_iff_mul_le hMq2_pos, ← Nat.le_sqrt]
    have hsum1_eq :
        (∑ n' ∈ Finset.Icc 1 N_cap,
          if ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ S then
            (1 / (n' : ℝ)) * normShavedYArea B H (((d' * q_d * n' : ℕ) : ℝ)) ξ ζ
          else 0) =
        ∑ n' ∈ Finset.Icc 1 N₁,
          (1 / (n' : ℝ)) * normShavedYArea B H (A * (n' : ℝ)) ξ ζ := by
      rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 N_cap).filter
          (fun n' => ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ S) = Finset.Icc 1 N₁ := by
        ext n'
        simp only [Finset.mem_filter, Finset.mem_Icc, hbr1_iff]
        omega
      rw [hfilt]
      refine Finset.sum_congr rfl fun n' _ => ?_
      have : (((d' * q_d * n' : ℕ) : ℝ)) = A * (n' : ℝ) := by dsimp [A]; push_cast; ring
      rw [this]
    -- Compare Branch 2 filter with `Finset.Icc 1 N₁`: agrees everywhere except possibly `n' = N₁`
    have hbr2_gt : ∀ n' : ℕ, N₁ < n' →
        ¬ (((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S) := by
      intro n' hgt hle
      have h1 : M₀ * (q_d * n') ^ 2 ≤ M₀ * (q_d * n') * (q_d * n' + 1) := by
        have : M₀ * (q_d * n') ^ 2 = M₀ * (q_d * n') * (q_d * n') := by ring
        rw [this]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
      have h2 : ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ S :=
        (by exact_mod_cast h1 : ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ _).trans hle
      have := (hbr1_iff n').mp h2
      omega
    have hbr2_lt : ∀ n' : ℕ, 1 ≤ n' → n' < N₁ →
        ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S := by
      intro n' _ hlt
      have hle_succ : n' + 1 ≤ N₁ := hlt
      have h1 : M₀ * (q_d * n') * (q_d * n' + 1) ≤ M₀ * (q_d * (n' + 1)) ^ 2 := by
        have hq1 : q_d * n' + 1 ≤ q_d * (n' + 1) := by
          calc q_d * n' + 1 ≤ q_d * n' + q_d := Nat.add_le_add_left hqd_pos _
            _ = q_d * (n' + 1) := by ring
        calc M₀ * (q_d * n') * (q_d * n' + 1)
            ≤ M₀ * (q_d * (n' + 1)) * (q_d * (n' + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left M₀ (Nat.mul_le_mul_left q_d (Nat.le_succ n'))) hq1
          _ = M₀ * (q_d * (n' + 1)) ^ 2 := by ring
      exact (by exact_mod_cast h1 : ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ _).trans
        ((hbr1_iff (n' + 1)).mpr hle_succ)
    rcases Nat.eq_zero_or_pos N₁ with hN1_0 | hN1_pos
    · -- `N₁ = 0`: both sums vanish and `S < A * C ≤ L^2`
      have hS_lt_AC : S < A * C := by
        have h0 : Nat.sqrt (Nat.floor S / Mq2) = 0 := hN1_0
        have hdiv0 : Nat.floor S / Mq2 = 0 := by
          by_contra hne
          have : 1 ≤ Nat.sqrt (Nat.floor S / Mq2) := Nat.sqrt_pos.mpr (Nat.pos_of_ne_zero hne)
          omega
        have hfl_lt : Nat.floor S < Mq2 := (Nat.div_eq_zero_iff_lt hMq2_pos).mp hdiv0
        have hfl_le : Nat.floor S + 1 ≤ Mq2 := hfl_lt
        rw [hAC_eq]
        exact (Nat.lt_floor_add_one S).trans_le (by exact_mod_cast hfl_le)
      have hsum1_0 :
          (∑ n' ∈ Finset.Icc 1 N_cap,
            if ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ S then
              (1 / (n' : ℝ)) * normShavedYArea B H (((d' * q_d * n' : ℕ) : ℝ)) ξ ζ
            else 0) = 0 := by
        rw [hsum1_eq, hN1_0]; simp
      have hsum2_0 :
          (∑ n' ∈ Finset.Icc 1 N_cap,
            if ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S then
              (1 / (n' : ℝ)) * normShavedYArea B H (S / (((k * q_d * n' : ℕ) : ℝ))) ξ ζ
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun n' hn' => ?_
        have hn1 : N₁ < n' := by rw [hN1_0]; exact (Finset.mem_Icc.mp hn').1
        have hneg := hbr2_gt n' hn1
        simp only [hneg, ↓reduceIte]
      rw [hsum1_0, hsum2_0, add_zero, zero_sub, abs_neg, hyScale_eq]
      have hlogS : |Real.log (S / 1)| ≤ 2 * Real.log (L : ℝ) := by
        rw [div_one, abs_of_nonneg (Real.log_nonneg hs1)]
        exact (Real.log_le_log hS_pos hS_lt_AC.le).trans hlogAC_le
      calc |(∫ E in (1 : ℝ)..S, normShavedYArea B H E ξ ζ / E)|
          ≤ omegaZeroArea H ξ ζ * |Real.log (S / 1)| :=
            abs_intervalIntegral_scaleIntegrand_le B H hfin zero_lt_one hS_pos
        _ ≤ omegaZeroArea H ξ ζ * (2 * Real.log (L : ℝ)) :=
            mul_le_mul_of_nonneg_left hlogS (omegaZeroArea_nonneg H ξ ζ)
        _ ≤ (13 + 2 * Real.log (L : ℝ)) * omegaZeroArea H ξ ζ := by
            have hΩ := omegaZeroArea_nonneg H ξ ζ
            nlinarith only [hΩ]
    · -- `1 ≤ N₁`: combine Branch 1, Branch 2, and the 5-interval `1 → A → E_right → E_left → S/C → S` identity
      have hsum2_diff :
          |(∑ n' ∈ Finset.Icc 1 N_cap,
              if ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S then
                (1 / (n' : ℝ)) * normShavedYArea B H (S / (((k * q_d * n' : ℕ) : ℝ))) ξ ζ
              else 0) -
            (∑ n' ∈ Finset.Icc 1 N₁,
              (1 / (n' : ℝ)) * normShavedYArea B H (S / (C * (n' : ℝ))) ξ ζ)| ≤
            omegaZeroArea H ξ ζ := by
        have hcap_trim :
            (∑ n' ∈ Finset.Icc 1 N_cap,
              if ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S then
                (1 / (n' : ℝ)) * normShavedYArea B H (S / (((k * q_d * n' : ℕ) : ℝ))) ξ ζ
              else 0) =
            ∑ n' ∈ Finset.Icc 1 N₁,
              if ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S then
                (1 / (n' : ℝ)) * normShavedYArea B H (S / (C * (n' : ℝ))) ξ ζ
              else 0 := by
          symm
          refine (Finset.sum_subset
            (fun n' hn' => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn').1,
              (Finset.mem_Icc.mp hn').2.trans hN₁_le_cap⟩)
            (fun n' hn' hnot => ?_)).trans ?_
          · have hgt : N₁ < n' := by
              have := (Finset.mem_Icc.mp hn').1
              by_contra hle; exact hnot (Finset.mem_Icc.mpr ⟨this, by omega⟩)
            have hneg := hbr2_gt n' hgt
            simp only [hneg, ↓reduceIte]
          · refine Finset.sum_congr rfl fun n' _ => ?_
            have : (((k * q_d * n' : ℕ) : ℝ)) = C * (n' : ℝ) := by dsimp [C]; push_cast; ring
            rw [this]
        rw [hcap_trim, ← Finset.sum_sub_distrib]
        have hsplit_N1 : Finset.Icc 1 N₁ = insert N₁ (Finset.Icc 1 (N₁ - 1)) := by
          ext n'; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot_N1 : N₁ ∉ Finset.Icc 1 (N₁ - 1) := by simp; omega
        rw [hsplit_N1, Finset.sum_insert hnot_N1]
        have hrest0 :
            (∑ x ∈ Finset.Icc 1 (N₁ - 1),
              ((if ((M₀ * (q_d * x) * (q_d * x + 1) : ℕ) : ℝ) ≤ S then
                  (1 / (x : ℝ)) * normShavedYArea B H (S / (C * (x : ℝ))) ξ ζ
                else 0) -
                (1 / (x : ℝ)) * normShavedYArea B H (S / (C * (x : ℝ))) ξ ζ)) = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
          have hcond := hbr2_lt x hx1 (by omega)
          simp only [hcond, ↓reduceIte, sub_self]
        rw [hrest0, add_zero]
        split_ifs with hN1_cond
        · rw [sub_self, abs_zero]; exact omegaZeroArea_nonneg H ξ ζ
        · rw [zero_sub, abs_neg, abs_of_nonneg
            (mul_nonneg (by positivity) (normShavedYArea_nonneg B H _ ξ ζ))]
          have h1div : (1 : ℝ) / (N₁ : ℝ) ≤ 1 :=
            div_le_one_of_le₀ (Nat.one_le_cast.mpr hN1_pos) (Nat.cast_nonneg _)
          calc (1 / (N₁ : ℝ)) * normShavedYArea B H (S / (C * (N₁ : ℝ))) ξ ζ
              ≤ 1 * omegaZeroArea H ξ ζ :=
                mul_le_mul h1div (normShavedYArea_le_omegaZeroArea B H _ ξ ζ hfin)
                  (normShavedYArea_nonneg B H _ ξ ζ) zero_le_one
            _ = omegaZeroArea H ξ ζ := one_mul _
      let E_right : ℝ := A * ((N₁ + 1 : ℕ) : ℝ)
      let E_left : ℝ := S / (C * ((N₁ + 1 : ℕ) : ℝ))
      have hEr_pos : 0 < E_right := mul_pos hA_pos (by positivity)
      have hEl_pos : 0 < E_left := div_pos hS_pos (mul_pos hC_pos (by positivity))
      have hSC_pos : 0 < S / C := div_pos hS_pos hC_pos
      -- 5-way adjacent `intervalIntegral` decomposition of `∫_{1..S}`
      have h5way :
          (∫ E in (1 : ℝ)..S, normShavedYArea B H E ξ ζ / E) =
            (∫ E in (1 : ℝ)..A, normShavedYArea B H E ξ ζ / E) +
            (∫ E in A..E_right, normShavedYArea B H E ξ ζ / E) +
            (∫ E in E_right..E_left, normShavedYArea B H E ξ ζ / E) +
            (∫ E in E_left..(S / C), normShavedYArea B H E ξ ζ / E) +
            (∫ E in (S / C)..S, normShavedYArea B H E ξ ζ / E) := by
        have hi := fun {u v : ℝ} (hu : 0 < u) (hv : 0 < v) =>
          intervalIntegrable_scaleIntegrand B H hfin hu hv
        symm
        rw [intervalIntegral.integral_add_adjacent_intervals (hi zero_lt_one hA_pos) (hi hA_pos hEr_pos),
            intervalIntegral.integral_add_adjacent_intervals (hi zero_lt_one hEr_pos) (hi hEr_pos hEl_pos),
            intervalIntegral.integral_add_adjacent_intervals (hi zero_lt_one hEl_pos) (hi hEl_pos hSC_pos),
            intervalIntegral.integral_add_adjacent_intervals (hi zero_lt_one hSC_pos) (hi hSC_pos hS_pos)]
      -- Ratio bound `1 < E_right / E_left ≤ 4`, so `|log(E_left / E_right)| ≤ 4`
      have hlog_mid : |Real.log (E_left / E_right)| ≤ 4 := by
        have hrat_eq : E_right / E_left = (A * C * (((N₁ + 1 : ℕ) : ℝ) ^ 2)) / S := by
          dsimp [E_right, E_left]
          field_simp [hS_pos.ne', hC_pos.ne']
        have hS_lt_top : S < A * C * (((N₁ + 1 : ℕ) : ℝ) ^ 2) := by
          have hgt_sq : Nat.floor S / Mq2 < (N₁ + 1) * (N₁ + 1) := Nat.lt_succ_sqrt _
          have hgt_mul : Nat.floor S < (N₁ + 1) * (N₁ + 1) * Mq2 := by
            by_contra hle
            exact not_le_of_gt hgt_sq ((Nat.le_div_iff_mul_le hMq2_pos).mpr (by omega))
          have hle1 : Nat.floor S + 1 ≤ Mq2 * (N₁ + 1) ^ 2 := by
            have : (N₁ + 1) * (N₁ + 1) * Mq2 = Mq2 * (N₁ + 1) ^ 2 := by ring
            omega
          have hr : S < ((Mq2 * (N₁ + 1) ^ 2 : ℕ) : ℝ) :=
            (Nat.lt_floor_add_one S).trans_le (by exact_mod_cast hle1)
          rw [hAC_eq]
          convert hr using 1; dsimp [Mq2]; push_cast; ring
        have hS_ge_bot : A * C * ((N₁ : ℝ) ^ 2) ≤ S := by
          have h1 := (hbr1_iff N₁).mpr le_rfl
          rw [hAC_eq]
          convert h1 using 1; push_cast; ring
        have hrat_gt1 : 1 ≤ E_right / E_left := by
          rw [hrat_eq, one_le_div hS_pos]; exact hS_lt_top.le
        have hrat_le4 : E_right / E_left ≤ 4 := by
          rw [hrat_eq, div_le_iff₀ hS_pos]
          have h2N : ((N₁ + 1 : ℕ) : ℝ) ≤ 2 * (N₁ : ℝ) := by
            push_cast; have : (1 : ℝ) ≤ (N₁ : ℝ) := Nat.one_le_cast.mpr hN1_pos; linarith
          calc A * C * (((N₁ + 1 : ℕ) : ℝ) ^ 2)
              ≤ A * C * ((2 * (N₁ : ℝ)) ^ 2) :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2N 2)
                  (mul_nonneg hA_pos.le hC_pos.le)
            _ = 4 * (A * C * ((N₁ : ℝ) ^ 2)) := by ring
            _ ≤ 4 * S := mul_le_mul_of_nonneg_left hS_ge_bot (by norm_num)
        have hlog_neg : Real.log (E_left / E_right) = -Real.log (E_right / E_left) := by
          rw [Real.log_div hEl_pos.ne' hEr_pos.ne', Real.log_div hEr_pos.ne' hEl_pos.ne']; ring
        rw [hlog_neg, abs_neg, abs_of_nonneg (Real.log_nonneg hrat_gt1)]
        have hlog4 : Real.log 4 ≤ 4 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
          linarith
        exact (Real.log_le_log (div_pos hEr_pos hEl_pos) hrat_le4).trans hlog4
      have hrem1 :
          |(∫ E in (1 : ℝ)..A, normShavedYArea B H E ξ ζ / E)| ≤
            omegaZeroArea H ξ ζ * Real.log A := by
        refine (abs_intervalIntegral_scaleIntegrand_le B H hfin zero_lt_one hA_pos).trans ?_
        rw [div_one, abs_of_nonneg (Real.log_nonneg hA_ge1)]
      have hrem2 :
          |(∫ E in E_right..E_left, normShavedYArea B H E ξ ζ / E)| ≤
            4 * omegaZeroArea H ξ ζ := by
        calc |(∫ E in E_right..E_left, normShavedYArea B H E ξ ζ / E)|
            ≤ omegaZeroArea H ξ ζ * |Real.log (E_left / E_right)| :=
              abs_intervalIntegral_scaleIntegrand_le B H hfin hEr_pos hEl_pos
          _ ≤ omegaZeroArea H ξ ζ * 4 :=
              mul_le_mul_of_nonneg_left hlog_mid (omegaZeroArea_nonneg H ξ ζ)
          _ = 4 * omegaZeroArea H ξ ζ := by ring
      have hrem3 :
          |(∫ E in (S / C)..S, normShavedYArea B H E ξ ζ / E)| ≤
            omegaZeroArea H ξ ζ * Real.log C := by
        refine (abs_intervalIntegral_scaleIntegrand_le B H hfin hSC_pos hS_pos).trans ?_
        have hrat : S / (S / C) = C := by field_simp [hS_pos.ne', hC_pos.ne']
        rw [hrat, abs_of_nonneg (Real.log_nonneg hC_ge1)]
      have hbr1_err := abs_branch1_sum_sub_intervalIntegral_le (B := B) (H := H)
        hA_pos hfin hN1_pos
      have hbr2_err := abs_branch2_sum_sub_intervalIntegral_le (B := B) (H := H)
        hC_pos hS_pos hfin hN1_pos
      rw [hsum1_eq, hyScale_eq, h5way]
      set S1 := ∑ n' ∈ Finset.Icc 1 N₁, (1 / (n' : ℝ)) * normShavedYArea B H (A * (n' : ℝ)) ξ ζ
      set S2_raw := ∑ n' ∈ Finset.Icc 1 N_cap,
        if ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S then
          (1 / (n' : ℝ)) * normShavedYArea B H (S / (((k * q_d * n' : ℕ) : ℝ))) ξ ζ
        else 0
      set S2 := ∑ n' ∈ Finset.Icc 1 N₁, (1 / (n' : ℝ)) * normShavedYArea B H (S / (C * (n' : ℝ))) ξ ζ
      set I1 := ∫ E in (1 : ℝ)..A, normShavedYArea B H E ξ ζ / E
      set IB1 := ∫ E in A..E_right, normShavedYArea B H E ξ ζ / E
      set Imid := ∫ E in E_right..E_left, normShavedYArea B H E ξ ζ / E
      set IB2 := ∫ E in E_left..(S / C), normShavedYArea B H E ξ ζ / E
      set I3 := ∫ E in (S / C)..S, normShavedYArea B H E ξ ζ / E
      have hsplit_tot :
          S1 + S2_raw - (I1 + IB1 + Imid + IB2 + I3) =
            (S1 - IB1) + (S2_raw - S2) + (S2 - IB2) - I1 - Imid - I3 := by ring
      rw [hsplit_tot]
      have htri :
          |(S1 - IB1) + (S2_raw - S2) + (S2 - IB2) - I1 - Imid - I3| ≤
            |S1 - IB1| + |S2_raw - S2| + |S2 - IB2| + |I1| + |Imid| + |I3| := by
        have t1 := abs_sub (((S1 - IB1) + (S2_raw - S2) + (S2 - IB2) - I1 - Imid)) I3
        have t2 := abs_sub (((S1 - IB1) + (S2_raw - S2) + (S2 - IB2) - I1)) Imid
        have t3 := abs_sub (((S1 - IB1) + (S2_raw - S2) + (S2 - IB2))) I1
        have t4 := abs_add_le ((S1 - IB1) + (S2_raw - S2)) (S2 - IB2)
        have t5 := abs_add_le (S1 - IB1) (S2_raw - S2)
        linarith
      have hlog_add : Real.log A + Real.log C = Real.log (A * C) :=
        (Real.log_mul hA_pos.ne' hC_pos.ne').symm
      have hΩ := omegaZeroArea_nonneg H ξ ζ
      calc |(S1 - IB1) + (S2_raw - S2) + (S2 - IB2) - I1 - Imid - I3|
          ≤ |S1 - IB1| + |S2_raw - S2| + |S2 - IB2| + |I1| + |Imid| + |I3| := htri
        _ ≤ 4 * omegaZeroArea H ξ ζ + omegaZeroArea H ξ ζ + 4 * omegaZeroArea H ξ ζ +
              omegaZeroArea H ξ ζ * Real.log A + 4 * omegaZeroArea H ξ ζ +
              omegaZeroArea H ξ ζ * Real.log C := by
            linarith only [hbr1_err, hsum2_diff, hbr2_err, hrem1, hrem2, hrem3]
        _ = (13 + Real.log (A * C)) * omegaZeroArea H ξ ζ := by
            rw [← hlog_add]; ring
        _ ≤ (13 + 2 * Real.log (L : ℝ)) * omegaZeroArea H ξ ζ :=
            mul_le_mul_of_nonneg_right (by linarith only [hlogAC_le]) hΩ
  · -- `S < 1`: both sums and `yScaleIntegral B ξ ζ` vanish
    simp only [hs1, ↓reduceIte, mul_zero]
    have hS_lt1 : S < 1 := not_le.mp hs1
    have hsum1_0 :
        (∑ n' ∈ Finset.Icc 1 N_cap,
          if ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ S then
            (1 / (n' : ℝ)) * normShavedYArea B H (((d' * q_d * n' : ℕ) : ℝ)) ξ ζ
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun n' hn' => ?_
      have hn1 := (Finset.mem_Icc.mp hn').1
      have hge1 : (1 : ℝ) ≤ ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.mul_pos hM₀_pos (Nat.pow_pos (Nat.mul_pos hqd_pos hn1)))
      have hneg : ¬ (((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ S) := by linarith
      simp only [hneg, ↓reduceIte]
    have hsum2_0 :
        (∑ n' ∈ Finset.Icc 1 N_cap,
          if ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S then
            (1 / (n' : ℝ)) * normShavedYArea B H (S / (((k * q_d * n' : ℕ) : ℝ))) ξ ζ
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun n' hn' => ?_
      have hn1 := (Finset.mem_Icc.mp hn').1
      have hge1 : (1 : ℝ) ≤ ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr
          (Nat.mul_pos (Nat.mul_pos hM₀_pos (Nat.mul_pos hqd_pos hn1)) (Nat.succ_pos _))
      have hneg : ¬ (((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ S) := by linarith
      simp only [hneg, ↓reduceIte]
    have hy0 : yScaleIntegral B ξ ζ = 0 := by
      unfold yScaleIntegral
      change (∫ E in Set.Icc (1 : ℝ) S, _) = 0
      rw [Set.Icc_eq_empty_of_lt hS_lt1, MeasureTheory.setIntegral_empty]
    rw [hsum1_0, hsum2_0, hy0]; norm_num


/-! ## Section 3: `(k, g, d)` 3-State Sieve Factorization & Convergence to `eulerProductAdic` -/

/-- Joint measurability of `(ξ, ζ) ↦ yScaleIntegral B ξ ζ`. -/
lemma measurable_yScaleIntegral (B : ℝ) :
    Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => yScaleIntegral B p.1 p.2 := by
  let H := (Nat.floor B : ℝ)
  let D_joint : Set (ℝ × ((ℝ × ℝ) × (ℝ × ℝ))) :=
    { q | 1 ≤ q.1 ∧ q.1 ≤ |sQuadReal q.2.2 q.2.1| }
  have hD_meas : MeasurableSet D_joint := by
    have hc_E : Continuous fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => q.1 := continuous_fst
    have hc_s : Continuous fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => |sQuadReal q.2.2 q.2.1| := by
      unfold sQuadReal
      have hx1 : Continuous fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.1.1 :=
        continuous_fst.comp (continuous_fst.comp continuous_snd)
      have hx2 : Continuous fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.1.2 :=
        continuous_snd.comp (continuous_fst.comp continuous_snd)
      have hz1 : Continuous fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.2.1 :=
        continuous_fst.comp (continuous_snd.comp continuous_snd)
      have hz2 : Continuous fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => q.2.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      exact ((hz2.mul (hx1.pow 2)).sub (hz1.mul (hx2.pow 2))).abs
    exact (isClosed_le continuous_const hc_E).measurableSet.inter
      (isClosed_le hc_E hc_s).measurableSet
  let f : ℝ → ((ℝ × ℝ) × (ℝ × ℝ)) → ℝ := fun E p =>
    (Set.Icc (1 : ℝ) |sQuadReal p.2 p.1|).indicator
      (fun x => contShavedYArea B H x p.1 p.2 / x ^ 2) E
  have hunc_eq :
      Function.uncurry f =
        D_joint.indicator (fun q => normShavedYArea B H q.1 q.2.1 q.2.2 / q.1) := by
    ext ⟨E, p⟩
    by_cases h : (E, p) ∈ D_joint
    · have h1 : E ∈ Set.Icc (1 : ℝ) |sQuadReal p.2 p.1| := h
      have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one h.1
      dsimp [Function.uncurry, f]
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h]
      unfold normShavedYArea
      simp only [hE_pos, ↓reduceIte, div_div, sq]
    · have h1 : E ∉ Set.Icc (1 : ℝ) |sQuadReal p.2 p.1| := h
      dsimp [Function.uncurry, f]
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h]
  have hunc_meas : Measurable (Function.uncurry f) := by
    rw [hunc_eq]
    exact ((measurable_normShavedYArea B H).div measurable_fst).indicator hD_meas
  have hint_meas : Measurable fun p : (ℝ × ℝ) × (ℝ × ℝ) => ∫ E : ℝ, f E p :=
    (hunc_meas.stronglyMeasurable.integral_prod_left).measurable
  have heq : (fun p : (ℝ × ℝ) × (ℝ × ℝ) => yScaleIntegral B p.1 p.2) =
      fun p => ∫ E : ℝ, f E p := by
    ext p; unfold yScaleIntegral; dsimp [f, H]
    exact (MeasureTheory.integral_indicator measurableSet_Icc).symm
  rw [heq]; exact hint_meas

/-- Integrability, non-negativity, and `O(B (log B)³)` upper bound for `shavedConeIntegral B`. -/
lemma integrableOn_shavedXZDomain_yScaleIntegral_and_le {B : ℝ} (hB : Real.exp 32 ≤ B) :
    IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => yScaleIntegral B p.1 p.2)
      (shavedXZDomain B) volume ∧
    0 ≤ shavedConeIntegral B ∧
    shavedConeIntegral B ≤ 4 * (10 : ℝ) ^ 9 * B * ((Real.log B) ^ 3) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL : 32 ≤ Real.log B := by
    rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hB_ge4 : (4 : ℝ) ≤ B :=
    le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
  let H := (Nat.floor B : ℝ)
  have hH_le_B : H ≤ B := Nat.floor_le hB_pos.le
  obtain ⟨hom_int, hom_le⟩ := setIntegral_shavedXZDomain_omegaZeroArea_le hB
  have hpt_nn : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), 0 ≤ yScaleIntegral B p.1 p.2 := fun p => by
    unfold yScaleIntegral
    exact MeasureTheory.setIntegral_nonneg measurableSet_Icc fun E _ =>
      div_nonneg (contShavedYArea_nonneg B H E p.1 p.2) (sq_nonneg E)
  have hpt_le : ∀ p ∈ shavedXZDomain B,
      yScaleIntegral B p.1 p.2 ≤
        (4 * Real.log B) *
          (if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea H p.1 p.2 else 0) := by
    rintro ⟨ξ, ζ⟩ ⟨_, _, _, hξ_hi, hζ_lo, hζ_hi⟩
    by_cases hs1 : 1 ≤ |sQuadReal ζ ξ|
    · simp only [hs1, ↓reduceIte]
      have hZ_pos : 0 < realNorm2 ζ := lt_of_le_of_lt (Nat.cast_nonneg _) hζ_lo
      have hs_ne : sQuadReal ζ ξ ≠ 0 := fun h0 => by rw [h0, abs_zero] at hs1; linarith
      have hfin : volume (omegaZeroSet H ξ ζ) ≠ ⊤ := volume_omegaZeroSet_ne_top H hZ_pos hs_ne
      have hy_eq :
          yScaleIntegral B ξ ζ =
            ∫ E in (1 : ℝ)..|sQuadReal ζ ξ|, normShavedYArea B H E ξ ζ / E := by
        unfold yScaleIntegral
        change (∫ E in Set.Icc (1 : ℝ) |sQuadReal ζ ξ|, contShavedYArea B H E ξ ζ / E ^ 2) = _
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hs1]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun E hE => ?_
        have hE_pos : 0 < E := lt_trans zero_lt_one hE.1
        unfold normShavedYArea; simp only [hE_pos, ↓reduceIte, div_div, sq]
      have hs_le_B4 : |sQuadReal ζ ξ| ≤ B ^ 4 := by
        calc |sQuadReal ζ ξ| ≤ 2 * realNorm2 ζ * ((realNorm2 ξ) ^ 2) := abs_sQuadReal_le ζ ξ
          _ ≤ 2 * B * (B ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hζ_hi.trans hH_le_B) zero_le_two)
                (pow_le_pow_left₀ (realNorm2_nonneg ξ) (hξ_hi.trans hH_le_B) 2)
                (sq_nonneg _) (by positivity)
          _ ≤ B * B * (B ^ 2) := by
              have : 2 * B ≤ B * B := by nlinarith only [hB_ge4]
              exact mul_le_mul_of_nonneg_right this (sq_nonneg B)
          _ = B ^ 4 := by ring
      have hlog_le : |Real.log (|sQuadReal ζ ξ| / 1)| ≤ 4 * Real.log B := by
        rw [div_one, abs_of_nonneg (Real.log_nonneg hs1)]
        calc Real.log |sQuadReal ζ ξ|
            ≤ Real.log (B ^ 4) := Real.log_le_log (lt_of_lt_of_le zero_lt_one hs1) hs_le_B4
          _ = 4 * Real.log B := by rw [Real.log_pow]; norm_num
      have h1 : yScaleIntegral B ξ ζ ≤ |(∫ E in (1 : ℝ)..|sQuadReal ζ ξ|, normShavedYArea B H E ξ ζ / E)| := by
        rw [← hy_eq]; exact le_abs_self _
      calc yScaleIntegral B ξ ζ
          ≤ omegaZeroArea H ξ ζ * |Real.log (|sQuadReal ζ ξ| / 1)| :=
            h1.trans (abs_intervalIntegral_scaleIntegrand_le B H hfin zero_lt_one
              (lt_of_lt_of_le zero_lt_one hs1))
        _ ≤ omegaZeroArea H ξ ζ * (4 * Real.log B) :=
            mul_le_mul_of_nonneg_left hlog_le (omegaZeroArea_nonneg H ξ ζ)
        _ = (4 * Real.log B) * omegaZeroArea H ξ ζ := mul_comm _ _
    · simp only [hs1, ↓reduceIte, mul_zero]
      have hlt : |sQuadReal ζ ξ| < 1 := not_le.mp hs1
      unfold yScaleIntegral
      rw [Set.Icc_eq_empty_of_lt hlt, MeasureTheory.setIntegral_empty]
  have hdom_meas : MeasurableSet (shavedXZDomain B) := by
    rw [← biUnion_contDyadXZBox_eq_shavedXZDomain hB]
    exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_contDyadXZBox _ _ _ _)
  have hInt : IntegrableOn (fun p : (ℝ × ℝ) × (ℝ × ℝ) => yScaleIntegral B p.1 p.2)
      (shavedXZDomain B) volume := by
    refine Integrable.mono' (hom_int.const_mul (4 * Real.log B))
      (measurable_yScaleIntegral B).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hdom_meas] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (hpt_nn p)]
    exact hpt_le p hp
  refine ⟨hInt, MeasureTheory.setIntegral_nonneg hdom_meas (fun p _ => hpt_nn p), ?_⟩
  unfold shavedConeIntegral
  calc (∫ p in shavedXZDomain B, yScaleIntegral B p.1 p.2)
      ≤ ∫ p in shavedXZDomain B,
          (4 * Real.log B) *
            (if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea H p.1 p.2 else 0) :=
        MeasureTheory.setIntegral_mono_on hInt (hom_int.const_mul (4 * Real.log B)) hdom_meas hpt_le
    _ = (4 * Real.log B) *
          (∫ p in shavedXZDomain B,
            (if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea H p.1 p.2 else 0)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (4 * Real.log B) * ((10 : ℝ) ^ 9 * B * ((Real.log B) ^ 2)) :=
        mul_le_mul_of_nonneg_left hom_le (by positivity)
    _ = 4 * (10 : ℝ) ^ 9 * B * ((Real.log B) ^ 3) := by ring

/-- Elementary harmonic bound `∑_{m = 1}^M 1 / m ≤ 1 + Real.log M` for all `M ≥ 1`. -/
private lemma sum_Icc_inv_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    (∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (M : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, M = k + 1 := ⟨M - 1, by omega⟩
  clear hM
  induction k with
  | zero => simp
  | succ j ih =>
    have hsplit : Finset.Icc 1 (j + 1 + 1) = insert (j + 1 + 1) (Finset.Icc 1 (j + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : (j + 1 + 1) ∉ Finset.Icc 1 (j + 1) := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hp1 : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
    have hp2 : (0 : ℝ) < ((j + 1 + 1 : ℕ) : ℝ) := by positivity
    have hlog_step : (1 : ℝ) / ((j + 1 + 1 : ℕ) : ℝ) ≤
        Real.log ((j + 1 + 1 : ℕ) : ℝ) - Real.log ((j + 1 : ℕ) : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hp1 hp2)
      rw [Real.log_div hp1.ne' hp2.ne'] at h1
      have h2 : ((j + 1 : ℕ) : ℝ) / ((j + 1 + 1 : ℕ) : ℝ) - 1 =
          -((1 : ℝ) / ((j + 1 + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp [hp2.ne']; ring
      rw [h2] at h1; linarith
    linarith

/-- Elementary log-to-fourth-root bound `Real.log x ≤ 4 * Real.sqrt (Real.sqrt x)` for `0 < x`. -/
private lemma log_le_four_q4 {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  let q := Real.sqrt (Real.sqrt x)
  have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have h1 : Real.log q ≤ q - 1 := Real.log_le_sub_one_of_pos hq_pos
  have hq4 : q ^ 4 = x := by
    have : q ^ 4 = (q ^ 2) ^ 2 := by ring
    dsimp [q]; rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hx.le]
  have hlog_q : Real.log x = 4 * Real.log q := by
    rw [← hq4, Real.log_pow]; norm_num
  linarith

/-- **Universal Fiberwise `L = lcm(lcm(k, g), d)` Tail Bound**:
For any finite set `T` of positive triples `(k, (g, d))` whose `lcm` exceeds `R` (`1 ≤ R`),
`∑ t ∈ T, (13 + 2 * log L) / (k * g * d * L) ≤ (42 * divisorsPow16Const) / √R`
(independent of `#T`!). -/
private lemma sum_triples_lcm_gt_le {R : ℕ} (hR : 1 ≤ R)
    (T : Finset (ℕ × (ℕ × ℕ)))
    (hT : ∀ t ∈ T, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
      R < Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2) :
    (∑ t ∈ T,
      (13 + 2 * Real.log ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)) /
        ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) *
          ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))) ≤
      (42 * divisorsPow16Const) / Real.sqrt (R : ℝ) := by
  let lcm3 (t : ℕ × (ℕ × ℕ)) : ℕ := Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2
  let M : ℕ := T.sup lcm3 + R
  have hmaps : ∀ t ∈ T, lcm3 t ∈ Finset.Ioc R M := fun t ht =>
    Finset.mem_Ioc.mpr ⟨(hT t ht).2.2.2,
      (Finset.le_sup (f := lcm3) ht).trans (Nat.le_add_right _ R)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib_le : ∀ L ∈ Finset.Ioc R M,
      (∑ t ∈ T.filter (fun t => lcm3 t = L),
        (13 + 2 * Real.log ((lcm3 t : ℕ) : ℝ)) /
          ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) * ((lcm3 t : ℕ) : ℝ))) ≤
      (21 * divisorsPow16Const) / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
    intro L hL_mem
    have hL1 : 1 ≤ L := by have := (Finset.mem_Ioc.mp hL_mem).1; omega
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL1
    -- Every `t` in the `L`-fiber belongs to `L.divisors³` and satisfies `L ≤ k * g * d`
    have hsub_div : T.filter (fun t => lcm3 t = L) ⊆
        L.divisors ×ˢ (L.divisors ×ˢ L.divisors) := by
      intro ⟨k, g, d⟩ ht
      obtain ⟨_, rfl⟩ := Finset.mem_filter.mp ht
      have hne : lcm3 (k, (g, d)) ≠ 0 := by omega
      have hk_dvd : k ∣ lcm3 (k, (g, d)) :=
        dvd_trans (Nat.dvd_lcm_left k g) (Nat.dvd_lcm_left (Nat.lcm k g) d)
      have hg_dvd : g ∣ lcm3 (k, (g, d)) :=
        dvd_trans (Nat.dvd_lcm_right k g) (Nat.dvd_lcm_left (Nat.lcm k g) d)
      have hd_dvd : d ∣ lcm3 (k, (g, d)) := Nat.dvd_lcm_right (Nat.lcm k g) d
      exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk_dvd, hne⟩,
        Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hg_dvd, hne⟩,
          Nat.mem_divisors.mpr ⟨hd_dvd, hne⟩⟩⟩
    have hpt_L : ∀ t ∈ T.filter (fun t => lcm3 t = L),
        (13 + 2 * Real.log ((lcm3 t : ℕ) : ℝ)) /
          ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) * ((lcm3 t : ℕ) : ℝ)) ≤
        (13 + 2 * Real.log (L : ℝ)) / ((L : ℝ) ^ 2) := by
      rintro ⟨k, g, d⟩ ht
      obtain ⟨ht_T, hlcm_eq⟩ := Finset.mem_filter.mp ht
      obtain ⟨hk1, hg1, hd1, _⟩ := hT (k, (g, d)) ht_T
      rw [hlcm_eq]
      have hL_dvd_prod : L ∣ k * g * d := by
        rw [← hlcm_eq]; dsimp [lcm3]
        refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
        · exact ⟨g * d, by ring⟩
        · exact ⟨k * d, by ring⟩
        · exact ⟨k * g, by ring⟩
      have hL_le_prod : (L : ℝ) ≤ (k : ℝ) * (g : ℝ) * (d : ℝ) := by
        have hnat : L ≤ k * g * d :=
          Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos hk1 hg1) hd1) hL_dvd_prod
        exact_mod_cast hnat
      have hnum_nn : 0 ≤ 13 + 2 * Real.log (L : ℝ) := by
        have : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hL1)
        linarith
      rw [sq]
      exact div_le_div_of_nonneg_left hnum_nn (mul_pos hL_pos hL_pos)
        (mul_le_mul_of_nonneg_right hL_le_prod hL_pos.le)
    -- `(L.divisors.card : ℝ) ^ 4 ≤ divisorsPow16Const * L^{1/4}`
    have hdiv4_le : ((L.divisors.card : ℝ) ^ 4) ≤
        divisorsPow16Const * Real.sqrt (Real.sqrt (L : ℝ)) := by
      have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
      set q := Real.sqrt (Real.sqrt (L : ℝ))
      have hq4 : q ^ 4 = (L : ℝ) := by
        have : q ^ 4 = (q ^ 2) ^ 2 := by ring
        dsimp [q]; rw [this, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hL_pos.le]
      have h16 : ((L.divisors.card : ℝ) ^ 16) ≤ divisorsPow16Const * (L : ℝ) :=
        (exists_divisors_pow_le_real 16 (by omega)).choose_spec.2 L hL1
      have hC4 : divisorsPow16Const ≤ divisorsPow16Const ^ 4 := by
        simpa using pow_le_pow_right₀ hC1 (by omega : 1 ≤ 4)
      have hpow : (((L.divisors.card : ℝ) ^ 4) ^ 4) ≤ (divisorsPow16Const * q) ^ 4 := by
        calc (((L.divisors.card : ℝ) ^ 4) ^ 4) = (L.divisors.card : ℝ) ^ 16 := by ring
          _ ≤ divisorsPow16Const * (L : ℝ) := h16
          _ = divisorsPow16Const * (q ^ 4) := by rw [hq4]
          _ ≤ (divisorsPow16Const ^ 4) * (q ^ 4) :=
              mul_le_mul_of_nonneg_right hC4 (by positivity)
          _ = (divisorsPow16Const * q) ^ 4 := by rw [← mul_pow]
      by_contra hgt
      exact (pow_lt_pow_left₀ (lt_of_not_ge hgt) (by positivity) (by omega : 4 ≠ 0)).not_ge hpow
    have hdiv3_le : ((L.divisors.card : ℝ) ^ 3) ≤ ((L.divisors.card : ℝ) ^ 4) := by
      have h1 : (1 : ℝ) ≤ (L.divisors.card : ℝ) := by
        have : 1 ∈ L.divisors := Nat.mem_divisors.mpr ⟨one_dvd L, by omega⟩
        exact Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨1, this⟩)
      exact pow_le_pow_right₀ h1 (by omega : 3 ≤ 4)
    have hcard_le : (((T.filter (fun t => lcm3 t = L)).card : ℕ) : ℝ) ≤
        divisorsPow16Const * Real.sqrt (Real.sqrt (L : ℝ)) := by
      have hc : (T.filter (fun t => lcm3 t = L)).card ≤ L.divisors.card ^ 3 := by
        calc (T.filter (fun t => lcm3 t = L)).card
            ≤ (L.divisors ×ˢ (L.divisors ×ˢ L.divisors)).card := Finset.card_le_card hsub_div
          _ = L.divisors.card ^ 3 := by simp [Finset.card_product]; ring
      exact (by exact_mod_cast hc : _ ≤ ((L.divisors.card : ℝ) ^ 3)).trans
        (hdiv3_le.trans hdiv4_le)
    have hlogL_le : 13 + 2 * Real.log (L : ℝ) ≤ 21 * Real.sqrt (Real.sqrt (L : ℝ)) := by
      have hq_ge1 : (1 : ℝ) ≤ Real.sqrt (Real.sqrt (L : ℝ)) := by
        have h1 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hL1)
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
      have hlog4 := log_le_four_q4 hL_pos
      linarith only [hq_ge1, hlog4]
    calc (∑ t ∈ T.filter (fun t => lcm3 t = L),
            (13 + 2 * Real.log ((lcm3 t : ℕ) : ℝ)) /
              ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) * ((lcm3 t : ℕ) : ℝ)))
        ≤ ∑ _t ∈ T.filter (fun t => lcm3 t = L),
            ((13 + 2 * Real.log (L : ℝ)) / ((L : ℝ) ^ 2)) :=
          Finset.sum_le_sum hpt_L
      _ = (((T.filter (fun t => lcm3 t = L)).card : ℕ) : ℝ) *
            ((13 + 2 * Real.log (L : ℝ)) / ((L : ℝ) ^ 2)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (divisorsPow16Const * Real.sqrt (Real.sqrt (L : ℝ))) *
            ((21 * Real.sqrt (Real.sqrt (L : ℝ))) / ((L : ℝ) ^ 2)) :=
          mul_le_mul hcard_le
            (div_le_div_of_nonneg_right hlogL_le (sq_nonneg _))
            (div_nonneg (by have := Real.log_nonneg (Nat.one_le_cast.mpr hL1); linarith) (sq_nonneg _))
            (by have := divisorsPow16Const_ge_one; positivity)
      _ = (21 * divisorsPow16Const) / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
          have hs_pos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.mpr hL_pos
          have hqq : Real.sqrt (Real.sqrt (L : ℝ)) * Real.sqrt (Real.sqrt (L : ℝ)) = Real.sqrt (L : ℝ) :=
            Real.mul_self_sqrt (Real.sqrt_nonneg _)
          have hss : Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ) = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
          rw [mul_div_assoc',
              show divisorsPow16Const * Real.sqrt (Real.sqrt (L : ℝ)) *
                  (21 * Real.sqrt (Real.sqrt (L : ℝ))) =
                21 * divisorsPow16Const *
                  (Real.sqrt (Real.sqrt (L : ℝ)) * Real.sqrt (Real.sqrt (L : ℝ))) by ring,
              hqq, div_eq_div_iff (pow_ne_zero 2 hL_pos.ne') (mul_ne_zero hL_pos.ne' hs_pos.ne')]
          calc 21 * divisorsPow16Const * Real.sqrt (L : ℝ) * ((L : ℝ) * Real.sqrt (L : ℝ))
              = 21 * divisorsPow16Const * (L : ℝ) * (Real.sqrt (L : ℝ) * Real.sqrt (L : ℝ)) := by ring
            _ = 21 * divisorsPow16Const * (L : ℝ) * (L : ℝ) := by rw [hss]
            _ = 21 * divisorsPow16Const * (L : ℝ) ^ 2 := by ring
  calc (∑ L ∈ Finset.Ioc R M,
          ∑ t ∈ T.filter (fun t => lcm3 t = L),
            (13 + 2 * Real.log ((lcm3 t : ℕ) : ℝ)) /
              ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) * ((lcm3 t : ℕ) : ℝ)))
      ≤ ∑ L ∈ Finset.Ioc R M, (21 * divisorsPow16Const) / ((L : ℝ) * Real.sqrt (L : ℝ)) :=
        Finset.sum_le_sum hfib_le
    _ = (21 * divisorsPow16Const) *
          ∑ L ∈ Finset.Ioc R M, (1 : ℝ) / ((L : ℝ) * Real.sqrt (L : ℝ)) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (21 * divisorsPow16Const) * (2 / Real.sqrt (R : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_Ioc_inv_mul_sqrt_le hR)
          (by have := divisorsPow16Const_ge_one; positivity)
    _ = (42 * divisorsPow16Const) / Real.sqrt (R : ℝ) := by ring

/-- Global `O(1)` bound on `∑ t ∈ T, (13 + 2 * log L) / (k * g * d * L)` over ANY finite set `T`
of positive triples (`L = 1` contributes `(1, (1, 1))` with `13`, plus `L > 1` contributes
`≤ 42 * divisorsPow16Const`). -/
private lemma sum_triples_lcm_all_le (T : Finset (ℕ × (ℕ × ℕ)))
    (hT : ∀ t ∈ T, 1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2) :
    (∑ t ∈ T,
      (13 + 2 * Real.log ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)) /
        ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) *
          ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))) ≤
      55 * divisorsPow16Const := by
  let lcm3 (t : ℕ × (ℕ × ℕ)) : ℕ := Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t => lcm3 t ≤ 1)]
  have hhead :
      (∑ t ∈ T.filter (fun t => lcm3 t ≤ 1),
        (13 + 2 * Real.log ((lcm3 t : ℕ) : ℝ)) /
          ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) * ((lcm3 t : ℕ) : ℝ))) ≤ 13 := by
    have hsub1 : T.filter (fun t => lcm3 t ≤ 1) ⊆ {(1, (1, 1))} := by
      rintro ⟨k, g, d⟩ ht
      obtain ⟨ht_T, hle1⟩ := Finset.mem_filter.mp ht
      obtain ⟨hk1, hg1, hd1⟩ := hT (k, (g, d)) ht_T
      dsimp only at hk1 hg1 hd1
      have hL1 : 1 ≤ lcm3 (k, (g, d)) :=
        Nat.lcm_pos (Nat.lcm_pos hk1 hg1) hd1
      have hk_le : k ≤ 1 := (Nat.le_of_dvd hL1
        (dvd_trans (Nat.dvd_lcm_left k g) (Nat.dvd_lcm_left (Nat.lcm k g) d))).trans hle1
      have hg_le : g ≤ 1 := (Nat.le_of_dvd hL1
        (dvd_trans (Nat.dvd_lcm_right k g) (Nat.dvd_lcm_left (Nat.lcm k g) d))).trans hle1
      have hd_le : d ≤ 1 := (Nat.le_of_dvd hL1 (Nat.dvd_lcm_right (Nat.lcm k g) d)).trans hle1
      rw [Finset.mem_singleton]
      exact Prod.ext (by dsimp; omega) (Prod.ext (by dsimp; omega) (by dsimp; omega))
    calc (∑ t ∈ T.filter (fun t => lcm3 t ≤ 1), _)
        ≤ ∑ t ∈ ({(1, (1, 1))} : Finset (ℕ × (ℕ × ℕ))),
            (13 + 2 * Real.log ((lcm3 t : ℕ) : ℝ)) /
              ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) * ((lcm3 t : ℕ) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun t _ _ => by
            by_cases h0 : lcm3 t = 0
            · simp [h0]
            · have : (1 : ℝ) ≤ ((lcm3 t : ℕ) : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h0)
              have hln : 0 ≤ Real.log ((lcm3 t : ℕ) : ℝ) := Real.log_nonneg this
              exact div_nonneg (by linarith) (by positivity)
      _ = 13 := by simp [lcm3]
  have htail :
      (∑ t ∈ T.filter (fun t => ¬ lcm3 t ≤ 1),
        (13 + 2 * Real.log ((lcm3 t : ℕ) : ℝ)) /
          ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) * ((lcm3 t : ℕ) : ℝ))) ≤
        42 * divisorsPow16Const := by
    have h1 := sum_triples_lcm_gt_le (R := 1) le_rfl (T.filter (fun t => ¬ lcm3 t ≤ 1))
      fun t ht => by
        obtain ⟨ht_T, hgt⟩ := Finset.mem_filter.mp ht
        obtain ⟨hk1, hg1, hd1⟩ := hT t ht_T
        exact ⟨hk1, hg1, hd1, Nat.lt_of_not_le hgt⟩
    simpa using h1
  have hC1 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  linarith only [hhead, htail, hC1]

/-- Continuous dyadic hyperbola Branch 1 + Branch 2 sum on a single dyadic box `(X_lo, X_hi, Z_lo, Z_hi)`
at `(k, g)` (matching `discHypBranch1 + discHypBranch2` via `abs_discHypSum_sub_cont_le`). -/
def contHypBranchesBox (B : ℝ) (X_lo X_hi Z_lo Z_hi k g : ℕ) : ℝ :=
  (1 / (k : ℝ)) *
    ((∑ e₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
        xzLocalDensity (hypM0 k g * e₁) *
          contHypInt B X_lo X_hi Z_lo Z_hi
            ((dyPrime k g * e₁ : ℕ) : ℝ) 0 ((hypM0 k g * e₁ ^ 2 : ℕ) : ℝ)) +
     (∑ q₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi (hypM0 k g)),
        xzLocalDensity (hypM0 k g * q₁) *
          contHypInt B X_lo X_hi Z_lo Z_hi
            0 (1 / ((k * q₁ : ℕ) : ℝ)) ((hypM0 k g * q₁ * (q₁ + 1) : ℕ) : ℝ)))

/-- **Step 3.1**: Summing the unified Regime 1 / Regime 2 hyperbola theorem `abs_discHypSum_sub_cont_le`
over both branches, all `(k, g) ∈ [1, K_mob B] × [1, L_y B]`, and all `(dyadSteps B)²` dyadic boxes. -/
private lemma abs_yTruncArea_sum_sub_dyadContHyp_le {B : ℝ} (hB : Real.exp 32 ≤ B) :
    |(∑ e ∈ Finset.Icc 1 (Nat.floor B),
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
            (∑ xz ∈ shavedXZPairs B (e * k),
              shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)) -
      (∑ jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B),
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          ∑ g ∈ Finset.Icc 1 (L_y B),
            (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
              contHypBranchesBox B
                (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
                (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) k g)| ≤
      ((10 : ℝ) ^ 160 * (divisorsPow16Const ^ 3)) *
        B * ((Real.log B) ^ 2) * ((Real.log (Real.log B)) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  let L := Real.log B
  let LL := Real.log L
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hLL_ge1 : (1 : ℝ) ≤ LL := by
    dsimp [LL]
    have he1_le_32 : Real.exp 1 ≤ 32 := by
      have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm
      have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith
      calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
        _ ≤ 2 * 2 := mul_le_mul he_half he_half (Real.exp_nonneg _) (by norm_num)
        _ ≤ 32 := by norm_num
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (he1_le_32.trans hL)
  let Grid := Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B)
  -- Partition `shavedXZPairs B (e * k)` across `Grid` and pull `jk ∈ Grid` outside `(e, k)`
  have hpart :
      (∑ e ∈ Finset.Icc 1 (Nat.floor B),
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
            (∑ xz ∈ shavedXZPairs B (e * k),
              shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)) =
      ∑ jk ∈ Grid,
        ∑ e ∈ Finset.Icc 1 (Nat.floor B),
          ∑ k ∈ Finset.Icc 1 (K_mob B),
            (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
              (∑ xz ∈ discDyadXZPairs
                  (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
                  (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) (e * k),
                shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2) := by
    simp_rw [sum_shavedXZPairs_eq_sum_dyad hB, Finset.mul_sum]
    rw [Finset.sum_congr rfl fun e _ => Finset.sum_comm, Finset.sum_comm]
  rw [hpart, ← Finset.sum_sub_distrib]
  -- Bound the hyperbola sum-to-integral error on each box `jk ∈ Grid`
  have hbox_err : ∀ jk ∈ Grid,
      |(∑ e ∈ Finset.Icc 1 (Nat.floor B),
          ∑ k ∈ Finset.Icc 1 (K_mob B),
            (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
              (∑ xz ∈ discDyadXZPairs
                  (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
                  (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) (e * k),
                shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)) -
        (∑ k ∈ Finset.Icc 1 (K_mob B),
          ∑ g ∈ Finset.Icc 1 (L_y B),
            (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
              contHypBranchesBox B
                (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
                (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) k g)| ≤
      ((10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2)) / (L ^ 2) +
        ((10 : ℝ) ^ 12 * B * LL) / L := by
    intro jk _
    set X_lo := xDyadPt B jk.1
    set X_hi := xDyadPt B (jk.1 + 1)
    set Z_lo := zDyadPt B jk.2
    set Z_hi := zDyadPt B (jk.2 + 1)
    by_cases hact : X_lo < X_hi ∧ Z_lo < Z_hi
    · obtain ⟨hX_cut, hX_hi, hX_B⟩ := xDyadPt_step_props B hact.1
      obtain ⟨hZ_cut, hZ_hi, hZ_B⟩ := zDyadPt_step_props B hact.2
      have hX1 : 1 ≤ X_lo := le_trans
        (Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ L ^ 100 := one_le_pow₀ (by linarith); linarith)) hX_cut
      have hZ1 : 1 ≤ Z_lo := le_trans
        (Nat.floor_pos.mpr (by have : (1 : ℝ) ≤ L ^ 160 := one_le_pow₀ (by linarith); linarith)) hZ_cut
      rw [dyad_yTruncArea_sum_eq_hyperbola hB hX1 hZ1 hX_B hZ_B, ← Finset.sum_sub_distrib]
      have hkg_pt : ∀ k ∈ Finset.Icc 1 (K_mob B), ∀ g ∈ Finset.Icc 1 (L_y B),
          |((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
              (discHypBranch1 B X_lo X_hi Z_lo Z_hi k g +
               discHypBranch2 B X_lo X_hi Z_lo Z_hi k g)) -
            ((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
              contHypBranchesBox B X_lo X_hi Z_lo Z_hi k g)| ≤
          (|yTotientCoeff B g| / (((k : ℝ) ^ 2) * (dyPrime k g : ℝ))) *
              ((2 * 270000000 * 37 * B * LL) / L) +
            ((1 / (k : ℝ)) * |yTotientCoeff B g|) *
              ((2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (L ^ 2)) := by
        intro k hk g hg
        obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk
        obtain ⟨hg1, hg_hi⟩ := Finset.mem_Icc.mp hg
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        let d' := dyPrime k g
        let M₀ := hypM0 k g
        have hd'_pos : 1 ≤ d' := dyPrime_pos hk1 hg1
        have hM₀_pos : 1 ≤ M₀ := hypM0_pos hk1 hg1
        have hM₀_le36 : (M₀ : ℝ) ≤ L ^ 36 := by
          dsimp [M₀, hypM0, d', dyPrime]; push_cast
          have hd'_le : (((g / Nat.gcd g k : ℕ) : ℝ)) ≤ L ^ 16 :=
            (by exact_mod_cast ((Nat.div_le_self g _).trans hg_hi) : _ ≤ (L_y B : ℝ)).trans
              (Nat.floor_le (by positivity))
          have hk_le : (k : ℝ) ≤ L ^ 20 :=
            (by exact_mod_cast hk_hi : (k : ℝ) ≤ (K_mob B : ℝ)).trans (Nat.floor_le (by positivity))
          calc (((g / Nat.gcd g k : ℕ) : ℝ)) * (k : ℝ)
              ≤ (L ^ 16) * (L ^ 20) := mul_le_mul hd'_le hk_le (Nat.cast_nonneg _) (by positivity)
            _ = L ^ 36 := by ring
        have hM₀_hi : (M₀ : ℝ) ≤ L ^ 40 :=
          hM₀_le36.trans (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega : 36 ≤ 40))
        have hlogM₀_le : 1 + Real.log (M₀ : ℝ) ≤ 37 * LL := by
          have h1 : Real.log (M₀ : ℝ) ≤ 36 * LL := by
            calc Real.log (M₀ : ℝ) ≤ Real.log (L ^ 36) :=
                  Real.log_le_log (by exact_mod_cast hM₀_pos) hM₀_le36
              _ = 36 * LL := by dsimp [LL]; rw [Real.log_pow]; norm_num
          linarith only [h1, hLL_ge1]
        -- Branch 1 error via `abs_discHypSum_sub_cont_le`
        have herr1 := abs_discHypSum_sub_cont_le hB hX_cut hact.1.le hX_hi hX_B
          hZ_cut hact.2.le hZ_hi hZ_B hM₀_pos hM₀_hi le_rfl
          (E₀ := fun n => ((d' * n : ℕ) : ℝ)) (c_inv := fun _ => 0)
          (S_cut := fun n => ((M₀ * n ^ 2 : ℕ) : ℝ))
          (fun _ _ => Nat.cast_nonneg _) (fun _ _ => le_rfl)
          (fun n hn => Nat.one_le_cast.mpr (Nat.mul_pos hM₀_pos (Nat.pow_pos (Finset.mem_Icc.mp hn).1)))
          (fun n hn => by
            rw [zero_mul, add_zero]
            exact Nat.one_le_cast.mpr (Nat.mul_pos hd'_pos (Finset.mem_Icc.mp hn).1))
          (fun j _ => by exact_mod_cast Nat.mul_le_mul_left M₀ (Nat.pow_le_pow_left (Nat.le_succ j) 2))
          (Or.inl fun j _ => ⟨by exact_mod_cast Nat.mul_le_mul_left d' (Nat.le_succ j), le_rfl⟩)
        -- Branch 2 error via `abs_discHypSum_sub_cont_le`
        have herr2 := abs_discHypSum_sub_cont_le hB hX_cut hact.1.le hX_hi hX_B
          hZ_cut hact.2.le hZ_hi hZ_B hM₀_pos hM₀_hi le_rfl
          (E₀ := fun _ => 0) (c_inv := fun n => 1 / ((k * n : ℕ) : ℝ))
          (S_cut := fun n => ((M₀ * n * (n + 1) : ℕ) : ℝ))
          (fun _ _ => le_rfl) (fun _ _ => by positivity)
          (fun n hn => Nat.one_le_cast.mpr
            (Nat.mul_pos (Nat.mul_pos hM₀_pos (Finset.mem_Icc.mp hn).1) (Nat.succ_pos n)))
          (fun n hn => by
            have hn1 := (Finset.mem_Icc.mp hn).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
            rw [zero_add]
            have heq : (1 / ((k * n : ℕ) : ℝ)) * ((M₀ * n * (n + 1) : ℕ) : ℝ) =
                ((d' * (n + 1) : ℕ) : ℝ) := by
              dsimp [M₀, hypM0]; push_cast; field_simp [hk_pos.ne', hn_pos.ne']; ring
            rw [heq]; exact Nat.one_le_cast.mpr (Nat.mul_pos hd'_pos (Nat.succ_pos n)))
          (fun j _ => by
            exact_mod_cast Nat.mul_le_mul
              (Nat.mul_le_mul_left M₀ (Nat.le_succ j)) (Nat.le_succ (j + 1)))
          (Or.inr fun j hj => ⟨le_rfl,
            div_le_div_of_nonneg_left zero_le_one
              (by exact_mod_cast Nat.mul_pos hk1 (Finset.mem_Icc.mp hj).1)
              (by exact_mod_cast Nat.mul_le_mul_left k (Nat.le_succ j))⟩)
        -- Combine Branch 1 and Branch 2 inside `(1 / k)`
        let S1 : ℝ := ∑ e₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi M₀),
          (discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * e₁) ((d' * e₁ : ℕ) : ℝ) 0 ((M₀ * e₁ ^ 2 : ℕ) : ℝ) -
           xzLocalDensity (M₀ * e₁) *
            contHypInt B X_lo X_hi Z_lo Z_hi ((d' * e₁ : ℕ) : ℝ) 0 ((M₀ * e₁ ^ 2 : ℕ) : ℝ))
        let S2 : ℝ := ∑ q₁ ∈ Finset.Icc 1 (hypNMax X_hi Z_hi M₀),
          (discHypTerm B X_lo X_hi Z_lo Z_hi (M₀ * q₁) 0 (1 / ((k * q₁ : ℕ) : ℝ)) ((M₀ * q₁ * (q₁ + 1) : ℕ) : ℝ) -
           xzLocalDensity (M₀ * q₁) *
            contHypInt B X_lo X_hi Z_lo Z_hi 0 (1 / ((k * q₁ : ℕ) : ℝ)) ((M₀ * q₁ * (q₁ + 1) : ℕ) : ℝ))
        have hdiff_br :
            (discHypBranch1 B X_lo X_hi Z_lo Z_hi k g +
             discHypBranch2 B X_lo X_hi Z_lo Z_hi k g) -
            contHypBranchesBox B X_lo X_hi Z_lo Z_hi k g =
            (1 / (k : ℝ)) * (S1 + S2) := by
          dsimp only [S1, S2]
          rw [discHypBranch1_eq_sum_discHypTerm, discHypBranch2_eq_sum_discHypTerm]
          unfold contHypBranchesBox
          simp only [← Finset.mul_sum, Finset.sum_sub_distrib]
          ring
        rw [← mul_sub, hdiff_br, abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by positivity : 0 ≤ 1 / (k : ℝ))]
        have hmoeb : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := abs_moebius_cast_le_one k
        have hsum_err :
            |S1 + S2| ≤
            (2 * 270000000 * 37 * B * LL) / ((M₀ : ℝ) * L) +
              (2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (L ^ 2) := by
          have ht1 : (270000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) ≤
              (270000000 * 37 * B * LL) / ((M₀ : ℝ) * Real.log B) := by
            have hM₀_r : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast hM₀_pos
            have hL_pos : 0 < Real.log B := by dsimp [L] at hL; linarith
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            calc 270000000 * B * (1 + Real.log (M₀ : ℝ))
                ≤ 270000000 * B * (37 * LL) :=
                  mul_le_mul_of_nonneg_left hlogM₀_le (by positivity)
              _ = 270000000 * 37 * B * LL := by ring
          dsimp only [L]
          let E2 : ℝ := ((10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (Real.log B ^ 2)
          calc |S1 + S2| ≤ |S1| + |S2| := abs_add_le _ _
            _ ≤ ((270000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) + E2) +
                ((270000000 * B * (1 + Real.log (M₀ : ℝ))) / ((M₀ : ℝ) * Real.log B) + E2) :=
                add_le_add herr1 herr2
            _ ≤ ((270000000 * 37 * B * LL) / ((M₀ : ℝ) * Real.log B) + E2) +
                ((270000000 * 37 * B * LL) / ((M₀ : ℝ) * Real.log B) + E2) :=
                add_le_add (add_le_add ht1 le_rfl) (add_le_add ht1 le_rfl)
            _ = (2 * 270000000 * 37 * B * LL) / ((M₀ : ℝ) * Real.log B) +
                  (2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (Real.log B ^ 2) := by
                dsimp only [E2]; ring
        have hpref : |(ArithmeticFunction.moebius k : ℝ)| * |yTotientCoeff B g| * (1 / (k : ℝ)) ≤
            (1 / (k : ℝ)) * |yTotientCoeff B g| := by
          calc |(ArithmeticFunction.moebius k : ℝ)| * |yTotientCoeff B g| * (1 / (k : ℝ))
              ≤ 1 * |yTotientCoeff B g| * (1 / (k : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmoeb (abs_nonneg _)) (by positivity)
            _ = (1 / (k : ℝ)) * |yTotientCoeff B g| := by ring
        calc (|(ArithmeticFunction.moebius k : ℝ)| * |yTotientCoeff B g|) *
                ((1 / (k : ℝ)) * |S1 + S2|)
            = (|(ArithmeticFunction.moebius k : ℝ)| * |yTotientCoeff B g| * (1 / (k : ℝ))) *
                |S1 + S2| := by ring
          _ ≤ ((1 / (k : ℝ)) * |yTotientCoeff B g|) *
                ((2 * 270000000 * 37 * B * LL) / ((M₀ : ℝ) * L) +
                  (2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (L ^ 2)) :=
              mul_le_mul hpref hsum_err (abs_nonneg _) (by positivity)
          _ = (|yTotientCoeff B g| / (((k : ℝ) ^ 2) * (d' : ℝ))) *
                ((2 * 270000000 * 37 * B * LL) / L) +
              ((1 / (k : ℝ)) * |yTotientCoeff B g|) *
                ((2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (L ^ 2)) := by
              have hd'_r : (0 : ℝ) < (d' : ℝ) := by exact_mod_cast hd'_pos
              have hM₀_r : (M₀ : ℝ) = (d' : ℝ) * (k : ℝ) := by dsimp [M₀, hypM0]; push_cast; rfl
              rw [mul_add, hM₀_r]; congr 1
              field_simp [hk_pos.ne', hd'_r.ne', (show L ≠ 0 by linarith)]
      -- Sum `hkg_pt` over `k ∈ Icc 1 (K_mob B)` and `g ∈ Icc 1 (L_y B)`
      have hK1 : 1 ≤ K_mob B := Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
      have hLy1 : 1 ≤ L_y B := Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
      have hsum_k : (∑ k ∈ Finset.Icc 1 (K_mob B), (1 : ℝ) / (k : ℝ)) ≤ 21 * LL := by
        have h1 := sum_Icc_inv_le_one_add_log hK1
        have h2 : Real.log (K_mob B : ℝ) ≤ 20 * LL := by
          calc Real.log (K_mob B : ℝ)
              ≤ Real.log (L ^ 20) :=
                Real.log_le_log (by exact_mod_cast hK1) (Nat.floor_le (by positivity))
            _ = 20 * LL := by dsimp [LL]; rw [Real.log_pow]; norm_num
        linarith only [h1, h2, hLL_ge1]
      have hsum_g : (∑ g ∈ Finset.Icc 1 (L_y B), |yTotientCoeff B g|) ≤ 34 * LL := by
        have hpt_g : ∀ g ∈ Finset.Icc 1 (L_y B), |yTotientCoeff B g| ≤ 2 * ((1 : ℝ) / (g : ℝ)) := by
          intro g hg; rw [mul_one_div]; exact abs_yTotientCoeff_le B (Finset.mem_Icc.mp hg).1
        have h1 := sum_Icc_inv_le_one_add_log hLy1
        have h2 : Real.log (L_y B : ℝ) ≤ 16 * LL := by
          calc Real.log (L_y B : ℝ)
              ≤ Real.log (L ^ 16) :=
                Real.log_le_log (by exact_mod_cast hLy1) (Nat.floor_le (by positivity))
            _ = 16 * LL := by dsimp [LL]; rw [Real.log_pow]; norm_num
        calc (∑ g ∈ Finset.Icc 1 (L_y B), |yTotientCoeff B g|)
            ≤ ∑ g ∈ Finset.Icc 1 (L_y B), (2 * ((1 : ℝ) / (g : ℝ))) := Finset.sum_le_sum hpt_g
          _ = 2 * (∑ g ∈ Finset.Icc 1 (L_y B), (1 : ℝ) / (g : ℝ)) := (Finset.mul_sum _ _ _).symm
          _ ≤ 2 * (17 * LL) := mul_le_mul_of_nonneg_left (by linarith only [h1, h2, hLL_ge1]) zero_le_two
          _ = 34 * LL := by ring
      have hsum_kg_prod :
          (∑ k ∈ Finset.Icc 1 (K_mob B),
            ∑ g ∈ Finset.Icc 1 (L_y B), (1 / (k : ℝ)) * |yTotientCoeff B g|) ≤ 714 * (LL ^ 2) := by
        have hfac :
            (∑ k ∈ Finset.Icc 1 (K_mob B),
              ∑ g ∈ Finset.Icc 1 (L_y B), (1 / (k : ℝ)) * |yTotientCoeff B g|) =
            (∑ k ∈ Finset.Icc 1 (K_mob B), (1 : ℝ) / (k : ℝ)) *
              (∑ g ∈ Finset.Icc 1 (L_y B), |yTotientCoeff B g|) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [hfac]
        calc (∑ k ∈ Finset.Icc 1 (K_mob B), (1 : ℝ) / (k : ℝ)) *
                (∑ g ∈ Finset.Icc 1 (L_y B), |yTotientCoeff B g|)
            ≤ (21 * LL) * (34 * LL) :=
              mul_le_mul hsum_k hsum_g
                (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
          _ = 714 * (LL ^ 2) := by ring
      have hstep_abs :
          |(∑ k ∈ Finset.Icc 1 (K_mob B),
              ((∑ g ∈ Finset.Icc 1 (L_y B),
                  (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
                    (discHypBranch1 B X_lo X_hi Z_lo Z_hi k g +
                     discHypBranch2 B X_lo X_hi Z_lo Z_hi k g)) -
               (∑ g ∈ Finset.Icc 1 (L_y B),
                  (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
                    contHypBranchesBox B X_lo X_hi Z_lo Z_hi k g)))| ≤
          ∑ k ∈ Finset.Icc 1 (K_mob B),
            ∑ g ∈ Finset.Icc 1 (L_y B),
              |((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
                  (discHypBranch1 B X_lo X_hi Z_lo Z_hi k g +
                   discHypBranch2 B X_lo X_hi Z_lo Z_hi k g)) -
                ((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
                  contHypBranchesBox B X_lo X_hi Z_lo Z_hi k g)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [← Finset.sum_sub_distrib]
        exact Finset.abs_sum_le_sum_abs _ _
      refine hstep_abs.trans ?_
      calc (∑ k ∈ Finset.Icc 1 (K_mob B),
              ∑ g ∈ Finset.Icc 1 (L_y B),
                |((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
                    (discHypBranch1 B X_lo X_hi Z_lo Z_hi k g +
                     discHypBranch2 B X_lo X_hi Z_lo Z_hi k g)) -
                  ((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
                    contHypBranchesBox B X_lo X_hi Z_lo Z_hi k g)|)
          ≤ ∑ k ∈ Finset.Icc 1 (K_mob B),
              ∑ g ∈ Finset.Icc 1 (L_y B),
                ((|yTotientCoeff B g| / (((k : ℝ) ^ 2) * (dyPrime k g : ℝ))) *
                    ((2 * 270000000 * 37 * B * LL) / L) +
                  ((1 / (k : ℝ)) * |yTotientCoeff B g|) *
                    ((2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (L ^ 2))) :=
              Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun g hg => hkg_pt k hk g hg
        _ = (∑ k ∈ Finset.Icc 1 (K_mob B),
              ∑ g ∈ Finset.Icc 1 (L_y B),
                |yTotientCoeff B g| / (((k : ℝ) ^ 2) * (dyPrime k g : ℝ))) *
              ((2 * 270000000 * 37 * B * LL) / L) +
            (∑ k ∈ Finset.Icc 1 (K_mob B),
              ∑ g ∈ Finset.Icc 1 (L_y B), (1 / (k : ℝ)) * |yTotientCoeff B g|) *
              ((2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (L ^ 2)) := by
              simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        _ ≤ 16 * ((2 * 270000000 * 37 * B * LL) / L) +
              (714 * (LL ^ 2)) *
                ((2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (L ^ 2)) :=
              add_le_add
                (mul_le_mul_of_nonneg_right (sum_abs_yTotientCoeff_div_sq_dyPrime_le B) (by positivity))
                (mul_le_mul_of_nonneg_right hsum_kg_prod
                  (by have := divisorsPow16Const_ge_one; positivity))
        _ ≤ ((10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2)) / (L ^ 2) +
              ((10 : ℝ) ^ 12 * B * LL) / L := by
              have h1 : 16 * ((2 * 270000000 * 37 * B * LL) / L) ≤ ((10 : ℝ) ^ 12 * B * LL) / L := by
                rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (by linarith only [hL])
                have hnn : 0 ≤ B * LL := by positivity
                have hc : (16 * 2 * 270000000 * 37 : ℝ) ≤ (10 : ℝ) ^ 12 := by norm_num
                calc 16 * (2 * 270000000 * 37 * B * LL)
                    = (16 * 2 * 270000000 * 37) * (B * LL) := by ring
                  _ ≤ ((10 : ℝ) ^ 12) * (B * LL) := mul_le_mul_of_nonneg_right hc hnn
                  _ = (10 : ℝ) ^ 12 * B * LL := by ring
              have h2 : (714 * (LL ^ 2)) *
                  ((2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B) / (L ^ 2)) ≤
                  ((10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2)) / (L ^ 2) := by
                rw [mul_div_assoc']; refine div_le_div_of_nonneg_right ?_ (sq_nonneg L)
                have : 0 ≤ (divisorsPow16Const ^ 3) * B * (LL ^ 2) := by
                  have := divisorsPow16Const_ge_one; positivity
                have hc : (714 * 2 * (10 : ℝ) ^ 152) ≤ (10 : ℝ) ^ 157 := by norm_num
                calc (714 * (LL ^ 2)) * (2 * (10 : ℝ) ^ 152 * (divisorsPow16Const ^ 3) * B)
                    = (714 * 2 * (10 : ℝ) ^ 152) * ((divisorsPow16Const ^ 3) * B * (LL ^ 2)) := by ring
                  _ ≤ ((10 : ℝ) ^ 157) * ((divisorsPow16Const ^ 3) * B * (LL ^ 2)) :=
                      mul_le_mul_of_nonneg_right hc this
                  _ = (10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2) := by ring
              linarith only [h1, h2]
    · -- Inactive dyadic box: both discrete and continuous box sums vanish
      have hdisc_empty : ∀ m : ℕ, discDyadXZPairs X_lo X_hi Z_lo Z_hi m = ∅ := fun m => by
        ext xz; simp only [Finset.notMem_empty, iff_false]
        intro hmem
        obtain ⟨_, _, _, _, hx1, hx2, hz1, hz2, _⟩ := Finset.mem_filter.mp hmem
        exact hact ⟨lt_of_lt_of_le hx1 hx2, lt_of_lt_of_le hz1 hz2⟩
      have hcont_empty : contDyadXZBox X_lo X_hi Z_lo Z_hi = ∅ := by
        ext ⟨ξ, ζ⟩; simp only [contDyadXZBox, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨_, _, hx1, hx2, hz1, hz2⟩
        have hxl : X_lo < X_hi := by exact_mod_cast lt_of_lt_of_le hx1 hx2
        have hzl : Z_lo < Z_hi := by exact_mod_cast lt_of_lt_of_le hz1 hz2
        exact hact ⟨hxl, hzl⟩
      have hlhs0 :
          (∑ e ∈ Finset.Icc 1 (Nat.floor B),
            ∑ k ∈ Finset.Icc 1 (K_mob B),
              (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
                (∑ xz ∈ discDyadXZPairs X_lo X_hi Z_lo Z_hi (e * k),
                  shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)) = 0 := by
        simp [hdisc_empty]
      have hrhs0 :
          (∑ k ∈ Finset.Icc 1 (K_mob B),
            ∑ g ∈ Finset.Icc 1 (L_y B),
              (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
                contHypBranchesBox B X_lo X_hi Z_lo Z_hi k g) = 0 := by
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun g _ => ?_
        have hbox0 : contHypBranchesBox B X_lo X_hi Z_lo Z_hi k g = 0 := by
          unfold contHypBranchesBox contHypInt
          simp [hcont_empty]
        rw [hbox0, mul_zero]
      rw [hlhs0, hrhs0, sub_zero, abs_zero]
      have := divisorsPow16Const_ge_one
      positivity
  -- Sum `hbox_err` over `Grid` (`#Grid = (dyadSteps B)^2 ≤ 64 * L^2`)
  have hsteps := dyadSteps_le_eight_log hB
  have hGrid_card : (Grid.card : ℝ) ≤ 64 * (L ^ 2) := by
    have h1 : (Grid.card : ℝ) = ((dyadSteps B : ℝ) ^ 2) := by
      dsimp [Grid]; rw [Finset.card_product, Finset.card_range]; push_cast; ring
    rw [h1]
    calc ((dyadSteps B : ℝ) ^ 2) ≤ ((8 * L) ^ 2) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hsteps 2
      _ = 64 * (L ^ 2) := by ring
  have hC16 : 1 ≤ divisorsPow16Const ^ 3 := one_le_pow₀ divisorsPow16Const_ge_one
  calc |(∑ jk ∈ Grid, _)|
      ≤ ∑ jk ∈ Grid, _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _jk ∈ Grid,
          (((10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2)) / (L ^ 2) +
            ((10 : ℝ) ^ 12 * B * LL) / L) := Finset.sum_le_sum hbox_err
    _ = (Grid.card : ℝ) *
          (((10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2)) / (L ^ 2) +
            ((10 : ℝ) ^ 12 * B * LL) / L) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (64 * (L ^ 2)) *
          (((10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2)) / (L ^ 2) +
            ((10 : ℝ) ^ 12 * B * LL) / L) :=
        mul_le_mul_of_nonneg_right hGrid_card (by positivity)
    _ = 64 * (10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2) +
          64 * (10 : ℝ) ^ 12 * B * L * LL := by
        have hL_ne : L ≠ 0 := by linarith
        field_simp [hL_ne]
    _ ≤ ((10 : ℝ) ^ 160 * (divisorsPow16Const ^ 3)) * B * (L ^ 2) * (LL ^ 2) := by
        have hL2_ge1 : (1 : ℝ) ≤ L ^ 2 := one_le_pow₀ (by linarith : (1 : ℝ) ≤ L)
        have hterm1 :
            64 * (10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2) ≤
              (64 * (10 : ℝ) ^ 157) * (divisorsPow16Const ^ 3) * B * (L ^ 2) * (LL ^ 2) := by
          have hnn : 0 ≤ 64 * (10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2) := by positivity
          calc 64 * (10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2)
              = (64 * (10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2)) * 1 := (mul_one _).symm
            _ ≤ (64 * (10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2)) * (L ^ 2) :=
                mul_le_mul_of_nonneg_left hL2_ge1 hnn
            _ = (64 * (10 : ℝ) ^ 157) * (divisorsPow16Const ^ 3) * B * (L ^ 2) * (LL ^ 2) := by ring
        have hterm2 :
            64 * (10 : ℝ) ^ 12 * B * L * LL ≤
              (64 * (10 : ℝ) ^ 12) * (divisorsPow16Const ^ 3) * B * (L ^ 2) * (LL ^ 2) := by
          have hL_le_L2 : L ≤ L ^ 2 := by nlinarith only [hL]
          have hLL_le_LL2 : LL ≤ LL ^ 2 := by nlinarith only [hLL_ge1]
          calc 64 * (10 : ℝ) ^ 12 * B * L * LL
              = (64 * (10 : ℝ) ^ 12 * B) * 1 * L * LL := by ring
            _ ≤ (64 * (10 : ℝ) ^ 12 * B) * (divisorsPow16Const ^ 3) * (L ^ 2) * (LL ^ 2) :=
                mul_le_mul
                  (mul_le_mul
                    (mul_le_mul_of_nonneg_left hC16 (by positivity))
                    hL_le_L2 (by linarith) (by positivity))
                  hLL_le_LL2 (by linarith) (by positivity)
            _ = (64 * (10 : ℝ) ^ 12) * (divisorsPow16Const ^ 3) * B * (L ^ 2) * (LL ^ 2) := by ring
        have hnum : (64 * (10 : ℝ) ^ 157) + (64 * (10 : ℝ) ^ 12) ≤ (10 : ℝ) ^ 160 := by norm_num
        have hbase_nn : 0 ≤ (divisorsPow16Const ^ 3) * B * (L ^ 2) * (LL ^ 2) := by positivity
        calc 64 * (10 : ℝ) ^ 157 * (divisorsPow16Const ^ 3) * B * (LL ^ 2) +
                64 * (10 : ℝ) ^ 12 * B * L * LL
            ≤ ((64 * (10 : ℝ) ^ 157) + (64 * (10 : ℝ) ^ 12)) *
                ((divisorsPow16Const ^ 3) * B * (L ^ 2) * (LL ^ 2)) := by
              linarith only [hterm1, hterm2]
          _ ≤ ((10 : ℝ) ^ 160) * ((divisorsPow16Const ^ 3) * B * (L ^ 2) * (LL ^ 2)) :=
              mul_le_mul_of_nonneg_right hnum hbase_nn
          _ = ((10 : ℝ) ^ 160 * (divisorsPow16Const ^ 3)) * B * (L ^ 2) * (LL ^ 2) := by ring

/-- Global dyadic-box-independent hyperbola summation cap `2 * ⌊B⌋₊²`. -/
def N_glob (B : ℝ) : ℕ :=
  2 * (Nat.floor B) ^ 2

/-- Exact global divisor cap `K_mob B * L_y B * N_glob B` covering all `d ∣ hypM0 k g * n`
with **zero** truncation error. -/
def D_glob (B : ℝ) : ℕ :=
  K_mob B * L_y B * N_glob B

/-- Global 3-state sieve box `[1, K_mob B] × [1, L_y B] × [1, D_glob B]`. -/
def boxSieveTriples (B : ℝ) : Finset (ℕ × (ℕ × ℕ)) :=
  Finset.Icc 1 (K_mob B) ×ˢ (Finset.Icc 1 (L_y B) ×ˢ Finset.Icc 1 (D_glob B))

/-- Pure 3-state `(k, g, d)` prime-sieve summand `μ(k) * α(g) * α(d) / (k * lcm(lcm(k, g), d))`. -/
def sieveTripleTerm (t : ℕ × (ℕ × ℕ)) : ℝ :=
  ((ArithmeticFunction.moebius t.1 : ℝ) *
    sieveDirichletCoeff t.2.1 * sieveDirichletCoeff t.2.2) /
    ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))

/-- Continuous hyperbola cut integrand on `(ℝ × ℝ) × (ℝ × ℝ)`. -/
def hypCutIntegrand (B E₀ c_inv S_cut : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  if S_cut ≤ |sQuadReal p.2 p.1| then
    normShavedYArea B (Nat.floor B : ℝ) (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2
  else 0

/-- Summing `contHypInt` across all dyadic boxes recombines into the global integral of
`hypCutIntegrand` over `shavedXZDomain B`. -/
private lemma sum_dyad_contHypInt_eq_setIntegral {B : ℝ} (hB : Real.exp 32 ≤ B)
    (E₀ c_inv S_cut : ℝ) (hS1 : 1 ≤ S_cut) :
    IntegrableOn (hypCutIntegrand B E₀ c_inv S_cut) (shavedXZDomain B) volume ∧
    (∑ jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B),
      contHypInt B
        (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
        (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) E₀ c_inv S_cut) =
      ∫ p in shavedXZDomain B, hypCutIntegrand B E₀ c_inv S_cut p := by
  let H := (Nat.floor B : ℝ)
  have hcs : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => |sQuadReal p.2 p.1| := by
    unfold sQuadReal
    have hx1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1 := continuous_fst.comp continuous_fst
    have hx2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2 := continuous_snd.comp continuous_fst
    have hz1 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1 := continuous_fst.comp continuous_snd
    have hz2 : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2 := continuous_snd.comp continuous_snd
    exact ((hz2.mul (hx1.pow 2)).sub (hz1.mul (hx2.pow 2))).abs
  let S_set : Set ((ℝ × ℝ) × (ℝ × ℝ)) := { p | S_cut ≤ |sQuadReal p.2 p.1| }
  have hS_meas : MeasurableSet S_set := (isClosed_le continuous_const hcs).measurableSet
  let F0 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p =>
    normShavedYArea B H (hypScaleE E₀ c_inv p.1 p.2) p.1 p.2
  have hF0_meas : Measurable F0 := by
    have hpair : Continuous fun p : (ℝ × ℝ) × (ℝ × ℝ) => (hypScaleE E₀ c_inv p.1 p.2, p) := by
      unfold hypScaleE
      exact Continuous.prodMk (continuous_const.add (continuous_const.mul hcs)) continuous_id
    intro s hs
    exact hpair.measurable (measurable_normShavedYArea B H hs)
  have hind_eq : hypCutIntegrand B E₀ c_inv S_cut = S_set.indicator F0 := by
    ext p; unfold hypCutIntegrand
    by_cases h : S_cut ≤ |sQuadReal p.2 p.1|
    · have hm : p ∈ S_set := h
      simp [hm, h, F0, H]
    · have hm : p ∉ S_set := h
      simp [hm, h]
  have hmeas : Measurable (hypCutIntegrand B E₀ c_inv S_cut) := by
    rw [hind_eq]; exact hF0_meas.indicator hS_meas
  have hdom_meas : MeasurableSet (shavedXZDomain B) := by
    rw [← biUnion_contDyadXZBox_eq_shavedXZDomain hB]
    exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_contDyadXZBox _ _ _ _)
  obtain ⟨hom_int, _⟩ := setIntegral_shavedXZDomain_omegaZeroArea_le hB
  have hInt : IntegrableOn (hypCutIntegrand B E₀ c_inv S_cut) (shavedXZDomain B) volume := by
    refine Integrable.mono' hom_int hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hdom_meas] with p hp
    have hZ_pos : 0 < realNorm2 p.2 := lt_of_le_of_lt (Nat.cast_nonneg _) hp.2.2.2.2.1
    rw [Real.norm_eq_abs]
    unfold hypCutIntegrand
    split_ifs with hsc hs1 hs1'
    · have hs_ne : sQuadReal p.2 p.1 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hs1; linarith
      rw [abs_of_nonneg (normShavedYArea_nonneg B H _ p.1 p.2)]
      exact normShavedYArea_le_omegaZeroArea B H _ p.1 p.2
        (volume_omegaZeroSet_ne_top H hZ_pos hs_ne)
    · exact False.elim (hs1 (hS1.trans hsc))
    · rw [abs_zero]; exact omegaZeroArea_nonneg H p.1 p.2
    · rw [abs_zero]
  refine ⟨hInt, ?_⟩
  rw [setIntegral_shavedXZDomain_eq_sum_dyad hB hInt]
  refine Finset.sum_congr rfl fun jk _ => ?_
  rw [hind_eq, MeasureTheory.setIntegral_indicator hS_meas]
  rfl

/-- Extending the inner summation cap in `contHypBranchesBox` from `hypNMax X_hi Z_hi (hypM0 k g)`
to the box-independent cap `N_glob B` is exact (`contHypInt = 0` for `n > hypNMax`). -/
private lemma contHypBranchesBox_eq_sum_N_glob {B : ℝ} (hB : Real.exp 32 ≤ B)
    (jk : ℕ × ℕ) {k g : ℕ} (hk : 1 ≤ k) (hg : 1 ≤ g) :
    let X_lo := xDyadPt B jk.1
    let X_hi := xDyadPt B (jk.1 + 1)
    let Z_lo := zDyadPt B jk.2
    let Z_hi := zDyadPt B (jk.2 + 1)
    let M₀ := hypM0 k g
    contHypBranchesBox B X_lo X_hi Z_lo Z_hi k g =
      (1 / (k : ℝ)) *
        ((∑ e₁ ∈ Finset.Icc 1 (N_glob B),
            xzLocalDensity (M₀ * e₁) *
              contHypInt B X_lo X_hi Z_lo Z_hi
                ((dyPrime k g * e₁ : ℕ) : ℝ) 0 ((M₀ * e₁ ^ 2 : ℕ) : ℝ)) +
         (∑ q₁ ∈ Finset.Icc 1 (N_glob B),
            xzLocalDensity (M₀ * q₁) *
              contHypInt B X_lo X_hi Z_lo Z_hi
                0 (1 / ((k * q₁ : ℕ) : ℝ)) ((M₀ * q₁ * (q₁ + 1) : ℕ) : ℝ))) := by
  intro X_lo X_hi Z_lo Z_hi M₀
  unfold contHypBranchesBox
  by_cases hact : X_lo < X_hi ∧ Z_lo < Z_hi
  · obtain ⟨_, _, hX_B⟩ := xDyadPt_step_props B hact.1
    obtain ⟨_, _, hZ_B⟩ := zDyadPt_step_props B hact.2
    have hM₀_pos : 1 ≤ M₀ := hypM0_pos hk hg
    have hH1 : 1 ≤ Nat.floor B :=
      Nat.floor_pos.mpr (le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB))
    have hN_le : hypNMax X_hi Z_hi M₀ ≤ N_glob B := by
      unfold hypNMax N_glob
      have h1 : (2 * X_hi ^ 2 * Z_hi) / M₀ ≤ (2 * (Nat.floor B) ^ 2) * (2 * (Nat.floor B) ^ 2) := by
        have ha : (2 * X_hi ^ 2 * Z_hi) / M₀ ≤ 2 * X_hi ^ 2 * Z_hi := Nat.div_le_self _ _
        have hb : 2 * X_hi ^ 2 * Z_hi ≤ 2 * (Nat.floor B) ^ 2 * (Nat.floor B) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hX_B 2)) hZ_B
        have hc : 2 * (Nat.floor B) ^ 2 * (Nat.floor B) ≤
            (2 * (Nat.floor B) ^ 2) * (2 * (Nat.floor B) ^ 2) := by
          have : Nat.floor B ≤ 2 * (Nat.floor B) ^ 2 := by nlinarith only [hH1]
          exact Nat.mul_le_mul_left _ this
        exact ha.trans (hb.trans hc)
      exact (Nat.sqrt_le_sqrt h1).trans (by rw [Nat.sqrt_eq])
    -- Whenever `M₀ * n ^ 2 ≤ S_cut` and `hypNMax X_hi Z_hi M₀ < n`, `contHypInt = 0`
    have hvanish : ∀ n : ℕ, hypNMax X_hi Z_hi M₀ < n →
        ∀ E₀ c_inv S_cut : ℝ, ((M₀ * n ^ 2 : ℕ) : ℝ) ≤ S_cut →
          contHypInt B X_lo X_hi Z_lo Z_hi E₀ c_inv S_cut = 0 := by
      intro n hgt E₀ c_inv S_cut hScut
      have hlt_sq : (2 * X_hi ^ 2 * Z_hi) / M₀ < n ^ 2 := by
        by_contra hge
        have hsq_le : n * n ≤ (2 * X_hi ^ 2 * Z_hi) / M₀ := by
          rw [← sq]; exact not_lt.mp hge
        have hle : n ≤ hypNMax X_hi Z_hi M₀ := Nat.le_sqrt.mpr hsq_le
        exact not_le_of_gt hgt hle
      have hlt_mul : 2 * X_hi ^ 2 * Z_hi < M₀ * n ^ 2 := by
        rw [mul_comm M₀ (n ^ 2)]; exact (Nat.div_lt_iff_lt_mul hM₀_pos).mp hlt_sq
      have hemp : (contDyadXZBox X_lo X_hi Z_lo Z_hi) ∩
          { p | S_cut ≤ |sQuadReal p.2 p.1| } = ∅ := by
        ext ⟨ξ, ζ⟩
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        rintro ⟨_, _, _, hξ_hi, _, hζ_hi⟩ hS_le
        have hs_le : |sQuadReal ζ ξ| ≤ ((2 * X_hi ^ 2 * Z_hi : ℕ) : ℝ) := by
          calc |sQuadReal ζ ξ|
              ≤ 2 * realNorm2 ζ * ((realNorm2 ξ) ^ 2) := abs_sQuadReal_le ζ ξ
            _ ≤ 2 * (Z_hi : ℝ) * ((X_hi : ℝ) ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hζ_hi zero_le_two)
                  (pow_le_pow_left₀ (realNorm2_nonneg ξ) hξ_hi 2)
                  (sq_nonneg _) (by positivity)
            _ = ((2 * X_hi ^ 2 * Z_hi : ℕ) : ℝ) := by push_cast; ring
        have hlt_r : ((2 * X_hi ^ 2 * Z_hi : ℕ) : ℝ) < ((M₀ * n ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hlt_mul
        linarith
      unfold contHypInt
      rw [hemp, MeasureTheory.setIntegral_empty]
    have hunion : Finset.Icc 1 (N_glob B) =
        Finset.Icc 1 (hypNMax X_hi Z_hi M₀) ∪ Finset.Ioc (hypNMax X_hi Z_hi M₀) (N_glob B) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (hypNMax X_hi Z_hi M₀))
        (Finset.Ioc (hypNMax X_hi Z_hi M₀) (N_glob B)) := by
      rw [Finset.disjoint_left]; intro n h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    congr 1; congr 1
    · rw [hunion, Finset.sum_union hdisj]
      have hz : (∑ e₁ ∈ Finset.Ioc (hypNMax X_hi Z_hi M₀) (N_glob B),
          xzLocalDensity (M₀ * e₁) *
            contHypInt B X_lo X_hi Z_lo Z_hi
              ((dyPrime k g * e₁ : ℕ) : ℝ) 0 ((M₀ * e₁ ^ 2 : ℕ) : ℝ)) = 0 :=
        Finset.sum_eq_zero fun e₁ he₁ => by
          rw [hvanish e₁ (Finset.mem_Ioc.mp he₁).1 _ _ _ le_rfl, mul_zero]
      rw [hz, add_zero]
    · rw [hunion, Finset.sum_union hdisj]
      have hz : (∑ q₁ ∈ Finset.Ioc (hypNMax X_hi Z_hi M₀) (N_glob B),
          xzLocalDensity (M₀ * q₁) *
            contHypInt B X_lo X_hi Z_lo Z_hi
              0 (1 / ((k * q₁ : ℕ) : ℝ)) ((M₀ * q₁ * (q₁ + 1) : ℕ) : ℝ)) = 0 :=
        Finset.sum_eq_zero fun q₁ hq₁ => by
          have hle : ((M₀ * q₁ ^ 2 : ℕ) : ℝ) ≤ ((M₀ * q₁ * (q₁ + 1) : ℕ) : ℝ) := by
            have : M₀ * q₁ ^ 2 ≤ M₀ * q₁ * (q₁ + 1) := by
              rw [sq, ← mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_succ _)
            exact_mod_cast this
          rw [hvanish q₁ (Finset.mem_Ioc.mp hq₁).1 _ _ _ hle, mul_zero]
      rw [hz, add_zero]
  · have hcont_empty : contDyadXZBox X_lo X_hi Z_lo Z_hi = ∅ := by
      ext ⟨ξ, ζ⟩; simp only [contDyadXZBox, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hx1, hx2, hz1, hz2⟩
      exact hact ⟨by exact_mod_cast lt_of_lt_of_le hx1 hx2,
                  by exact_mod_cast lt_of_lt_of_le hz1 hz2⟩
    unfold contHypInt
    simp [hcont_empty]

/-- **Step 3.2**: Recombining all `(dyadSteps B)²` dyadic hyperbola integrals over `shavedXZDomain B`,
expanding `xzLocalDensity (M₀ * n)` into exact divisors `d ∈ [1, D_glob B]` with **zero** divisor-truncation
error, and applying `abs_contHypBranches_sub_yScaleIntegral_le` + `sum_triples_lcm_all_le`. -/
private lemma abs_dyadContHyp_sub_boxSieve_cone_le {B : ℝ} (hB : Real.exp 32 ≤ B) :
    |(∑ jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B),
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          ∑ g ∈ Finset.Icc 1 (L_y B),
            (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
              contHypBranchesBox B
                (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
                (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) k g) -
      (primLatConst ^ 2 *
        ∑ t ∈ boxSieveTriples B,
          ((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
            sieveDirichletCoeff t.2.2) /
            ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))) *
        shavedConeIntegral B| ≤
      (440 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * ((Real.log B) ^ 2) := by
  let Grid := Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B)
  let H := (Nat.floor B : ℝ)
  have hH1 : 1 ≤ Nat.floor B :=
    Nat.floor_pos.mpr (le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB))
  -- Step A: Replace `hypNMax` by `N_glob B`, pull `jk ∈ Grid` inside, and recombine each `contHypInt`
  -- over `shavedXZDomain B` into a single integral `∫ p in shavedXZDomain B, F_sum p`.
  let term_kg (k g : ℕ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
    ((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g * (1 / (k : ℝ))) *
      ((∑ n ∈ Finset.Icc 1 (N_glob B),
          xzLocalDensity (hypM0 k g * n) *
            hypCutIntegrand B ((dyPrime k g * n : ℕ) : ℝ) 0 ((hypM0 k g * n ^ 2 : ℕ) : ℝ) p) +
       (∑ n ∈ Finset.Icc 1 (N_glob B),
          xzLocalDensity (hypM0 k g * n) *
            hypCutIntegrand B 0 (1 / ((k * n : ℕ) : ℝ)) ((hypM0 k g * n * (n + 1) : ℕ) : ℝ) p))
  have hkg_int_and_eq : ∀ k ∈ Finset.Icc 1 (K_mob B), ∀ g ∈ Finset.Icc 1 (L_y B),
      IntegrableOn (term_kg k g) (shavedXZDomain B) volume ∧
      (∑ jk ∈ Grid,
        (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
          contHypBranchesBox B
            (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
            (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) k g) =
        ∫ p in shavedXZDomain B, term_kg k g p := by
    intro k hk g hg
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hg1 := (Finset.mem_Icc.mp hg).1
    have hM₀_pos : 1 ≤ hypM0 k g := hypM0_pos hk1 hg1
    have h1_props : ∀ n ∈ Finset.Icc 1 (N_glob B),
        IntegrableOn
          (fun p => xzLocalDensity (hypM0 k g * n) *
            hypCutIntegrand B ((dyPrime k g * n : ℕ) : ℝ) 0 ((hypM0 k g * n ^ 2 : ℕ) : ℝ) p)
          (shavedXZDomain B) volume ∧
        (∑ jk ∈ Grid,
          xzLocalDensity (hypM0 k g * n) *
            contHypInt B (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
              (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1))
              ((dyPrime k g * n : ℕ) : ℝ) 0 ((hypM0 k g * n ^ 2 : ℕ) : ℝ)) =
          ∫ p in shavedXZDomain B,
            xzLocalDensity (hypM0 k g * n) *
              hypCutIntegrand B ((dyPrime k g * n : ℕ) : ℝ) 0 ((hypM0 k g * n ^ 2 : ℕ) : ℝ) p := by
      intro n hn
      have hS1 : (1 : ℝ) ≤ ((hypM0 k g * n ^ 2 : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.mul_pos hM₀_pos (Nat.pow_pos (Finset.mem_Icc.mp hn).1))
      obtain ⟨hi, heq⟩ := sum_dyad_contHypInt_eq_setIntegral hB _ _ _ hS1
      refine ⟨hi.const_mul _, ?_⟩
      rw [← Finset.mul_sum, heq, ← MeasureTheory.integral_const_mul]
    have h2_props : ∀ n ∈ Finset.Icc 1 (N_glob B),
        IntegrableOn
          (fun p => xzLocalDensity (hypM0 k g * n) *
            hypCutIntegrand B 0 (1 / ((k * n : ℕ) : ℝ)) ((hypM0 k g * n * (n + 1) : ℕ) : ℝ) p)
          (shavedXZDomain B) volume ∧
        (∑ jk ∈ Grid,
          xzLocalDensity (hypM0 k g * n) *
            contHypInt B (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
              (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1))
              0 (1 / ((k * n : ℕ) : ℝ)) ((hypM0 k g * n * (n + 1) : ℕ) : ℝ)) =
          ∫ p in shavedXZDomain B,
            xzLocalDensity (hypM0 k g * n) *
              hypCutIntegrand B 0 (1 / ((k * n : ℕ) : ℝ)) ((hypM0 k g * n * (n + 1) : ℕ) : ℝ) p := by
      intro n hn
      have hS1 : (1 : ℝ) ≤ ((hypM0 k g * n * (n + 1) : ℕ) : ℝ) :=
        Nat.one_le_cast.mpr (Nat.mul_pos (Nat.mul_pos hM₀_pos (Finset.mem_Icc.mp hn).1) (Nat.succ_pos n))
      obtain ⟨hi, heq⟩ := sum_dyad_contHypInt_eq_setIntegral hB _ _ _ hS1
      refine ⟨hi.const_mul _, ?_⟩
      rw [← Finset.mul_sum, heq, ← MeasureTheory.integral_const_mul]
    have hInt1 : IntegrableOn
        (fun p => ∑ n ∈ Finset.Icc 1 (N_glob B),
          xzLocalDensity (hypM0 k g * n) *
            hypCutIntegrand B ((dyPrime k g * n : ℕ) : ℝ) 0 ((hypM0 k g * n ^ 2 : ℕ) : ℝ) p)
        (shavedXZDomain B) volume :=
      MeasureTheory.integrable_finsetSum _ fun n hn => (h1_props n hn).1
    have hInt2 : IntegrableOn
        (fun p => ∑ n ∈ Finset.Icc 1 (N_glob B),
          xzLocalDensity (hypM0 k g * n) *
            hypCutIntegrand B 0 (1 / ((k * n : ℕ) : ℝ)) ((hypM0 k g * n * (n + 1) : ℕ) : ℝ) p)
        (shavedXZDomain B) volume :=
      MeasureTheory.integrable_finsetSum _ fun n hn => (h2_props n hn).1
    have hInt_kg : IntegrableOn (term_kg k g) (shavedXZDomain B) volume :=
      (hInt1.add hInt2).const_mul _
    refine ⟨hInt_kg, ?_⟩
    have hbox_rw : ∀ jk ∈ Grid,
        (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
          contHypBranchesBox B
            (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
            (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) k g =
        ((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g * (1 / (k : ℝ))) *
          ((∑ n ∈ Finset.Icc 1 (N_glob B),
              xzLocalDensity (hypM0 k g * n) *
                contHypInt B (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
                  (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1))
                  ((dyPrime k g * n : ℕ) : ℝ) 0 ((hypM0 k g * n ^ 2 : ℕ) : ℝ)) +
           (∑ n ∈ Finset.Icc 1 (N_glob B),
              xzLocalDensity (hypM0 k g * n) *
                contHypInt B (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
                  (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1))
                  0 (1 / ((k * n : ℕ) : ℝ)) ((hypM0 k g * n * (n + 1) : ℕ) : ℝ))) := by
      intro jk _
      rw [contHypBranchesBox_eq_sum_N_glob hB jk hk1 hg1]
      ring
    rw [Finset.sum_congr rfl hbox_rw, ← Finset.mul_sum, Finset.sum_add_distrib,
        Finset.sum_comm (s := Grid), Finset.sum_comm (s := Grid) (t := Finset.Icc 1 (N_glob B)),
        Finset.sum_congr rfl (fun n hn => (h1_props n hn).2),
        Finset.sum_congr rfl (fun n hn => (h2_props n hn).2),
        ← MeasureTheory.integral_finsetSum _ (fun n hn => (h1_props n hn).1),
        ← MeasureTheory.integral_finsetSum _ (fun n hn => (h2_props n hn).1),
        ← MeasureTheory.integral_add hInt1 hInt2,
        ← MeasureTheory.integral_const_mul]
  let F_sum (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
    ∑ k ∈ Finset.Icc 1 (K_mob B), ∑ g ∈ Finset.Icc 1 (L_y B), term_kg k g p
  have hF_int : IntegrableOn F_sum (shavedXZDomain B) volume :=
    MeasureTheory.integrable_finsetSum _ fun k hk =>
      MeasureTheory.integrable_finsetSum _ fun g hg => (hkg_int_and_eq k hk g hg).1
  have hlhs_eq :
      (∑ jk ∈ Grid,
        ∑ k ∈ Finset.Icc 1 (K_mob B),
          ∑ g ∈ Finset.Icc 1 (L_y B),
            (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
              contHypBranchesBox B
                (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
                (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) k g) =
      ∫ p in shavedXZDomain B, F_sum p := by
    rw [Finset.sum_comm]
    have h1 : ∀ k ∈ Finset.Icc 1 (K_mob B),
        (∑ jk ∈ Grid, ∑ g ∈ Finset.Icc 1 (L_y B),
          (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
            contHypBranchesBox B
              (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
              (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) k g) =
        ∫ p in shavedXZDomain B, ∑ g ∈ Finset.Icc 1 (L_y B), term_kg k g p := by
      intro k hk
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun g hg => (hkg_int_and_eq k hk g hg).2),
          ← MeasureTheory.integral_finsetSum _ (fun g hg => (hkg_int_and_eq k hk g hg).1)]
    rw [Finset.sum_congr rfl h1,
        ← MeasureTheory.integral_finsetSum _
          (fun k hk => MeasureTheory.integrable_finsetSum _ fun g hg => (hkg_int_and_eq k hk g hg).1)]
  let C_box : ℝ :=
    primLatConst ^ 2 *
      ∑ t ∈ boxSieveTriples B,
        ((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
          sieveDirichletCoeff t.2.2) /
          ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))
  obtain ⟨hy_int, _, _⟩ := integrableOn_shavedXZDomain_yScaleIntegral_and_le hB
  have hrhs_eq :
      C_box * shavedConeIntegral B =
        ∫ p in shavedXZDomain B, C_box * yScaleIntegral B p.1 p.2 := by
    unfold shavedConeIntegral
    exact (MeasureTheory.integral_const_mul C_box _).symm
  rw [hlhs_eq, hrhs_eq, ← MeasureTheory.integral_sub hF_int (hy_int.const_mul C_box)]
  -- Step B: Pointwise bound on `|F_sum p - C_box * yScaleIntegral B p.1 p.2|` on `shavedXZDomain B`
  have hpt_err : ∀ p ∈ shavedXZDomain B,
      |F_sum p - C_box * yScaleIntegral B p.1 p.2| ≤
        (440 * divisorsPow16Const) *
          (if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea H p.1 p.2 else 0) := by
    rintro ⟨ξ, ζ⟩ ⟨_, _, _, hξ_hi, hζ_lo, hζ_hi⟩
    have hZ_pos : 0 < realNorm2 ζ := lt_of_le_of_lt (Nat.cast_nonneg _) hζ_lo
    -- Expand `term_kg k g (ξ, ζ)` across `d ∈ Icc 1 (D_glob B)` and reindex `n = q_d * n'`
    have hterm_kg_eq : ∀ k ∈ Finset.Icc 1 (K_mob B), ∀ g ∈ Finset.Icc 1 (L_y B),
        term_kg k g (ξ, ζ) =
          ∑ d ∈ Finset.Icc 1 (D_glob B),
            (primLatConst ^ 2 *
              (((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
                sieveDirichletCoeff d) /
                ((k : ℝ) * ((Nat.lcm (Nat.lcm k g) d : ℕ) : ℝ)))) *
              ((∑ n' ∈ Finset.Icc 1 (N_glob B / (d / Nat.gcd (hypM0 k g) d)),
                  if ((hypM0 k g * ((d / Nat.gcd (hypM0 k g) d) * n') ^ 2 : ℕ) : ℝ) ≤ |sQuadReal ζ ξ| then
                    (1 / (n' : ℝ)) *
                      normShavedYArea B H (((dyPrime k g * (d / Nat.gcd (hypM0 k g) d) * n' : ℕ) : ℝ)) ξ ζ
                  else 0) +
               (∑ n' ∈ Finset.Icc 1 (N_glob B / (d / Nat.gcd (hypM0 k g) d)),
                  if ((hypM0 k g * ((d / Nat.gcd (hypM0 k g) d) * n') *
                        ((d / Nat.gcd (hypM0 k g) d) * n' + 1) : ℕ) : ℝ) ≤ |sQuadReal ζ ξ| then
                    (1 / (n' : ℝ)) *
                      normShavedYArea B H (|sQuadReal ζ ξ| / (((k * (d / Nat.gcd (hypM0 k g) d) * n' : ℕ) : ℝ))) ξ ζ
                  else 0)) := by
      intro k hk g hg
      obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk
      obtain ⟨hg1, hg_hi⟩ := Finset.mem_Icc.mp hg
      let M₀ := hypM0 k g
      have hM₀_pos : 1 ≤ M₀ := hypM0_pos hk1 hg1
      have hM₀_le : M₀ ≤ K_mob B * L_y B := by
        dsimp [M₀, hypM0, dyPrime]
        rw [mul_comm]
        exact Nat.mul_le_mul hk_hi ((Nat.div_le_self g _).trans hg_hi)
      -- Exact divisor expansion of `xzLocalDensity (M₀ * n)` over `d ∈ Icc 1 (D_glob B)`
      have hdens_exp : ∀ n ∈ Finset.Icc 1 (N_glob B),
          xzLocalDensity (M₀ * n) =
            (primLatConst ^ 2 / ((M₀ * n : ℕ) : ℝ)) *
              ∑ d ∈ Finset.Icc 1 (D_glob B),
                if d ∣ M₀ * n then sieveDirichletCoeff d else 0 := by
        intro n hn
        obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn
        have hMn_pos : 1 ≤ M₀ * n := Nat.mul_pos hM₀_pos hn1
        have hMn_le : M₀ * n ≤ D_glob B := by
          unfold D_glob; exact Nat.mul_le_mul hM₀_le hn_hi
        unfold xzLocalDensity
        have hne : M₀ * n ≠ 0 := by omega
        simp only [hne, ↓reduceIte, prod_primeFactors_div_add_one_eq_sum_divisors hMn_pos]
        congr 1
        rw [← Finset.sum_filter]
        congr 1
        ext d
        simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, hne, ne_eq, not_false_eq_true, and_true]
        refine ⟨fun hdvd => ⟨⟨Nat.pos_of_dvd_of_pos hdvd hMn_pos, (Nat.le_of_dvd hMn_pos hdvd).trans hMn_le⟩, hdvd⟩,
          fun h => h.2⟩
      -- Divisibility reindexing helper for any `W : ℕ → ℝ`
      have hreindex : ∀ (W : ℕ → ℝ),
          (∑ n ∈ Finset.Icc 1 (N_glob B), xzLocalDensity (M₀ * n) * W n) =
            ∑ d ∈ Finset.Icc 1 (D_glob B),
              (primLatConst ^ 2 * sieveDirichletCoeff d / ((Nat.lcm (Nat.lcm k g) d : ℕ) : ℝ)) *
                ∑ n' ∈ Finset.Icc 1 (N_glob B / (d / Nat.gcd M₀ d)),
                  (1 / (n' : ℝ)) * W ((d / Nat.gcd M₀ d) * n') := by
        intro W
        have h1 : ∀ n ∈ Finset.Icc 1 (N_glob B),
            xzLocalDensity (M₀ * n) * W n =
              ∑ d ∈ Finset.Icc 1 (D_glob B),
                if d ∣ M₀ * n then
                  (primLatConst ^ 2 * sieveDirichletCoeff d / ((M₀ * n : ℕ) : ℝ)) * W n
                else 0 := by
          intro n hn
          rw [hdens_exp n hn, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => ?_
          split_ifs <;> ring
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 := (Finset.mem_Icc.mp hd).1
        let g₀ := Nat.gcd M₀ d
        let q_d := d / g₀
        have hg₀_pos : 1 ≤ g₀ := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₀ d) hM₀_pos
        have hqd_pos : 1 ≤ q_d := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_right M₀ d)) hg₀_pos
        -- `M₀ * q_d = lcm(lcm(k, g), d)`
        have hM₀_eq_lcm : M₀ = Nat.lcm k g := by
          have hgk : Nat.gcd g k * M₀ = g * k := by
            dsimp [M₀, hypM0, dyPrime]; rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left g k)]
          rw [Nat.lcm_comm k g]
          exact Nat.eq_of_mul_eq_mul_left
            (Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left g k) hg1) (hgk.trans (Nat.gcd_mul_lcm g k).symm)
        have hMqd_eq_L : M₀ * q_d = Nat.lcm (Nat.lcm k g) d := by
          have hmd : g₀ * (M₀ * q_d) = M₀ * d := by
            dsimp [q_d, g₀]
            calc Nat.gcd M₀ d * (M₀ * (d / Nat.gcd M₀ d))
                = M₀ * (Nat.gcd M₀ d * (d / Nat.gcd M₀ d)) := by ring
              _ = M₀ * d := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right M₀ d)]
          have heq : M₀ * q_d = Nat.lcm M₀ d :=
            Nat.eq_of_mul_eq_mul_left hg₀_pos (hmd.trans (Nat.gcd_mul_lcm M₀ d).symm)
          rw [heq, hM₀_eq_lcm]
        -- `d ∣ M₀ * n ↔ q_d ∣ n`
        have hdvd_iff : ∀ n : ℕ, d ∣ M₀ * n ↔ q_d ∣ n := fun n => by
          let M₀' := M₀ / g₀
          have hcop : Nat.Coprime M₀' q_d := Nat.coprime_div_gcd_div_gcd hg₀_pos
          have hd_eq : g₀ * q_d = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right M₀ d)
          have hM_eq : g₀ * M₀' = M₀ := Nat.mul_div_cancel' (Nat.gcd_dvd_left M₀ d)
          refine ⟨fun h => ?_, fun ⟨n', hn'⟩ => ⟨M₀' * n', by rw [← hM_eq, hn']; nth_rw 1 [← hd_eq]; ring⟩⟩
          rw [← hd_eq, ← hM_eq, mul_assoc] at h
          exact hcop.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg₀_pos h)
        rw [← Finset.sum_filter, Finset.mul_sum]
        refine (Finset.sum_bij (fun n' _ => q_d * n') ?_ ?_ ?_ ?_).symm
        · intro n' hn'
          obtain ⟨hn'1, hn'_hi⟩ := Finset.mem_Icc.mp hn'
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hqd_pos hn'1,
              (mul_comm q_d n' ▸ (Nat.le_div_iff_mul_le hqd_pos).mp hn'_hi)⟩,
             (hdvd_iff _).mpr ⟨n', rfl⟩⟩
        · intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left hqd_pos hab
        · intro n hn
          obtain ⟨hn_Icc, hdvd⟩ := Finset.mem_filter.mp hn
          obtain ⟨n', rfl⟩ := (hdvd_iff n).mp hdvd
          obtain ⟨hn1, hn_hi⟩ := Finset.mem_Icc.mp hn_Icc
          have hn'1 : 1 ≤ n' := by
            by_contra h0; have hz : n' = 0 := by omega
            rw [hz, mul_zero] at hn1; omega
          exact ⟨n', Finset.mem_Icc.mpr ⟨hn'1,
            (Nat.le_div_iff_mul_le hqd_pos).mpr (by rw [mul_comm]; exact hn_hi)⟩, rfl⟩
        · intro n' hn'
          have hn'_pos : (0 : ℝ) < (n' : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn').1
          have hL_pos : (0 : ℝ) < ((Nat.lcm (Nat.lcm k g) d : ℕ) : ℝ) := by
            rw [← hMqd_eq_L]; exact_mod_cast Nat.mul_pos hM₀_pos hqd_pos
          have hcast : ((M₀ * (q_d * n') : ℕ) : ℝ) = ((Nat.lcm (Nat.lcm k g) d : ℕ) : ℝ) * (n' : ℝ) := by
            rw [← mul_assoc, hMqd_eq_L]; push_cast; rfl
          rw [hcast]
          dsimp only [q_d, g₀]
          field_simp [hL_pos.ne', hn'_pos.ne']
      dsimp only [term_kg]
      rw [hreindex (fun n => hypCutIntegrand B ((dyPrime k g * n : ℕ) : ℝ) 0 ((M₀ * n ^ 2 : ℕ) : ℝ) (ξ, ζ)),
          hreindex (fun n => hypCutIntegrand B 0 (1 / ((k * n : ℕ) : ℝ)) ((M₀ * n * (n + 1) : ℕ) : ℝ) (ξ, ζ)),
          ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      let q_d := d / Nat.gcd M₀ d
      have hb1 : ∀ n' ∈ Finset.Icc 1 (N_glob B / q_d),
          (1 / (n' : ℝ)) *
            hypCutIntegrand B ((dyPrime k g * (q_d * n') : ℕ) : ℝ) 0
              ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) (ξ, ζ) =
          if ((M₀ * (q_d * n') ^ 2 : ℕ) : ℝ) ≤ |sQuadReal ζ ξ| then
            (1 / (n' : ℝ)) * normShavedYArea B H (((dyPrime k g * q_d * n' : ℕ) : ℝ)) ξ ζ
          else 0 := by
        intro n' _
        dsimp only [hypCutIntegrand, hypScaleE]
        rw [mul_ite, mul_zero, zero_mul, add_zero,
            show dyPrime k g * (q_d * n') = dyPrime k g * q_d * n' from (mul_assoc _ _ _).symm]
      have hb2 : ∀ n' ∈ Finset.Icc 1 (N_glob B / q_d),
          (1 / (n' : ℝ)) *
            hypCutIntegrand B 0 (1 / ((k * (q_d * n') : ℕ) : ℝ))
              ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) (ξ, ζ) =
          if ((M₀ * (q_d * n') * (q_d * n' + 1) : ℕ) : ℝ) ≤ |sQuadReal ζ ξ| then
            (1 / (n' : ℝ)) *
              normShavedYArea B H (|sQuadReal ζ ξ| / (((k * q_d * n' : ℕ) : ℝ))) ξ ζ
          else 0 := by
        intro n' _
        dsimp only [hypCutIntegrand, hypScaleE]
        rw [mul_ite, mul_zero, zero_add, one_div_mul_eq_div (((k * (q_d * n') : ℕ) : ℝ)),
            show k * (q_d * n') = k * q_d * n' from (mul_assoc k q_d n').symm]
      rw [Finset.sum_congr rfl hb1, Finset.sum_congr rfl hb2]
      ring
    -- Rewrite `F_sum (ξ, ζ) - C_box * yScaleIntegral B ξ ζ` as a single sum over `boxSieveTriples B`
    have hdiff_triples :
        F_sum (ξ, ζ) - C_box * yScaleIntegral B ξ ζ =
          ∑ t ∈ boxSieveTriples B,
            (primLatConst ^ 2 *
              (((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
                sieveDirichletCoeff t.2.2) /
                ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)))) *
              (((∑ n' ∈ Finset.Icc 1 (N_glob B / (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2)),
                  if ((hypM0 t.1 t.2.1 * ((t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n') ^ 2 : ℕ) : ℝ) ≤
                      |sQuadReal ζ ξ| then
                    (1 / (n' : ℝ)) *
                      normShavedYArea B H
                        (((dyPrime t.1 t.2.1 * (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n' : ℕ) : ℝ)) ξ ζ
                  else 0) +
                (∑ n' ∈ Finset.Icc 1 (N_glob B / (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2)),
                  if ((hypM0 t.1 t.2.1 * ((t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n') *
                        ((t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n' + 1) : ℕ) : ℝ) ≤
                      |sQuadReal ζ ξ| then
                    (1 / (n' : ℝ)) *
                      normShavedYArea B H
                        (|sQuadReal ζ ξ| / (((t.1 * (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n' : ℕ) : ℝ))) ξ ζ
                  else 0)) -
               yScaleIntegral B ξ ζ) := by
      have hF_prod :
          F_sum (ξ, ζ) =
            ∑ t ∈ boxSieveTriples B,
              (primLatConst ^ 2 *
                (((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
                  sieveDirichletCoeff t.2.2) /
                  ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)))) *
                ((∑ n' ∈ Finset.Icc 1 (N_glob B / (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2)),
                    if ((hypM0 t.1 t.2.1 * ((t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n') ^ 2 : ℕ) : ℝ) ≤
                        |sQuadReal ζ ξ| then
                      (1 / (n' : ℝ)) *
                        normShavedYArea B H
                          (((dyPrime t.1 t.2.1 * (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n' : ℕ) : ℝ)) ξ ζ
                    else 0) +
                 (∑ n' ∈ Finset.Icc 1 (N_glob B / (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2)),
                    if ((hypM0 t.1 t.2.1 * ((t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n') *
                          ((t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n' + 1) : ℕ) : ℝ) ≤
                        |sQuadReal ζ ξ| then
                      (1 / (n' : ℝ)) *
                        normShavedYArea B H
                          (|sQuadReal ζ ξ| / (((t.1 * (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n' : ℕ) : ℝ))) ξ ζ
                    else 0)) := by
        dsimp only [F_sum, boxSieveTriples]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Finset.sum_product]
        exact Finset.sum_congr rfl fun g hg => hterm_kg_eq k hk g hg
      have hC_prod :
          C_box * yScaleIntegral B ξ ζ =
            ∑ t ∈ boxSieveTriples B,
              (primLatConst ^ 2 *
                (((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
                  sieveDirichletCoeff t.2.2) /
                  ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)))) *
                yScaleIntegral B ξ ζ := by
        dsimp only [C_box]
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hF_prod, hC_prod, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => (mul_sub _ _ _).symm
    rw [hdiff_triples]
    let Ω_ind : ℝ := if 1 ≤ |sQuadReal ζ ξ| then omegaZeroArea H ξ ζ else 0
    have hΩ_nn : 0 ≤ Ω_ind := by
      dsimp only [Ω_ind]; split_ifs
      · exact omegaZeroArea_nonneg H ξ ζ
      · exact le_rfl
    have hpt_t : ∀ t ∈ boxSieveTriples B,
        |(primLatConst ^ 2 *
            (((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
              sieveDirichletCoeff t.2.2) /
              ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)))) *
          (((∑ n' ∈ Finset.Icc 1 (N_glob B / (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2)),
              if ((hypM0 t.1 t.2.1 * ((t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n') ^ 2 : ℕ) : ℝ) ≤
                  |sQuadReal ζ ξ| then
                (1 / (n' : ℝ)) *
                  normShavedYArea B H
                    (((dyPrime t.1 t.2.1 * (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n' : ℕ) : ℝ)) ξ ζ
              else 0) +
            (∑ n' ∈ Finset.Icc 1 (N_glob B / (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2)),
              if ((hypM0 t.1 t.2.1 * ((t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n') *
                    ((t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n' + 1) : ℕ) : ℝ) ≤
                  |sQuadReal ζ ξ| then
                (1 / (n' : ℝ)) *
                  normShavedYArea B H
                    (|sQuadReal ζ ξ| / (((t.1 * (t.2.2 / Nat.gcd (hypM0 t.1 t.2.1) t.2.2) * n' : ℕ) : ℝ))) ξ ζ
              else 0)) -
           yScaleIntegral B ξ ζ)| ≤
        (8 * ((13 + 2 * Real.log ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)) /
          ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) *
            ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)))) * Ω_ind := by
      rintro ⟨k, g, d⟩ ht
      obtain ⟨hk_mem, hgd_mem⟩ := Finset.mem_product.mp ht
      obtain ⟨hg_mem, hd_mem⟩ := Finset.mem_product.mp hgd_mem
      have hk1 := (Finset.mem_Icc.mp hk_mem).1
      have hg1 := (Finset.mem_Icc.mp hg_mem).1
      have hd1 := (Finset.mem_Icc.mp hd_mem).1
      dsimp only
      let M₀ := hypM0 k g
      let q_d := d / Nat.gcd M₀ d
      have hM₀_pos : 1 ≤ M₀ := hypM0_pos hk1 hg1
      have hgcd_pos : 1 ≤ Nat.gcd M₀ d := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left M₀ d) hM₀_pos
      have hqd_pos : 1 ≤ q_d := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_right M₀ d)) hgcd_pos
      -- Verify `|sQuadReal ζ ξ| < M₀ * (q_d * (N_glob B / q_d + 1)) ^ 2`
      have hcap : |sQuadReal ζ ξ| <
          ((M₀ * (q_d * (N_glob B / q_d + 1)) ^ 2 : ℕ) : ℝ) := by
        have hs_le : |sQuadReal ζ ξ| ≤ ((2 * (Nat.floor B) ^ 3 : ℕ) : ℝ) := by
          calc |sQuadReal ζ ξ|
              ≤ 2 * realNorm2 ζ * ((realNorm2 ξ) ^ 2) := abs_sQuadReal_le ζ ξ
            _ ≤ 2 * (Nat.floor B : ℝ) * ((Nat.floor B : ℝ) ^ 2) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hζ_hi zero_le_two)
                  (pow_le_pow_left₀ (realNorm2_nonneg ξ) hξ_hi 2)
                  (sq_nonneg _) (by positivity)
            _ = ((2 * (Nat.floor B) ^ 3 : ℕ) : ℝ) := by push_cast; ring
        have hdiv_gt : N_glob B + 1 ≤ q_d * (N_glob B / q_d + 1) :=
          Nat.lt_mul_div_succ (N_glob B) hqd_pos
        have hnat_lt : 2 * (Nat.floor B) ^ 3 < M₀ * (q_d * (N_glob B / q_d + 1)) ^ 2 := by
          have hpow34 : (Nat.floor B) ^ 3 ≤ (Nat.floor B) ^ 4 :=
            Nat.pow_le_pow_right hH1 (by omega : 3 ≤ 4)
          have h1 : 2 * (Nat.floor B) ^ 3 < (N_glob B + 1) ^ 2 := by
            unfold N_glob; nlinarith only [hH1, hpow34]
          have h2 : (N_glob B + 1) ^ 2 ≤ (q_d * (N_glob B / q_d + 1)) ^ 2 :=
            Nat.pow_le_pow_left hdiv_gt 2
          have h3 : (q_d * (N_glob B / q_d + 1)) ^ 2 ≤ M₀ * (q_d * (N_glob B / q_d + 1)) ^ 2 :=
            Nat.le_mul_of_pos_left _ hM₀_pos
          exact lt_of_lt_of_le h1 (h2.trans h3)
        exact lt_of_le_of_lt hs_le (by exact_mod_cast hnat_lt)
      have hrecomb := abs_contHypBranches_sub_yScaleIntegral_le B hZ_pos hk1 hg1 hd1 hcap
      obtain ⟨hplc_nn, hplc_le2⟩ := primLatConst_bounds
      have hplc2_le4 : primLatConst ^ 2 ≤ 4 := by nlinarith only [hplc_nn, hplc_le2]
      let L_nat := Nat.lcm (Nat.lcm k g) d
      have hL_pos : 1 ≤ L_nat := Nat.lcm_pos (Nat.lcm_pos hk1 hg1) hd1
      have hcoeff_le :
          |primLatConst ^ 2 *
            (((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
              sieveDirichletCoeff d) / ((k : ℝ) * (L_nat : ℝ)))| ≤
            8 / ((k : ℝ) * (g : ℝ) * (d : ℝ) * (L_nat : ℝ)) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg primLatConst), abs_div, abs_mul, abs_mul,
            abs_of_pos (by exact_mod_cast Nat.mul_pos hk1 hL_pos : (0 : ℝ) < (k : ℝ) * (L_nat : ℝ))]
        have hnum_le :
            |(ArithmeticFunction.moebius k : ℝ)| * |yTotientCoeff B g| * |sieveDirichletCoeff d| ≤
              2 / ((g : ℝ) * (d : ℝ)) := by
          calc |(ArithmeticFunction.moebius k : ℝ)| * |yTotientCoeff B g| * |sieveDirichletCoeff d|
              ≤ 1 * (2 / (g : ℝ)) * (1 / (d : ℝ)) :=
                mul_le_mul
                  (mul_le_mul (abs_moebius_cast_le_one k) (abs_yTotientCoeff_le B hg1)
                    (abs_nonneg _) zero_le_one)
                  (abs_sieveDirichletCoeff_le hd1) (abs_nonneg _) (by positivity)
            _ = 2 / ((g : ℝ) * (d : ℝ)) := by ring
        calc primLatConst ^ 2 *
                ((|(ArithmeticFunction.moebius k : ℝ)| * |yTotientCoeff B g| * |sieveDirichletCoeff d|) /
                  ((k : ℝ) * (L_nat : ℝ)))
            ≤ 4 * ((2 / ((g : ℝ) * (d : ℝ))) / ((k : ℝ) * (L_nat : ℝ))) :=
              mul_le_mul hplc2_le4
                (div_le_div_of_nonneg_right hnum_le (by positivity))
                (by positivity) (by norm_num)
          _ = 8 / ((k : ℝ) * (g : ℝ) * (d : ℝ) * (L_nat : ℝ)) := by
              have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
              have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
              have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
              have hL_r : (0 : ℝ) < (L_nat : ℝ) := by exact_mod_cast hL_pos
              field_simp [hk_r.ne', hg_r.ne', hd_r.ne', hL_r.ne']; norm_num
      rw [abs_mul]
      calc |primLatConst ^ 2 *
              (((ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
                sieveDirichletCoeff d) / ((k : ℝ) * (L_nat : ℝ)))| *
            |_|
          ≤ (8 / ((k : ℝ) * (g : ℝ) * (d : ℝ) * (L_nat : ℝ))) *
              ((13 + 2 * Real.log (L_nat : ℝ)) * Ω_ind) :=
            mul_le_mul hcoeff_le hrecomb (abs_nonneg _) (by positivity)
        _ = (8 * ((13 + 2 * Real.log (L_nat : ℝ)) /
              ((k : ℝ) * (g : ℝ) * (d : ℝ) * (L_nat : ℝ)))) * Ω_ind := by ring
    have hall := sum_triples_lcm_all_le (boxSieveTriples B) fun t ht => by
      obtain ⟨hk_m, hgd_m⟩ := Finset.mem_product.mp ht
      obtain ⟨hg_m, hd_m⟩ := Finset.mem_product.mp hgd_m
      exact ⟨(Finset.mem_Icc.mp hk_m).1, (Finset.mem_Icc.mp hg_m).1, (Finset.mem_Icc.mp hd_m).1⟩
    calc |(∑ t ∈ boxSieveTriples B, _)|
        ≤ ∑ t ∈ boxSieveTriples B,
            (8 * ((13 + 2 * Real.log ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)) /
              ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) *
                ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)))) * Ω_ind :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt_t)
      _ = (8 * ∑ t ∈ boxSieveTriples B,
            (13 + 2 * Real.log ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)) /
              ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) *
                ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))) * Ω_ind := by
          rw [← Finset.sum_mul, Finset.mul_sum]
      _ ≤ (8 * (55 * divisorsPow16Const)) * Ω_ind :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hall (by norm_num)) hΩ_nn
      _ = (440 * divisorsPow16Const) * Ω_ind := by ring
  -- Step C: Integrate `hpt_err` over `shavedXZDomain B`
  have hdom_meas : MeasurableSet (shavedXZDomain B) := by
    rw [← biUnion_contDyadXZBox_eq_shavedXZDomain hB]
    exact Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_contDyadXZBox _ _ _ _)
  obtain ⟨hom_int, hom_le⟩ := setIntegral_shavedXZDomain_omegaZeroArea_le hB
  calc |(∫ p in shavedXZDomain B, (F_sum p - C_box * yScaleIntegral B p.1 p.2))|
      ≤ ∫ p in shavedXZDomain B, |F_sum p - C_box * yScaleIntegral B p.1 p.2| :=
        MeasureTheory.abs_integral_le_integral_abs
    _ ≤ ∫ p in shavedXZDomain B,
          (440 * divisorsPow16Const) *
            (if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea H p.1 p.2 else 0) :=
        MeasureTheory.setIntegral_mono_on
          (hF_int.sub (hy_int.const_mul C_box)).abs
          (hom_int.const_mul (440 * divisorsPow16Const)) hdom_meas hpt_err
    _ = (440 * divisorsPow16Const) *
          (∫ p in shavedXZDomain B,
            (if 1 ≤ |sQuadReal p.2 p.1| then omegaZeroArea H p.1 p.2 else 0)) :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (440 * divisorsPow16Const) * ((10 : ℝ) ^ 9 * B * ((Real.log B) ^ 2)) :=
        mul_le_mul_of_nonneg_left hom_le (by have := divisorsPow16Const_ge_one; positivity)
    _ = (440 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * ((Real.log B) ^ 2) := by ring

/-- **Step 3.3a**: Pointwise convergence of the `y`-sieve divisor coefficient `yTotientCoeff B g`
to `primLatConst * sieveDirichletCoeff g` up to `2 / L_y B` for all `1 ≤ g ≤ L_y B`. -/
private lemma abs_yTotientCoeff_sub_primLatConst_sieve_le {B : ℝ} {g : ℕ}
    (hg1 : 1 ≤ g) (hg_hi : g ≤ L_y B) :
    |yTotientCoeff B g - primLatConst * sieveDirichletCoeff g| ≤
      2 / (L_y B : ℝ) := by
  have hLy_pos : (0 : ℝ) < (L_y B : ℝ) := by exact_mod_cast (hg1.trans hg_hi)
  by_cases hsqf : Squarefree g
  · have hg0 : g ≠ 0 := by omega
    -- Product identities on prime sets `S`: `totient (∏ S)` and `moebius (∏ S)`
    have htot_moeb_prod : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
        (((∏ p ∈ S, p).totient : ℕ) : ℝ) = (∏ p ∈ S, ((p : ℝ) - 1)) ∧
        (ArithmeticFunction.moebius (∏ p ∈ S, p) : ℝ) = (-1 : ℝ) ^ S.card := by
      intro S
      refine Finset.induction_on S ?_ ?_
      · intro _; simp
      · intro q s hqs ih hmem
        have hq_pr : q.Prime := hmem q (Finset.mem_insert_self q s)
        have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hmem p (Finset.mem_insert_of_mem hp)
        obtain ⟨ih_tot, ih_mob⟩ := ih hs_pr
        have hs_props := prod_primes_props (m := ∏ p ∈ s, p) s
          (fun p hp => ⟨hs_pr p hp, Finset.dvd_prod_of_mem _ hp⟩)
        have hcop : Nat.Coprime q (∏ p ∈ s, p) := by
          rw [hq_pr.coprime_iff_not_dvd]
          intro hdvd
          have hpf : q ∈ (∏ p ∈ s, p).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, hs_props.1⟩
          rw [hs_props.2.2.1] at hpf
          exact hqs hpf
        rw [Finset.prod_insert hqs]
        refine ⟨?_, ?_⟩
        · rw [Nat.totient_mul hcop, Nat.totient_prime hq_pr, Nat.cast_mul,
              Nat.cast_sub hq_pr.one_le, Nat.cast_one, Finset.prod_insert hqs, ih_tot]
        · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
              ArithmeticFunction.moebius_apply_prime hq_pr, Int.cast_mul, Int.cast_neg,
              Int.cast_one, Finset.card_insert_of_notMem hqs, pow_succ', ih_mob]
    have hpr_g : ∀ p ∈ g.primeFactors, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
    have hg_prod : ∏ p ∈ g.primeFactors, p = g := prod_primeFactors_of_ne_zero_squarefree hg0 hsqf
    obtain ⟨htot_g, hmob_g⟩ := htot_moeb_prod g.primeFactors hpr_g
    rw [hg_prod] at htot_g hmob_g
    -- Relate `(totient g / g²) * moebius g` to `(∏_{p ∣ g} (1 - 1 / p²)) * sieveDirichletCoeff g`
    have hsieve_rel :
        (∏ p ∈ g.primeFactors, (1 - 1 / ((p : ℝ) ^ 2))) * sieveDirichletCoeff g =
          ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2)) * (ArithmeticFunction.moebius g : ℝ) := by
      unfold sieveDirichletCoeff
      split_ifs with hcond
      · have hg_r : (g : ℝ) = ∏ p ∈ g.primeFactors, (p : ℝ) := by
          rw [← Nat.cast_prod, hg_prod]
        rw [htot_g, hmob_g, hg_r, ← Finset.prod_pow, mul_div_left_comm, ← Finset.prod_div_distrib,
            ← Finset.prod_div_distrib, mul_comm _ ((-1 : ℝ) ^ g.primeFactors.card)]
        congr 1
        refine Finset.prod_congr rfl fun p hp => ?_
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hpr_g p hp).two_le
        have hp_ne : (p : ℝ) ≠ 0 := by linarith
        have hp1_ne : (p : ℝ) + 1 ≠ 0 := by linarith
        field_simp [hp_ne, hp1_ne]; ring
      · exact False.elim (hcond ⟨hg0, hsqf⟩)
    -- Deduce `((totient g / g²) * moebius g) * tsum_coprime = primLatConst * sieveDirichletCoeff g`
    have htsum_rel :
        ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2)) * (ArithmeticFunction.moebius g : ℝ) *
          (∑' r : ℕ, if Nat.Coprime r g then primLatTerm r else 0) =
          primLatConst * sieveDirichletCoeff g := by
      rw [← hsieve_rel, mul_right_comm, prod_one_sub_inv_sq_mul_tsum_coprime_eq hg1]
    -- Rewrite `yTotientCoeff B g` in terms of `if Nat.Coprime r g`
    have hy_eq :
        yTotientCoeff B g =
          ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2)) * (ArithmeticFunction.moebius g : ℝ) *
            ∑ r ∈ Finset.Icc 1 (L_y B / g),
              (if Nat.Coprime r g then (ArithmeticFunction.moebius r : ℝ) / ((r : ℝ) ^ 2) else 0) := by
      unfold yTotientCoeff
      simp only [hg0, ↓reduceIte, mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs with hcop
      · rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm,
            Int.cast_mul, mul_div_assoc]
      · rw [mul_zero]
        have hnot_sqf : ¬ Squarefree (g * r) := by
          obtain ⟨p, hp_pr, hpd⟩ := Nat.exists_prime_and_dvd hcop
          have hpg : p ∣ g := hpd.trans (Nat.gcd_dvd_right r g)
          have hpr : p ∣ r := hpd.trans (Nat.gcd_dvd_left r g)
          intro hsq
          exact hp_pr.not_isUnit (hsq p (mul_dvd_mul hpg hpr))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnot_sqf, Int.cast_zero, zero_div]
    rw [hy_eq, ← htsum_rel, ← mul_sub, abs_mul, abs_mul, abs_sub_comm]
    have hRg_pos : 1 ≤ L_y B / g := Nat.div_pos hg_hi hg1
    have htail := abs_tsum_coprime_sub_sum_le g hRg_pos
    have htot_le : |((Nat.totient g : ℝ) / ((g : ℝ) ^ 2))| * |(ArithmeticFunction.moebius g : ℝ)| ≤
        1 / (g : ℝ) := by
      have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      rw [abs_of_nonneg (by positivity)]
      have h1 : ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2)) ≤ 1 / (g : ℝ) := by
        have htle : (Nat.totient g : ℝ) ≤ (g : ℝ) := by exact_mod_cast Nat.totient_le g
        calc ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2))
            ≤ (g : ℝ) / ((g : ℝ) ^ 2) := div_le_div_of_nonneg_right htle (sq_nonneg _)
          _ = 1 / (g : ℝ) := by field_simp [hg_r.ne']
      calc ((Nat.totient g : ℝ) / ((g : ℝ) ^ 2)) * |(ArithmeticFunction.moebius g : ℝ)|
          ≤ (1 / (g : ℝ)) * 1 :=
            mul_le_mul h1 (abs_moebius_cast_le_one g) (abs_nonneg _) (by positivity)
        _ = 1 / (g : ℝ) := mul_one _
    have hgRg : (L_y B : ℝ) ≤ 2 * ((g : ℝ) * ((L_y B / g : ℕ) : ℝ)) := by
      have hnat : L_y B ≤ 2 * (g * (L_y B / g)) := by
        have hlt : L_y B < g * (L_y B / g + 1) := Nat.lt_mul_div_succ (L_y B) hg1
        have h2 : L_y B / g + 1 ≤ 2 * (L_y B / g) := by omega
        calc L_y B ≤ g * (L_y B / g + 1) := hlt.le
          _ ≤ g * (2 * (L_y B / g)) := Nat.mul_le_mul_left g h2
          _ = 2 * (g * (L_y B / g)) := by ring
      exact_mod_cast hnat
    have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
    have hRg_r : (0 : ℝ) < ((L_y B / g : ℕ) : ℝ) := by exact_mod_cast hRg_pos
    calc |((Nat.totient g : ℝ) / ((g : ℝ) ^ 2))| * |(ArithmeticFunction.moebius g : ℝ)| *
            |(∑' r : ℕ, if Nat.Coprime r g then primLatTerm r else 0) - _|
        ≤ (1 / (g : ℝ)) * (1 / ((L_y B / g : ℕ) : ℝ)) :=
          mul_le_mul htot_le htail (abs_nonneg _) (by positivity)
      _ = 2 / (2 * ((g : ℝ) * ((L_y B / g : ℕ) : ℝ))) := by
          field_simp [hg_r.ne', hRg_r.ne']
      _ ≤ 2 / (L_y B : ℝ) :=
          div_le_div_of_nonneg_left zero_le_two hLy_pos hgRg
  · have hy0 : yTotientCoeff B g = 0 := by
      unfold yTotientCoeff
      split_ifs with hg0
      · rfl
      · suffices hz : (∑ r ∈ Finset.Icc 1 (L_y B / g),
            (ArithmeticFunction.moebius (g * r) : ℝ) / ((r : ℝ) ^ 2)) = 0 by
          rw [hz, mul_zero]
        refine Finset.sum_eq_zero fun r _ => ?_
        have hns : ¬ Squarefree (g * r) := fun h => hsqf (h.squarefree_of_dvd (dvd_mul_right g r))
        rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns, Int.cast_zero, zero_div]
    have hs0 : sieveDirichletCoeff g = 0 := by
      unfold sieveDirichletCoeff
      split_ifs with h
      · exact False.elim (hsqf h.2)
      · rfl
    rw [hy0, hs0, mul_zero, sub_zero, abs_zero]
    positivity

/-- **Step 3.3b**: Replacing `yTotientCoeff B g` by `primLatConst * sieveDirichletCoeff g` across
`boxSieveTriples B`, multiplied by `shavedConeIntegral B`. -/
private lemma abs_boxSieve_yTotient_sub_pureSieve_le {B : ℝ} (hB : Real.exp 32 ≤ B) :
    |((primLatConst ^ 2 *
        ∑ t ∈ boxSieveTriples B,
          ((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
            sieveDirichletCoeff t.2.2) /
            ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))) *
        shavedConeIntegral B) -
      ((primLatConst ^ 3 *
        ∑ t ∈ boxSieveTriples B, sieveTripleTerm t) *
        shavedConeIntegral B)| ≤
      (10 : ℝ) ^ 16 * B * ((Real.log B) ^ 2) := by
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  let L := Real.log B
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hB_ge2 : (2 : ℝ) ≤ B :=
    le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB)
  obtain ⟨_, hcone_nn, hcone_le⟩ := integrableOn_shavedXZDomain_yScaleIntegral_and_le hB
  obtain ⟨hplc_nn, hplc_le2⟩ := primLatConst_bounds
  have hplc2_le4 : primLatConst ^ 2 ≤ 4 := by nlinarith only [hplc_nn, hplc_le2]
  have hK1 : 1 ≤ K_mob B := Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
  have hLy1 : 1 ≤ L_y B := Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
  have hH1 : 1 ≤ Nat.floor B := Nat.floor_pos.mpr (by linarith)
  have hN1 : 1 ≤ N_glob B := by unfold N_glob; exact Nat.mul_pos (by omega) (Nat.pow_pos hH1)
  have hD1 : 1 ≤ D_glob B := by unfold D_glob; exact Nat.mul_pos (Nat.mul_pos hK1 hLy1) hN1
  have hLy_lo : (L ^ 16) / 2 ≤ (L_y B : ℝ) := by
    have h16_ge2 : (2 : ℝ) ≤ L ^ 16 := by
      calc (2 : ℝ) ≤ L := by linarith
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 16 := pow_le_pow_right₀ (by linarith) (by omega)
    have hlt := Nat.lt_floor_add_one (L ^ 16)
    change L ^ 16 < (L_y B : ℝ) + 1 at hlt
    linarith
  -- Harmonic bounds on `K_mob B`, `L_y B`, and `D_glob B`
  have hsum_k : (∑ k ∈ Finset.Icc 1 (K_mob B), (1 : ℝ) / (k : ℝ)) ≤ 21 * L := by
    have h1 := sum_Icc_inv_le_one_add_log hK1
    have h2 : Real.log (K_mob B : ℝ) ≤ 20 * L := by
      calc Real.log (K_mob B : ℝ)
          ≤ Real.log (L ^ 20) := Real.log_le_log (by exact_mod_cast hK1) (Nat.floor_le (by positivity))
        _ = 20 * Real.log L := by rw [Real.log_pow]; norm_num
        _ ≤ 20 * L := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) (by norm_num)
    linarith
  have hsum_g : (∑ g ∈ Finset.Icc 1 (L_y B), (1 : ℝ) / (g : ℝ)) ≤ 17 * L := by
    have h1 := sum_Icc_inv_le_one_add_log hLy1
    have h2 : Real.log (L_y B : ℝ) ≤ 16 * L := by
      calc Real.log (L_y B : ℝ)
          ≤ Real.log (L ^ 16) := Real.log_le_log (by exact_mod_cast hLy1) (Nat.floor_le (by positivity))
        _ = 16 * Real.log L := by rw [Real.log_pow]; norm_num
        _ ≤ 16 * L := mul_le_mul_of_nonneg_left
            ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)) (by norm_num)
    linarith
  have hsum_d : (∑ d ∈ Finset.Icc 1 (D_glob B), (1 : ℝ) / (d : ℝ)) ≤ 40 * L := by
    have h1 := sum_Icc_inv_le_one_add_log hD1
    have hD_le : (D_glob B : ℝ) ≤ (L ^ 36) * (B ^ 3) := by
      unfold D_glob N_glob; push_cast
      have hk_le : (K_mob B : ℝ) ≤ L ^ 20 := Nat.floor_le (by positivity)
      have hg_le : (L_y B : ℝ) ≤ L ^ 16 := Nat.floor_le (by positivity)
      have hN_le : 2 * ((Nat.floor B : ℝ) ^ 2) ≤ B ^ 3 := by
        have hfl : (Nat.floor B : ℝ) ≤ B := Nat.floor_le hB_pos.le
        calc 2 * ((Nat.floor B : ℝ) ^ 2)
            ≤ B * (B ^ 2) := mul_le_mul hB_ge2
              (pow_le_pow_left₀ (Nat.cast_nonneg _) hfl 2) (sq_nonneg _) hB_pos.le
          _ = B ^ 3 := by ring
      calc (K_mob B : ℝ) * (L_y B : ℝ) * (2 * (Nat.floor B : ℝ) ^ 2)
          ≤ (L ^ 20) * (L ^ 16) * (B ^ 3) :=
            mul_le_mul (mul_le_mul hk_le hg_le (Nat.cast_nonneg _) (by positivity))
              hN_le (by positivity) (by positivity)
        _ = (L ^ 36) * (B ^ 3) := by ring
    have h2 : Real.log (D_glob B : ℝ) ≤ 39 * L := by
      have hL_pos : 0 < L := by linarith only [hL]
      calc Real.log (D_glob B : ℝ)
          ≤ Real.log ((L ^ 36) * (B ^ 3)) :=
            Real.log_le_log (by exact_mod_cast hD1 : (0 : ℝ) < (D_glob B : ℝ)) hD_le
        _ = Real.log (L ^ 36) + Real.log (B ^ 3) :=
            Real.log_mul (pow_ne_zero 36 hL_pos.ne') (pow_ne_zero 3 hB_pos.ne')
        _ = 36 * Real.log L + 3 * L := by dsimp [L]; rw [Real.log_pow, Real.log_pow]; norm_num
        _ ≤ 36 * L + 3 * L := add_le_add
            (mul_le_mul_of_nonneg_left
              ((Real.log_le_sub_one_of_pos hL_pos).trans (by linarith only [hL_pos]))
              (by norm_num : (0 : ℝ) ≤ 36)) le_rfl
        _ = 39 * L := by ring
    linarith
  -- Bound the coefficient difference across `boxSieveTriples B`
  have hcoeff_diff :
      |(primLatConst ^ 2 *
          ∑ t ∈ boxSieveTriples B,
            ((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
              sieveDirichletCoeff t.2.2) /
              ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))) -
        (primLatConst ^ 3 * ∑ t ∈ boxSieveTriples B, sieveTripleTerm t)| ≤
        (228480 * (L ^ 3)) / (L ^ 16) := by
    have hrw :
        (primLatConst ^ 2 *
            ∑ t ∈ boxSieveTriples B,
              ((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
                sieveDirichletCoeff t.2.2) /
                ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))) -
          (primLatConst ^ 3 * ∑ t ∈ boxSieveTriples B, sieveTripleTerm t) =
        primLatConst ^ 2 *
          ∑ t ∈ boxSieveTriples B,
            (((ArithmeticFunction.moebius t.1 : ℝ) *
              (yTotientCoeff B t.2.1 - primLatConst * sieveDirichletCoeff t.2.1) *
              sieveDirichletCoeff t.2.2) /
              ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))) := by
      unfold sieveTripleTerm
      have h3 : primLatConst ^ 3 = primLatConst ^ 2 * primLatConst := by ring
      rw [h3, mul_assoc, ← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [hrw, abs_mul, abs_of_nonneg (sq_nonneg primLatConst)]
    have hpt : ∀ t ∈ boxSieveTriples B,
        |(((ArithmeticFunction.moebius t.1 : ℝ) *
            (yTotientCoeff B t.2.1 - primLatConst * sieveDirichletCoeff t.2.1) *
            sieveDirichletCoeff t.2.2) /
            ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)))| ≤
          (2 / (L_y B : ℝ)) * ((1 / (t.1 : ℝ)) * (1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ))) := by
      rintro ⟨k, g, d⟩ ht
      obtain ⟨hk_m, hgd_m⟩ := Finset.mem_product.mp ht
      obtain ⟨hg_m, hd_m⟩ := Finset.mem_product.mp hgd_m
      obtain ⟨hk1, _⟩ := Finset.mem_Icc.mp hk_m
      obtain ⟨hg1, hg_hi⟩ := Finset.mem_Icc.mp hg_m
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd_m
      dsimp only
      let L_nat := Nat.lcm (Nat.lcm k g) d
      have hL_pos : 1 ≤ L_nat := Nat.lcm_pos (Nat.lcm_pos hk1 hg1) hd1
      have hg_le_L : (g : ℝ) ≤ (L_nat : ℝ) := by
        have hdvd : g ∣ L_nat :=
          dvd_trans (Nat.dvd_lcm_right k g) (Nat.dvd_lcm_left (Nat.lcm k g) d)
        exact_mod_cast Nat.le_of_dvd hL_pos hdvd
      have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
      have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      rw [abs_div, abs_mul, abs_mul,
          abs_of_pos (by exact_mod_cast Nat.mul_pos hk1 hL_pos : (0 : ℝ) < (k : ℝ) * (L_nat : ℝ))]
      have hnum :
          |(ArithmeticFunction.moebius k : ℝ)| *
            |yTotientCoeff B g - primLatConst * sieveDirichletCoeff g| *
            |sieveDirichletCoeff d| ≤
          (2 / (L_y B : ℝ)) * (1 / (d : ℝ)) := by
        calc |(ArithmeticFunction.moebius k : ℝ)| *
              |yTotientCoeff B g - primLatConst * sieveDirichletCoeff g| *
              |sieveDirichletCoeff d|
            ≤ 1 * (2 / (L_y B : ℝ)) * (1 / (d : ℝ)) :=
              mul_le_mul
                (mul_le_mul (abs_moebius_cast_le_one k)
                  (abs_yTotientCoeff_sub_primLatConst_sieve_le hg1 hg_hi)
                  (abs_nonneg _) zero_le_one)
                (abs_sieveDirichletCoeff_le hd1) (abs_nonneg _) (by positivity)
          _ = (2 / (L_y B : ℝ)) * (1 / (d : ℝ)) := by ring
      calc (|(ArithmeticFunction.moebius k : ℝ)| *
              |yTotientCoeff B g - primLatConst * sieveDirichletCoeff g| *
              |sieveDirichletCoeff d|) / ((k : ℝ) * (L_nat : ℝ))
          ≤ ((2 / (L_y B : ℝ)) * (1 / (d : ℝ))) / ((k : ℝ) * (g : ℝ)) :=
            div_le_div₀ (by positivity) hnum (mul_pos hk_r hg_r)
              (mul_le_mul_of_nonneg_left hg_le_L hk_r.le)
        _ = (2 / (L_y B : ℝ)) * ((1 / (k : ℝ)) * (1 / (g : ℝ)) * (1 / (d : ℝ))) := by ring
    have hsum_box :
        (∑ t ∈ boxSieveTriples B,
          (1 / (t.1 : ℝ)) * (1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ))) ≤
          14280 * (L ^ 3) := by
      have hfac :
          (∑ t ∈ boxSieveTriples B,
            (1 / (t.1 : ℝ)) * (1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ))) =
          (∑ k ∈ Finset.Icc 1 (K_mob B), (1 : ℝ) / (k : ℝ)) *
            ((∑ g ∈ Finset.Icc 1 (L_y B), (1 : ℝ) / (g : ℝ)) *
              (∑ d ∈ Finset.Icc 1 (D_glob B), (1 : ℝ) / (d : ℝ))) := by
        dsimp only [boxSieveTriples]
        rw [Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_product, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ => by dsimp only; ring
      rw [hfac]
      calc (∑ k ∈ Finset.Icc 1 (K_mob B), (1 : ℝ) / (k : ℝ)) *
              ((∑ g ∈ Finset.Icc 1 (L_y B), (1 : ℝ) / (g : ℝ)) *
                (∑ d ∈ Finset.Icc 1 (D_glob B), (1 : ℝ) / (d : ℝ)))
          ≤ (21 * L) * ((17 * L) * (40 * L)) :=
            mul_le_mul hsum_k
              (mul_le_mul hsum_g hsum_d
                (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
              (mul_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
                (Finset.sum_nonneg fun _ _ => by positivity))
              (by positivity)
        _ = 14280 * (L ^ 3) := by ring
    calc primLatConst ^ 2 * |(∑ t ∈ boxSieveTriples B, _)|
        ≤ 4 * (∑ t ∈ boxSieveTriples B,
            (2 / (L_y B : ℝ)) * ((1 / (t.1 : ℝ)) * (1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ)))) :=
          mul_le_mul hplc2_le4
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hpt))
            (abs_nonneg _) (by norm_num)
      _ = (8 / (L_y B : ℝ)) *
            (∑ t ∈ boxSieveTriples B,
              (1 / (t.1 : ℝ)) * (1 / (t.2.1 : ℝ)) * (1 / (t.2.2 : ℝ))) := by
          rw [← Finset.mul_sum]; ring
      _ ≤ (8 / ((L ^ 16) / 2)) * (14280 * (L ^ 3)) :=
          mul_le_mul
            (div_le_div_of_nonneg_left (by norm_num) (by positivity) hLy_lo)
            hsum_box
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
      _ = (228480 * (L ^ 3)) / (L ^ 16) := by
          have hL16 : L ^ 16 ≠ 0 := pow_ne_zero 16 (by linarith)
          field_simp [hL16]; ring
  rw [← sub_mul, abs_mul, abs_of_nonneg hcone_nn]
  calc |((primLatConst ^ 2 * _) - (primLatConst ^ 3 * _))| * shavedConeIntegral B
      ≤ ((228480 * (L ^ 3)) / (L ^ 16)) * (4 * (10 : ℝ) ^ 9 * B * (L ^ 3)) :=
        mul_le_mul hcoeff_diff hcone_le hcone_nn (by positivity)
    _ = ((913920 * (10 : ℝ) ^ 9 * B * (L ^ 2)) * (L ^ 4)) / (L ^ 16) := by ring
    _ ≤ ((913920 * (10 : ℝ) ^ 9 * B * (L ^ 2)) * (L ^ 16)) / (L ^ 16) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega : 4 ≤ 16)) (by positivity)
    _ = 913920 * (10 : ℝ) ^ 9 * B * (L ^ 2) :=
        mul_div_cancel_right₀ _ (pow_ne_zero 16 (by linarith))
    _ ≤ (10 : ℝ) ^ 16 * B * (L ^ 2) := by
        have hc : (913920 * (10 : ℝ) ^ 9 : ℝ) ≤ (10 : ℝ) ^ 16 := by norm_num
        calc 913920 * (10 : ℝ) ^ 9 * B * (L ^ 2)
            = (913920 * (10 : ℝ) ^ 9) * (B * (L ^ 2)) := by ring
          _ ≤ ((10 : ℝ) ^ 16) * (B * (L ^ 2)) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = (10 : ℝ) ^ 16 * B * (L ^ 2) := by ring

/-- Coprime multiplicativity of `sieveDirichletCoeff`. -/
private lemma sieveDirichletCoeff_mul_of_coprime {a b : ℕ} (hcop : Nat.Coprime a b) :
    sieveDirichletCoeff (a * b) = sieveDirichletCoeff a * sieveDirichletCoeff b := by
  unfold sieveDirichletCoeff
  by_cases ha : a ≠ 0 ∧ Squarefree a
  · by_cases hb : b ≠ 0 ∧ Squarefree b
    · have hab : a * b ≠ 0 ∧ Squarefree (a * b) :=
        ⟨mul_ne_zero ha.1 hb.1, (Nat.squarefree_mul hcop).mpr ⟨ha.2, hb.2⟩⟩
      split_ifs
      have hdisj : Disjoint a.primeFactors b.primeFactors :=
        Finset.disjoint_left.mpr fun p hpa hpb =>
          (Nat.prime_of_mem_primeFactors hpa).not_dvd_one
            (hcop.gcd_eq_one ▸ Nat.dvd_gcd
              (Nat.dvd_of_mem_primeFactors hpa) (Nat.dvd_of_mem_primeFactors hpb))
      rw [hcop.primeFactors_mul, Finset.card_union_of_disjoint hdisj, pow_add,
          Finset.prod_union hdisj, div_mul_div_comm]
    · have hnab : ¬ (a * b ≠ 0 ∧ Squarefree (a * b)) := fun ⟨hab0, hab_sqf⟩ =>
        hb ⟨right_ne_zero_of_mul hab0, hab_sqf.squarefree_of_dvd (dvd_mul_left b a)⟩
      split_ifs; ring
  · have hnab : ¬ (a * b ≠ 0 ∧ Squarefree (a * b)) := fun ⟨hab0, hab_sqf⟩ =>
      ha ⟨left_ne_zero_of_mul hab0, hab_sqf.squarefree_of_dvd (dvd_mul_right a b)⟩
    split_ifs <;> ring

/-- Squarefree `S`-smooth integers `{ ∏_{p ∈ T} p | T ⊆ S }` generated by a finite prime set `S`. -/
def smoothSet (S : Finset ℕ) : Finset ℕ :=
  S.powerset.image (fun T => ∏ p ∈ T, p)

/-- Every `m ∈ smoothSet S` (when `S` consists of primes) is positive, squarefree, and has
all prime factors in `S`. -/
private lemma smoothSet_props {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {m : ℕ} (hm : m ∈ smoothSet S) :
    1 ≤ m ∧ Squarefree m ∧ m.primeFactors ⊆ S := by
  obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hm
  have hT_sub : T ⊆ S := Finset.mem_powerset.mp hT
  have hpr : ∀ p ∈ T, p.Prime ∧ p ∣ ∏ r ∈ T, r := fun p hp =>
    ⟨hS p (hT_sub hp), Finset.dvd_prod_of_mem _ hp⟩
  obtain ⟨hne, hsqf, hpf, _⟩ := prod_primes_props (m := ∏ r ∈ T, r) T hpr
  exact ⟨Nat.pos_of_ne_zero hne, hsqf, hpf.symm ▸ hT_sub⟩

/-- 1D reindexing of `smoothSet (insert q s)` via `{1, q} ×ˢ smoothSet s` when `q` is prime and `q ∉ s`. -/
private lemma sum_smoothSet_insert {q : ℕ} {s : Finset ℕ}
    (hq_pr : q.Prime) (hqs : q ∉ s) (hs : ∀ p ∈ s, p.Prime) (F : ℕ → ℝ) :
    (∑ x ∈ smoothSet (insert q s), F x) =
      ∑ a ∈ ({1, q} : Finset ℕ), ∑ m ∈ smoothSet s, F (a * m) := by
  let PairQ : Finset ℕ := {1, q}
  have hnot_dvd : ∀ m ∈ smoothSet s, ¬ (q ∣ m) := fun m hm hdvd => by
    obtain ⟨hm1, _, hsub⟩ := smoothSet_props hs hm
    exact hqs (hsub (Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, by omega⟩))
  have himg_eq : smoothSet (insert q s) = (PairQ ×ˢ smoothSet s).image (fun am => am.1 * am.2) := by
    ext x
    constructor
    · intro hx
      obtain ⟨T, hT_ps, rfl⟩ := Finset.mem_image.mp hx
      have hT_sub : T ⊆ insert q s := Finset.mem_powerset.mp hT_ps
      by_cases hqT : q ∈ T
      · let T' := T.erase q
        have hT'_sub : T' ⊆ s := fun p hp => by
          obtain ⟨hp_ne, hpT⟩ := Finset.mem_erase.mp hp
          rcases Finset.mem_insert.mp (hT_sub hpT) with rfl | hps
          · exact False.elim (hp_ne rfl)
          · exact hps
        have hm_mem : (∏ p ∈ T', p) ∈ smoothSet s :=
          Finset.mem_image.mpr ⟨T', Finset.mem_powerset.mpr hT'_sub, rfl⟩
        refine Finset.mem_image.mpr ⟨(q, ∏ p ∈ T', p),
          Finset.mem_product.mpr ⟨by simp [PairQ], hm_mem⟩, ?_⟩
        dsimp only [T']
        conv_rhs => rw [← Finset.insert_erase hqT, Finset.prod_insert (Finset.notMem_erase q T)]
      · have hT_s : T ⊆ s := fun p hp => by
          rcases Finset.mem_insert.mp (hT_sub hp) with rfl | hps
          · exact False.elim (hqT hp)
          · exact hps
        have hm_mem : (∏ p ∈ T, p) ∈ smoothSet s :=
          Finset.mem_image.mpr ⟨T, Finset.mem_powerset.mpr hT_s, rfl⟩
        exact Finset.mem_image.mpr ⟨(1, ∏ p ∈ T, p),
          Finset.mem_product.mpr ⟨by simp [PairQ], hm_mem⟩, one_mul _⟩
    · intro hx
      obtain ⟨⟨a, m⟩, ham, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨ha_mem, hm_mem⟩ := Finset.mem_product.mp ham
      obtain ⟨T, hT_ps, rfl⟩ := Finset.mem_image.mp hm_mem
      have hT_sub : T ⊆ s := Finset.mem_powerset.mp hT_ps
      dsimp only at ha_mem ⊢
      rcases Finset.mem_insert.mp ha_mem with rfl | ha_q
      · rw [one_mul]
        exact Finset.mem_image.mpr ⟨T,
          Finset.mem_powerset.mpr (hT_sub.trans (Finset.subset_insert q s)), rfl⟩
      · rw [Finset.mem_singleton.mp ha_q]
        have hqT : q ∉ T := fun h => hqs (hT_sub h)
        have hprod : (∏ p ∈ insert q T, p) = q * (∏ p ∈ T, p) := Finset.prod_insert hqT
        rw [← hprod]
        exact Finset.mem_image.mpr ⟨insert q T,
          Finset.mem_powerset.mpr (Finset.insert_subset_insert q hT_sub), rfl⟩
  have hinj : ∀ u ∈ PairQ ×ˢ smoothSet s, ∀ v ∈ PairQ ×ˢ smoothSet s,
      u.1 * u.2 = v.1 * v.2 → u = v := by
    rintro ⟨a₁, m₁⟩ hu ⟨a₂, m₂⟩ hv heq
    obtain ⟨ha₁, hm₁⟩ := Finset.mem_product.mp hu
    obtain ⟨ha₂, hm₂⟩ := Finset.mem_product.mp hv
    dsimp only at heq
    have ha₁_cases : a₁ = 1 ∨ a₁ = q := by simpa [PairQ] using ha₁
    have ha₂_cases : a₂ = 1 ∨ a₂ = q := by simpa [PairQ] using ha₂
    rcases ha₁_cases with rfl | rfl <;> rcases ha₂_cases with rfl | rfl
    · simp only [one_mul] at heq; subst heq; rfl
    · exfalso; rw [one_mul] at heq; exact hnot_dvd m₁ hm₁ ⟨m₂, heq⟩
    · exfalso; rw [one_mul] at heq; exact hnot_dvd m₂ hm₂ ⟨m₁, heq.symm⟩
    · exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hq_pr.pos heq)
  rw [himg_eq, Finset.sum_image (fun u hu v hv h => hinj u (Finset.mem_coe.mp hu) v (Finset.mem_coe.mp hv) h),
      Finset.sum_product]

/-- **Step 3.4a (8-State Prime Product Factorization)**:
Over the cube `smoothSet S ×ˢ (smoothSet S ×ˢ smoothSet S)` of `S`-smooth squarefree triples,
`((∏_{p ∈ S} (1 - 1 / p²))³) * (∑ sieveTripleTerm) = ∏_{p ∈ S} localEulerFactor p`. -/
private lemma prod_localEulerFactor_eq_smooth_sum {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    ((∏ p ∈ S, (1 - 1 / ((p : ℝ) ^ 2))) ^ 3) *
      (∑ t ∈ smoothSet S ×ˢ (smoothSet S ×ˢ smoothSet S), sieveTripleTerm t) =
      ∏ p ∈ S, localEulerFactor p := by
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _
    have hs0 : smoothSet ∅ = {1} := by simp [smoothSet]
    have hs1 : sieveDirichletCoeff 1 = 1 := by
      unfold sieveDirichletCoeff
      split_ifs with h
      · simp
      · exact False.elim (h ⟨one_ne_zero, squarefree_one⟩)
    simp [hs0, sieveTripleTerm, hs1]
  · intro q s hqs ih hmem
    have hq_pr : q.Prime := hmem q (Finset.mem_insert_self q s)
    have hs_pr : ∀ p ∈ s, p.Prime := fun p hp => hmem p (Finset.mem_insert_of_mem hp)
    let PairQ : Finset ℕ := {1, q}
    have hnot_dvd : ∀ m ∈ smoothSet s, ¬ (q ∣ m) := fun m hm hdvd => by
      obtain ⟨hm1, _, hsub⟩ := smoothSet_props hs_pr hm
      exact hqs (hsub (Nat.mem_primeFactors.mpr ⟨hq_pr, hdvd, by omega⟩))
    have hcop_pair : ∀ a ∈ PairQ, ∀ m ∈ smoothSet s, Nat.Coprime a m := by
      intro a ha m hm
      have ha_cases : a = 1 ∨ a = q := by simpa [PairQ] using ha
      rcases ha_cases with rfl | rfl
      · exact Nat.coprime_one_left m
      · exact hq_pr.coprime_iff_not_dvd.mpr (hnot_dvd m hm)
    -- Factor `sieveTripleTerm (a₁ * k, (a₂ * g, a₃ * d))` into `a`-factor * `t`-factor
    have hterm_mul :
        ∀ a₁ ∈ PairQ, ∀ a₂ ∈ PairQ, ∀ a₃ ∈ PairQ,
        ∀ k ∈ smoothSet s, ∀ g ∈ smoothSet s, ∀ d ∈ smoothSet s,
          sieveTripleTerm (a₁ * k, (a₂ * g, a₃ * d)) =
            sieveTripleTerm (a₁, (a₂, a₃)) * sieveTripleTerm (k, (g, d)) := by
      intro a₁ ha₁ a₂ ha₂ a₃ ha₃ k hk g hg d hd
      have hc1 := hcop_pair a₁ ha₁ k hk
      have hc2 := hcop_pair a₂ ha₂ g hg
      have hc3 := hcop_pair a₃ ha₃ d hd
      let L_s := Nat.lcm (Nat.lcm k g) d
      let L_a := Nat.lcm (Nat.lcm a₁ a₂) a₃
      have hnot_q_Ls : ¬ (q ∣ L_s) := by
        intro hqL
        have hLs_dvd : L_s ∣ k * g * d := by
          refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
          · exact ⟨g * d, by ring⟩
          · exact ⟨k * d, by ring⟩
          · exact ⟨k * g, by ring⟩
        have hq_prod : q ∣ k * g * d := dvd_trans hqL hLs_dvd
        rcases hq_pr.dvd_mul.mp hq_prod with hq_kg | hqd
        · rcases hq_pr.dvd_mul.mp hq_kg with hqk | hqg
          · exact hnot_dvd k hk hqk
          · exact hnot_dvd g hg hqg
        · exact hnot_dvd d hd hqd
      have hlcm_mul : Nat.lcm (Nat.lcm (a₁ * k) (a₂ * g)) (a₃ * d) = L_a * L_s := by
        have ha₁_c : a₁ = 1 ∨ a₁ = q := by simpa [PairQ] using ha₁
        have ha₂_c : a₂ = 1 ∨ a₂ = q := by simpa [PairQ] using ha₂
        have ha₃_c : a₃ = 1 ∨ a₃ = q := by simpa [PairQ] using ha₃
        by_cases hall1 : a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 1
        · rcases hall1 with ⟨rfl, rfl, rfl⟩
          dsimp [L_a, L_s]; simp
        · have ha_dvd_q : a₁ ∣ q ∧ a₂ ∣ q ∧ a₃ ∣ q := by
            refine ⟨?_, ?_, ?_⟩
            · rcases ha₁_c with rfl | rfl <;> simp
            · rcases ha₂_c with rfl | rfl <;> simp
            · rcases ha₃_c with rfl | rfl <;> simp
          have hq_eq : a₁ = q ∨ a₂ = q ∨ a₃ = q := by
            rcases ha₁_c with rfl | rfl
            · rcases ha₂_c with rfl | rfl
              · rcases ha₃_c with rfl | rfl
                · exact False.elim (hall1 ⟨rfl, rfl, rfl⟩)
                · exact Or.inr (Or.inr rfl)
              · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
          have hLa_eq_q : L_a = q := by
            dsimp only [L_a]
            apply Nat.dvd_antisymm
            · exact Nat.lcm_dvd (Nat.lcm_dvd ha_dvd_q.1 ha_dvd_q.2.1) ha_dvd_q.2.2
            · rcases hq_eq with h1 | h2 | h3
              · rw [h1]; exact dvd_trans (Nat.dvd_lcm_left q a₂) (Nat.dvd_lcm_left _ a₃)
              · rw [h2]; exact dvd_trans (Nat.dvd_lcm_right a₁ q) (Nat.dvd_lcm_left _ a₃)
              · rw [h3]; exact Nat.dvd_lcm_right _ q
          rw [hLa_eq_q]
          apply Nat.dvd_antisymm
          · refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
            · exact mul_dvd_mul ha_dvd_q.1
                (dvd_trans (Nat.dvd_lcm_left k g) (Nat.dvd_lcm_left _ d))
            · exact mul_dvd_mul ha_dvd_q.2.1
                (dvd_trans (Nat.dvd_lcm_right k g) (Nat.dvd_lcm_left _ d))
            · exact mul_dvd_mul ha_dvd_q.2.2 (Nat.dvd_lcm_right _ d)
          · refine (hq_pr.coprime_iff_not_dvd.mpr hnot_q_Ls).mul_dvd_of_dvd_of_dvd ?_ ?_
            · rcases hq_eq with h1 | h2 | h3
              · rw [h1]; exact dvd_trans (dvd_mul_right q k)
                  (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
              · rw [h2]; exact dvd_trans (dvd_mul_right q g)
                  (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _))
              · rw [h3]; exact dvd_trans (dvd_mul_right q d) (Nat.dvd_lcm_right _ _)
            · refine Nat.lcm_dvd (Nat.lcm_dvd ?_ ?_) ?_
              · exact dvd_trans (dvd_mul_left k a₁)
                  (dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _))
              · exact dvd_trans (dvd_mul_left g a₂)
                  (dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _))
              · exact dvd_trans (dvd_mul_left d a₃) (Nat.dvd_lcm_right _ _)
      unfold sieveTripleTerm
      dsimp only
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc1,
          Int.cast_mul, sieveDirichletCoeff_mul_of_coprime hc2,
          sieveDirichletCoeff_mul_of_coprime hc3, hlcm_mul]
      push_cast; ring
    -- Factor the 3D sum over `smoothSet (insert q s)³` into `(PairQ³ sum) * (smoothSet s³ sum)`
    have hsum_fac :
        (∑ t ∈ smoothSet (insert q s) ×ˢ (smoothSet (insert q s) ×ˢ smoothSet (insert q s)),
          sieveTripleTerm t) =
        (∑ a₁ ∈ PairQ, ∑ a₂ ∈ PairQ, ∑ a₃ ∈ PairQ, sieveTripleTerm (a₁, (a₂, a₃))) *
          (∑ t ∈ smoothSet s ×ˢ (smoothSet s ×ˢ smoothSet s), sieveTripleTerm t) := by
      let S_tail := ∑ t ∈ smoothSet s ×ˢ (smoothSet s ×ˢ smoothSet s), sieveTripleTerm t
      rw [Finset.sum_product, sum_smoothSet_insert hq_pr hqs hs_pr]
      have hstep1 : ∀ a₁ ∈ PairQ,
          (∑ k ∈ smoothSet s,
            ∑ gd ∈ smoothSet (insert q s) ×ˢ smoothSet (insert q s),
              sieveTripleTerm (a₁ * k, gd)) =
          (∑ a₂ ∈ PairQ, ∑ a₃ ∈ PairQ, sieveTripleTerm (a₁, (a₂, a₃))) * S_tail := by
        intro a₁ ha₁
        have hk_step : ∀ k ∈ smoothSet s,
            (∑ gd ∈ smoothSet (insert q s) ×ˢ smoothSet (insert q s),
              sieveTripleTerm (a₁ * k, gd)) =
            ∑ a₂ ∈ PairQ, ∑ a₃ ∈ PairQ,
              sieveTripleTerm (a₁, (a₂, a₃)) *
                (∑ g ∈ smoothSet s, ∑ d ∈ smoothSet s, sieveTripleTerm (k, (g, d))) := by
          intro k hk
          rw [Finset.sum_product, sum_smoothSet_insert hq_pr hqs hs_pr]
          have ha2_step : ∀ a₂ ∈ PairQ,
              (∑ g ∈ smoothSet s, ∑ d' ∈ smoothSet (insert q s),
                sieveTripleTerm (a₁ * k, (a₂ * g, d'))) =
              ∑ a₃ ∈ PairQ,
                sieveTripleTerm (a₁, (a₂, a₃)) *
                  (∑ g ∈ smoothSet s, ∑ d ∈ smoothSet s, sieveTripleTerm (k, (g, d))) := by
            intro a₂ ha₂
            have hg_step : ∀ g ∈ smoothSet s,
                (∑ d' ∈ smoothSet (insert q s), sieveTripleTerm (a₁ * k, (a₂ * g, d'))) =
                ∑ a₃ ∈ PairQ,
                  sieveTripleTerm (a₁, (a₂, a₃)) *
                    (∑ d ∈ smoothSet s, sieveTripleTerm (k, (g, d))) := by
              intro g hg
              rw [sum_smoothSet_insert hq_pr hqs hs_pr]
              refine Finset.sum_congr rfl fun a₃ ha₃ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun d hd => hterm_mul a₁ ha₁ a₂ ha₂ a₃ ha₃ k hk g hg d hd
            rw [Finset.sum_congr rfl hg_step, Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₃ _ => (Finset.mul_sum _ _ _).symm
          exact Finset.sum_congr rfl ha2_step
        rw [Finset.sum_congr rfl hk_step, Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := smoothSet s) (t := PairQ), ← Finset.mul_sum, ← Finset.sum_mul]
        congr 1
        dsimp [S_tail]
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_product]
      rw [Finset.sum_congr rfl hstep1, ← Finset.sum_mul]
    -- Evaluate the 8-state prime factor at `q`
    have h8state :
        ((1 - 1 / ((q : ℝ) ^ 2)) ^ 3) *
          (∑ a₁ ∈ PairQ, ∑ a₂ ∈ PairQ, ∑ a₃ ∈ PairQ, sieveTripleTerm (a₁, (a₂, a₃))) =
          localEulerFactor q := by
      have h1q : (1 : ℕ) ≠ q := hq_pr.one_lt.ne
      simp only [PairQ, Finset.sum_pair h1q]
      have hs1 : sieveDirichletCoeff 1 = 1 := by
        unfold sieveDirichletCoeff
        split_ifs with h
        · simp
        · exact False.elim (h ⟨one_ne_zero, squarefree_one⟩)
      have hsq : sieveDirichletCoeff q = (-1 : ℝ) / ((q : ℝ) + 1) := by
        unfold sieveDirichletCoeff
        split_ifs with h
        · rw [hq_pr.primeFactors, Finset.card_singleton, pow_one, Finset.prod_singleton]
        · exact False.elim (h ⟨hq_pr.ne_zero, hq_pr.squarefree⟩)
      have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
      have hq_ne : (q : ℝ) ≠ 0 := by linarith
      have hq1_ne : (q : ℝ) + 1 ≠ 0 := by linarith
      have hl1q : Nat.lcm 1 q = q := by simp
      have hlq1 : Nat.lcm q 1 = q := by simp
      unfold sieveTripleTerm localEulerFactor
      simp only [ArithmeticFunction.moebius_apply_one, ArithmeticFunction.moebius_apply_prime hq_pr,
        hs1, hsq, Nat.lcm_self, hl1q, hlq1]
      push_cast
      field_simp [hq_ne, hq1_ne]
      ring
    rw [Finset.prod_insert hqs, Finset.prod_insert hqs, mul_pow, hsum_fac]
    calc (((1 - 1 / ((q : ℝ) ^ 2)) ^ 3) * ((∏ p ∈ s, (1 - 1 / ((p : ℝ) ^ 2))) ^ 3)) *
            ((∑ a₁ ∈ PairQ, ∑ a₂ ∈ PairQ, ∑ a₃ ∈ PairQ, sieveTripleTerm (a₁, (a₂, a₃))) *
              (∑ t ∈ smoothSet s ×ˢ (smoothSet s ×ˢ smoothSet s), sieveTripleTerm t))
        = (((1 - 1 / ((q : ℝ) ^ 2)) ^ 3) *
            (∑ a₁ ∈ PairQ, ∑ a₂ ∈ PairQ, ∑ a₃ ∈ PairQ, sieveTripleTerm (a₁, (a₂, a₃)))) *
          (((∏ p ∈ s, (1 - 1 / ((p : ℝ) ^ 2))) ^ 3) *
            (∑ t ∈ smoothSet s ×ˢ (smoothSet s ×ˢ smoothSet s), sieveTripleTerm t)) := by ring
      _ = localEulerFactor q * (∏ p ∈ s, localEulerFactor p) := by rw [h8state, ih hs_pr]

private lemma prod_one_sub_inv_sq_bounds {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    0 ≤ (∏ p ∈ S, (1 - 1 / ((p : ℝ) ^ 2))) ∧
    (∏ p ∈ S, (1 - 1 / ((p : ℝ) ^ 2))) ≤ 1 := by
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro _; simp
  · intro q s hqs ih hmem
    have hq_pr : q.Prime := hmem q (Finset.mem_insert_self q s)
    obtain ⟨h0, h1⟩ := ih (fun p hp => hmem p (Finset.mem_insert_of_mem hp))
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_pr.two_le
    have hinv_le : 1 / ((q : ℝ) ^ 2) ≤ 1 / 4 :=
      div_le_div_of_nonneg_left zero_le_one (by norm_num) (by nlinarith)
    have hinv_nn : (0 : ℝ) ≤ 1 / ((q : ℝ) ^ 2) := by positivity
    rw [Finset.prod_insert hqs]
    exact ⟨mul_nonneg (by linarith) h0,
      (mul_le_mul_of_nonneg_right (by linarith : 1 - 1 / ((q : ℝ) ^ 2) ≤ 1) h0).trans
        (by linarith only [h1])⟩

/-- **Step 3.4b**: Finite Euler product `∏_{p ≤ N} (1 - 1 / p²)` converges to `primLatConst`
with explicit rate `≤ 1 / N` for all `N ≥ 1`. -/
private lemma tendsto_prod_one_sub_inv_sq :
    Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime, (1 - 1 / ((p : ℝ) ^ 2)))
      atTop (nhds primLatConst) := by
  let P_N (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
  let C_N (N : ℕ) : ℝ := ∏ p ∈ P_N N, (1 - 1 / ((p : ℝ) ^ 2))
  have hbound : ∀ N : ℕ, 1 ≤ N → |C_N N - primLatConst| ≤ 1 / (N : ℝ) := by
    intro N hN
    let m_N : ℕ := ∏ p ∈ P_N N, p
    have hm_props := prod_primes_props (m := m_N) (P_N N) fun p hp =>
      ⟨(Finset.mem_filter.mp hp).2, Finset.dvd_prod_of_mem _ hp⟩
    have hm1 : 1 ≤ m_N := Nat.pos_of_ne_zero hm_props.1
    have hrel : C_N N * (∑' ℓ : ℕ, if Nat.Coprime ℓ m_N then primLatTerm ℓ else 0) = primLatConst := by
      have h := prod_one_sub_inv_sq_mul_tsum_coprime_eq hm1
      rw [hm_props.2.2.1] at h
      exact h
    have hsum1 :
        (∑ ℓ ∈ Finset.Icc 1 N,
          if Nat.Coprime ℓ m_N then (ArithmeticFunction.moebius ℓ : ℝ) / ((ℓ : ℝ) ^ 2) else 0) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro ℓ hℓ hℓ1
        obtain ⟨h1, hhi⟩ := Finset.mem_Icc.mp hℓ
        let p := ℓ.minFac
        have hp_pr : p.Prime := Nat.minFac_prime hℓ1
        have hp_dvd_ℓ : p ∣ ℓ := Nat.minFac_dvd ℓ
        have hp_le_N : p ≤ N := (Nat.minFac_le h1).trans hhi
        have hp_mem : p ∈ P_N N :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr⟩
        have hp_dvd_m : p ∣ m_N := Finset.dvd_prod_of_mem _ hp_mem
        have hnot_cop : ¬ Nat.Coprime ℓ m_N := fun hcop =>
          hp_pr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_dvd_ℓ hp_dvd_m)
        split_ifs
        rfl
      · intro hnot
        exact False.elim (hnot (Finset.mem_Icc.mpr ⟨le_rfl, hN⟩))
    have htail := abs_tsum_coprime_sub_sum_le m_N hN
    rw [hsum1] at htail
    have hCN_bounds : 0 ≤ C_N N ∧ C_N N ≤ 1 :=
      prod_one_sub_inv_sq_bounds fun _ hp => (Finset.mem_filter.mp hp).2
    calc |C_N N - primLatConst|
        = |C_N N * 1 - C_N N * (∑' ℓ : ℕ, if Nat.Coprime ℓ m_N then primLatTerm ℓ else 0)| := by
          rw [mul_one, hrel]
      _ = C_N N * |(∑' ℓ : ℕ, if Nat.Coprime ℓ m_N then primLatTerm ℓ else 0) - 1| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hCN_bounds.1, abs_sub_comm]
      _ ≤ 1 * (1 / (N : ℝ)) :=
          mul_le_mul hCN_bounds.2 htail (abs_nonneg _) zero_le_one
      _ = 1 / (N : ℝ) := one_mul _
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1div : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1div
  refine eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
  rw [Real.norm_eq_abs]
  exact hbound N hN

/-- **Step 3.4c**: Passing `N → ∞` from `boxSieveTriples B` through `Smooth_N³` to
`eulerProductAdic * shavedConeIntegral B`. -/
private lemma abs_pureSieve_sub_eulerProductAdic_le {B : ℝ} (hB : Real.exp 32 ≤ B) :
    |((primLatConst ^ 3 * ∑ t ∈ boxSieveTriples B, sieveTripleTerm t) *
        shavedConeIntegral B) -
      eulerProductAdic * shavedConeIntegral B| ≤
      (336 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * ((Real.log B) ^ 2) := by
  let L := Real.log B
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  obtain ⟨_, hcone_nn, hcone_le⟩ := integrableOn_shavedXZDomain_yScaleIntegral_and_le hB
  have hK1 : 1 ≤ K_mob B := Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
  have hLy1 : 1 ≤ L_y B := Nat.floor_pos.mpr (one_le_pow₀ (by linarith : (1 : ℝ) ≤ L))
  have hH1 : 1 ≤ Nat.floor B :=
    Nat.floor_pos.mpr (le_trans (by norm_num) ((Real.add_one_le_exp 32).trans hB))
  have hN1 : 1 ≤ N_glob B := by unfold N_glob; exact Nat.mul_pos (by omega) (Nat.pow_pos hH1)
  have hLy_le_K : L_y B ≤ K_mob B :=
    Nat.floor_mono (pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ L) (by omega : 16 ≤ 20))
  have hK_le_D : K_mob B ≤ D_glob B := by
    unfold D_glob
    calc K_mob B ≤ K_mob B * L_y B := Nat.le_mul_of_pos_right _ hLy1
      _ ≤ K_mob B * L_y B * N_glob B := Nat.le_mul_of_pos_right _ hN1
  have hLy_le_D : L_y B ≤ D_glob B := hLy_le_K.trans hK_le_D
  -- Bound `|(primLatConst³ * ∑_{boxSieveTriples B} sieveTripleTerm) - eulerProductAdic|`
  have heuler_diff :
      |(primLatConst ^ 3 * ∑ t ∈ boxSieveTriples B, sieveTripleTerm t) -
        eulerProductAdic| ≤
        (42 * divisorsPow16Const) / Real.sqrt (L_y B : ℝ) := by
    let S_box : ℝ := ∑ t ∈ boxSieveTriples B, sieveTripleTerm t
    let Box_sqf := (boxSieveTriples B).filter
      (fun t => Squarefree t.1 ∧ Squarefree t.2.1 ∧ Squarefree t.2.2)
    have hbox_eq_sqf : S_box = ∑ t ∈ Box_sqf, sieveTripleTerm t := by
      dsimp [S_box, Box_sqf]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with hsq
      · rfl
      · unfold sieveTripleTerm
        by_cases h1 : Squarefree t.1
        · by_cases h2 : Squarefree t.2.1
          · have hnot3 : ¬ Squarefree t.2.2 := fun h3 => hsq ⟨h1, h2, h3⟩
            have hz : sieveDirichletCoeff t.2.2 = 0 := by
              unfold sieveDirichletCoeff
              split_ifs with hc
              · exact False.elim (hnot3 hc.2)
              · rfl
            rw [hz, mul_zero, zero_div]
          · have hz : sieveDirichletCoeff t.2.1 = 0 := by
              unfold sieveDirichletCoeff
              split_ifs with hc
              · exact False.elim (h2 hc.2)
              · rfl
            rw [hz, mul_zero, zero_mul, zero_div]
        · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h1,
              Int.cast_zero, zero_mul, zero_mul, zero_div]
    let P_N (N : ℕ) : Finset ℕ := (Finset.range (N + 1)).filter Nat.Prime
    let C_N (N : ℕ) : ℝ := ∏ p ∈ P_N N, (1 - 1 / ((p : ℝ) ^ 2))
    let E_N (N : ℕ) : ℝ := ∏ p ∈ P_N N, localEulerFactor p
    have hlim_lhs :
        Tendsto (fun N : ℕ => |primLatConst ^ 3 * S_box - E_N N|)
          atTop (nhds |primLatConst ^ 3 * S_box - eulerProductAdic|) :=
      (continuous_abs.tendsto _).comp
        (tendsto_const_nhds.sub tendsto_eulerProductAdic_and_pos.1)
    have hlim_rhs :
        Tendsto
          (fun N : ℕ =>
            |primLatConst ^ 3 - (C_N N) ^ 3| * |S_box| +
              (42 * divisorsPow16Const) / Real.sqrt (L_y B : ℝ))
          atTop (nhds ((42 * divisorsPow16Const) / Real.sqrt (L_y B : ℝ))) := by
      have h0 : Tendsto (fun N : ℕ => |primLatConst ^ 3 - (C_N N) ^ 3| * |S_box|)
          atTop (nhds 0) := by
        have hc3 : Tendsto (fun N : ℕ => (C_N N) ^ 3) atTop (nhds (primLatConst ^ 3)) :=
          tendsto_prod_one_sub_inv_sq.pow 3
        have hsub : Tendsto (fun N : ℕ => |primLatConst ^ 3 - (C_N N) ^ 3|) atTop (nhds 0) := by
          have h1 : Tendsto (fun N : ℕ => primLatConst ^ 3 - (C_N N) ^ 3)
              atTop (nhds (primLatConst ^ 3 - primLatConst ^ 3)) :=
            tendsto_const_nhds.sub hc3
          rw [sub_self] at h1
          have h2 := (continuous_abs.tendsto (0 : ℝ)).comp h1
          rw [abs_zero] at h2
          exact h2
        simpa [zero_mul] using hsub.mul_const |S_box|
      simpa [zero_add] using h0.add tendsto_const_nhds
    refine le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
      (eventually_atTop.mpr ⟨D_glob B, fun N hND => ?_⟩)
    let Smooth3 := smoothSet (P_N N) ×ˢ (smoothSet (P_N N) ×ˢ smoothSet (P_N N))
    have hP_pr : ∀ p ∈ P_N N, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
    have hEN_eq : E_N N = ((C_N N) ^ 3) * (∑ t ∈ Smooth3, sieveTripleTerm t) :=
      (prod_localEulerFactor_eq_smooth_sum hP_pr).symm
    -- Every `m` with `1 ≤ m ≤ N` and `Squarefree m` lies in `smoothSet (P_N N)`
    have hmem_smooth : ∀ {m : ℕ}, 1 ≤ m → m ≤ N → Squarefree m → m ∈ smoothSet (P_N N) := by
      intro m hm1 hmN hsq
      have hm0 : m ≠ 0 := by omega
      refine Finset.mem_image.mpr ⟨m.primeFactors, Finset.mem_powerset.mpr fun p hp => ?_,
        prod_primeFactors_of_ne_zero_squarefree hm0 hsq⟩
      obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      have hp_le : p ≤ N := (Nat.le_of_dvd hm1 hp_dvd).trans hmN
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp_pr⟩
    have hsub_smooth : Box_sqf ⊆ Smooth3 := by
      rintro ⟨k, g, d⟩ ht
      obtain ⟨ht_box, hk_sq, hg_sq, hd_sq⟩ := Finset.mem_filter.mp ht
      obtain ⟨hk_m, hgd_m⟩ := Finset.mem_product.mp ht_box
      obtain ⟨hg_m, hd_m⟩ := Finset.mem_product.mp hgd_m
      obtain ⟨hk1, hk_hi⟩ := Finset.mem_Icc.mp hk_m
      obtain ⟨hg1, hg_hi⟩ := Finset.mem_Icc.mp hg_m
      obtain ⟨hd1, hd_hi⟩ := Finset.mem_Icc.mp hd_m
      exact Finset.mem_product.mpr
        ⟨hmem_smooth hk1 (hk_hi.trans (hK_le_D.trans hND)) hk_sq,
         Finset.mem_product.mpr
          ⟨hmem_smooth hg1 (hg_hi.trans (hLy_le_D.trans hND)) hg_sq,
           hmem_smooth hd1 (hd_hi.trans hND) hd_sq⟩⟩
    -- Tail `Smooth3 \ Box_sqf` has `lcm(lcm(k, g), d) > L_y B`
    have hsdiff_le :
        |(∑ t ∈ Smooth3, sieveTripleTerm t) - S_box| ≤
          (42 * divisorsPow16Const) / Real.sqrt (L_y B : ℝ) := by
      rw [hbox_eq_sqf, ← Finset.sum_sdiff hsub_smooth, add_sub_cancel_right]
      have htail_props : ∀ t ∈ Smooth3 \ Box_sqf,
          1 ≤ t.1 ∧ 1 ≤ t.2.1 ∧ 1 ≤ t.2.2 ∧
            L_y B < Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 := by
        rintro ⟨k, g, d⟩ ht
        obtain ⟨ht_sm, ht_not⟩ := Finset.mem_sdiff.mp ht
        obtain ⟨hk_sm, hgd_sm⟩ := Finset.mem_product.mp ht_sm
        obtain ⟨hg_sm, hd_sm⟩ := Finset.mem_product.mp hgd_sm
        obtain ⟨hk1, hk_sq, _⟩ := smoothSet_props hP_pr hk_sm
        obtain ⟨hg1, hg_sq, _⟩ := smoothSet_props hP_pr hg_sm
        obtain ⟨hd1, hd_sq, _⟩ := smoothSet_props hP_pr hd_sm
        dsimp only
        have hnot_box : (k, (g, d)) ∉ boxSieveTriples B := fun hbox =>
          ht_not (Finset.mem_filter.mpr ⟨hbox, hk_sq, hg_sq, hd_sq⟩)
        have hL_pos : 1 ≤ Nat.lcm (Nat.lcm k g) d := Nat.lcm_pos (Nat.lcm_pos hk1 hg1) hd1
        have hk_le_L : k ≤ Nat.lcm (Nat.lcm k g) d :=
          Nat.le_of_dvd hL_pos (dvd_trans (Nat.dvd_lcm_left k g) (Nat.dvd_lcm_left _ d))
        have hg_le_L : g ≤ Nat.lcm (Nat.lcm k g) d :=
          Nat.le_of_dvd hL_pos (dvd_trans (Nat.dvd_lcm_right k g) (Nat.dvd_lcm_left _ d))
        have hd_le_L : d ≤ Nat.lcm (Nat.lcm k g) d :=
          Nat.le_of_dvd hL_pos (Nat.dvd_lcm_right _ d)
        have hgt_Ly : L_y B < Nat.lcm (Nat.lcm k g) d := by
          by_contra hle
          have hk_hi : k ≤ K_mob B := by
            by_contra hk_gt
            have : L_y B < k := lt_of_le_of_lt hLy_le_K (not_le.mp hk_gt)
            omega
          have hg_hi : g ≤ L_y B := by omega
          have hd_hi : d ≤ D_glob B := by
            by_contra hd_gt
            have : L_y B < d := lt_of_le_of_lt hLy_le_D (not_le.mp hd_gt)
            omega
          exact hnot_box (Finset.mem_product.mpr
            ⟨Finset.mem_Icc.mpr ⟨hk1, hk_hi⟩,
             Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg1, hg_hi⟩,
               Finset.mem_Icc.mpr ⟨hd1, hd_hi⟩⟩⟩)
        exact ⟨hk1, hg1, hd1, hgt_Ly⟩
      have hpt : ∀ t ∈ Smooth3 \ Box_sqf,
          |sieveTripleTerm t| ≤
            (13 + 2 * Real.log ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)) /
              ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) *
                ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ)) := by
        rintro ⟨k, g, d⟩ ht
        obtain ⟨hk1, hg1, hd1, _⟩ := htail_props (k, (g, d)) ht
        dsimp only
        let L_nat := Nat.lcm (Nat.lcm k g) d
        have hL_pos : 1 ≤ L_nat := Nat.lcm_pos (Nat.lcm_pos hk1 hg1) hd1
        have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hg_r : (0 : ℝ) < (g : ℝ) := by exact_mod_cast hg1
        have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
        have hL_r : (0 : ℝ) < (L_nat : ℝ) := by exact_mod_cast hL_pos
        unfold sieveTripleTerm; dsimp only
        rw [abs_div, abs_mul, abs_mul, abs_of_pos (mul_pos hk_r hL_r)]
        have hnum :
            |(ArithmeticFunction.moebius k : ℝ)| *
              |sieveDirichletCoeff g| * |sieveDirichletCoeff d| ≤
            1 / ((g : ℝ) * (d : ℝ)) := by
          calc |(ArithmeticFunction.moebius k : ℝ)| *
                |sieveDirichletCoeff g| * |sieveDirichletCoeff d|
              ≤ 1 * (1 / (g : ℝ)) * (1 / (d : ℝ)) :=
                mul_le_mul
                  (mul_le_mul (abs_moebius_cast_le_one k) (abs_sieveDirichletCoeff_le hg1)
                    (abs_nonneg _) zero_le_one)
                  (abs_sieveDirichletCoeff_le hd1) (abs_nonneg _) (by positivity)
            _ = 1 / ((g : ℝ) * (d : ℝ)) := by ring
        have h13 : (1 : ℝ) ≤ 13 + 2 * Real.log (L_nat : ℝ) := by
          have : 0 ≤ Real.log (L_nat : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hL_pos)
          linarith
        calc (|(ArithmeticFunction.moebius k : ℝ)| *
                |sieveDirichletCoeff g| * |sieveDirichletCoeff d|) / ((k : ℝ) * (L_nat : ℝ))
            ≤ (1 / ((g : ℝ) * (d : ℝ))) / ((k : ℝ) * (L_nat : ℝ)) :=
              div_le_div_of_nonneg_right hnum (by positivity)
          _ = 1 / ((k : ℝ) * (g : ℝ) * (d : ℝ) * (L_nat : ℝ)) := by
              field_simp [hk_r.ne', hg_r.ne', hd_r.ne', hL_r.ne']
          _ ≤ (13 + 2 * Real.log (L_nat : ℝ)) / ((k : ℝ) * (g : ℝ) * (d : ℝ) * (L_nat : ℝ)) :=
              div_le_div_of_nonneg_right h13 (by positivity)
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum hpt).trans (sum_triples_lcm_gt_le hLy1 _ htail_props))
    have hCN3_bounds : 0 ≤ (C_N N) ^ 3 ∧ (C_N N) ^ 3 ≤ 1 := by
      have hCN : 0 ≤ C_N N ∧ C_N N ≤ 1 := prod_one_sub_inv_sq_bounds hP_pr
      exact ⟨pow_nonneg hCN.1 3, pow_le_one₀ hCN.1 hCN.2⟩
    dsimp only
    rw [hEN_eq]
    calc |primLatConst ^ 3 * S_box - ((C_N N) ^ 3) * (∑ t ∈ Smooth3, sieveTripleTerm t)|
        = |(primLatConst ^ 3 - (C_N N) ^ 3) * S_box +
            ((C_N N) ^ 3) * (S_box - ∑ t ∈ Smooth3, sieveTripleTerm t)| := by ring_nf
      _ ≤ |(primLatConst ^ 3 - (C_N N) ^ 3) * S_box| +
            |((C_N N) ^ 3) * (S_box - ∑ t ∈ Smooth3, sieveTripleTerm t)| := abs_add_le _ _
      _ = |primLatConst ^ 3 - (C_N N) ^ 3| * |S_box| +
            ((C_N N) ^ 3) * |(∑ t ∈ Smooth3, sieveTripleTerm t) - S_box| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hCN3_bounds.1, abs_sub_comm S_box]
      _ ≤ |primLatConst ^ 3 - (C_N N) ^ 3| * |S_box| +
            1 * ((42 * divisorsPow16Const) / Real.sqrt (L_y B : ℝ)) :=
          add_le_add le_rfl (mul_le_mul hCN3_bounds.2 hsdiff_le (abs_nonneg _) zero_le_one)
      _ = |primLatConst ^ 3 - (C_N N) ^ 3| * |S_box| +
            (42 * divisorsPow16Const) / Real.sqrt (L_y B : ℝ) := by rw [one_mul]
  -- Lower bound `L^8 / 2 ≤ √(L_y B)` and multiply by `shavedConeIntegral B ≤ 4 * 10^9 * B * L^3`
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  have hL_pos : 0 < L := by linarith only [hL]
  have hsqrt_Ly : (L ^ 8) / 2 ≤ Real.sqrt (L_y B : ℝ) := by
    have h16_ge4 : (4 : ℝ) ≤ L ^ 16 := by
      calc (4 : ℝ) ≤ L := by linarith
        _ = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 16 := pow_le_pow_right₀ (by linarith) (by omega)
    have hlt := Nat.lt_floor_add_one (L ^ 16)
    change L ^ 16 < (L_y B : ℝ) + 1 at hlt
    have hsq_le : ((L ^ 8) / 2) ^ 2 ≤ (L_y B : ℝ) := by
      have : ((L ^ 8) / 2) ^ 2 = (L ^ 16) / 4 := by ring
      rw [this]; linarith
    have hnn : 0 ≤ (L ^ 8) / 2 := by positivity
    rw [← Real.sqrt_sq hnn]
    exact Real.sqrt_le_sqrt hsq_le
  rw [← sub_mul, abs_mul, abs_of_nonneg hcone_nn]
  have hC_nn : 0 ≤ divisorsPow16Const := le_trans zero_le_one divisorsPow16Const_ge_one
  have hlog_pos : 0 < Real.log B := hL_pos
  calc |((primLatConst ^ 3 * ∑ t ∈ boxSieveTriples B, sieveTripleTerm t) - eulerProductAdic)| *
          shavedConeIntegral B
      ≤ ((42 * divisorsPow16Const) / Real.sqrt (L_y B : ℝ)) *
          (4 * (10 : ℝ) ^ 9 * B * ((Real.log B) ^ 3)) :=
        mul_le_mul heuler_diff hcone_le hcone_nn (by positivity)
    _ ≤ ((42 * divisorsPow16Const) / (((Real.log B) ^ 8) / 2)) *
          (4 * (10 : ℝ) ^ 9 * B * ((Real.log B) ^ 3)) :=
        mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_Ly)
          (by positivity)
    _ = (((336 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * ((Real.log B) ^ 2)) * Real.log B) /
          ((Real.log B) ^ 8) := by
        have hL8 : (Real.log B) ^ 8 ≠ 0 := pow_ne_zero 8 hlog_pos.ne'
        field_simp [hL8]; ring
    _ ≤ (((336 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * ((Real.log B) ^ 2)) * ((Real.log B) ^ 8)) /
          ((Real.log B) ^ 8) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have h18 : Real.log B ≤ (Real.log B) ^ 8 := by
          calc Real.log B = (Real.log B) ^ 1 := (pow_one _).symm
            _ ≤ (Real.log B) ^ 8 := pow_le_pow_right₀ (by linarith only [hL]) (by omega)
        exact mul_le_mul_of_nonneg_left h18 (by positivity)
    _ = (336 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * ((Real.log B) ^ 2) :=
        mul_div_cancel_right₀ _ (pow_ne_zero 8 hlog_pos.ne')

/-- **Main `(x, z)` Hyperbola & Adic Euler Product Reduction Theorem**:
For `B ≥ exp 32`, `#(openTriplesFinset B)` equals `eulerProductAdic * shavedConeIntegral B`
up to `O(B (log B)² (log log B)²)`. -/
theorem abs_openTriples_sub_eulerProduct_cone_le :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℝ, Real.exp 32 ≤ B →
      |((openTriplesFinset B).card : ℝ) -
        eulerProductAdic * shavedConeIntegral B| ≤
        C * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
  obtain ⟨C₀, hC₀_pos, h₀⟩ := abs_openTriples_sub_yTruncArea_sum_le
  have hC16 : 1 ≤ divisorsPow16Const := divisorsPow16Const_ge_one
  let C_tot : ℝ :=
    C₀ + (10 : ℝ) ^ 160 * (divisorsPow16Const ^ 3) +
      440 * (10 : ℝ) ^ 9 * divisorsPow16Const +
      (10 : ℝ) ^ 16 +
      336 * (10 : ℝ) ^ 9 * divisorsPow16Const
  refine ⟨C_tot, by dsimp [C_tot]; positivity, ?_⟩
  intro B hB
  have hB_pos : 0 < B := lt_of_lt_of_le (Real.exp_pos 32) hB
  let L := Real.log B
  let LL := Real.log L
  have hL : 32 ≤ L := by
    dsimp [L]; rw [← Real.log_exp 32]; exact Real.log_le_log (Real.exp_pos 32) hB
  have hLL_ge1 : (1 : ℝ) ≤ LL := by
    dsimp [LL]
    have he1_le_32 : Real.exp 1 ≤ 32 := by
      have h1 : (1 / 2 : ℝ) ≤ (Real.exp (1 / 2 : ℝ))⁻¹ := by
        have := Real.add_one_le_exp (-(1 / 2 : ℝ)); rw [Real.exp_neg] at this; linarith
      have hp := Real.exp_pos (1 / 2 : ℝ)
      have hm := mul_le_mul_of_nonneg_left h1 hp.le
      rw [mul_inv_cancel₀ hp.ne'] at hm
      have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by linarith
      calc Real.exp 1 = Real.exp ((1 / 2 : ℝ) + (1 / 2 : ℝ)) := by norm_num
        _ = Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) := Real.exp_add _ _
        _ ≤ 2 * 2 := mul_le_mul he_half he_half (Real.exp_nonneg _) (by norm_num)
        _ ≤ 32 := by norm_num
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (he1_le_32.trans hL)
  have hLL2_ge1 : (1 : ℝ) ≤ LL ^ 2 := one_le_pow₀ hLL_ge1
  have e0 := h₀ B hB
  have e1 := abs_yTruncArea_sum_sub_dyadContHyp_le hB
  have e2 := abs_dyadContHyp_sub_boxSieve_cone_le hB
  have e3 := abs_boxSieve_yTotient_sub_pureSieve_le hB
  have e4 := abs_pureSieve_sub_eulerProductAdic_le hB
  let A0 : ℝ := ((openTriplesFinset B).card : ℝ)
  let A1 : ℝ := ∑ e ∈ Finset.Icc 1 (Nat.floor B),
    ∑ k ∈ Finset.Icc 1 (K_mob B),
      (ArithmeticFunction.moebius k : ℝ) * ySieveTruncFactor B (e * k) *
        (∑ xz ∈ shavedXZPairs B (e * k), shavedYArea B (Nat.floor B : ℝ) e xz.1 xz.2)
  let A2 : ℝ := ∑ jk ∈ Finset.range (dyadSteps B) ×ˢ Finset.range (dyadSteps B),
    ∑ k ∈ Finset.Icc 1 (K_mob B),
      ∑ g ∈ Finset.Icc 1 (L_y B),
        (ArithmeticFunction.moebius k : ℝ) * yTotientCoeff B g *
          contHypBranchesBox B
            (xDyadPt B jk.1) (xDyadPt B (jk.1 + 1))
            (zDyadPt B jk.2) (zDyadPt B (jk.2 + 1)) k g
  let A3 : ℝ :=
    (primLatConst ^ 2 *
      ∑ t ∈ boxSieveTriples B,
        ((ArithmeticFunction.moebius t.1 : ℝ) * yTotientCoeff B t.2.1 *
          sieveDirichletCoeff t.2.2) /
          ((t.1 : ℝ) * ((Nat.lcm (Nat.lcm t.1 t.2.1) t.2.2 : ℕ) : ℝ))) *
      shavedConeIntegral B
  let A4 : ℝ := (primLatConst ^ 3 * ∑ t ∈ boxSieveTriples B, sieveTripleTerm t) * shavedConeIntegral B
  let A5 : ℝ := eulerProductAdic * shavedConeIntegral B
  have htri : |A0 - A5| ≤ |A0 - A1| + |A1 - A2| + |A2 - A3| + |A3 - A4| + |A4 - A5| := by
    have h05 : A0 - A5 = (A0 - A1) + (A1 - A2) + (A2 - A3) + (A3 - A4) + (A4 - A5) := by ring
    rw [h05]
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
    exact abs_add_le _ _
  have he2' : |A2 - A3| ≤ (440 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * (L ^ 2) * (LL ^ 2) := by
    calc |A2 - A3| ≤ (440 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * (L ^ 2) * 1 := by
          rw [mul_one]; exact e2
      _ ≤ (440 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * (L ^ 2) * (LL ^ 2) :=
          mul_le_mul_of_nonneg_left hLL2_ge1 (by positivity)
  have he3' : |A3 - A4| ≤ (10 : ℝ) ^ 16 * B * (L ^ 2) * (LL ^ 2) := by
    calc |A3 - A4| ≤ (10 : ℝ) ^ 16 * B * (L ^ 2) * 1 := by rw [mul_one]; exact e3
      _ ≤ (10 : ℝ) ^ 16 * B * (L ^ 2) * (LL ^ 2) :=
          mul_le_mul_of_nonneg_left hLL2_ge1 (by positivity)
  have he4' : |A4 - A5| ≤ (336 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * (L ^ 2) * (LL ^ 2) := by
    calc |A4 - A5| ≤ (336 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * (L ^ 2) * 1 := by
          rw [mul_one]; exact e4
      _ ≤ (336 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * (L ^ 2) * (LL ^ 2) :=
          mul_le_mul_of_nonneg_left hLL2_ge1 (by positivity)
  dsimp only [L, LL] at e1 he2' he3' he4' ⊢
  calc |A0 - A5|
      ≤ |A0 - A1| + |A1 - A2| + |A2 - A3| + |A3 - A4| + |A4 - A5| := htri
    _ ≤ C₀ * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
        ((10 : ℝ) ^ 160 * (divisorsPow16Const ^ 3)) * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
        (440 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
        (10 : ℝ) ^ 16 * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 +
        (336 * (10 : ℝ) ^ 9 * divisorsPow16Const) * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 :=
      add_le_add (add_le_add (add_le_add (add_le_add e0 e1) he2') he3') he4'
    _ = C_tot * B * (Real.log B) ^ 2 * (Real.log (Real.log B)) ^ 2 := by
      dsimp only [C_tot]; ring

end TruthMines.Results.FanoThreefold43Manin

end
