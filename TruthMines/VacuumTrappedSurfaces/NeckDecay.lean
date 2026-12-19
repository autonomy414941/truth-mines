module

public import TruthMines.VacuumTrappedSurfaces.NeckCompression

/-!
# Asymptotic `H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` norm decay under neck compression

Given any smooth 3D Einstein vacuum seed `(gSeed, kSeed)` with constant Kasner core on
`{‖y‖ ≤ 21/10}` and a smooth 4D lift `(G4, K4)` satisfying polynomial decay
`|∂^m (G4 - I_3)(Y)| ≤ C (1 + rad4 Y)^{-1/2 - m}` (`m ≤ 2`) and
`|∂^m K4(Y)| ≤ C (1 + rad4 Y)^{-5/4 - m}` (`m ≤ 1`), this module proves an explicit
`O(2^{-n/2})` upper bound on
`sym2H32RestrictNorm3 (Metric.ball 0 1) (gNeck n gSeed - euclidMetric3) +
 sym2H12RestrictNorm3 (Metric.ball 0 1) (kNeck n kSeed)` for all `n ≥ 1`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Matrix Set
open scoped ContDiff ENNReal Real

namespace TruthMines.VacuumTrappedSurfaces

/-! ### 1. Packaged 4D-lifted asymptotically flat 3D Einstein vacuum seed -/

/-- A smooth globally defined 3D Einstein vacuum initial data set `(gSeed, kSeed)` on `ℝ³`,
equipped with a smooth `3 × 3` matrix-valued 4D lift `(G4, K4)` on `ℝ³ × ℝ` satisfying
`O(r^{-1/2 - m})` / `O(r^{-5/4 - m})` Cartesian derivative decay (without prescribing the specific
core tensor inside `{‖y‖ ≤ 21/10}`). -/
structure SeedDecay4 where
  gSeed : Sym2Field3
  kSeed : Sym2Field3
  G4 : Vec4 → Matrix (Fin 3) (Fin 3) ℝ
  K4 : Vec4 → Matrix (Fin 3) (Fin 3) ℝ
  C : ℝ
  C_ge_one : 1 ≤ C
  vac : SatisfiesVacuumConstraints3 gSeed kSeed Set.univ
  g_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 => gSeed y i j)
  k_smooth : ∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun y : Vec3 => kSeed y i j)
  G4_slice : ∀ y : Vec3, G4 (y, 0) = gSeed y
  K4_slice : ∀ y : Vec3, K4 (y, 0) = kSeed y
  G4_smooth : ∀ i j : Fin 3, ContDiff ℝ 2 (fun p : Vec4 => G4 p i j)
  K4_smooth : ∀ i j : Fin 3, ContDiff ℝ 1 (fun p : Vec4 => K4 p i j)
  G4_decay0 : ∀ i j : Fin 3, ∀ Y : Vec4,
    Real.sqrt (1 + rad4 Y) *
      |G4 Y i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ C
  G4_decay1 : ∀ i j : Fin 3, ∀ d : Dir4, ∀ Y : Vec4,
    Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) *
      |pderiv4 d (fun Z => G4 Z i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) Y| ≤ C
  G4_decay2 : ∀ i j : Fin 3, ∀ d1 d2 : Dir4, ∀ Y : Vec4,
    Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) ^ 2 *
      |pderiv4 d2 (pderiv4 d1 (fun Z => G4 Z i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)) Y| ≤ C
  K4_decay0 : ∀ i j : Fin 3, ∀ Y : Vec4,
    Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) * |K4 Y i j| ≤ C
  K4_decay1 : ∀ i j : Fin 3, ∀ d : Dir4, ∀ Y : Vec4,
    Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) ^ 2 *
      |pderiv4 d (fun Z => K4 Z i j) Y| ≤ C

/-- A smooth globally defined 3D Einstein vacuum initial data set `(gSeed, kSeed)` on `ℝ³` agreeing
with the constant flat-Kasner slice `(I_3, kasnerMat3)` on `{‖y‖ ≤ 21/10}`, equipped with a smooth
`3 × 3` matrix-valued 4D lift `(G4, K4)` on `ℝ³ × ℝ` with `O(r^{-1/2 - m})` / `O(r^{-5/4 - m})`
Cartesian derivative decay. -/
structure SeedLift4 extends SeedDecay4 where
  core_g : ∀ y : Vec3, ‖y‖ ≤ (21 / 10 : ℝ) → gSeed y = 1
  core_k : ∀ y : Vec3, ‖y‖ ≤ (21 / 10 : ℝ) → kSeed y = kasnerMat3

instance : Coe SeedLift4 SeedDecay4 := ⟨SeedLift4.toSeedDecay4⟩

/-! ### 2. First, second, and third derivatives of `neckScale n` on `(0, ∞)` -/

private def ratF1 (r1 : ℝ) (q : ℝ) : ℝ :=
  (2 * q) / (q ^ 2 + r1 ^ 4)

private def ratF2 (r1 : ℝ) (q : ℝ) : ℝ :=
  (2 * (r1 ^ 4 - q ^ 2)) / (q ^ 2 + r1 ^ 4) ^ 2

private def ratF3 (r1 : ℝ) (q : ℝ) : ℝ :=
  (4 * q * (q ^ 2 - 3 * r1 ^ 4)) / (q ^ 2 + r1 ^ 4) ^ 3

private lemma hasDerivAt_ratF1 {r1 : ℝ} (hr1 : 0 < r1) (q : ℝ) :
    HasDerivAt (ratF1 r1) (ratF2 r1 q) q := by
  unfold ratF1 ratF2
  have hden : q ^ 2 + r1 ^ 4 ≠ 0 :=
    ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg q) (pow_pos hr1 4))
  have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 q := by
    simpa using (hasDerivAt_id q).const_mul (2 : ℝ)
  have hdd : HasDerivAt (fun t : ℝ => t ^ 2 + r1 ^ 4) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).add_const (r1 ^ 4)
  convert hnum.div hdd hden using 1
  ring

private lemma hasDerivAt_ratF2 {r1 : ℝ} (hr1 : 0 < r1) (q : ℝ) :
    HasDerivAt (ratF2 r1) (ratF3 r1 q) q := by
  unfold ratF2 ratF3
  have hpos : 0 < q ^ 2 + r1 ^ 4 :=
    add_pos_of_nonneg_of_pos (sq_nonneg q) (pow_pos hr1 4)
  have hden2 : (q ^ 2 + r1 ^ 4) ^ 2 ≠ 0 := ne_of_gt (pow_pos hpos 2)
  have hnum : HasDerivAt (fun t : ℝ => 2 * (r1 ^ 4 - t ^ 2)) (-4 * q) q := by
    have h1 : HasDerivAt (fun t : ℝ => r1 ^ 4 - t ^ 2) (-(2 * q)) q := by
      simpa using (hasDerivAt_pow 2 q).const_sub (r1 ^ 4)
    convert h1.const_mul (2 : ℝ) using 1
    ring
  have hdd : HasDerivAt (fun t : ℝ => (t ^ 2 + r1 ^ 4) ^ 2)
      (2 * (q ^ 2 + r1 ^ 4) * (2 * q)) q := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + r1 ^ 4) (2 * q) q := by
      simpa using (hasDerivAt_pow 2 q).add_const (r1 ^ 4)
    convert h1.pow 2 using 1
    ring
  convert hnum.div hdd hden2 using 1
  have hne : q ^ 2 + r1 ^ 4 ≠ 0 := ne_of_gt hpos
  field_simp [hne]
  ring

private lemma abs_ratF1_le {r1 q : ℝ} (hr1 : 0 < r1) (hq : 0 < q) :
    |ratF1 r1 q| ≤ 2 / q := by
  unfold ratF1
  have hden : 0 < q ^ 2 + r1 ^ 4 := add_pos (sq_pos_of_pos hq) (pow_pos hr1 4)
  rw [abs_of_pos (div_pos (by positivity) hden), div_le_div_iff₀ hden hq]
  nlinarith [pow_pos hr1 4]

private lemma abs_ratF2_le {r1 q : ℝ} (hr1 : 0 < r1) (hq : 0 < q) :
    |ratF2 r1 q| ≤ 2 / q ^ 2 := by
  unfold ratF2
  have hden : 0 < q ^ 2 + r1 ^ 4 := add_pos (sq_pos_of_pos hq) (pow_pos hr1 4)
  rw [abs_div, abs_of_pos (pow_pos hden 2), div_le_div_iff₀ (pow_pos hden 2) (sq_pos_of_pos hq)]
  have hnum : |2 * (r1 ^ 4 - q ^ 2)| ≤ 2 * (q ^ 2 + r1 ^ 4) := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg q, pow_pos hr1 4]
  have hq2 : q ^ 2 ≤ q ^ 2 + r1 ^ 4 := by linarith [pow_pos hr1 4]
  nlinarith [sq_pos_of_pos hq, hden]

private lemma abs_ratF3_le {r1 q : ℝ} (hr1 : 0 < r1) (hq : 0 < q) :
    |ratF3 r1 q| ≤ 12 / q ^ 3 := by
  unfold ratF3
  have hden : 0 < q ^ 2 + r1 ^ 4 := add_pos (sq_pos_of_pos hq) (pow_pos hr1 4)
  rw [abs_div, abs_of_pos (pow_pos hden 3),
      div_le_div_iff₀ (pow_pos hden 3) (pow_pos hq 3)]
  have hnum : |4 * q * (q ^ 2 - 3 * r1 ^ 4)| ≤ 12 * q * (q ^ 2 + r1 ^ 4) := by
    rw [abs_le]
    constructor <;> nlinarith [hq, sq_nonneg q, pow_pos hr1 4]
  have hq4 : q ^ 4 ≤ (q ^ 2 + r1 ^ 4) ^ 2 := by
    have hq2 : q ^ 2 ≤ q ^ 2 + r1 ^ 4 := by linarith [pow_pos hr1 4]
    calc q ^ 4 = (q ^ 2) ^ 2 := by ring
      _ ≤ (q ^ 2 + r1 ^ 4) ^ 2 := pow_le_pow_left₀ (sq_nonneg q) hq2 2
  calc |4 * q * (q ^ 2 - 3 * r1 ^ 4)| * q ^ 3
      ≤ (12 * q * (q ^ 2 + r1 ^ 4)) * q ^ 3 :=
        mul_le_mul_of_nonneg_right hnum (pow_nonneg (le_of_lt hq) 3)
    _ = 12 * (q ^ 2 + r1 ^ 4) * q ^ 4 := by ring
    _ ≤ 12 * (q ^ 2 + r1 ^ 4) * (q ^ 2 + r1 ^ 4) ^ 2 :=
        mul_le_mul_of_nonneg_left hq4 (by positivity)
    _ = 12 * (q ^ 2 + r1 ^ 4) ^ 3 := by ring

/-- Universal constant bounding `|A_n^{(m)}(q)| / (Λ_n q^{-m})` for `m ∈ {1, 2, 3}` and `q > 0`. -/
def neckDerivConst : ℝ :=
  48 * tauDerivBound * ((Real.log 2)⁻¹ + ((Real.log 2)⁻¹) ^ 2 + ((Real.log 2)⁻¹) ^ 3)

lemma neckDerivConst_pos : 0 < neckDerivConst := by
  unfold neckDerivConst
  have htb : 0 < tauDerivBound := tauDerivBound_pos
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  positivity

private lemma deriv_neckScale_eq (n : ℕ) (q : ℝ) :
    deriv (neckScale n) q =
      ((1 - lambdaCore n) / denomNeck n) *
        (deriv Real.smoothTransition (neckCoord n q) * ratF1 (r1Neck n) q) := by
  rw [(hasDerivAt_neckScale n q).deriv]
  unfold ratF1
  rw [div_eq_mul_inv, mul_inv, div_eq_mul_inv]
  ring

private lemma hasDerivAt_neckCoord_ratF1 (n : ℕ) (q : ℝ) :
    HasDerivAt (neckCoord n) ((denomNeck n)⁻¹ * ratF1 (r1Neck n) q) q := by
  convert hasDerivAt_neckCoord n q using 1
  unfold ratF1
  rw [inv_mul_eq_div, div_div, mul_comm (q ^ 2 + (r1Neck n) ^ 4) (denomNeck n)]

private lemma deriv2_neckScale_eq (n : ℕ) (q : ℝ) :
    deriv (deriv (neckScale n)) q =
      ((1 - lambdaCore n) / denomNeck n) *
        ((denomNeck n)⁻¹ * deriv (deriv Real.smoothTransition) (neckCoord n q) *
            (ratF1 (r1Neck n) q) ^ 2 +
          deriv Real.smoothTransition (neckCoord n q) * ratF2 (r1Neck n) q) := by
  have hfn : deriv (neckScale n) = fun t =>
      ((1 - lambdaCore n) / denomNeck n) *
        (deriv Real.smoothTransition (neckCoord n t) * ratF1 (r1Neck n) t) :=
    funext (deriv_neckScale_eq n)
  rw [hfn]
  have hc3 : ContDiff ℝ (3 : ℕ∞ω) Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 3)).of_le le_rfl
  have hc2 : ContDiff ℝ (2 : ℕ∞ω) (deriv Real.smoothTransition) := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl] at hc3
    exact (contDiff_succ_iff_deriv.mp hc3).2.2
  have hd_tau1 : HasDerivAt (deriv Real.smoothTransition)
      (deriv (deriv Real.smoothTransition) (neckCoord n q)) (neckCoord n q) :=
    ((hc2.of_le one_le_two).differentiable one_ne_zero _).hasDerivAt
  have hd_u := hasDerivAt_neckCoord_ratF1 n q
  have hd_comp : HasDerivAt ((deriv Real.smoothTransition) ∘ neckCoord n)
      (deriv (deriv Real.smoothTransition) (neckCoord n q) *
        ((denomNeck n)⁻¹ * ratF1 (r1Neck n) q)) q :=
    HasDerivAt.comp q hd_tau1 hd_u
  have hd_prod := hd_comp.mul (hasDerivAt_ratF1 (r1Neck_pos n) q)
  have hd_tot := hd_prod.const_mul ((1 - lambdaCore n) / denomNeck n)
  have hd_eq := hd_tot.deriv
  dsimp only [Pi.mul_apply, Function.comp_apply] at hd_eq
  rw [hd_eq]
  ring

private lemma deriv3_neckScale_eq (n : ℕ) (q : ℝ) :
    deriv (deriv (deriv (neckScale n))) q =
      ((1 - lambdaCore n) / denomNeck n) *
        (((denomNeck n)⁻¹) ^ 2 *
            deriv (deriv (deriv Real.smoothTransition)) (neckCoord n q) *
            (ratF1 (r1Neck n) q) ^ 3 +
          3 * (denomNeck n)⁻¹ *
            deriv (deriv Real.smoothTransition) (neckCoord n q) *
            ratF1 (r1Neck n) q * ratF2 (r1Neck n) q +
          deriv Real.smoothTransition (neckCoord n q) * ratF3 (r1Neck n) q) := by
  have hfn : deriv (deriv (neckScale n)) = fun t =>
      ((1 - lambdaCore n) / denomNeck n) *
        ((denomNeck n)⁻¹ * (((deriv (deriv Real.smoothTransition)) ∘ neckCoord n) t *
            (ratF1 (r1Neck n) t * ratF1 (r1Neck n) t)) +
          ((deriv Real.smoothTransition) ∘ neckCoord n) t * ratF2 (r1Neck n) t) := by
    ext t
    rw [deriv2_neckScale_eq n t]
    dsimp only [Function.comp_apply]
    ring
  rw [hfn]
  have hc3 : ContDiff ℝ (3 : ℕ∞ω) Real.smoothTransition :=
    (Real.smoothTransition.contDiff (n := 3)).of_le le_rfl
  have hc2 : ContDiff ℝ (2 : ℕ∞ω) (deriv Real.smoothTransition) := by
    rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl] at hc3
    exact (contDiff_succ_iff_deriv.mp hc3).2.2
  have hc1 : ContDiff ℝ (1 : ℕ∞ω) (deriv (deriv Real.smoothTransition)) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl] at hc2
    exact (contDiff_succ_iff_deriv.mp hc2).2.2
  have hd_u := hasDerivAt_neckCoord_ratF1 n q
  have hd_tau1 : HasDerivAt ((deriv Real.smoothTransition) ∘ neckCoord n)
      (deriv (deriv Real.smoothTransition) (neckCoord n q) *
        ((denomNeck n)⁻¹ * ratF1 (r1Neck n) q)) q :=
    HasDerivAt.comp q (((hc2.of_le one_le_two).differentiable one_ne_zero _).hasDerivAt) hd_u
  have hd_tau2 : HasDerivAt ((deriv (deriv Real.smoothTransition)) ∘ neckCoord n)
      (deriv (deriv (deriv Real.smoothTransition)) (neckCoord n q) *
        ((denomNeck n)⁻¹ * ratF1 (r1Neck n) q)) q :=
    HasDerivAt.comp q ((hc1.differentiable one_ne_zero _).hasDerivAt) hd_u
  have hdf1 := hasDerivAt_ratF1 (r1Neck_pos n) q
  have hdf2 := hasDerivAt_ratF2 (r1Neck_pos n) q
  have hd_f1sq := hdf1.mul hdf1
  have hd_termA := (hd_tau2.mul hd_f1sq).const_mul (denomNeck n)⁻¹
  have hd_termB := hd_tau1.mul hdf2
  have hd_tot := (hd_termA.add hd_termB).const_mul ((1 - lambdaCore n) / denomNeck n)
  have hd_eq := hd_tot.deriv
  dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply] at hd_eq ⊢
  rw [hd_eq]
  ring

private lemma factor_denomNeck_le (n : ℕ) :
    |(1 - lambdaCore n) / denomNeck n| ≤ (Real.log 2)⁻¹ * lambdaCore n ∧
      (denomNeck n)⁻¹ ≤ (Real.log 2)⁻¹ := by
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hΛ_le : lambdaCore n ≤ 1 := by
    unfold lambdaCore; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hD_pos : 0 < denomNeck n := denomNeck_pos n
  have hD_ge : (2 : ℝ) ^ n * Real.log 2 ≤ denomNeck n := denomNeck_ge_pow_log2 n
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hD_ge_log : Real.log 2 ≤ denomNeck n := by nlinarith
  have hinvD2 : (denomNeck n)⁻¹ ≤ (Real.log 2)⁻¹ := inv_anti₀ hlog_pos hD_ge_log
  have hinvD1 : (denomNeck n)⁻¹ ≤ (Real.log 2)⁻¹ * lambdaCore n := by
    have h1 : (denomNeck n)⁻¹ ≤ ((2 : ℝ) ^ n * Real.log 2)⁻¹ :=
      inv_anti₀ (by positivity) hD_ge
    calc (denomNeck n)⁻¹
        ≤ ((2 : ℝ) ^ n * Real.log 2)⁻¹ := h1
      _ = (Real.log 2)⁻¹ * lambdaCore n := by unfold lambdaCore; rw [mul_inv, mul_comm]
  refine ⟨?_, hinvD2⟩
  rw [abs_of_nonneg (div_nonneg (by linarith) (le_of_lt hD_pos)), div_eq_mul_inv]
  calc (1 - lambdaCore n) * (denomNeck n)⁻¹
      ≤ 1 * ((Real.log 2)⁻¹ * lambdaCore n) :=
        mul_le_mul (by linarith) hinvD1 (inv_nonneg.mpr (le_of_lt hD_pos)) zero_le_one
    _ = (Real.log 2)⁻¹ * lambdaCore n := one_mul _

lemma abs_deriv123_neckScale_le (n : ℕ) {q : ℝ} (hq : 0 < q) :
    |deriv (neckScale n) q| ≤ neckDerivConst * lambdaCore n / q ∧
      |deriv (deriv (neckScale n)) q| ≤ neckDerivConst * lambdaCore n / q ^ 2 ∧
      |deriv (deriv (deriv (neckScale n))) q| ≤ neckDerivConst * lambdaCore n / q ^ 3 := by
  obtain ⟨hfac, hinvD⟩ := factor_denomNeck_le n
  have hlog_inv_pos : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos one_lt_two)
  have htb_pos : 0 < tauDerivBound := tauDerivBound_pos
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hD_inv_nn : 0 ≤ (denomNeck n)⁻¹ := inv_nonneg.mpr (le_of_lt (denomNeck_pos n))
  have hf1 := abs_ratF1_le (r1Neck_pos n) hq
  have hf2 := abs_ratF2_le (r1Neck_pos n) hq
  have hf3 := abs_ratF3_le (r1Neck_pos n) hq
  have ht1 := abs_deriv_smoothTransition_le (neckCoord n q)
  have ht2 := abs_deriv2_smoothTransition_le (neckCoord n q)
  have ht3 := abs_deriv3_smoothTransition_le (neckCoord n q)
  refine ⟨?_, ?_, ?_⟩
  · rw [deriv_neckScale_eq, abs_mul, abs_mul]
    calc |(1 - lambdaCore n) / denomNeck n| *
            (|deriv Real.smoothTransition (neckCoord n q)| * |ratF1 (r1Neck n) q|)
        ≤ ((Real.log 2)⁻¹ * lambdaCore n) * (tauDerivBound * (2 / q)) := by
          gcongr
      _ = (2 * tauDerivBound * (Real.log 2)⁻¹) * lambdaCore n / q := by ring
      _ ≤ neckDerivConst * lambdaCore n / q := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (le_of_lt hΛ_pos)) (le_of_lt hq)
          unfold neckDerivConst
          nlinarith [sq_nonneg (Real.log 2)⁻¹, pow_nonneg (le_of_lt hlog_inv_pos) 3]
  · rw [deriv2_neckScale_eq, abs_mul]
    have hsum : |(denomNeck n)⁻¹ * deriv (deriv Real.smoothTransition) (neckCoord n q) *
          (ratF1 (r1Neck n) q) ^ 2 +
        deriv Real.smoothTransition (neckCoord n q) * ratF2 (r1Neck n) q| ≤
        tauDerivBound * ((Real.log 2)⁻¹ * (4 / q ^ 2) + 2 / q ^ 2) := by
      have habs := abs_add_le
        ((denomNeck n)⁻¹ * deriv (deriv Real.smoothTransition) (neckCoord n q) *
          (ratF1 (r1Neck n) q) ^ 2)
        (deriv Real.smoothTransition (neckCoord n q) * ratF2 (r1Neck n) q)
      have hf1_sq : |ratF1 (r1Neck n) q| ^ 2 ≤ 4 / q ^ 2 := by
        calc |ratF1 (r1Neck n) q| ^ 2
            ≤ (2 / q) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hf1 2
          _ = 4 / q ^ 2 := by ring
      have hp1 : |(denomNeck n)⁻¹ * deriv (deriv Real.smoothTransition) (neckCoord n q) *
            (ratF1 (r1Neck n) q) ^ 2| ≤ (Real.log 2)⁻¹ * tauDerivBound * (4 / q ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hD_inv_nn, abs_pow]
        gcongr
      have hp2 : |deriv Real.smoothTransition (neckCoord n q) * ratF2 (r1Neck n) q| ≤
            tauDerivBound * (2 / q ^ 2) := by
        rw [abs_mul]
        gcongr
      linarith
    calc |(1 - lambdaCore n) / denomNeck n| *
            |(denomNeck n)⁻¹ * deriv (deriv Real.smoothTransition) (neckCoord n q) *
              (ratF1 (r1Neck n) q) ^ 2 +
            deriv Real.smoothTransition (neckCoord n q) * ratF2 (r1Neck n) q|
        ≤ ((Real.log 2)⁻¹ * lambdaCore n) *
            (tauDerivBound * ((Real.log 2)⁻¹ * (4 / q ^ 2) + 2 / q ^ 2)) := by
          gcongr
      _ = (tauDerivBound * (4 * ((Real.log 2)⁻¹) ^ 2 + 2 * (Real.log 2)⁻¹)) *
            lambdaCore n / q ^ 2 := by ring
      _ ≤ neckDerivConst * lambdaCore n / q ^ 2 := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (le_of_lt hΛ_pos)) (by positivity)
          unfold neckDerivConst
          nlinarith [pow_nonneg (le_of_lt hlog_inv_pos) 3]
  · rw [deriv3_neckScale_eq, abs_mul]
    have hf1_3 : |ratF1 (r1Neck n) q| ^ 3 ≤ 8 / q ^ 3 := by
      calc |ratF1 (r1Neck n) q| ^ 3
          ≤ (2 / q) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hf1 3
        _ = 8 / q ^ 3 := by ring
    have hf12 : |ratF1 (r1Neck n) q| * |ratF2 (r1Neck n) q| ≤ 4 / q ^ 3 := by
      calc |ratF1 (r1Neck n) q| * |ratF2 (r1Neck n) q|
          ≤ (2 / q) * (2 / q ^ 2) := by gcongr
        _ = 4 / q ^ 3 := by ring
    have hD2 : ((denomNeck n)⁻¹) ^ 2 ≤ ((Real.log 2)⁻¹) ^ 2 :=
      pow_le_pow_left₀ hD_inv_nn hinvD 2
    have hsum : |((denomNeck n)⁻¹) ^ 2 *
            deriv (deriv (deriv Real.smoothTransition)) (neckCoord n q) *
            (ratF1 (r1Neck n) q) ^ 3 +
          3 * (denomNeck n)⁻¹ *
            deriv (deriv Real.smoothTransition) (neckCoord n q) *
            ratF1 (r1Neck n) q * ratF2 (r1Neck n) q +
          deriv Real.smoothTransition (neckCoord n q) * ratF3 (r1Neck n) q| ≤
        tauDerivBound *
          (((Real.log 2)⁻¹) ^ 2 * (8 / q ^ 3) +
            (Real.log 2)⁻¹ * (12 / q ^ 3) + 12 / q ^ 3) := by
      have ha1 := abs_add_le
        (((denomNeck n)⁻¹) ^ 2 *
            deriv (deriv (deriv Real.smoothTransition)) (neckCoord n q) *
            (ratF1 (r1Neck n) q) ^ 3 +
          3 * (denomNeck n)⁻¹ *
            deriv (deriv Real.smoothTransition) (neckCoord n q) *
            ratF1 (r1Neck n) q * ratF2 (r1Neck n) q)
        (deriv Real.smoothTransition (neckCoord n q) * ratF3 (r1Neck n) q)
      have ha2 := abs_add_le
        (((denomNeck n)⁻¹) ^ 2 *
            deriv (deriv (deriv Real.smoothTransition)) (neckCoord n q) *
            (ratF1 (r1Neck n) q) ^ 3)
        (3 * (denomNeck n)⁻¹ *
            deriv (deriv Real.smoothTransition) (neckCoord n q) *
            ratF1 (r1Neck n) q * ratF2 (r1Neck n) q)
      have hp1 : |((denomNeck n)⁻¹) ^ 2 *
            deriv (deriv (deriv Real.smoothTransition)) (neckCoord n q) *
            (ratF1 (r1Neck n) q) ^ 3| ≤
          ((Real.log 2)⁻¹) ^ 2 * tauDerivBound * (8 / q ^ 3) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_pow]
        gcongr
      have hp2 : |3 * (denomNeck n)⁻¹ *
            deriv (deriv Real.smoothTransition) (neckCoord n q) *
            ratF1 (r1Neck n) q * ratF2 (r1Neck n) q| ≤
          3 * (Real.log 2)⁻¹ * tauDerivBound * (4 / q ^ 3) := by
        rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
            abs_of_nonneg hD_inv_nn, mul_assoc (3 * _ * _)]
        have hsub : 3 * (denomNeck n)⁻¹ * |deriv (deriv Real.smoothTransition) (neckCoord n q)| *
              (|ratF1 (r1Neck n) q| * |ratF2 (r1Neck n) q|) ≤
            3 * (Real.log 2)⁻¹ * tauDerivBound * (4 / q ^ 3) := by
          gcongr
        exact hsub
      have hp3 : |deriv Real.smoothTransition (neckCoord n q) * ratF3 (r1Neck n) q| ≤
          tauDerivBound * (12 / q ^ 3) := by
        rw [abs_mul]; gcongr
      have hrhs_eq : ((Real.log 2)⁻¹) ^ 2 * tauDerivBound * (8 / q ^ 3) +
            3 * (Real.log 2)⁻¹ * tauDerivBound * (4 / q ^ 3) +
            tauDerivBound * (12 / q ^ 3) =
          tauDerivBound *
            (((Real.log 2)⁻¹) ^ 2 * (8 / q ^ 3) +
              (Real.log 2)⁻¹ * (12 / q ^ 3) + 12 / q ^ 3) := by ring
      linarith
    calc |(1 - lambdaCore n) / denomNeck n| *
            |((denomNeck n)⁻¹) ^ 2 *
                deriv (deriv (deriv Real.smoothTransition)) (neckCoord n q) *
                (ratF1 (r1Neck n) q) ^ 3 +
              3 * (denomNeck n)⁻¹ *
                deriv (deriv Real.smoothTransition) (neckCoord n q) *
                ratF1 (r1Neck n) q * ratF2 (r1Neck n) q +
              deriv Real.smoothTransition (neckCoord n q) * ratF3 (r1Neck n) q|
        ≤ ((Real.log 2)⁻¹ * lambdaCore n) *
            (tauDerivBound *
              (((Real.log 2)⁻¹) ^ 2 * (8 / q ^ 3) +
                (Real.log 2)⁻¹ * (12 / q ^ 3) + 12 / q ^ 3)) := by
          gcongr
      _ = (tauDerivBound *
            (8 * ((Real.log 2)⁻¹) ^ 3 + 12 * ((Real.log 2)⁻¹) ^ 2 + 12 * (Real.log 2)⁻¹)) *
            lambdaCore n / q ^ 3 := by ring
      _ ≤ neckDerivConst * lambdaCore n / q ^ 3 := by
          refine div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right ?_ (le_of_lt hΛ_pos)) (by positivity)
          unfold neckDerivConst
          nlinarith [sq_nonneg (Real.log 2)⁻¹, pow_nonneg (le_of_lt hlog_inv_pos) 3]

/-! ### 3. 4D-lifted Jacobian `J4`, map `Y4`, and uniform `pderiv4` estimates -/

/-- `3 × 3` 4D-lifted rescaled Jacobian matrix
`J4_n(x, w)_{ab} = A_n(‖x‖² + w²) δ_{ab} + 2 A_n'(‖x‖² + w²) x_a x_b`. -/
def J4 (n : ℕ) (p : Vec4) (a b : Fin 3) : ℝ :=
  neckScale n (radSq4 p) * (if a = b then 1 else 0) +
    2 * deriv (neckScale n) (radSq4 p) * coord4 (Sum.inl a) p * coord4 (Sum.inl b) p

/-- 4D-lifted radial dilation map `Y4_n(p) = (λ_n A_n(radSq4 p)) • p`. -/
def Y4 (n : ℕ) (p : Vec4) : Vec4 :=
  (lamNeck n * neckScale n (radSq4 p)) • p

lemma contDiff_deriv_neckScale (n : ℕ) : ContDiff ℝ (2 : ℕ∞ω) (deriv (neckScale n)) := by
  have hc3 : ContDiff ℝ (3 : ℕ∞ω) (neckScale n) :=
    (contDiff_neckScale n (k := 3)).of_le le_rfl
  rw [show (3 : ℕ∞ω) = (2 : ℕ∞ω) + 1 from rfl] at hc3
  exact (contDiff_succ_iff_deriv.mp hc3).2.2

lemma contDiff_J4 (n : ℕ) (a b : Fin 3) : ContDiff ℝ (2 : ℕ∞ω) (fun p : Vec4 => J4 n p a b) := by
  unfold J4
  have hA : ContDiff ℝ (2 : ℕ∞ω) (fun p : Vec4 => neckScale n (radSq4 p)) :=
    ((contDiff_neckScale n (k := 2)).of_le le_rfl).comp (contDiff_radSq4 (n := 2))
  have hdA : ContDiff ℝ (2 : ℕ∞ω) (fun p : Vec4 => deriv (neckScale n) (radSq4 p)) :=
    (contDiff_deriv_neckScale n).comp (contDiff_radSq4 (n := 2))
  exact (hA.mul contDiff_const).add
    (((contDiff_const.mul hdA).mul (contDiff_coord4 (Sum.inl a))).mul
      (contDiff_coord4 (Sum.inl b)))

lemma contDiff_Y4 (n : ℕ) : ContDiff ℝ (2 : ℕ∞ω) (Y4 n) := by
  unfold Y4
  have hA : ContDiff ℝ (2 : ℕ∞ω) (fun p : Vec4 => neckScale n (radSq4 p)) :=
    ((contDiff_neckScale n (k := 2)).of_le le_rfl).comp (contDiff_radSq4 (n := 2))
  exact (contDiff_const.mul hA).smul contDiff_id

lemma contDiff_coord4_Y4 (n : ℕ) (e : Dir4) :
    ContDiff ℝ (2 : ℕ∞ω) (fun p : Vec4 => coord4 e (Y4 n p)) :=
  (contDiff_coord4 e).comp (contDiff_Y4 n)

lemma coord4_Y4_eq (n : ℕ) (e : Dir4) (p : Vec4) :
    coord4 e (Y4 n p) = lamNeck n * (neckScale n (radSq4 p) * coord4 e p) := by
  cases e with
  | inl i => simp [Y4, coord4, PiLp.smul_apply, mul_assoc]
  | inr _ => simp [Y4, coord4, mul_assoc]

lemma rad4_Y4_eq (n : ℕ) (p : Vec4) :
    rad4 (Y4 n p) = lamNeck n * neckScale n (radSq4 p) * rad4 p := by
  have hc : 0 ≤ lamNeck n * neckScale n (radSq4 p) :=
    mul_nonneg (le_of_lt (lamNeck_pos n))
      (le_trans (le_of_lt (lambdaCore_pos n)) (neckScale_bounds n (radSq4 p)).1)
  have h1 : radSq4 (Y4 n p) = (lamNeck n * neckScale n (radSq4 p)) ^ 2 * radSq4 p := by
    unfold Y4 radSq4
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul, mul_pow,
      sq_abs]
    ring
  unfold rad4
  rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]

/-- Universal constant `1 + 40 * neckDerivConst` controlling `J4` and `Y4` derivatives up to order 2. -/
def jyDerivConst : ℝ :=
  1 + 40 * neckDerivConst

lemma one_le_jyDerivConst : 1 ≤ jyDerivConst := by
  unfold jyDerivConst
  linarith [neckDerivConst_pos]

lemma J4_and_derivs_bounds (n : ℕ) (a b : Fin 3) {p : Vec4} (hp : 0 < rad4 p) :
    |J4 n p a b| ≤ jyDerivConst * neckScale n (radSq4 p) ∧
      (∀ d : Dir4,
        |pderiv4 d (fun z => J4 n z a b) p| ≤ jyDerivConst * lambdaCore n / rad4 p) ∧
      (∀ d1 d2 : Dir4,
        |pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a b)) p| ≤
          jyDerivConst * lambdaCore n / (rad4 p) ^ 2) := by
  let ρ := rad4 p
  have hρ : 0 < ρ := hp
  have hq : 0 < radSq4 p := by rw [← sq_rad4]; exact sq_pos_of_pos hρ
  obtain ⟨hd1A, hd2A, hd3A⟩ := abs_deriv123_neckScale_le n hq
  have hA_bounds := neckScale_bounds n (radSq4 p)
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hCA_pos : 0 < neckDerivConst := neckDerivConst_pos
  have hq_eq : radSq4 p = ρ ^ 2 := (sq_rad4 p).symm
  let uA : Vec4 → ℝ := fun z => neckScale n (radSq4 z)
  let udA : Vec4 → ℝ := fun z => 2 * deriv (neckScale n) (radSq4 z)
  let vab : Vec4 → ℝ := fun z => coord4 (Sum.inl a) z * coord4 (Sum.inl b) z
  have huA_cd : ContDiff ℝ 2 uA :=
    ((contDiff_neckScale n (k := 2)).of_le le_rfl).comp (contDiff_radSq4 (n := 2))
  have hudA_cd : ContDiff ℝ 2 udA :=
    contDiff_const.mul ((contDiff_deriv_neckScale n).comp (contDiff_radSq4 (n := 2)))
  have hvab_cd : ContDiff ℝ 2 vab :=
    (contDiff_coord4 (Sum.inl a)).mul (contDiff_coord4 (Sum.inl b))
  have hvab_0 : |vab p| ≤ ρ ^ 2 := by
    dsimp only [vab]
    rw [abs_mul, sq]
    exact mul_le_mul (abs_coord4_le_rad4 _ p) (abs_coord4_le_rad4 _ p)
      (abs_nonneg _) (le_of_lt hρ)
  have hvab_1 : ∀ d : Dir4, |pderiv4 d vab p| ≤ 2 * ρ := by
    intro d
    dsimp only [vab]
    have hca := (contDiff_coord4 (n := 1) (Sum.inl a)).differentiable one_ne_zero p
    have hcb := (contDiff_coord4 (n := 1) (Sum.inl b)).differentiable one_ne_zero p
    rw [pderiv4_mul d hca hcb, pderiv4_coord4, pderiv4_coord4]
    have ha_le : |coord4 (Sum.inl a) p| ≤ ρ := abs_coord4_le_rad4 (Sum.inl a) p
    have hb_le : |coord4 (Sum.inl b) p| ≤ ρ := abs_coord4_le_rad4 (Sum.inl b) p
    have habs := abs_add_le
      (coord4 (Sum.inl a) p * if d = Sum.inl b then (1 : ℝ) else 0)
      ((if d = Sum.inl a then (1 : ℝ) else 0) * coord4 (Sum.inl b) p)
    have h1 : |coord4 (Sum.inl a) p * if d = Sum.inl b then (1 : ℝ) else 0| ≤ ρ := by
      split_ifs <;> simp only [mul_one, mul_zero, abs_zero] <;> linarith
    have h2 : |(if d = Sum.inl a then (1 : ℝ) else 0) * coord4 (Sum.inl b) p| ≤ ρ := by
      split_ifs <;> simp only [one_mul, zero_mul, abs_zero] <;> linarith
    linarith
  have hvab_2 : ∀ d1 d2 : Dir4, |pderiv4 d2 (pderiv4 d1 vab) p| ≤ 2 := by
    intro d1 d2
    dsimp only [vab]
    rw [pderiv4_two_mul d1 d2 (contDiff_coord4 (Sum.inl a)) (contDiff_coord4 (Sum.inl b)) p,
        pderiv4_two_coord4, pderiv4_two_coord4, pderiv4_coord4, pderiv4_coord4,
        pderiv4_coord4, pderiv4_coord4]
    simp only [mul_zero, zero_mul, zero_add, add_zero]
    have habs := abs_add_le
      ((if d2 = Sum.inl a then (1 : ℝ) else 0) * if d1 = Sum.inl b then 1 else 0)
      ((if d1 = Sum.inl a then (1 : ℝ) else 0) * if d2 = Sum.inl b then 1 else 0)
    have h1 : |((if d2 = Sum.inl a then (1 : ℝ) else 0) * if d1 = Sum.inl b then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    have h2 : |((if d1 = Sum.inl a then (1 : ℝ) else 0) * if d2 = Sum.inl b then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    linarith
  have huA_1 : ∀ d : Dir4, |pderiv4 d uA p| ≤ 2 * neckDerivConst * lambdaCore n / ρ := by
    intro d
    have h1 := abs_pderiv4_comp_radSq4_le d ((contDiff_neckScale n (k := 1)).of_le le_rfl) p
    calc |pderiv4 d uA p|
        ≤ 2 * ρ * |deriv (neckScale n) (radSq4 p)| := h1
      _ ≤ 2 * ρ * (neckDerivConst * lambdaCore n / ρ ^ 2) := by
          rw [← hq_eq]; gcongr
      _ = 2 * neckDerivConst * lambdaCore n / ρ := by
          field_simp [ne_of_gt hρ]
  have huA_2 : ∀ d1 d2 : Dir4,
      |pderiv4 d2 (pderiv4 d1 uA) p| ≤ 6 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
    intro d1 d2
    have h1 := abs_pderiv4_two_comp_radSq4_le d1 d2
      ((contDiff_neckScale n (k := 2)).of_le le_rfl) p
    calc |pderiv4 d2 (pderiv4 d1 uA) p|
        ≤ 4 * radSq4 p * |deriv (deriv (neckScale n)) (radSq4 p)| +
            2 * |deriv (neckScale n) (radSq4 p)| := h1
      _ ≤ 4 * radSq4 p * (neckDerivConst * lambdaCore n / (radSq4 p) ^ 2) +
            2 * (neckDerivConst * lambdaCore n / radSq4 p) := by
          gcongr
      _ = 6 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
          rw [hq_eq]
          field_simp [ne_of_gt hρ]
          ring
  have hudA_0 : |udA p| ≤ 2 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
    dsimp only [udA]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |deriv (neckScale n) (radSq4 p)|
        ≤ 2 * (neckDerivConst * lambdaCore n / ρ ^ 2) := by rw [← hq_eq]; gcongr
      _ = 2 * neckDerivConst * lambdaCore n / ρ ^ 2 := by ring
  have hudA_1 : ∀ d : Dir4, |pderiv4 d udA p| ≤ 4 * neckDerivConst * lambdaCore n / ρ ^ 3 := by
    intro d
    dsimp only [udA]
    have hd_diff : DifferentiableAt ℝ (fun z => deriv (neckScale n) (radSq4 z)) p :=
      (((contDiff_deriv_neckScale n).of_le one_le_two).comp
        (contDiff_radSq4 (n := 1))).differentiable one_ne_zero p
    rw [pderiv4_const_mul d 2 hd_diff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := abs_pderiv4_comp_radSq4_le d
      ((contDiff_deriv_neckScale n).of_le one_le_two) p
    calc 2 * |pderiv4 d (fun z => deriv (neckScale n) (radSq4 z)) p|
        ≤ 2 * (2 * ρ * |deriv (deriv (neckScale n)) (radSq4 p)|) := by gcongr
      _ ≤ 2 * (2 * ρ * (neckDerivConst * lambdaCore n / (radSq4 p) ^ 2)) := by gcongr
      _ = 4 * neckDerivConst * lambdaCore n / ρ ^ 3 := by
          rw [hq_eq]
          field_simp [ne_of_gt hρ]
          ring
  have hudA_2 : ∀ d1 d2 : Dir4,
      |pderiv4 d2 (pderiv4 d1 udA) p| ≤ 12 * neckDerivConst * lambdaCore n / ρ ^ 4 := by
    intro d1 d2
    have h1fn : pderiv4 d1 udA =
        fun z => 2 * pderiv4 d1 (fun w => deriv (neckScale n) (radSq4 w)) z := by
      ext z
      exact pderiv4_const_mul d1 2
        ((((contDiff_deriv_neckScale n).of_le one_le_two).comp
          (contDiff_radSq4 (n := 1))).differentiable one_ne_zero z)
    have hd1_diff : DifferentiableAt ℝ
        (pderiv4 d1 (fun w => deriv (neckScale n) (radSq4 w))) p :=
      (contDiff_pderiv4 (n := 1) d1
        ((contDiff_deriv_neckScale n).comp (contDiff_radSq4 (n := 2)))
        (by norm_num)).differentiable one_ne_zero p
    rw [h1fn, pderiv4_const_mul d2 2 hd1_diff, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h2 := abs_pderiv4_two_comp_radSq4_le d1 d2 (contDiff_deriv_neckScale n) p
    calc 2 * |pderiv4 d2 (pderiv4 d1 (fun w => deriv (neckScale n) (radSq4 w))) p|
        ≤ 2 * (4 * radSq4 p * |deriv (deriv (deriv (neckScale n))) (radSq4 p)| +
            2 * |deriv (deriv (neckScale n)) (radSq4 p)|) := by gcongr
      _ ≤ 2 * (4 * radSq4 p * (neckDerivConst * lambdaCore n / (radSq4 p) ^ 3) +
            2 * (neckDerivConst * lambdaCore n / (radSq4 p) ^ 2)) := by gcongr
      _ = 12 * neckDerivConst * lambdaCore n / ρ ^ 4 := by
          rw [hq_eq]
          field_simp [ne_of_gt hρ]
          ring
  have hdelta_le : |if a = b then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
  have hJ_eq : (fun z => J4 n z a b) =
      fun z => (if a = b then (1 : ℝ) else 0) * uA z + udA z * vab z := by
    ext z; unfold J4; dsimp only [uA, udA, vab]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [congr_fun hJ_eq p]
    have habs := abs_add_le ((if a = b then (1 : ℝ) else 0) * uA p) (udA p * vab p)
    have ht1 : |(if a = b then (1 : ℝ) else 0) * uA p| ≤ neckScale n (radSq4 p) := by
      rw [abs_mul, abs_of_nonneg (le_trans (le_of_lt hΛ_pos) hA_bounds.1)]
      calc |if a = b then (1 : ℝ) else 0| * neckScale n (radSq4 p)
          ≤ 1 * neckScale n (radSq4 p) :=
            mul_le_mul_of_nonneg_right hdelta_le (le_trans (le_of_lt hΛ_pos) hA_bounds.1)
        _ = neckScale n (radSq4 p) := one_mul _
    have ht2 : |udA p * vab p| ≤ 2 * neckDerivConst * neckScale n (radSq4 p) := by
      rw [abs_mul]
      calc |udA p| * |vab p|
          ≤ (2 * neckDerivConst * lambdaCore n / ρ ^ 2) * ρ ^ 2 := by gcongr
        _ = 2 * neckDerivConst * lambdaCore n := by field_simp [ne_of_gt hρ]
        _ ≤ 2 * neckDerivConst * neckScale n (radSq4 p) := by
            have := hA_bounds.1; gcongr
    unfold jyDerivConst
    nlinarith [le_trans (le_of_lt hΛ_pos) hA_bounds.1]
  · intro d
    rw [hJ_eq]
    have hu1 := (huA_cd.of_le one_le_two).differentiable one_ne_zero p
    have hu2 := (hudA_cd.of_le one_le_two).differentiable one_ne_zero p
    have hv2 := (hvab_cd.of_le one_le_two).differentiable one_ne_zero p
    rw [pderiv4_add d (hu1.const_mul _) (hu2.fun_mul hv2),
        pderiv4_const_mul d _ hu1,
        pderiv4_mul d hu2 hv2]
    have habs1 := abs_add_le
      ((if a = b then (1 : ℝ) else 0) * pderiv4 d uA p)
      (udA p * pderiv4 d vab p + pderiv4 d udA p * vab p)
    have habs2 := abs_add_le (udA p * pderiv4 d vab p) (pderiv4 d udA p * vab p)
    have ht1 : |(if a = b then (1 : ℝ) else 0) * pderiv4 d uA p| ≤
        2 * neckDerivConst * lambdaCore n / ρ := by
      rw [abs_mul]
      calc |if a = b then (1 : ℝ) else 0| * |pderiv4 d uA p|
          ≤ 1 * (2 * neckDerivConst * lambdaCore n / ρ) :=
            mul_le_mul hdelta_le (huA_1 d) (abs_nonneg _) zero_le_one
        _ = 2 * neckDerivConst * lambdaCore n / ρ := one_mul _
    have ht2 : |udA p * pderiv4 d vab p| ≤ 4 * neckDerivConst * lambdaCore n / ρ := by
      rw [abs_mul]
      calc |udA p| * |pderiv4 d vab p|
          ≤ (2 * neckDerivConst * lambdaCore n / ρ ^ 2) * (2 * ρ) := by
            gcongr; exact hvab_1 d
        _ = 4 * neckDerivConst * lambdaCore n / ρ := by
            field_simp [ne_of_gt hρ]; ring
    have ht3 : |pderiv4 d udA p * vab p| ≤ 4 * neckDerivConst * lambdaCore n / ρ := by
      rw [abs_mul]
      calc |pderiv4 d udA p| * |vab p|
          ≤ (4 * neckDerivConst * lambdaCore n / ρ ^ 3) * ρ ^ 2 := by
            gcongr; exact hudA_1 d
        _ = 4 * neckDerivConst * lambdaCore n / ρ := by
            field_simp [ne_of_gt hρ]
    have htot : |(if a = b then (1 : ℝ) else 0) * pderiv4 d uA p +
        (udA p * pderiv4 d vab p + pderiv4 d udA p * vab p)| ≤
        10 * neckDerivConst * lambdaCore n / ρ := by
      have h10 : 2 * neckDerivConst * lambdaCore n / ρ +
          4 * neckDerivConst * lambdaCore n / ρ +
          4 * neckDerivConst * lambdaCore n / ρ =
          10 * neckDerivConst * lambdaCore n / ρ := by ring
      linarith
    refine le_trans htot ?_
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (le_of_lt hΛ_pos)) (le_of_lt hρ)
    unfold jyDerivConst
    linarith
  · intro d1 d2
    rw [hJ_eq]
    have hfn1 : pderiv4 d1 (fun z => (if a = b then (1 : ℝ) else 0) * uA z + udA z * vab z) =
        fun z => (if a = b then (1 : ℝ) else 0) * pderiv4 d1 uA z +
          pderiv4 d1 (fun w => udA w * vab w) z := by
      ext z
      have h1z := (huA_cd.of_le one_le_two).differentiable one_ne_zero z
      have h2z := ((hudA_cd.mul hvab_cd).of_le one_le_two).differentiable one_ne_zero z
      rw [pderiv4_add d1 (h1z.const_mul _) h2z, pderiv4_const_mul d1 _ h1z]
    have hd1_uA : DifferentiableAt ℝ (pderiv4 d1 uA) p :=
      (contDiff_pderiv4 (n := 1) d1 huA_cd (by norm_num)).differentiable one_ne_zero p
    have hd1_prod : DifferentiableAt ℝ (pderiv4 d1 (fun w => udA w * vab w)) p :=
      (contDiff_pderiv4 (n := 1) d1 (hudA_cd.mul hvab_cd) (by norm_num)).differentiable
        one_ne_zero p
    rw [hfn1, pderiv4_add d2 (hd1_uA.const_mul _) hd1_prod,
        pderiv4_const_mul d2 _ hd1_uA,
        pderiv4_two_mul d1 d2 hudA_cd hvab_cd p]
    have ht0 : |(if a = b then (1 : ℝ) else 0) * pderiv4 d2 (pderiv4 d1 uA) p| ≤
        6 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
      rw [abs_mul]
      calc |if a = b then (1 : ℝ) else 0| * |pderiv4 d2 (pderiv4 d1 uA) p|
          ≤ 1 * (6 * neckDerivConst * lambdaCore n / ρ ^ 2) :=
            mul_le_mul hdelta_le (huA_2 d1 d2) (abs_nonneg _) zero_le_one
        _ = 6 * neckDerivConst * lambdaCore n / ρ ^ 2 := one_mul _
    have ht1 : |udA p * pderiv4 d2 (pderiv4 d1 vab) p| ≤
        4 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
      rw [abs_mul]
      calc |udA p| * |pderiv4 d2 (pderiv4 d1 vab) p|
          ≤ (2 * neckDerivConst * lambdaCore n / ρ ^ 2) * 2 := by
            gcongr; exact hvab_2 d1 d2
        _ = 4 * neckDerivConst * lambdaCore n / ρ ^ 2 := by ring
    have ht2 : |pderiv4 d2 udA p * pderiv4 d1 vab p| ≤
        8 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
      rw [abs_mul]
      calc |pderiv4 d2 udA p| * |pderiv4 d1 vab p|
          ≤ (4 * neckDerivConst * lambdaCore n / ρ ^ 3) * (2 * ρ) := by
            gcongr
            · exact hudA_1 d2
            · exact hvab_1 d1
        _ = 8 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
            field_simp [ne_of_gt hρ]; ring
    have ht3 : |pderiv4 d1 udA p * pderiv4 d2 vab p| ≤
        8 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
      rw [abs_mul]
      calc |pderiv4 d1 udA p| * |pderiv4 d2 vab p|
          ≤ (4 * neckDerivConst * lambdaCore n / ρ ^ 3) * (2 * ρ) := by
            gcongr
            · exact hudA_1 d1
            · exact hvab_1 d2
        _ = 8 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
            field_simp [ne_of_gt hρ]; ring
    have ht4 : |pderiv4 d2 (pderiv4 d1 udA) p * vab p| ≤
        12 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
      rw [abs_mul]
      calc |pderiv4 d2 (pderiv4 d1 udA) p| * |vab p|
          ≤ (12 * neckDerivConst * lambdaCore n / ρ ^ 4) * ρ ^ 2 := by
            gcongr
            exact hudA_2 d1 d2
        _ = 12 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
            field_simp [ne_of_gt hρ]
    have ha_outer := abs_add_le
      ((if a = b then (1 : ℝ) else 0) * pderiv4 d2 (pderiv4 d1 uA) p)
      (udA p * pderiv4 d2 (pderiv4 d1 vab) p + pderiv4 d2 udA p * pderiv4 d1 vab p +
        pderiv4 d1 udA p * pderiv4 d2 vab p + pderiv4 d2 (pderiv4 d1 udA) p * vab p)
    have ha_i1 := abs_add_le
      (udA p * pderiv4 d2 (pderiv4 d1 vab) p + pderiv4 d2 udA p * pderiv4 d1 vab p +
        pderiv4 d1 udA p * pderiv4 d2 vab p)
      (pderiv4 d2 (pderiv4 d1 udA) p * vab p)
    have ha_i2 := abs_add_le
      (udA p * pderiv4 d2 (pderiv4 d1 vab) p + pderiv4 d2 udA p * pderiv4 d1 vab p)
      (pderiv4 d1 udA p * pderiv4 d2 vab p)
    have ha_i3 := abs_add_le
      (udA p * pderiv4 d2 (pderiv4 d1 vab) p)
      (pderiv4 d2 udA p * pderiv4 d1 vab p)
    have h38 : (6 * neckDerivConst * lambdaCore n / ρ ^ 2) +
        (4 * neckDerivConst * lambdaCore n / ρ ^ 2) +
        (8 * neckDerivConst * lambdaCore n / ρ ^ 2) +
        (8 * neckDerivConst * lambdaCore n / ρ ^ 2) +
        (12 * neckDerivConst * lambdaCore n / ρ ^ 2) =
        38 * neckDerivConst * lambdaCore n / ρ ^ 2 := by ring
    have htot : |(if a = b then (1 : ℝ) else 0) * pderiv4 d2 (pderiv4 d1 uA) p +
        (udA p * pderiv4 d2 (pderiv4 d1 vab) p + pderiv4 d2 udA p * pderiv4 d1 vab p +
          pderiv4 d1 udA p * pderiv4 d2 vab p + pderiv4 d2 (pderiv4 d1 udA) p * vab p)| ≤
        38 * neckDerivConst * lambdaCore n / ρ ^ 2 := by linarith
    refine le_trans htot ?_
    refine div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (le_of_lt hΛ_pos)) (by positivity)
    unfold jyDerivConst
    linarith

lemma Y4_derivs_bounds (n : ℕ) (e : Dir4) {p : Vec4} (hp : 0 < rad4 p) :
    (∀ d : Dir4,
      |pderiv4 d (fun z => coord4 e (Y4 n z)) p| ≤
        jyDerivConst * lamNeck n * neckScale n (radSq4 p)) ∧
    (∀ d1 d2 : Dir4,
      |pderiv4 d2 (pderiv4 d1 (fun z => coord4 e (Y4 n z))) p| ≤
        jyDerivConst * lamNeck n * neckScale n (radSq4 p) / rad4 p) := by
  let ρ := rad4 p
  have hρ : 0 < ρ := hp
  have hq : 0 < radSq4 p := by rw [← sq_rad4]; exact sq_pos_of_pos hρ
  obtain ⟨hd1A, hd2A, _⟩ := abs_deriv123_neckScale_le n hq
  have hA_bounds := neckScale_bounds n (radSq4 p)
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hCA_pos : 0 < neckDerivConst := neckDerivConst_pos
  have hlam_pos : 0 < lamNeck n := lamNeck_pos n
  have hq_eq : radSq4 p = ρ ^ 2 := (sq_rad4 p).symm
  let uA : Vec4 → ℝ := fun z => neckScale n (radSq4 z)
  have huA_cd : ContDiff ℝ 2 uA :=
    ((contDiff_neckScale n (k := 2)).of_le le_rfl).comp (contDiff_radSq4 (n := 2))
  have hY_eq : (fun z => coord4 e (Y4 n z)) =
      fun z => lamNeck n * (uA z * coord4 e z) :=
    funext (coord4_Y4_eq n e)
  have huA_1 : ∀ d : Dir4, |pderiv4 d uA p| ≤ 2 * neckDerivConst * lambdaCore n / ρ := by
    intro d
    have h1 := abs_pderiv4_comp_radSq4_le d ((contDiff_neckScale n (k := 1)).of_le le_rfl) p
    calc |pderiv4 d uA p|
        ≤ 2 * ρ * |deriv (neckScale n) (radSq4 p)| := h1
      _ ≤ 2 * ρ * (neckDerivConst * lambdaCore n / ρ ^ 2) := by rw [← hq_eq]; gcongr
      _ = 2 * neckDerivConst * lambdaCore n / ρ := by field_simp [ne_of_gt hρ]
  have huA_2 : ∀ d1 d2 : Dir4,
      |pderiv4 d2 (pderiv4 d1 uA) p| ≤ 6 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
    intro d1 d2
    have h1 := abs_pderiv4_two_comp_radSq4_le d1 d2
      ((contDiff_neckScale n (k := 2)).of_le le_rfl) p
    calc |pderiv4 d2 (pderiv4 d1 uA) p|
        ≤ 4 * radSq4 p * |deriv (deriv (neckScale n)) (radSq4 p)| +
            2 * |deriv (neckScale n) (radSq4 p)| := h1
      _ ≤ 4 * radSq4 p * (neckDerivConst * lambdaCore n / (radSq4 p) ^ 2) +
            2 * (neckDerivConst * lambdaCore n / radSq4 p) := by gcongr
      _ = 6 * neckDerivConst * lambdaCore n / ρ ^ 2 := by
          rw [hq_eq]; field_simp [ne_of_gt hρ]; ring
  refine ⟨?_, ?_⟩
  · intro d
    rw [hY_eq]
    have hu1 := (huA_cd.of_le one_le_two).differentiable one_ne_zero p
    have hv1 := (contDiff_coord4 (n := 1) e).differentiable one_ne_zero p
    rw [pderiv4_const_mul d (lamNeck n) (hu1.fun_mul hv1),
        pderiv4_mul d hu1 hv1, pderiv4_coord4, abs_mul, abs_of_pos hlam_pos]
    have habs := abs_add_le (uA p * if d = e then (1 : ℝ) else 0) (pderiv4 d uA p * coord4 e p)
    have h1 : |uA p * if d = e then (1 : ℝ) else 0| ≤ neckScale n (radSq4 p) := by
      split_ifs
      · simp [uA, abs_of_nonneg (le_trans (le_of_lt hΛ_pos) hA_bounds.1)]
      · simp [le_trans (le_of_lt hΛ_pos) hA_bounds.1]
    have h2 : |pderiv4 d uA p * coord4 e p| ≤
        2 * neckDerivConst * neckScale n (radSq4 p) := by
      rw [abs_mul]
      calc |pderiv4 d uA p| * |coord4 e p|
          ≤ (2 * neckDerivConst * lambdaCore n / ρ) * ρ := by
            gcongr
            · exact huA_1 d
            · exact abs_coord4_le_rad4 e p
        _ = 2 * neckDerivConst * lambdaCore n := by field_simp [ne_of_gt hρ]
        _ ≤ 2 * neckDerivConst * neckScale n (radSq4 p) := by
            have := hA_bounds.1; gcongr
    have hinner : |uA p * (if d = e then (1 : ℝ) else 0) + pderiv4 d uA p * coord4 e p| ≤
        jyDerivConst * neckScale n (radSq4 p) := by
      unfold jyDerivConst
      nlinarith [le_trans (le_of_lt hΛ_pos) hA_bounds.1]
    calc lamNeck n * |uA p * (if d = e then (1 : ℝ) else 0) + pderiv4 d uA p * coord4 e p|
        ≤ lamNeck n * (jyDerivConst * neckScale n (radSq4 p)) :=
          mul_le_mul_of_nonneg_left hinner (le_of_lt hlam_pos)
      _ = jyDerivConst * lamNeck n * neckScale n (radSq4 p) := by ring
  · intro d1 d2
    rw [hY_eq]
    have hfn1 : pderiv4 d1 (fun z => lamNeck n * (uA z * coord4 e z)) =
        fun z => lamNeck n * pderiv4 d1 (fun w => uA w * coord4 e w) z := by
      ext z
      exact pderiv4_const_mul d1 (lamNeck n)
        (((huA_cd.mul (contDiff_coord4 e)).of_le one_le_two).differentiable one_ne_zero z)
    have hd1_prod : DifferentiableAt ℝ (pderiv4 d1 (fun w => uA w * coord4 e w)) p :=
      (contDiff_pderiv4 (n := 1) d1 (huA_cd.mul (contDiff_coord4 e))
        (by norm_num)).differentiable one_ne_zero p
    rw [hfn1, pderiv4_const_mul d2 (lamNeck n) hd1_prod,
        pderiv4_two_mul d1 d2 huA_cd (contDiff_coord4 e) p,
        pderiv4_two_coord4, pderiv4_coord4, pderiv4_coord4,
        mul_zero, zero_add, abs_mul, abs_of_pos hlam_pos]
    have ht1 : |pderiv4 d2 uA p * if d1 = e then (1 : ℝ) else 0| ≤
        2 * neckDerivConst * lambdaCore n / ρ := by
      rw [abs_mul]
      have hif : |if d1 = e then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      calc |pderiv4 d2 uA p| * |if d1 = e then (1 : ℝ) else 0|
          ≤ (2 * neckDerivConst * lambdaCore n / ρ) * 1 :=
            mul_le_mul (huA_1 d2) hif (abs_nonneg _) (by positivity)
        _ = 2 * neckDerivConst * lambdaCore n / ρ := mul_one _
    have ht2 : |pderiv4 d1 uA p * if d2 = e then (1 : ℝ) else 0| ≤
        2 * neckDerivConst * lambdaCore n / ρ := by
      rw [abs_mul]
      have hif : |if d2 = e then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      calc |pderiv4 d1 uA p| * |if d2 = e then (1 : ℝ) else 0|
          ≤ (2 * neckDerivConst * lambdaCore n / ρ) * 1 :=
            mul_le_mul (huA_1 d1) hif (abs_nonneg _) (by positivity)
        _ = 2 * neckDerivConst * lambdaCore n / ρ := mul_one _
    have ht3 : |pderiv4 d2 (pderiv4 d1 uA) p * coord4 e p| ≤
        6 * neckDerivConst * lambdaCore n / ρ := by
      rw [abs_mul]
      calc |pderiv4 d2 (pderiv4 d1 uA) p| * |coord4 e p|
          ≤ (6 * neckDerivConst * lambdaCore n / ρ ^ 2) * ρ := by
            gcongr
            · exact huA_2 d1 d2
            · exact abs_coord4_le_rad4 e p
        _ = 6 * neckDerivConst * lambdaCore n / ρ := by field_simp [ne_of_gt hρ]
    have ha1 := abs_add_le
      (pderiv4 d2 uA p * (if d1 = e then (1 : ℝ) else 0) +
        pderiv4 d1 uA p * (if d2 = e then (1 : ℝ) else 0))
      (pderiv4 d2 (pderiv4 d1 uA) p * coord4 e p)
    have ha2 := abs_add_le
      (pderiv4 d2 uA p * (if d1 = e then (1 : ℝ) else 0))
      (pderiv4 d1 uA p * (if d2 = e then (1 : ℝ) else 0))
    have h10 : 2 * neckDerivConst * lambdaCore n / ρ +
        2 * neckDerivConst * lambdaCore n / ρ +
        6 * neckDerivConst * lambdaCore n / ρ =
        10 * neckDerivConst * lambdaCore n / ρ := by ring
    have hinner : |pderiv4 d2 uA p * (if d1 = e then (1 : ℝ) else 0) +
          pderiv4 d1 uA p * (if d2 = e then (1 : ℝ) else 0) +
          pderiv4 d2 (pderiv4 d1 uA) p * coord4 e p| ≤
        jyDerivConst * neckScale n (radSq4 p) / ρ := by
      have hle10 : 10 * neckDerivConst * lambdaCore n / ρ ≤
          jyDerivConst * neckScale n (radSq4 p) / ρ := by
        refine div_le_div_of_nonneg_right ?_ (le_of_lt hρ)
        calc 10 * neckDerivConst * lambdaCore n
            ≤ 10 * neckDerivConst * neckScale n (radSq4 p) := by
              have := hA_bounds.1; gcongr
          _ ≤ jyDerivConst * neckScale n (radSq4 p) := by
              unfold jyDerivConst
              nlinarith [le_trans (le_of_lt hΛ_pos) hA_bounds.1]
      linarith
    calc lamNeck n * |pderiv4 d2 uA p * (if d1 = e then (1 : ℝ) else 0) +
            pderiv4 d1 uA p * (if d2 = e then (1 : ℝ) else 0) +
            pderiv4 d2 (pderiv4 d1 uA) p * coord4 e p|
        ≤ lamNeck n * (jyDerivConst * neckScale n (radSq4 p) / ρ) :=
          mul_le_mul_of_nonneg_left hinner (le_of_lt hlam_pos)
      _ = jyDerivConst * lamNeck n * neckScale n (radSq4 p) / ρ := by ring

/-! ### 4. Homogeneous derivative calculus, 4D energy decomposition, and `FG1_term` estimate -/

private lemma sq_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    by_cases hs : s.card = 0
    · have hse : s = ∅ := Finset.card_eq_zero.mp hs
      subst hse; simp
    · have hk_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs)
      let S := ∑ i ∈ s, f i
      let Q := ∑ i ∈ s, (f i) ^ 2
      have hdiff : (s.card : ℝ) * (((s.card : ℝ) + 1) * ((f a) ^ 2 + Q) - (f a + S) ^ 2) =
          ((s.card : ℝ) * f a - S) ^ 2 + ((s.card : ℝ) + 1) * ((s.card : ℝ) * Q - S ^ 2) := by
        dsimp only [S, Q]; ring
      have hnn : 0 ≤ (s.card : ℝ) * (((s.card : ℝ) + 1) * ((f a) ^ 2 + Q) - (f a + S) ^ 2) := by
        rw [hdiff]
        have h1 : 0 ≤ ((s.card : ℝ) * f a - S) ^ 2 := sq_nonneg _
        have h2 : 0 ≤ (s.card : ℝ) * Q - S ^ 2 := by dsimp only [S, Q]; linarith
        exact add_nonneg h1 (mul_nonneg (by positivity) h2)
      have hnn2 : 0 ≤ ((s.card : ℝ) + 1) * ((f a) ^ 2 + Q) - (f a + S) ^ 2 :=
        nonneg_of_mul_nonneg_right hnn hk_pos
      dsimp only [S, Q] at hnn2
      linarith

private lemma lift4Energy1_finset_sum_le {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) (p : Vec4) :
    lift4Energy1 (fun z => ∑ i ∈ s, f i z) p ≤
      (s.card : ℝ) * ∑ i ∈ s, lift4Energy1 (f i) p := by
  simp only [lift4Energy1_eq_sum_pderiv4]
  have h0 : (∑ i ∈ s, f i p) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i p) ^ 2 :=
    sq_finset_sum_le s (fun i => f i p)
  have hd : ∀ d : Dir4,
      (pderiv4 d (fun z => ∑ i ∈ s, f i z) p) ^ 2 ≤
        (s.card : ℝ) * ∑ i ∈ s, (pderiv4 d (f i) p) ^ 2 := by
    intro d
    rw [pderiv4_finset_sum d s (fun i hi => (hf i hi).differentiable one_ne_zero p)]
    exact sq_finset_sum_le s (fun i => pderiv4 d (f i) p)
  have hsum_d : (∑ d : Dir4, (pderiv4 d (fun z => ∑ i ∈ s, f i z) p) ^ 2) ≤
      (s.card : ℝ) * ∑ i ∈ s, ∑ d : Dir4, (pderiv4 d (f i) p) ^ 2 := by
    calc (∑ d : Dir4, (pderiv4 d (fun z => ∑ i ∈ s, f i z) p) ^ 2)
        ≤ ∑ d : Dir4, (s.card : ℝ) * ∑ i ∈ s, (pderiv4 d (f i) p) ^ 2 :=
          Finset.sum_le_sum fun d _ => hd d
      _ = (s.card : ℝ) * ∑ d : Dir4, ∑ i ∈ s, (pderiv4 d (f i) p) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ = (s.card : ℝ) * ∑ i ∈ s, ∑ d : Dir4, (pderiv4 d (f i) p) ^ 2 := by
          rw [Finset.sum_comm]
  rw [Finset.sum_add_distrib, mul_add]
  linarith

private lemma lift4Energy2_finset_sum_le {ι : Type*} (s : Finset ι) {f : ι → Vec4 → ℝ}
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (p : Vec4) :
    lift4Energy2 (fun z => ∑ i ∈ s, f i z) p ≤
      (s.card : ℝ) * ∑ i ∈ s, lift4Energy2 (f i) p := by
  unfold lift4Energy2
  have h1 := lift4Energy1_finset_sum_le s (fun i hi => (hf i hi).of_le one_le_two) p
  have hxk : ∀ k : Fin 3,
      pderiv4_x k (fun z => ∑ i ∈ s, f i z) = fun z => ∑ i ∈ s, pderiv4_x k (f i) z := by
    intro k
    ext z
    exact pderiv4_finset_sum (Sum.inl k) s
      (fun i hi => ((hf i hi).of_le one_le_two).differentiable one_ne_zero z)
  have hk_le : ∀ k : Fin 3,
      lift4Energy1 (pderiv4_x k (fun z => ∑ i ∈ s, f i z)) p ≤
        (s.card : ℝ) * ∑ i ∈ s, lift4Energy1 (pderiv4_x k (f i)) p := by
    intro k
    rw [hxk k]
    exact lift4Energy1_finset_sum_le s
      (fun i hi => contDiff_pderiv4_x k (hf i hi) (by norm_num)) p
  have hsum_k : (∑ k : Fin 3, lift4Energy1 (pderiv4_x k (fun z => ∑ i ∈ s, f i z)) p) ≤
      (s.card : ℝ) * ∑ i ∈ s, ∑ k : Fin 3, lift4Energy1 (pderiv4_x k (f i)) p := by
    calc (∑ k : Fin 3, lift4Energy1 (pderiv4_x k (fun z => ∑ i ∈ s, f i z)) p)
        ≤ ∑ k : Fin 3, (s.card : ℝ) * ∑ i ∈ s, lift4Energy1 (pderiv4_x k (f i)) p :=
          Finset.sum_le_sum fun k _ => hk_le k
      _ = (s.card : ℝ) * ∑ k : Fin 3, ∑ i ∈ s, lift4Energy1 (pderiv4_x k (f i)) p :=
          (Finset.mul_sum _ _ _).symm
      _ = (s.card : ℝ) * ∑ i ∈ s, ∑ k : Fin 3, lift4Energy1 (pderiv4_x k (f i)) p := by
          rw [Finset.sum_comm]
  rw [Finset.sum_add_distrib, mul_add]
  linarith

private lemma lift4Energy2_add_le {u v : Vec4 → ℝ}
    (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (p : Vec4) :
    lift4Energy2 (fun z => u z + v z) p ≤
      2 * (lift4Energy2 u p + lift4Energy2 v p) := by
  let f : Bool → Vec4 → ℝ := fun b => if b then u else v
  have hf : ∀ b ∈ (Finset.univ : Finset Bool), ContDiff ℝ 2 (f b) := by
    intro b _; cases b <;> simpa [f]
  have hfn : (fun z => u z + v z) = fun z => ∑ b : Bool, f b z := by
    ext z; simp [f]
  rw [hfn]
  have h := lift4Energy2_finset_sum_le (Finset.univ : Finset Bool) hf p
  simpa [f] using h

private lemma outside_two_of_four_le_rad4 {p : Vec4} (hp : (4 : ℝ) ≤ rad4 p) :
    (2 : ℝ) ≤ ‖p.1‖ ∨ (2 : ℝ) ≤ |p.2| := by
  have h1 : (2 : ℝ) ≤ ‖p‖ := by linarith [rad4_le_two_mul_norm p]
  rw [Prod.norm_def] at h1
  rcases max_cases ‖p.1‖ ‖p.2‖ with ⟨hm, _⟩ | ⟨hm, _⟩
  · rw [hm] at h1; exact Or.inl h1
  · rw [hm, Real.norm_eq_abs] at h1; exact Or.inr h1

private lemma vanish_fifteen_eighths_of_seven_fourths {F : Vec4 → ℝ}
    (hsupp : ∀ p : Vec4, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| → F p = 0) :
    ∀ p : Vec4, (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → F p = 0 := by
  rintro p (hx | hw)
  · exact hsupp p (Or.inl (by linarith))
  · exact hsupp p (Or.inr (by linarith))

private lemma vanish_deriv_x_fifteen_eighths {F : Vec4 → ℝ} (k : Fin 3)
    (hsupp : ∀ p : Vec4, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| → F p = 0) :
    ∀ p : Vec4, (15 / 8 : ℝ) ≤ ‖p.1‖ ∨ (15 / 8 : ℝ) ≤ |p.2| → pderiv4_x k F p = 0 := by
  rintro ⟨x, w⟩ (hx | hw)
  · have hx' : (7 / 4 : ℝ) < ‖x‖ := by
      have : (15 / 8 : ℝ) ≤ ‖x‖ := hx
      linarith
    have hev : (fun y : Vec3 => F (y, w)) =ᶠ[nhds x] 0 := by
      have hopen : IsOpen {y : Vec3 | (7 / 4 : ℝ) < ‖y‖} :=
        isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds hx'] with y hy
      exact hsupp (y, w) (Or.inl (le_of_lt hy))
    unfold pderiv4_x pderiv3
    rw [hev.fderiv_eq]; simp
  · have hw' : (7 / 4 : ℝ) ≤ |w| := by
      have : (15 / 8 : ℝ) ≤ |w| := hw
      linarith
    have hev : (fun y : Vec3 => F (y, w)) = 0 :=
      funext fun y => hsupp (y, w) (Or.inr hw')
    unfold pderiv4_x pderiv3
    rw [hev]; simp

private lemma integrable_lift4Energy2 {F : Vec4 → ℝ} (hF : ContDiff ℝ 2 F)
    (hsupp : ∀ p : Vec4, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| → F p = 0) :
    Integrable (lift4Energy2 F) (volume : Measure Vec4) := by
  unfold lift4Energy2
  exact (integrable_lift4Energy1 (hF.of_le one_le_two)
      (vanish_fifteen_eighths_of_seven_fourths hsupp)).add
    (integrable_finsetSum _ fun k _ =>
      integrable_lift4Energy1 (contDiff_pderiv4_x k hF (by norm_num))
        (vanish_deriv_x_fifteen_eighths k hsupp))

private lemma lift4Energy2_eq_zero_of_four_le_rad4 {F : Vec4 → ℝ}
    (hsupp : ∀ p : Vec4, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| → F p = 0)
    {p : Vec4} (hp : (4 : ℝ) ≤ rad4 p) :
    lift4Energy2 F p = 0 := by
  have hout := outside_two_of_four_le_rad4 hp
  unfold lift4Energy2
  rw [lift4Energy1_eq_zero_of_outside_two (vanish_fifteen_eighths_of_seven_fourths hsupp) hout,
      zero_add, Finset.sum_eq_zero]
  intro k _
  exact lift4Energy1_eq_zero_of_outside_two (vanish_deriv_x_fifteen_eighths k hsupp) hout

private lemma lift4Energy1_le_of_uniform {F : Vec4 → ℝ} {p : Vec4} {B : ℝ}
    (h0 : |F p| ≤ B) (h1 : ∀ d : Dir4, |pderiv4 d F p| ≤ B) :
    lift4Energy1 F p ≤ 5 * B ^ 2 := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) h0
  rw [lift4Energy1_eq_sum_pderiv4]
  have hs0 : (F p) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsd : ∀ d : Dir4, (pderiv4 d F p) ^ 2 ≤ B ^ 2 := fun d => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 d) 2
  have hcard_nat : (Finset.univ : Finset Dir4).card = 4 := by decide
  have hcard : ((Finset.univ : Finset Dir4).card : ℝ) = 4 := by exact_mod_cast hcard_nat
  have hsum : (∑ d : Dir4, (pderiv4 d F p) ^ 2) ≤ 4 * B ^ 2 := by
    calc (∑ d : Dir4, (pderiv4 d F p) ^ 2)
        ≤ ∑ _d : Dir4, B ^ 2 := Finset.sum_le_sum fun d _ => hsd d
      _ = 4 * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  linarith

private lemma lift4Energy2_le_of_uniform {F : Vec4 → ℝ} {p : Vec4} {B : ℝ}
    (h0 : |F p| ≤ B)
    (h1 : ∀ d : Dir4, |pderiv4 d F p| ≤ B)
    (h2 : ∀ d1 d2 : Dir4, |pderiv4 d2 (pderiv4 d1 F) p| ≤ B) :
    lift4Energy2 F p ≤ 25 * B ^ 2 := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) h0
  have hle := lift4Energy2_le_sum_pderiv4 F p
  have hs0 : (F p) ^ 2 ≤ B ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsd1 : ∀ d : Dir4, (pderiv4 d F p) ^ 2 ≤ B ^ 2 := fun d => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h1 d) 2
  have hsd2 : ∀ d1 d2 : Dir4, (pderiv4 d2 (pderiv4 d1 F) p) ^ 2 ≤ B ^ 2 := fun d1 d2 => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h2 d1 d2) 2
  have hcard_nat : (Finset.univ : Finset Dir4).card = 4 := by decide
  have hcard : ((Finset.univ : Finset Dir4).card : ℝ) = 4 := by exact_mod_cast hcard_nat
  have hsum1 : (∑ d : Dir4, (pderiv4 d F p) ^ 2) ≤ 4 * B ^ 2 := by
    calc (∑ d : Dir4, (pderiv4 d F p) ^ 2)
        ≤ ∑ _d : Dir4, B ^ 2 := Finset.sum_le_sum fun d _ => hsd1 d
      _ = 4 * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
  have hsum2 : (∑ d1 : Dir4, ∑ d2 : Dir4, (pderiv4 d2 (pderiv4 d1 F) p) ^ 2) ≤ 16 * B ^ 2 := by
    calc (∑ d1 : Dir4, ∑ d2 : Dir4, (pderiv4 d2 (pderiv4 d1 F) p) ^ 2)
        ≤ ∑ _d1 : Dir4, 4 * B ^ 2 := by
          refine Finset.sum_le_sum fun d1 _ => ?_
          calc (∑ d2 : Dir4, (pderiv4 d2 (pderiv4 d1 F) p) ^ 2)
              ≤ ∑ _d2 : Dir4, B ^ 2 := Finset.sum_le_sum fun d2 _ => hsd2 d1 d2
            _ = 4 * B ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
      _ = 16 * B ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
          ring
  linarith

/-- Homogeneous 2nd-order radial derivative bound at `p`: `|∂^m F(p)| ≤ M / (rad4 p)^m` (`m ≤ 2`). -/
private structure HomogBound2 (F : Vec4 → ℝ) (p : Vec4) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  bound0 : |F p| ≤ M
  bound1 : ∀ d : Dir4, |pderiv4 d F p| ≤ M / rad4 p
  bound2 : ∀ d1 d2 : Dir4, |pderiv4 d2 (pderiv4 d1 F) p| ≤ M / (rad4 p) ^ 2

private lemma HomogBound2.mul {u v : Vec4 → ℝ} {p : Vec4} {Mu Mv : ℝ}
    (hu_cd : ContDiff ℝ 2 u) (hv_cd : ContDiff ℝ 2 v)
    (hp : 0 < rad4 p) (hu : HomogBound2 u p Mu) (hv : HomogBound2 v p Mv) :
    HomogBound2 (fun z => u z * v z) p (4 * Mu * Mv) where
  nonneg := by have := hu.nonneg; have := hv.nonneg; positivity
  bound0 := by
    rw [abs_mul]
    have h1 : |u p| * |v p| ≤ Mu * Mv :=
      mul_le_mul hu.bound0 hv.bound0 (abs_nonneg _) hu.nonneg
    nlinarith [hu.nonneg, hv.nonneg]
  bound1 := fun d => by
    have hu1 := (hu_cd.of_le one_le_two).differentiable one_ne_zero p
    have hv1 := (hv_cd.of_le one_le_two).differentiable one_ne_zero p
    rw [pderiv4_mul d hu1 hv1]
    have habs := abs_add_le (u p * pderiv4 d v p) (pderiv4 d u p * v p)
    rw [abs_mul, abs_mul] at habs
    have ht1 : |u p| * |pderiv4 d v p| ≤ Mu * (Mv / rad4 p) :=
      mul_le_mul hu.bound0 (hv.bound1 d) (abs_nonneg _) hu.nonneg
    have ht2 : |pderiv4 d u p| * |v p| ≤ (Mu / rad4 p) * Mv :=
      mul_le_mul (hu.bound1 d) hv.bound0 (abs_nonneg _) (div_nonneg hu.nonneg (le_of_lt hp))
    have hsum : Mu * (Mv / rad4 p) + (Mu / rad4 p) * Mv ≤ (4 * Mu * Mv) / rad4 p := by
      have hEq : Mu * (Mv / rad4 p) + (Mu / rad4 p) * Mv = (2 * Mu * Mv) / rad4 p := by ring
      rw [hEq]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hp)
      nlinarith [hu.nonneg, hv.nonneg]
    linarith
  bound2 := fun d1 d2 => by
    rw [pderiv4_two_mul d1 d2 hu_cd hv_cd p]
    have ha1 := abs_add_le
      (u p * pderiv4 d2 (pderiv4 d1 v) p + pderiv4 d2 u p * pderiv4 d1 v p +
        pderiv4 d1 u p * pderiv4 d2 v p)
      (pderiv4 d2 (pderiv4 d1 u) p * v p)
    have ha2 := abs_add_le
      (u p * pderiv4 d2 (pderiv4 d1 v) p + pderiv4 d2 u p * pderiv4 d1 v p)
      (pderiv4 d1 u p * pderiv4 d2 v p)
    have ha3 := abs_add_le
      (u p * pderiv4 d2 (pderiv4 d1 v) p)
      (pderiv4 d2 u p * pderiv4 d1 v p)
    rw [abs_mul] at ha1
    rw [abs_mul] at ha2
    rw [abs_mul, abs_mul] at ha3
    have ht1 : |u p| * |pderiv4 d2 (pderiv4 d1 v) p| ≤ Mu * (Mv / (rad4 p) ^ 2) :=
      mul_le_mul hu.bound0 (hv.bound2 d1 d2) (abs_nonneg _) hu.nonneg
    have ht2 : |pderiv4 d2 u p| * |pderiv4 d1 v p| ≤ (Mu / rad4 p) * (Mv / rad4 p) :=
      mul_le_mul (hu.bound1 d2) (hv.bound1 d1) (abs_nonneg _) (div_nonneg hu.nonneg (le_of_lt hp))
    have ht3 : |pderiv4 d1 u p| * |pderiv4 d2 v p| ≤ (Mu / rad4 p) * (Mv / rad4 p) :=
      mul_le_mul (hu.bound1 d1) (hv.bound1 d2) (abs_nonneg _) (div_nonneg hu.nonneg (le_of_lt hp))
    have ht4 : |pderiv4 d2 (pderiv4 d1 u) p| * |v p| ≤ (Mu / (rad4 p) ^ 2) * Mv :=
      mul_le_mul (hu.bound2 d1 d2) hv.bound0 (abs_nonneg _)
        (div_nonneg hu.nonneg (sq_nonneg _))
    have hEq : Mu * (Mv / (rad4 p) ^ 2) + (Mu / rad4 p) * (Mv / rad4 p) +
        (Mu / rad4 p) * (Mv / rad4 p) + (Mu / (rad4 p) ^ 2) * Mv =
        (4 * Mu * Mv) / (rad4 p) ^ 2 := by
      field_simp [ne_of_gt hp]
      ring
    linarith

private lemma homogBound2_cutoff4 {p : Vec4} (hp0 : 0 < rad4 p) (hp4 : rad4 p ≤ 4) :
    HomogBound2 cutoff4 p (288 * tauDerivBound) where
  nonneg := by linarith [one_le_tauDerivBound]
  bound0 := le_trans (abs_cutoff4_le_one p) (by linarith [one_le_tauDerivBound])
  bound1 := fun d => by
    have h1 := abs_pderiv4_cutoff4_le d p
    have htb : 0 < tauDerivBound := tauDerivBound_pos
    rw [le_div_iff₀ hp0]
    nlinarith
  bound2 := fun d1 d2 => by
    have h2 := abs_pderiv4_two_cutoff4_le d1 d2 p
    have htb : 0 < tauDerivBound := tauDerivBound_pos
    have hsq : (rad4 p) ^ 2 ≤ 16 := by nlinarith
    rw [le_div_iff₀ (sq_pos_of_pos hp0)]
    nlinarith

private lemma homogBound2_J4 (n : ℕ) (a b : Fin 3) {p : Vec4} (hp : 0 < rad4 p) :
    HomogBound2 (fun z => J4 n z a b) p jyDerivConst := by
  obtain ⟨h0, h1, h2⟩ := J4_and_derivs_bounds n a b hp
  have hA := neckScale_bounds n (radSq4 p)
  have hΛ : lambdaCore n ≤ 1 := by
    unfold lambdaCore; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hjy : 0 ≤ jyDerivConst := le_trans zero_le_one one_le_jyDerivConst
  refine ⟨hjy, ?_, fun d => ?_, fun d1 d2 => ?_⟩
  · calc |J4 n p a b|
        ≤ jyDerivConst * neckScale n (radSq4 p) := h0
      _ ≤ jyDerivConst * 1 := mul_le_mul_of_nonneg_left hA.2 hjy
      _ = jyDerivConst := mul_one _
  · refine le_trans (h1 d) (div_le_div_of_nonneg_right ?_ (le_of_lt hp))
    nlinarith
  · refine le_trans (h2 d1 d2) (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith

private lemma lift4Energy2_le_of_homogBound2 {F : Vec4 → ℝ} {p : Vec4} {M : ℝ}
    (hp0 : 0 < rad4 p) (hp4 : rad4 p ≤ 4) (hH : HomogBound2 F p M) :
    lift4Energy2 F p ≤ 6400 * M ^ 2 / (rad4 p) ^ 4 := by
  let B : ℝ := 16 * M / (rad4 p) ^ 2
  have hρ_sq : (rad4 p) ^ 2 ≤ 16 := by nlinarith
  have hM_nn : 0 ≤ M := hH.nonneg
  have h0 : |F p| ≤ B := by
    dsimp only [B]
    rw [le_div_iff₀ (sq_pos_of_pos hp0)]
    nlinarith [hH.bound0]
  have h1 : ∀ d : Dir4, |pderiv4 d F p| ≤ B := fun d => by
    dsimp only [B]
    refine le_trans (hH.bound1 d) ?_
    rw [div_le_div_iff₀ hp0 (sq_pos_of_pos hp0)]
    have hMρ : 0 ≤ M * rad4 p := mul_nonneg hM_nn (le_of_lt hp0)
    nlinarith
  have h2 : ∀ d1 d2 : Dir4, |pderiv4 d2 (pderiv4 d1 F) p| ≤ B := fun d1 d2 => by
    dsimp only [B]
    refine le_trans (hH.bound2 d1 d2) (div_le_div_of_nonneg_right ?_ (sq_nonneg _))
    linarith
  calc lift4Energy2 F p
      ≤ 25 * B ^ 2 := lift4Energy2_le_of_uniform h0 h1 h2
    _ = 6400 * M ^ 2 / (rad4 p) ^ 4 := by
        dsimp only [B]
        field_simp [ne_of_gt hp0]
        ring

/-- Elementary pure-Jacobian 4D lift component
`FG1_term n i j a (p) = χ₄(p) (J4_n(p)_{ai} J4_n(p)_{aj} - δ_{ai} δ_{aj})`. -/
private def FG1_term (n : ℕ) (i j a : Fin 3) (p : Vec4) : ℝ :=
  cutoff4 p * (J4 n p a i * J4 n p a j - if a = i ∧ a = j then 1 else 0)

private lemma contDiff_FG1_term (n : ℕ) (i j a : Fin 3) :
    ContDiff ℝ 2 (FG1_term n i j a) :=
  (contDiff_cutoff4 (n := 2)).mul
    (((contDiff_J4 n a i).mul (contDiff_J4 n a j)).sub contDiff_const)

private lemma FG1_term_supp (n : ℕ) (i j a : Fin 3) :
    ∀ p : Vec4, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| → FG1_term n i j a p = 0 := by
  intro p hp
  unfold FG1_term
  rw [cutoff4_eq_zero_outside hp, zero_mul]

private lemma eventuallyEq_core_ball {n : ℕ} (hn : 1 ≤ n) {p : Vec4}
    (hp : rad4 p < r1Neck n) :
    cutoff4 =ᶠ[nhds p] (fun _ => (1 : ℝ)) ∧
      (∀ a b : Fin 3, (fun z => J4 n z a b) =ᶠ[nhds p]
        fun _ => lambdaCore n * (if a = b then 1 else 0)) ∧
      Y4 n =ᶠ[nhds p] fun z => muNeck n • z := by
  have hr1_le : r1Neck n ≤ 1 / 2 := by
    unfold r1Neck
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (n + 2 ^ n) :=
      pow_le_pow_right₀ one_le_two (Nat.le_add_right_of_le hn)
    rw [one_div]
    exact inv_anti₀ zero_lt_two (by simpa using h1)
  have hq_lt : radSq4 p < (r1Neck n) ^ 2 := by
    rw [← sq_rad4]
    exact pow_lt_pow_left₀ hp (rad4_nonneg p) two_ne_zero
  have hopen : IsOpen {z : Vec4 | radSq4 z < (r1Neck n) ^ 2} :=
    isOpen_lt (contDiff_radSq4 (n := 0)).continuous continuous_const
  have hmem : p ∈ {z : Vec4 | radSq4 z < (r1Neck n) ^ 2} := hq_lt
  have hA_ev : ∀ z ∈ {w : Vec4 | radSq4 w < (r1Neck n) ^ 2},
      neckScale n (radSq4 z) = lambdaCore n ∧ deriv (neckScale n) (radSq4 z) = 0 := by
    intro z hz
    have hz_lt : radSq4 z < (r1Neck n) ^ 2 := hz
    have hA_loc : neckScale n =ᶠ[nhds (radSq4 z)] fun _ => lambdaCore n := by
      have hopen_q : IsOpen {q : ℝ | |q| < (r1Neck n) ^ 2} :=
        isOpen_lt continuous_abs continuous_const
      have hmem_q : radSq4 z ∈ {q : ℝ | |q| < (r1Neck n) ^ 2} := by
        change |radSq4 z| < (r1Neck n) ^ 2
        rwa [abs_of_nonneg (radSq4_nonneg z)]
      filter_upwards [hopen_q.mem_nhds hmem_q] with q hq'
      exact neckScale_eq_core (le_of_lt hq')
    exact ⟨neckScale_eq_core (by rw [abs_of_nonneg (radSq4_nonneg z)]; exact le_of_lt hz_lt),
      by rw [hA_loc.deriv_eq, deriv_const]⟩
  refine ⟨?_, fun a b => ?_, ?_⟩
  · filter_upwards [hopen.mem_nhds hmem] with z hz
    have hz_lt : radSq4 z < (r1Neck n) ^ 2 := hz
    have h14 : (r1Neck n) ^ 2 ≤ 1 / 4 := by nlinarith [r1Neck_pos n]
    unfold cutoff4 cutoffProfile1D
    rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  · filter_upwards [hopen.mem_nhds hmem] with z hz
    obtain ⟨hAz, hdAz⟩ := hA_ev z hz
    unfold J4
    rw [hAz, hdAz]
    ring
  · filter_upwards [hopen.mem_nhds hmem] with z hz
    obtain ⟨hAz, _⟩ := hA_ev z hz
    unfold Y4
    rw [hAz, lamNeck_mul_lambdaCore]

private lemma FG1_term_eventually_zero_of_r2_le (n : ℕ) (i j a : Fin 3) {p : Vec4}
    (hp : r2Neck n ≤ rad4 p) :
    FG1_term n i j a =ᶠ[nhds p] fun _ => 0 := by
  have hq : (r2Neck n) ^ 2 ≤ radSq4 p := by
    rw [← sq_rad4]
    exact pow_le_pow_left₀ (le_of_lt (r2Neck_pos n)) hp 2
  have hu : 1 < neckCoord n (radSq4 p) := neckCoord_gt_one_of_r2_le hq
  have hopen : IsOpen {z : Vec4 | 1 < neckCoord n (radSq4 z)} :=
    isOpen_lt continuous_const
      ((contDiff_neckCoord n (k := 0)).continuous.comp (contDiff_radSq4 (n := 0)).continuous)
  filter_upwards [hopen.mem_nhds hu] with z hz
  have hz_gt : 1 < neckCoord n (radSq4 z) := hz
  have hA_loc : neckScale n =ᶠ[nhds (radSq4 z)] fun _ => (1 : ℝ) := by
    have hopen_q : IsOpen {q : ℝ | 1 < neckCoord n q} :=
      isOpen_lt continuous_const (contDiff_neckCoord n (k := 0)).continuous
    filter_upwards [hopen_q.mem_nhds hz_gt] with q hq'
    unfold neckScale
    rw [Real.smoothTransition.one_of_one_le (le_of_lt hq')]
    ring
  have hAz : neckScale n (radSq4 z) = 1 := hA_loc.self_of_nhds
  have hdAz : deriv (neckScale n) (radSq4 z) = 0 := by
    rw [hA_loc.deriv_eq, deriv_const]
  unfold FG1_term J4
  rw [hAz, hdAz]
  by_cases hai : a = i <;> by_cases haj : a = j <;> simp [hai, haj]

private lemma lift4Energy2_FG1_term_eq_zero_of_r2_le (n : ℕ) (i j a : Fin 3) {p : Vec4}
    (hp : r2Neck n ≤ rad4 p) :
    lift4Energy2 (FG1_term n i j a) p = 0 := by
  have hF_cd := contDiff_FG1_term n i j a
  have hev := FG1_term_eventually_zero_of_r2_le n i j a hp
  have h0 : FG1_term n i j a p = 0 := hev.self_of_nhds
  have hd1 : ∀ d : Dir4, pderiv4 d (FG1_term n i j a) p = 0 := by
    intro d
    rw [pderiv4_eq_fderiv_apply d ((hF_cd.of_le one_le_two).differentiable one_ne_zero p),
        hev.fderiv_eq]
    simp
  have hd2 : ∀ d1 d2 : Dir4, pderiv4 d2 (pderiv4 d1 (FG1_term n i j a)) p = 0 := by
    intro d1 d2
    have hev1 : pderiv4 d1 (FG1_term n i j a) =ᶠ[nhds p] fun _ => 0 := by
      have hq : (r2Neck n) ^ 2 ≤ radSq4 p := by
        rw [← sq_rad4]; exact pow_le_pow_left₀ (le_of_lt (r2Neck_pos n)) hp 2
      have hu : 1 < neckCoord n (radSq4 p) := neckCoord_gt_one_of_r2_le hq
      have hopen : IsOpen {z : Vec4 | 1 < neckCoord n (radSq4 z)} :=
        isOpen_lt continuous_const
          ((contDiff_neckCoord n (k := 0)).continuous.comp (contDiff_radSq4 (n := 0)).continuous)
      filter_upwards [hopen.mem_nhds hu] with z hz
      have hz_gt : 1 < neckCoord n (radSq4 z) := hz
      have hev_z : FG1_term n i j a =ᶠ[nhds z] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hz_gt] with w hw
        have hw_gt : 1 < neckCoord n (radSq4 w) := hw
        have hA_loc : neckScale n =ᶠ[nhds (radSq4 w)] fun _ => (1 : ℝ) := by
          have hopen_q : IsOpen {q : ℝ | 1 < neckCoord n q} :=
            isOpen_lt continuous_const (contDiff_neckCoord n (k := 0)).continuous
          filter_upwards [hopen_q.mem_nhds hw_gt] with q hq'
          unfold neckScale
          rw [Real.smoothTransition.one_of_one_le (le_of_lt hq')]; ring
        have hAw : neckScale n (radSq4 w) = 1 := hA_loc.self_of_nhds
        have hdAw : deriv (neckScale n) (radSq4 w) = 0 := by rw [hA_loc.deriv_eq, deriv_const]
        unfold FG1_term J4
        rw [hAw, hdAw]
        by_cases hai : a = i <;> by_cases haj : a = j <;> simp [hai, haj]
      rw [pderiv4_eq_fderiv_apply d1 ((hF_cd.of_le one_le_two).differentiable one_ne_zero z),
          hev_z.fderiv_eq]
      simp
    have hd1_diff : DifferentiableAt ℝ (pderiv4 d1 (FG1_term n i j a)) p :=
      (contDiff_pderiv4 (n := 1) d1 hF_cd (by norm_num)).differentiable one_ne_zero p
    rw [pderiv4_eq_fderiv_apply d2 hd1_diff, hev1.fderiv_eq]
    simp
  have hle := lift4Energy2_le_of_uniform (F := FG1_term n i j a) (p := p) (B := 0)
    (by simp [h0]) (fun d => by simp [hd1 d]) (fun d1 d2 => by simp [hd2 d1 d2])
  linarith [lift4Energy2_nonneg (FG1_term n i j a) p]

/-- **Lemma A (`FG1_term` integral decay)**:
each pure-Jacobian term `FG1_term n i j a` satisfies
`∫ lift4Energy2 (FG1_term n i j a) ≤ unitBoxVol4 * (1 + 400 * (4 * jyDerivConst ^ 2 + 1) ^ 2) * lambdaCore n`
for all `n ≥ 1`. -/
private lemma integral_lift4Energy2_FG1_term_le {n : ℕ} (hn : 1 ≤ n) (i j a : Fin 3) :
    (∫ p : Vec4, lift4Energy2 (FG1_term n i j a) p) ≤
      unitBoxVol4 * (1 + 400 * (4 * jyDerivConst ^ 2 + 1) ^ 2) * lambdaCore n := by
  let F := FG1_term n i j a
  have hF_cd : ContDiff ℝ 2 F := contDiff_FG1_term n i j a
  have hE_int : Integrable (lift4Energy2 F) volume :=
    integrable_lift4Energy2 hF_cd (FG1_term_supp n i j a)
  have hK_eq : (2 : ℝ) ^ (2 ^ n) * r1Neck n = r2Neck n := (r2Neck_eq_pow_mul_r1Neck n).symm
  have hvanish : ∀ p : Vec4, (2 : ℝ) ^ (2 ^ n) * r1Neck n ≤ rad4 p → lift4Energy2 F p = 0 := by
    intro p hp
    rw [hK_eq] at hp
    exact lift4Energy2_FG1_term_eq_zero_of_r2_le n i j a hp
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hΛ_le_one : lambdaCore n ≤ 1 := by
    unfold lambdaCore; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hr2_eq_Λ : r2Neck n = lambdaCore n := rfl
  have hr2_le_half : r2Neck n ≤ 1 / 2 := by
    unfold r2Neck
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ one_le_two hn
    rw [one_div]
    exact inv_anti₀ zero_lt_two (by simpa using this)
  have hcore : ∀ p : Vec4, rad4 p < r1Neck n → lift4Energy2 F p ≤ 1 := by
    intro p hp
    obtain ⟨hchi_ev, hJ_ev, _⟩ := eventuallyEq_core_ball hn hp
    let c0 : ℝ :=
      (lambdaCore n * if a = i then 1 else 0) * (lambdaCore n * if a = j then 1 else 0) -
        if a = i ∧ a = j then 1 else 0
    have hevF : F =ᶠ[nhds p] fun _ => c0 := by
      filter_upwards [hchi_ev, hJ_ev a i, hJ_ev a j] with z hcz hJi hJj
      dsimp only [F, FG1_term, c0]
      rw [hcz, hJi, hJj, one_mul]
    have hc0_abs : |c0| ≤ 1 := by
      dsimp only [c0]
      by_cases hai : a = i
      · subst hai
        by_cases haj : a = j
        · subst haj
          simp only [↓reduceIte, and_self, mul_one]
          rw [abs_le]
          constructor <;> nlinarith [hΛ_pos, hΛ_le_one]
        · simp [haj]
      · simp [hai]
    have hd1 : ∀ d : Dir4, pderiv4 d F p = 0 := by
      intro d
      rw [pderiv4_eq_fderiv_apply d ((hF_cd.of_le one_le_two).differentiable one_ne_zero p),
          hevF.fderiv_eq]
      simp
    have hd2 : ∀ d1 d2 : Dir4, pderiv4 d2 (pderiv4 d1 F) p = 0 := by
      intro d1 d2
      have hopen : IsOpen {z : Vec4 | radSq4 z < (r1Neck n) ^ 2} :=
        isOpen_lt (contDiff_radSq4 (n := 0)).continuous continuous_const
      have hq_lt : radSq4 p < (r1Neck n) ^ 2 := by
        rw [← sq_rad4]; exact pow_lt_pow_left₀ hp (rad4_nonneg p) two_ne_zero
      have hev1 : pderiv4 d1 F =ᶠ[nhds p] fun _ => 0 := by
        filter_upwards [hopen.mem_nhds hq_lt] with z hz
        have hz_rad : rad4 z < r1Neck n := by
          unfold rad4
          rw [← Real.sqrt_sq (le_of_lt (r1Neck_pos n))]
          exact Real.sqrt_lt_sqrt (radSq4_nonneg z) hz
        obtain ⟨hc_z, hJ_z, _⟩ := eventuallyEq_core_ball hn hz_rad
        have hev_z : F =ᶠ[nhds z] fun _ => c0 := by
          filter_upwards [hc_z, hJ_z a i, hJ_z a j] with w hcw hJwi hJwj
          dsimp only [F, FG1_term, c0]
          rw [hcw, hJwi, hJwj, one_mul]
        rw [pderiv4_eq_fderiv_apply d1 ((hF_cd.of_le one_le_two).differentiable one_ne_zero z),
            hev_z.fderiv_eq]
        simp
      have hd1_diff : DifferentiableAt ℝ (pderiv4 d1 F) p :=
        (contDiff_pderiv4 (n := 1) d1 hF_cd (by norm_num)).differentiable one_ne_zero p
      rw [pderiv4_eq_fderiv_apply d2 hd1_diff, hev1.fderiv_eq]
      simp
    rw [lift4Energy2]
    have hE1 : lift4Energy1 F p = (F p) ^ 2 := by
      rw [lift4Energy1_eq_sum_pderiv4]
      simp [hd1]
    have hEk : ∀ k : Fin 3, lift4Energy1 (pderiv4_x k F) p = 0 := by
      intro k
      rw [lift4Energy1_eq_sum_pderiv4]
      have hxk : pderiv4_x k F p = 0 := hd1 (Sum.inl k)
      have hxk2 : ∀ d2 : Dir4, pderiv4 d2 (pderiv4_x k F) p = 0 := fun d2 => hd2 (Sum.inl k) d2
      simp [hxk, hxk2]
    rw [hE1, Finset.sum_eq_zero fun k _ => hEk k, add_zero, hevF.self_of_nhds, ← sq_abs]
    nlinarith [abs_nonneg c0]
  let cB : ℝ := 4 * jyDerivConst ^ 2 + 1
  let M : ℕ → ℝ := fun k => 25 * (cB * lambdaCore n / ((2 : ℝ) ^ k * r1Neck n) ^ 2) ^ 2
  have hM_nn : ∀ k < 2 ^ n, 0 ≤ M k := fun _ _ => by dsimp only [M]; positivity
  have hshell : ∀ k < 2 ^ n, ∀ p : Vec4,
      (2 : ℝ) ^ k * r1Neck n ≤ rad4 p → rad4 p < (2 : ℝ) ^ (k + 1) * r1Neck n →
        lift4Energy2 F p ≤ M k := by
    intro k hk p hlo hhi
    let Rk := (2 : ℝ) ^ k * r1Neck n
    have hRk_pos : 0 < Rk := mul_pos (pow_pos zero_lt_two k) (r1Neck_pos n)
    have hp_pos : 0 < rad4 p := lt_of_lt_of_le hRk_pos hlo
    have hp_lt_r2 : rad4 p < r2Neck n := by
      have hle_pow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ (2 ^ n) :=
        pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hk)
      calc rad4 p
          < (2 : ℝ) ^ (k + 1) * r1Neck n := hhi
        _ ≤ (2 : ℝ) ^ (2 ^ n) * r1Neck n :=
            mul_le_mul_of_nonneg_right hle_pow (le_of_lt (r1Neck_pos n))
        _ = r2Neck n := hK_eq
    have hp_lt_Λ : rad4 p < lambdaCore n := hp_lt_r2
    have hchi_one : cutoff4 =ᶠ[nhds p] fun _ => (1 : ℝ) := by
      have hq_lt : radSq4 p < (1 : ℝ) := by
        rw [← sq_rad4]
        have hp_lt_half : rad4 p < 1 / 2 := lt_of_lt_of_le hp_lt_r2 hr2_le_half
        nlinarith [rad4_nonneg p]
      have hopen : IsOpen {z : Vec4 | radSq4 z < (1 : ℝ)} :=
        isOpen_lt (contDiff_radSq4 (n := 0)).continuous continuous_const
      filter_upwards [hopen.mem_nhds hq_lt] with z hz
      have hz_lt : radSq4 z < 1 := hz
      unfold cutoff4 cutoffProfile1D
      rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
    let G : Vec4 → ℝ := fun z => J4 n z a i * J4 n z a j - if a = i ∧ a = j then 1 else 0
    have hG_cd : ContDiff ℝ 2 G :=
      ((contDiff_J4 n a i).mul (contDiff_J4 n a j)).sub contDiff_const
    have hev_FG : F =ᶠ[nhds p] G := by
      filter_upwards [hchi_one] with z hz
      dsimp only [F, FG1_term, G]
      rw [hz, one_mul]
    have hF0_eq : F p = G p := hev_FG.self_of_nhds
    have hF1_eq : ∀ d : Dir4, pderiv4 d F p = pderiv4 d G p := by
      intro d
      rw [pderiv4_eq_fderiv_apply d ((hF_cd.of_le one_le_two).differentiable one_ne_zero p),
          pderiv4_eq_fderiv_apply d ((hG_cd.of_le one_le_two).differentiable one_ne_zero p),
          hev_FG.fderiv_eq]
    have hF2_eq : ∀ d1 d2 : Dir4,
        pderiv4 d2 (pderiv4 d1 F) p = pderiv4 d2 (pderiv4 d1 G) p := by
      intro d1 d2
      have hq_lt : radSq4 p < (1 : ℝ) := by
        rw [← sq_rad4]
        have hp_lt_half : rad4 p < 1 / 2 := lt_of_lt_of_le hp_lt_r2 hr2_le_half
        nlinarith [rad4_nonneg p]
      have hopen : IsOpen {z : Vec4 | radSq4 z < (1 : ℝ)} :=
        isOpen_lt (contDiff_radSq4 (n := 0)).continuous continuous_const
      have hev1 : pderiv4 d1 F =ᶠ[nhds p] pderiv4 d1 G := by
        filter_upwards [hopen.mem_nhds hq_lt] with z hz
        have hz_lt : radSq4 z < 1 := hz
        have hev_z : F =ᶠ[nhds z] G := by
          filter_upwards [hopen.mem_nhds hz_lt] with w hw
          have hw_lt : radSq4 w < 1 := hw
          dsimp only [F, FG1_term, G]
          have hc_w : cutoff4 w = 1 := by
            unfold cutoff4 cutoffProfile1D
            rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
          rw [hc_w, one_mul]
        rw [pderiv4_eq_fderiv_apply d1 ((hF_cd.of_le one_le_two).differentiable one_ne_zero z),
            pderiv4_eq_fderiv_apply d1 ((hG_cd.of_le one_le_two).differentiable one_ne_zero z),
            hev_z.fderiv_eq]
      have hdF : DifferentiableAt ℝ (pderiv4 d1 F) p :=
        (contDiff_pderiv4 (n := 1) d1 hF_cd (by norm_num)).differentiable one_ne_zero p
      have hdG : DifferentiableAt ℝ (pderiv4 d1 G) p :=
        (contDiff_pderiv4 (n := 1) d1 hG_cd (by norm_num)).differentiable one_ne_zero p
      rw [pderiv4_eq_fderiv_apply d2 hdF, pderiv4_eq_fderiv_apply d2 hdG, hev1.fderiv_eq]
    obtain ⟨hJi0, hJi1, hJi2⟩ := J4_and_derivs_bounds n a i hp_pos
    obtain ⟨hJj0, hJj1, hJj2⟩ := J4_and_derivs_bounds n a j hp_pos
    have hA_le : neckScale n (radSq4 p) ≤ 1 := (neckScale_bounds n (radSq4 p)).2
    have hjy_nn : 0 ≤ jyDerivConst := le_trans zero_le_one one_le_jyDerivConst
    have hJi0' : |J4 n p a i| ≤ jyDerivConst :=
      le_trans hJi0 (by nlinarith)
    have hJj0' : |J4 n p a j| ≤ jyDerivConst :=
      le_trans hJj0 (by nlinarith)
    let B : ℝ := cB * lambdaCore n / Rk ^ 2
    have hRk_sq_le_ρ : Rk ^ 2 ≤ (rad4 p) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hRk_pos) hlo 2
    have hρ_sq_lt_Λ : (rad4 p) ^ 2 ≤ lambdaCore n := by
      have hp_lt_one : rad4 p ≤ 1 := le_trans (le_of_lt hp_lt_Λ) hΛ_le_one
      nlinarith
    have h1_le_div : 1 ≤ lambdaCore n / Rk ^ 2 := by
      rw [one_le_div (sq_pos_of_pos hRk_pos)]
      linarith
    have hρ_inv_le : lambdaCore n / rad4 p ≤ lambdaCore n / Rk ^ 2 := by
      rw [div_le_div_iff₀ hp_pos (sq_pos_of_pos hRk_pos)]
      have hp_le_one : rad4 p ≤ 1 := le_trans (le_of_lt hp_lt_Λ) hΛ_le_one
      have hRk2_le_ρ : Rk ^ 2 ≤ rad4 p :=
        le_trans hRk_sq_le_ρ (by nlinarith [hp_pos])
      nlinarith [hΛ_pos]
    have hρ2_inv_le : lambdaCore n / (rad4 p) ^ 2 ≤ lambdaCore n / Rk ^ 2 :=
      div_le_div_of_nonneg_left (le_of_lt hΛ_pos) (sq_pos_of_pos hRk_pos) hRk_sq_le_ρ
    have hb0 : |F p| ≤ B := by
      rw [hF0_eq]
      dsimp only [G, B, cB]
      have hdel : |if a = i ∧ a = j then (1 : ℝ) else 0| ≤ 1 := by split_ifs <;> norm_num
      have habs := abs_sub (J4 n p a i * J4 n p a j) (if a = i ∧ a = j then 1 else 0)
      rw [abs_mul] at habs
      have hmul : |J4 n p a i| * |J4 n p a j| ≤ jyDerivConst ^ 2 := by
        rw [sq]; exact mul_le_mul hJi0' hJj0' (abs_nonneg _) hjy_nn
      have hG0 : |J4 n p a i * J4 n p a j - if a = i ∧ a = j then 1 else 0| ≤
          4 * jyDerivConst ^ 2 + 1 := by nlinarith
      calc |J4 n p a i * J4 n p a j - if a = i ∧ a = j then 1 else 0|
          ≤ (4 * jyDerivConst ^ 2 + 1) * 1 := by linarith
        _ ≤ (4 * jyDerivConst ^ 2 + 1) * (lambdaCore n / Rk ^ 2) :=
            mul_le_mul_of_nonneg_left h1_le_div (by positivity)
        _ = (4 * jyDerivConst ^ 2 + 1) * lambdaCore n / Rk ^ 2 := by ring
    have hb1 : ∀ d : Dir4, |pderiv4 d F p| ≤ B := by
      intro d
      rw [hF1_eq d]
      dsimp only [G, B, cB]
      have hdi := ((contDiff_J4 n a i).of_le one_le_two).differentiable one_ne_zero p
      have hdj := ((contDiff_J4 n a j).of_le one_le_two).differentiable one_ne_zero p
      rw [pderiv4_sub d (hdi.fun_mul hdj) (differentiableAt_const _),
          pderiv4_const, sub_zero, pderiv4_mul d hdi hdj]
      have habs := abs_add_le
        (J4 n p a i * pderiv4 d (fun z => J4 n z a j) p)
        (pderiv4 d (fun z => J4 n z a i) p * J4 n p a j)
      rw [abs_mul, abs_mul] at habs
      have ht1 : |J4 n p a i| * |pderiv4 d (fun z => J4 n z a j) p| ≤
          jyDerivConst ^ 2 * (lambdaCore n / rad4 p) := by
        calc |J4 n p a i| * |pderiv4 d (fun z => J4 n z a j) p|
            ≤ jyDerivConst * (jyDerivConst * lambdaCore n / rad4 p) :=
              mul_le_mul hJi0' (hJj1 d) (abs_nonneg _) hjy_nn
          _ = jyDerivConst ^ 2 * (lambdaCore n / rad4 p) := by ring
      have ht2 : |pderiv4 d (fun z => J4 n z a i) p| * |J4 n p a j| ≤
          jyDerivConst ^ 2 * (lambdaCore n / rad4 p) := by
        calc |pderiv4 d (fun z => J4 n z a i) p| * |J4 n p a j|
            ≤ (jyDerivConst * lambdaCore n / rad4 p) * jyDerivConst :=
              mul_le_mul (hJi1 d) hJj0' (abs_nonneg _) (by positivity)
          _ = jyDerivConst ^ 2 * (lambdaCore n / rad4 p) := by ring
      calc |J4 n p a i * pderiv4 d (fun z => J4 n z a j) p +
              pderiv4 d (fun z => J4 n z a i) p * J4 n p a j|
          ≤ 2 * jyDerivConst ^ 2 * (lambdaCore n / rad4 p) := by linarith
        _ ≤ (4 * jyDerivConst ^ 2 + 1) * (lambdaCore n / Rk ^ 2) := by
            nlinarith [sq_nonneg jyDerivConst, div_nonneg (le_of_lt hΛ_pos) (le_of_lt hp_pos)]
        _ = (4 * jyDerivConst ^ 2 + 1) * lambdaCore n / Rk ^ 2 := by ring
    have hb2 : ∀ d1 d2 : Dir4, |pderiv4 d2 (pderiv4 d1 F) p| ≤ B := by
      intro d1 d2
      rw [hF2_eq d1 d2]
      dsimp only [G, B, cB]
      have hfn1 : pderiv4 d1 (fun z => J4 n z a i * J4 n z a j - if a = i ∧ a = j then 1 else 0) =
          pderiv4 d1 (fun z => J4 n z a i * J4 n z a j) := by
        ext z
        have hdi := ((contDiff_J4 n a i).of_le one_le_two).differentiable one_ne_zero z
        have hdj := ((contDiff_J4 n a j).of_le one_le_two).differentiable one_ne_zero z
        rw [pderiv4_sub d1 (hdi.fun_mul hdj) (differentiableAt_const _),
            pderiv4_const, sub_zero]
      rw [hfn1, pderiv4_two_mul d1 d2 (contDiff_J4 n a i) (contDiff_J4 n a j) p]
      have ha1 := abs_add_le
        (J4 n p a i * pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a j)) p +
          pderiv4 d2 (fun z => J4 n z a i) p * pderiv4 d1 (fun z => J4 n z a j) p +
          pderiv4 d1 (fun z => J4 n z a i) p * pderiv4 d2 (fun z => J4 n z a j) p)
        (pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a i)) p * J4 n p a j)
      have ha2 := abs_add_le
        (J4 n p a i * pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a j)) p +
          pderiv4 d2 (fun z => J4 n z a i) p * pderiv4 d1 (fun z => J4 n z a j) p)
        (pderiv4 d1 (fun z => J4 n z a i) p * pderiv4 d2 (fun z => J4 n z a j) p)
      have ha3 := abs_add_le
        (J4 n p a i * pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a j)) p)
        (pderiv4 d2 (fun z => J4 n z a i) p * pderiv4 d1 (fun z => J4 n z a j) p)
      rw [abs_mul] at ha1
      rw [abs_mul] at ha2
      rw [abs_mul, abs_mul] at ha3
      have ht1 : |J4 n p a i| * |pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a j)) p| ≤
          jyDerivConst ^ 2 * (lambdaCore n / (rad4 p) ^ 2) := by
        calc |J4 n p a i| * |pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a j)) p|
            ≤ jyDerivConst * (jyDerivConst * lambdaCore n / (rad4 p) ^ 2) :=
              mul_le_mul hJi0' (hJj2 d1 d2) (abs_nonneg _) hjy_nn
          _ = jyDerivConst ^ 2 * (lambdaCore n / (rad4 p) ^ 2) := by ring
      have ht2 : |pderiv4 d2 (fun z => J4 n z a i) p| * |pderiv4 d1 (fun z => J4 n z a j) p| ≤
          jyDerivConst ^ 2 * (lambdaCore n / (rad4 p) ^ 2) := by
        calc |pderiv4 d2 (fun z => J4 n z a i) p| * |pderiv4 d1 (fun z => J4 n z a j) p|
            ≤ (jyDerivConst * lambdaCore n / rad4 p) * (jyDerivConst * lambdaCore n / rad4 p) :=
              mul_le_mul (hJi1 d2) (hJj1 d1) (abs_nonneg _) (by positivity)
          _ = jyDerivConst ^ 2 * lambdaCore n * (lambdaCore n / (rad4 p) ^ 2) := by ring
          _ ≤ jyDerivConst ^ 2 * 1 * (lambdaCore n / (rad4 p) ^ 2) := by gcongr
          _ = jyDerivConst ^ 2 * (lambdaCore n / (rad4 p) ^ 2) := by ring
      have ht3 : |pderiv4 d1 (fun z => J4 n z a i) p| * |pderiv4 d2 (fun z => J4 n z a j) p| ≤
          jyDerivConst ^ 2 * (lambdaCore n / (rad4 p) ^ 2) := by
        calc |pderiv4 d1 (fun z => J4 n z a i) p| * |pderiv4 d2 (fun z => J4 n z a j) p|
            ≤ (jyDerivConst * lambdaCore n / rad4 p) * (jyDerivConst * lambdaCore n / rad4 p) :=
              mul_le_mul (hJi1 d1) (hJj1 d2) (abs_nonneg _) (by positivity)
          _ = jyDerivConst ^ 2 * lambdaCore n * (lambdaCore n / (rad4 p) ^ 2) := by ring
          _ ≤ jyDerivConst ^ 2 * 1 * (lambdaCore n / (rad4 p) ^ 2) := by gcongr
          _ = jyDerivConst ^ 2 * (lambdaCore n / (rad4 p) ^ 2) := by ring
      have ht4 : |pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a i)) p| * |J4 n p a j| ≤
          jyDerivConst ^ 2 * (lambdaCore n / (rad4 p) ^ 2) := by
        calc |pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a i)) p| * |J4 n p a j|
            ≤ (jyDerivConst * lambdaCore n / (rad4 p) ^ 2) * jyDerivConst :=
              mul_le_mul (hJi2 d1 d2) hJj0' (abs_nonneg _) (by positivity)
          _ = jyDerivConst ^ 2 * (lambdaCore n / (rad4 p) ^ 2) := by ring
      calc |J4 n p a i * pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a j)) p +
              pderiv4 d2 (fun z => J4 n z a i) p * pderiv4 d1 (fun z => J4 n z a j) p +
              pderiv4 d1 (fun z => J4 n z a i) p * pderiv4 d2 (fun z => J4 n z a j) p +
              pderiv4 d2 (pderiv4 d1 (fun z => J4 n z a i)) p * J4 n p a j|
          ≤ 4 * jyDerivConst ^ 2 * (lambdaCore n / (rad4 p) ^ 2) := by linarith
        _ ≤ (4 * jyDerivConst ^ 2 + 1) * (lambdaCore n / Rk ^ 2) := by
            nlinarith [sq_nonneg jyDerivConst, div_nonneg (le_of_lt hΛ_pos) (sq_nonneg (rad4 p))]
        _ = (4 * jyDerivConst ^ 2 + 1) * lambdaCore n / Rk ^ 2 := by ring
    exact lift4Energy2_le_of_uniform hb0 hb1 hb2
  have hdyad := integral_le_dyadic_rad4_shells hE_int (r1Neck_pos n) (2 ^ n)
    hvanish zero_le_one hcore hM_nn hshell
  have hr1_le_Λ : (r1Neck n) ^ 4 ≤ lambdaCore n := by
    have hr1_le_r2 : r1Neck n ≤ lambdaCore n := by
      rw [← hr2_eq_Λ, r2Neck_eq_pow_mul_r1Neck]
      have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 ^ n) := one_le_pow₀ (by norm_num)
      nlinarith [r1Neck_pos n]
    calc (r1Neck n) ^ 4
        ≤ (lambdaCore n) ^ 4 := pow_le_pow_left₀ (le_of_lt (r1Neck_pos n)) hr1_le_r2 4
      _ ≤ lambdaCore n := pow_le_of_le_one (le_of_lt hΛ_pos) hΛ_le_one (by norm_num)
  have hsum_eq : (∑ k ∈ Finset.range (2 ^ n), 16 * M k * ((2 : ℝ) ^ k * r1Neck n) ^ 4) =
      400 * cB ^ 2 * lambdaCore n := by
    have hterm : ∀ k ∈ Finset.range (2 ^ n),
        16 * M k * ((2 : ℝ) ^ k * r1Neck n) ^ 4 =
          400 * cB ^ 2 * (lambdaCore n) ^ 2 := by
      intro k _
      dsimp only [M]
      have hr1_ne : r1Neck n ≠ 0 := ne_of_gt (r1Neck_pos n)
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hr1_ne, h2k_ne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    unfold lambdaCore
    have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h2ne]
  calc (∫ p : Vec4, lift4Energy2 F p)
      ≤ unitBoxVol4 * (1 * (r1Neck n) ^ 4 + 400 * cB ^ 2 * lambdaCore n) := by
          rw [← hsum_eq]; exact hdyad
    _ ≤ unitBoxVol4 * (lambdaCore n + 400 * cB ^ 2 * lambdaCore n) :=
          mul_le_mul_of_nonneg_left (by linarith) unitBoxVol4_nonneg
    _ = unitBoxVol4 * (1 + 400 * (4 * jyDerivConst ^ 2 + 1) ^ 2) * lambdaCore n := by
          dsimp only [cB]; ring

/-! ### 5. Perturbation integral bounds (`FG2_term` and `FK_term`) -/

private lemma contDiff_smul_vec4 (k : ℕ∞ω) (μ : ℝ) :
    ContDiff ℝ k (fun z : Vec4 => μ • z) :=
  ((contDiff_const : ContDiff ℝ k (fun _ : Vec4 => μ))).smul (contDiff_id : ContDiff ℝ k _)

private lemma one_le_sqrt_one_add {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ Real.sqrt (1 + r) := by
  rw [Real.le_sqrt zero_le_one (by linarith)]
  linarith

private lemma one_le_sqrt_sqrt_one_add {r : ℝ} (hr : 0 ≤ r) :
    1 ≤ Real.sqrt (Real.sqrt (1 + r)) := by
  rw [Real.le_sqrt zero_le_one (Real.sqrt_nonneg _), one_pow]
  exact one_le_sqrt_one_add hr

private lemma rad4_smul {μ : ℝ} (hμ : 0 ≤ μ) (p : Vec4) :
    rad4 (μ • p) = μ * rad4 p := by
  have hsq : radSq4 (μ • p) = μ ^ 2 * radSq4 p := by
    unfold radSq4
    simp only [Prod.smul_fst, Prod.smul_snd, norm_smul, Real.norm_eq_abs, smul_eq_mul,
      mul_pow, sq_abs]
    ring
  unfold rad4
  rw [hsq, Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ]

private lemma pderiv4_comp_smul {g : Vec4 → ℝ} (hg : ContDiff ℝ 1 g) (μ : ℝ)
    (d : Dir4) (p : Vec4) :
    pderiv4 d (fun z => g (μ • z)) p = μ * pderiv4 d g (μ • p) := by
  have hΥ : DifferentiableAt ℝ (fun z : Vec4 => μ • z) p :=
    (contDiff_smul_vec4 1 μ).differentiable one_ne_zero p
  rw [pderiv4_comp_vec4 d (hg.differentiable one_ne_zero (μ • p)) hΥ]
  have hce : ∀ e : Dir4,
      pderiv4 d (fun z : Vec4 => coord4 e (μ • z)) p = μ * if d = e then 1 else 0 := by
    intro e
    have hfn : (fun z : Vec4 => coord4 e (μ • z)) = fun z => μ * coord4 e z := by
      cases e <;> ext z <;> simp [coord4, PiLp.smul_apply]
    rw [hfn, pderiv4_const_mul d μ
      ((contDiff_coord4 (n := 1) e).differentiable one_ne_zero p), pderiv4_coord4]
  simp_rw [hce]
  simp [mul_comm]

private lemma pderiv4_two_comp_smul {g : Vec4 → ℝ} (hg : ContDiff ℝ 2 g) (μ : ℝ)
    (d1 d2 : Dir4) (p : Vec4) :
    pderiv4 d2 (pderiv4 d1 (fun z => g (μ • z))) p =
      μ ^ 2 * pderiv4 d2 (pderiv4 d1 g) (μ • p) := by
  have h1 : pderiv4 d1 (fun z => g (μ • z)) = fun z => μ * pderiv4 d1 g (μ • z) :=
    funext (pderiv4_comp_smul (hg.of_le one_le_two) μ d1)
  have hdg : ContDiff ℝ 1 (pderiv4 d1 g) := contDiff_pderiv4 d1 hg (by norm_num)
  have hd_comp : DifferentiableAt ℝ (fun z => pderiv4 d1 g (μ • z)) p :=
    (hdg.comp (contDiff_smul_vec4 1 μ)).differentiable one_ne_zero p
  rw [h1, pderiv4_const_mul d2 μ hd_comp, pderiv4_comp_smul hdg μ d2 p]
  ring

private lemma abs_pderiv4_comp_Y4_le (n : ℕ) {g : Vec4 → ℝ} (hg : ContDiff ℝ 1 g)
    {p : Vec4} (hp : 0 < rad4 p) {Mg : ℝ} (hMg_nn : 0 ≤ Mg)
    (hMg : ∀ e : Dir4, |pderiv4 e g (Y4 n p)| ≤ Mg) (d : Dir4) :
    |pderiv4 d (fun z => g (Y4 n z)) p| ≤
      4 * jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) * Mg := by
  have hY_diff : DifferentiableAt ℝ (Y4 n) p :=
    ((contDiff_Y4 n).of_le one_le_two).differentiable one_ne_zero p
  rw [pderiv4_comp_vec4 d (hg.differentiable one_ne_zero (Y4 n p)) hY_diff]
  have hcard_nat : (Finset.univ : Finset Dir4).card = 4 := by decide
  have hcard : ((Finset.univ : Finset Dir4).card : ℝ) = 4 := by exact_mod_cast hcard_nat
  calc |∑ e : Dir4, pderiv4 e g (Y4 n p) * pderiv4 d (fun z => coord4 e (Y4 n z)) p|
      ≤ ∑ e : Dir4, |pderiv4 e g (Y4 n p) * pderiv4 d (fun z => coord4 e (Y4 n z)) p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Dir4, Mg * (jyDerivConst * lamNeck n * neckScale n (radSq4 p)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hMg e) ((Y4_derivs_bounds n e hp).1 d) (abs_nonneg _) hMg_nn
    _ = 4 * jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) * Mg := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring

private lemma abs_pderiv4_two_comp_Y4_le (n : ℕ) {g : Vec4 → ℝ} (hg : ContDiff ℝ 2 g)
    {p : Vec4} (hp : 0 < rad4 p) {Mg1 Mg2 : ℝ} (hMg1_nn : 0 ≤ Mg1) (hMg2_nn : 0 ≤ Mg2)
    (hMg1 : ∀ e : Dir4, |pderiv4 e g (Y4 n p)| ≤ Mg1)
    (hMg2 : ∀ e f : Dir4, |pderiv4 f (pderiv4 e g) (Y4 n p)| ≤ Mg2)
    (d1 d2 : Dir4) :
    |pderiv4 d2 (pderiv4 d1 (fun z => g (Y4 n z))) p| ≤
      16 * jyDerivConst ^ 2 * (lamNeck n * neckScale n (radSq4 p)) ^ 2 * Mg2 +
        4 * jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) * Mg1 / rad4 p := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le one_le_two
  have hY1 : ContDiff ℝ 1 (Y4 n) := (contDiff_Y4 n).of_le one_le_two
  have hfn1 : pderiv4 d1 (fun z => g (Y4 n z)) =
      fun z => ∑ e : Dir4, pderiv4 e g (Y4 n z) * pderiv4 d1 (fun w => coord4 e (Y4 n w)) z :=
    funext fun z => pderiv4_comp_vec4 d1
      (hg1.differentiable one_ne_zero (Y4 n z)) (hY1.differentiable one_ne_zero z)
  have hdeg : ∀ e : Dir4, ContDiff ℝ 1 (pderiv4 e g) :=
    fun e => contDiff_pderiv4 e hg (by norm_num)
  have hu_diff : ∀ e : Dir4, DifferentiableAt ℝ (fun z => pderiv4 e g (Y4 n z)) p :=
    fun e => ((hdeg e).comp hY1).differentiable one_ne_zero p
  have hv_diff : ∀ e : Dir4,
      DifferentiableAt ℝ (pderiv4 d1 (fun w => coord4 e (Y4 n w))) p :=
    fun e => (contDiff_pderiv4 (n := 1) d1 (contDiff_coord4_Y4 n e) (by norm_num)).differentiable
      one_ne_zero p
  rw [hfn1, pderiv4_finset_sum d2 Finset.univ (fun e _ => (hu_diff e).fun_mul (hv_diff e))]
  have hL_pos : 0 < lamNeck n := lamNeck_pos n
  have hA_pos : 0 < neckScale n (radSq4 p) :=
    lt_of_lt_of_le (lambdaCore_pos n) (neckScale_bounds n (radSq4 p)).1
  have hjy_pos : 0 < jyDerivConst := lt_of_lt_of_le zero_lt_one one_le_jyDerivConst
  have hcard_nat : (Finset.univ : Finset Dir4).card = 4 := by decide
  have hcard : ((Finset.univ : Finset Dir4).card : ℝ) = 4 := by exact_mod_cast hcard_nat
  calc |∑ e : Dir4, pderiv4 d2
          (fun z => pderiv4 e g (Y4 n z) * pderiv4 d1 (fun w => coord4 e (Y4 n w)) z) p|
      ≤ ∑ e : Dir4, |pderiv4 d2
          (fun z => pderiv4 e g (Y4 n z) * pderiv4 d1 (fun w => coord4 e (Y4 n w)) z) p| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e : Dir4,
          (4 * jyDerivConst ^ 2 * (lamNeck n * neckScale n (radSq4 p)) ^ 2 * Mg2 +
            jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) * Mg1 / rad4 p) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [pderiv4_mul d2 (hu_diff e) (hv_diff e)]
        have habs := abs_add_le
          (pderiv4 e g (Y4 n p) * pderiv4 d2 (pderiv4 d1 (fun w => coord4 e (Y4 n w))) p)
          (pderiv4 d2 (fun z => pderiv4 e g (Y4 n z)) p *
            pderiv4 d1 (fun w => coord4 e (Y4 n w)) p)
        rw [abs_mul, abs_mul] at habs
        obtain ⟨hY_d1, hY_d2⟩ := Y4_derivs_bounds n e hp
        have ht1 : |pderiv4 e g (Y4 n p)| *
            |pderiv4 d2 (pderiv4 d1 (fun w => coord4 e (Y4 n w))) p| ≤
            jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) * Mg1 / rad4 p := by
          calc |pderiv4 e g (Y4 n p)| *
                |pderiv4 d2 (pderiv4 d1 (fun w => coord4 e (Y4 n w))) p|
              ≤ Mg1 * (jyDerivConst * lamNeck n * neckScale n (radSq4 p) / rad4 p) :=
                mul_le_mul (hMg1 e) (hY_d2 d1 d2) (abs_nonneg _) hMg1_nn
            _ = jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) * Mg1 / rad4 p := by ring
        have hd_comp := abs_pderiv4_comp_Y4_le n (hdeg e) hp hMg2_nn (hMg2 e) d2
        have ht2 : |pderiv4 d2 (fun z => pderiv4 e g (Y4 n z)) p| *
            |pderiv4 d1 (fun w => coord4 e (Y4 n w)) p| ≤
            4 * jyDerivConst ^ 2 * (lamNeck n * neckScale n (radSq4 p)) ^ 2 * Mg2 := by
          calc |pderiv4 d2 (fun z => pderiv4 e g (Y4 n z)) p| *
                |pderiv4 d1 (fun w => coord4 e (Y4 n w)) p|
              ≤ (4 * jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) * Mg2) *
                  (jyDerivConst * lamNeck n * neckScale n (radSq4 p)) :=
                mul_le_mul hd_comp (hY_d1 d1) (abs_nonneg _) (by positivity)
            _ = 4 * jyDerivConst ^ 2 * (lamNeck n * neckScale n (radSq4 p)) ^ 2 * Mg2 := by ring
        linarith
    _ = 16 * jyDerivConst ^ 2 * (lamNeck n * neckScale n (radSq4 p)) ^ 2 * Mg2 +
          4 * jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) * Mg1 / rad4 p := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard]
        ring

private lemma rad4_Y4_decay_factors (n : ℕ) {p : Vec4} (hp : r1Neck n ≤ rad4 p) :
    (lambdaCore n)⁻¹ ≤ Real.sqrt (1 + rad4 (Y4 n p)) ∧
      (lambdaCore n)⁻¹ ≤ Real.sqrt (Real.sqrt (1 + rad4 (Y4 n p))) ∧
      lamNeck n * neckScale n (radSq4 p) * rad4 p ≤ 1 + rad4 (Y4 n p) := by
  have hY : rad4 (Y4 n p) = lamNeck n * neckScale n (radSq4 p) * rad4 p := rad4_Y4_eq n p
  have hA := (neckScale_bounds n (radSq4 p)).1
  have hlow : (2 : ℝ) ^ (4 * n) ≤ 1 + rad4 (Y4 n p) := by
    have h1 : (2 : ℝ) ^ (4 * n) ≤ rad4 (Y4 n p) := by
      rw [hY, ← muNeck_mul_r1Neck n, ← lamNeck_mul_lambdaCore n]
      have hLA : lamNeck n * lambdaCore n ≤ lamNeck n * neckScale n (radSq4 p) :=
        mul_le_mul_of_nonneg_left hA (le_of_lt (lamNeck_pos n))
      exact mul_le_mul hLA hp (le_of_lt (r1Neck_pos n))
        (mul_nonneg (le_of_lt (lamNeck_pos n))
          (le_trans (le_of_lt (lambdaCore_pos n)) hA))
    linarith
  have hsqrt1 : (2 : ℝ) ^ (2 * n) ≤ Real.sqrt (1 + rad4 (Y4 n p)) := by
    have hpow : ((2 : ℝ) ^ (2 * n)) ^ 2 = (2 : ℝ) ^ (4 * n) := by
      rw [← pow_mul]; congr 1; omega
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * n)), hpow]
    exact Real.sqrt_le_sqrt hlow
  have hsqrt2 : (2 : ℝ) ^ n ≤ Real.sqrt (Real.sqrt (1 + rad4 (Y4 n p))) := by
    have hpow : ((2 : ℝ) ^ n) ^ 2 = (2 : ℝ) ^ (2 * n) := by
      rw [← pow_mul]; congr 1; omega
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n), hpow]
    exact Real.sqrt_le_sqrt hsqrt1
  have hpow_le : (2 : ℝ) ^ n ≤ (2 : ℝ) ^ (2 * n) :=
    pow_le_pow_right₀ one_le_two (by omega)
  have hinv : (lambdaCore n)⁻¹ = (2 : ℝ) ^ n := by
    unfold lambdaCore; exact inv_inv _
  refine ⟨?_, ?_, ?_⟩
  · rw [hinv]; exact le_trans hpow_le hsqrt1
  · rw [hinv]; exact hsqrt2
  · linarith

private def K_tot (n : ℕ) : ℕ :=
  5 * n + 2 + 2 ^ n

private lemma two_pow_K_tot_mul_r0Neck (n : ℕ) :
    (2 : ℝ) ^ (K_tot n) * r0Neck n = 4 := by
  unfold K_tot r0Neck
  have heq : 5 * n + 2 + 2 ^ n = 2 + (5 * n + 2 ^ n) := by omega
  rw [heq, pow_add, mul_assoc, mul_inv_cancel₀ (by positivity)]
  norm_num

private lemma K_tot_mul_lambdaCore_sq_le (n : ℕ) :
    (K_tot n : ℝ) * (lambdaCore n) ^ 2 ≤ 8 * lambdaCore n := by
  have h1 : n < 2 ^ n := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hnat : K_tot n ≤ 8 * 2 ^ n := by unfold K_tot; omega
  have hcast : (K_tot n : ℝ) ≤ 8 * (2 : ℝ) ^ n := by exact_mod_cast hnat
  calc (K_tot n : ℝ) * (lambdaCore n) ^ 2
      ≤ (8 * (2 : ℝ) ^ n) * (lambdaCore n) ^ 2 :=
        mul_le_mul_of_nonneg_right hcast (sq_nonneg _)
    _ = 8 * lambdaCore n := by
        unfold lambdaCore
        have hne : (2 : ℝ) ^ n ≠ 0 := by positivity
        field_simp [hne]

/-- Elementary metric perturbation 4D lift component
`FG2_term S n i j a b (p) = χ₄(p) (J4_n(p)_{ai} (G4(Y4_n p)_{ab} - δ_{ab}) J4_n(p)_{bj})`. -/
private def FG2_term (S : SeedDecay4) (n : ℕ) (i j a b : Fin 3) (p : Vec4) : ℝ :=
  cutoff4 p *
    ((J4 n p a i * (S.G4 (Y4 n p) a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b)) * J4 n p b j)

private lemma contDiff_FG2_term (S : SeedDecay4) (n : ℕ) (i j a b : Fin 3) :
    ContDiff ℝ 2 (FG2_term S n i j a b) := by
  unfold FG2_term
  have hH : ContDiff ℝ 2 (fun p : Vec4 =>
      S.G4 (Y4 n p) a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b) :=
    ((S.G4_smooth a b).sub contDiff_const).comp (contDiff_Y4 n)
  exact (contDiff_cutoff4 (n := 2)).mul
    (((contDiff_J4 n a i).mul hH).mul (contDiff_J4 n b j))

private lemma FG2_term_supp (S : SeedDecay4) (n : ℕ) (i j a b : Fin 3) :
    ∀ p : Vec4, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| →
      FG2_term S n i j a b p = 0 := by
  intro p hp
  unfold FG2_term
  rw [cutoff4_eq_zero_outside hp, zero_mul]

private lemma FG2_term_core_derivs (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j a b : Fin 3) {p : Vec4} (hp : rad4 p < r1Neck n) :
    |FG2_term S n i j a b p| ≤
        (lambdaCore n) ^ 2 *
          |S.G4 (muNeck n • p) a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b| ∧
      (∀ d : Dir4, |pderiv4 d (FG2_term S n i j a b) p| ≤
        (lambdaCore n) ^ 2 * muNeck n *
          |pderiv4 d (fun Y => S.G4 Y a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b)
            (muNeck n • p)|) ∧
      (∀ d1 d2 : Dir4, |pderiv4 d2 (pderiv4 d1 (FG2_term S n i j a b)) p| ≤
        (lambdaCore n) ^ 2 * (muNeck n) ^ 2 *
          |pderiv4 d2 (pderiv4 d1
            (fun Y => S.G4 Y a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b))
            (muNeck n • p)|) := by
  let F := FG2_term S n i j a b
  let H : Vec4 → ℝ := fun Y => S.G4 Y a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
  have hH_cd : ContDiff ℝ 2 H := (S.G4_smooth a b).sub contDiff_const
  have hF_cd : ContDiff ℝ 2 F := contDiff_FG2_term S n i j a b
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  let cG : ℝ :=
    (lambdaCore n * if a = i then 1 else 0) * (lambdaCore n * if b = j then 1 else 0)
  have hcG_le : |cG| ≤ (lambdaCore n) ^ 2 := by
    dsimp only [cG]
    by_cases hai : a = i <;> by_cases hbj : b = j
    · simp only [hai, hbj, ↓reduceIte, mul_one, abs_mul, abs_of_pos hΛ_pos, sq, le_refl]
    · simp only [hai, hbj, ↓reduceIte, mul_zero, abs_zero]; exact sq_nonneg _
    · simp only [hai, hbj, ↓reduceIte, mul_zero, zero_mul, abs_zero]; exact sq_nonneg _
    · simp only [hai, hbj, ↓reduceIte, mul_zero, abs_zero]; exact sq_nonneg _
  let Fc : Vec4 → ℝ := fun z => cG * H (muNeck n • z)
  have hFc_cd : ContDiff ℝ 2 Fc :=
    contDiff_const.mul (hH_cd.comp (contDiff_smul_vec4 2 (muNeck n)))
  have hopen : IsOpen {z : Vec4 | radSq4 z < (r1Neck n) ^ 2} :=
    isOpen_lt (contDiff_radSq4 (n := 0)).continuous continuous_const
  have hq_lt : radSq4 p < (r1Neck n) ^ 2 := by
    rw [← sq_rad4]; exact pow_lt_pow_left₀ hp (rad4_nonneg p) two_ne_zero
  have hev_all : ∀ z ∈ {w : Vec4 | radSq4 w < (r1Neck n) ^ 2}, F z = Fc z := by
    intro z hz
    have hz_rad : rad4 z < r1Neck n := by
      unfold rad4
      rw [← Real.sqrt_sq (le_of_lt (r1Neck_pos n))]
      exact Real.sqrt_lt_sqrt (radSq4_nonneg z) hz
    obtain ⟨hcz, hJz, hYz⟩ := eventuallyEq_core_ball hn hz_rad
    have hcz0 : cutoff4 z = 1 := hcz.self_of_nhds
    have hJzi : J4 n z a i = lambdaCore n * (if a = i then 1 else 0) := (hJz a i).self_of_nhds
    have hJzj : J4 n z b j = lambdaCore n * (if b = j then 1 else 0) := (hJz b j).self_of_nhds
    have hYz0 : Y4 n z = muNeck n • z := hYz.self_of_nhds
    dsimp only [F, FG2_term, Fc, cG, H]
    rw [hcz0, hJzi, hJzj, hYz0]
    ring
  have hev0 : F =ᶠ[nhds p] Fc := by
    filter_upwards [hopen.mem_nhds hq_lt] with z hz
    exact hev_all z hz
  have hev1 : ∀ d1 : Dir4, pderiv4 d1 F =ᶠ[nhds p] pderiv4 d1 Fc := by
    intro d1
    filter_upwards [hopen.mem_nhds hq_lt] with z hz
    have hev_z : F =ᶠ[nhds z] Fc := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact hev_all w hw
    rw [pderiv4_eq_fderiv_apply d1 ((hF_cd.of_le one_le_two).differentiable one_ne_zero z),
        pderiv4_eq_fderiv_apply d1 ((hFc_cd.of_le one_le_two).differentiable one_ne_zero z),
        hev_z.fderiv_eq]
  refine ⟨?_, fun d => ?_, fun d1 d2 => ?_⟩
  · change |F p| ≤ (lambdaCore n) ^ 2 * |H (muNeck n • p)|
    rw [hev0.self_of_nhds]
    dsimp only [Fc]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hcG_le (abs_nonneg _)
  · change |pderiv4 d F p| ≤ (lambdaCore n) ^ 2 * muNeck n * |pderiv4 d H (muNeck n • p)|
    have hEq : pderiv4 d F p = pderiv4 d Fc p := (hev1 d).self_of_nhds
    have hH_smul : DifferentiableAt ℝ (fun z => H (muNeck n • z)) p :=
      ((hH_cd.of_le one_le_two).comp (contDiff_smul_vec4 1 (muNeck n))).differentiable
        one_ne_zero p
    rw [hEq]
    dsimp only [Fc]
    rw [pderiv4_const_mul d cG hH_smul,
        pderiv4_comp_smul (hH_cd.of_le one_le_two) (muNeck n) d p,
        abs_mul cG, abs_mul (muNeck n), abs_of_pos (muNeck_pos n)]
    have hmu_pos : 0 < muNeck n := muNeck_pos n
    calc |cG| * (muNeck n * |pderiv4 d H (muNeck n • p)|)
        ≤ (lambdaCore n) ^ 2 * (muNeck n * |pderiv4 d H (muNeck n • p)|) :=
          mul_le_mul_of_nonneg_right hcG_le (by positivity)
      _ = (lambdaCore n) ^ 2 * muNeck n * |pderiv4 d H (muNeck n • p)| := by ring
  · change |pderiv4 d2 (pderiv4 d1 F) p| ≤
        (lambdaCore n) ^ 2 * (muNeck n) ^ 2 * |pderiv4 d2 (pderiv4 d1 H) (muNeck n • p)|
    have hdF : DifferentiableAt ℝ (pderiv4 d1 F) p :=
      (contDiff_pderiv4 (n := 1) d1 hF_cd (by norm_num)).differentiable one_ne_zero p
    have hdFc : DifferentiableAt ℝ (pderiv4 d1 Fc) p :=
      (contDiff_pderiv4 (n := 1) d1 hFc_cd (by norm_num)).differentiable one_ne_zero p
    rw [pderiv4_eq_fderiv_apply d2 hdF, (hev1 d1).fderiv_eq, ← pderiv4_eq_fderiv_apply d2 hdFc]
    have hfn1 : pderiv4 d1 Fc = fun z => cG * pderiv4 d1 (fun w => H (muNeck n • w)) z := by
      ext z
      exact pderiv4_const_mul d1 cG
        (((hH_cd.of_le one_le_two).comp (contDiff_smul_vec4 1 (muNeck n))).differentiable
          one_ne_zero z)
    have hd1_smul : DifferentiableAt ℝ (pderiv4 d1 (fun w => H (muNeck n • w))) p :=
      (contDiff_pderiv4 (n := 1) d1
        (hH_cd.comp (contDiff_smul_vec4 2 (muNeck n))) (by norm_num)).differentiable one_ne_zero p
    have hmu_pos : 0 < muNeck n := muNeck_pos n
    rw [hfn1, pderiv4_const_mul d2 cG hd1_smul,
        pderiv4_two_comp_smul hH_cd (muNeck n) d1 d2 p,
        abs_mul cG, abs_mul ((muNeck n) ^ 2), abs_of_pos (sq_pos_of_pos hmu_pos)]
    calc |cG| * ((muNeck n) ^ 2 * |pderiv4 d2 (pderiv4 d1 H) (muNeck n • p)|)
        ≤ (lambdaCore n) ^ 2 * ((muNeck n) ^ 2 * |pderiv4 d2 (pderiv4 d1 H) (muNeck n • p)|) :=
          mul_le_mul_of_nonneg_right hcG_le (by positivity)
      _ = (lambdaCore n) ^ 2 * (muNeck n) ^ 2 *
            |pderiv4 d2 (pderiv4 d1 H) (muNeck n • p)| := by ring

private lemma FG2_term_core0_bound (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j a b : Fin 3) {p : Vec4} (hp : rad4 p < r0Neck n) :
    lift4Energy2 (FG2_term S n i j a b) p ≤
      25 * (S.C * (lambdaCore n) ^ 2 * (muNeck n) ^ 2) ^ 2 := by
  have hp_r1 : rad4 p < r1Neck n := by
    rw [r1Neck_eq_pow_mul_r0Neck]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * n) := one_le_pow₀ (by norm_num)
    nlinarith [r0Neck_pos n]
  obtain ⟨hb0, hb1, hb2⟩ := FG2_term_core_derivs S hn i j a b hp_r1
  let H : Vec4 → ℝ := fun Y => S.G4 Y a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
  let Y := muNeck n • p
  have h1_rad : 1 ≤ 1 + rad4 Y := by linarith [rad4_nonneg Y]
  have h1_sqrt : 1 ≤ Real.sqrt (1 + rad4 Y) := one_le_sqrt_one_add (rad4_nonneg Y)
  have hH0 : |H Y| ≤ S.C := by
    have h := S.G4_decay0 a b Y
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) h1_sqrt) h
  have hH1 : ∀ d : Dir4, |pderiv4 d H Y| ≤ S.C := fun d => by
    have h := S.G4_decay1 a b d Y
    have hprod : 1 ≤ Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) :=
      one_le_mul_of_one_le_of_one_le h1_sqrt h1_rad
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hprod) h
  have hH2 : ∀ d1 d2 : Dir4, |pderiv4 d2 (pderiv4 d1 H) Y| ≤ S.C := fun d1 d2 => by
    have h := S.G4_decay2 a b d1 d2 Y
    have hprod : 1 ≤ Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) ^ 2 :=
      one_le_mul_of_one_le_of_one_le h1_sqrt (one_le_pow₀ h1_rad)
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hprod) h
  have hmu_ge1 : 1 ≤ muNeck n := by unfold muNeck; exact one_le_pow₀ (by norm_num)
  have hmu_le_sq : muNeck n ≤ (muNeck n) ^ 2 := by nlinarith
  have h1_le_mu2 : (1 : ℝ) ≤ (muNeck n) ^ 2 := one_le_pow₀ hmu_ge1
  have h0' : |FG2_term S n i j a b p| ≤ S.C * (lambdaCore n) ^ 2 * (muNeck n) ^ 2 := by
    calc |FG2_term S n i j a b p|
        ≤ (lambdaCore n) ^ 2 * S.C := le_trans hb0 (mul_le_mul_of_nonneg_left hH0 (sq_nonneg _))
      _ = (S.C * (lambdaCore n) ^ 2) * 1 := by ring
      _ ≤ (S.C * (lambdaCore n) ^ 2) * (muNeck n) ^ 2 :=
          mul_le_mul_of_nonneg_left h1_le_mu2 (mul_nonneg (by linarith [S.C_ge_one]) (sq_nonneg _))
  have h1' : ∀ d : Dir4,
      |pderiv4 d (FG2_term S n i j a b) p| ≤ S.C * (lambdaCore n) ^ 2 * (muNeck n) ^ 2 := fun d => by
    calc |pderiv4 d (FG2_term S n i j a b) p|
        ≤ (lambdaCore n) ^ 2 * muNeck n * S.C :=
          le_trans (hb1 d) (mul_le_mul_of_nonneg_left (hH1 d) (by positivity))
      _ = (S.C * (lambdaCore n) ^ 2) * muNeck n := by ring
      _ ≤ (S.C * (lambdaCore n) ^ 2) * (muNeck n) ^ 2 :=
          mul_le_mul_of_nonneg_left hmu_le_sq (mul_nonneg (by linarith [S.C_ge_one]) (sq_nonneg _))
  have h2' : ∀ d1 d2 : Dir4,
      |pderiv4 d2 (pderiv4 d1 (FG2_term S n i j a b)) p| ≤
        S.C * (lambdaCore n) ^ 2 * (muNeck n) ^ 2 := fun d1 d2 => by
    calc |pderiv4 d2 (pderiv4 d1 (FG2_term S n i j a b)) p|
        ≤ (lambdaCore n) ^ 2 * (muNeck n) ^ 2 * S.C :=
          le_trans (hb2 d1 d2) (mul_le_mul_of_nonneg_left (hH2 d1 d2) (by positivity))
      _ = S.C * (lambdaCore n) ^ 2 * (muNeck n) ^ 2 := by ring
  exact lift4Energy2_le_of_uniform h0' h1' h2'

private lemma FG2_term_coreII_shell_bound (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j a b : Fin 3) {k : ℕ} (hk4 : k < 4 * n) {p : Vec4}
    (hlo : (2 : ℝ) ^ k * r0Neck n ≤ rad4 p)
    (hhi : rad4 p < (2 : ℝ) ^ (k + 1) * r0Neck n) :
    lift4Energy2 (FG2_term S n i j a b) p ≤
      25 * (S.C * lambdaCore n) ^ 2 / ((2 : ℝ) ^ k * r0Neck n) ^ 4 := by
  let Rk := (2 : ℝ) ^ k * r0Neck n
  have hRk_pos : 0 < Rk := mul_pos (pow_pos zero_lt_two k) (r0Neck_pos n)
  have hRk1_le_r1 : (2 : ℝ) ^ (k + 1) * r0Neck n ≤ r1Neck n := by
    rw [r1Neck_eq_pow_mul_r0Neck]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hk4)) (le_of_lt (r0Neck_pos n))
  have hp_r1 : rad4 p < r1Neck n := lt_of_lt_of_le hhi hRk1_le_r1
  have hRk_le_one : Rk ≤ 1 := by
    have hr1_le : r1Neck n ≤ 1 := by
      unfold r1Neck; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hRk_le_r1 : Rk ≤ r1Neck n := by
      calc Rk ≤ (2 : ℝ) ^ (k + 1) * r0Neck n := by
            dsimp only [Rk]; rw [pow_succ]; nlinarith [hRk_pos]
        _ ≤ r1Neck n := hRk1_le_r1
    linarith
  obtain ⟨hb0, hb1, hb2⟩ := FG2_term_core_derivs S hn i j a b hp_r1
  let H : Vec4 → ℝ := fun Y => S.G4 Y a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
  let Y := muNeck n • p
  have hradY : muNeck n * Rk ≤ 1 + rad4 Y := by
    have hYeq : rad4 Y = muNeck n * rad4 p := rad4_smul (le_of_lt (muNeck_pos n)) p
    have hmul : muNeck n * Rk ≤ muNeck n * rad4 p :=
      mul_le_mul_of_nonneg_left hlo (le_of_lt (muNeck_pos n))
    linarith
  have h1_sqrt : 1 ≤ Real.sqrt (1 + rad4 Y) := one_le_sqrt_one_add (rad4_nonneg Y)
  have hmuRk_pos : 0 < muNeck n * Rk := mul_pos (muNeck_pos n) hRk_pos
  have hH0 : |H Y| ≤ S.C :=
    le_trans (le_mul_of_one_le_left (abs_nonneg _) h1_sqrt) (S.G4_decay0 a b Y)
  have hH1 : ∀ d : Dir4, |pderiv4 d H Y| ≤ S.C / (muNeck n * Rk) := fun d => by
    rw [le_div_iff₀ hmuRk_pos]
    have h1 : muNeck n * Rk ≤ Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) := by
      calc muNeck n * Rk = 1 * (muNeck n * Rk) := (one_mul _).symm
        _ ≤ Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) :=
            mul_le_mul h1_sqrt hradY (le_of_lt hmuRk_pos) (by positivity)
    calc |pderiv4 d H Y| * (muNeck n * Rk)
        ≤ |pderiv4 d H Y| * (Real.sqrt (1 + rad4 Y) * (1 + rad4 Y)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) * |pderiv4 d H Y| := by ring
      _ ≤ S.C := S.G4_decay1 a b d Y
  have hH2 : ∀ d1 d2 : Dir4,
      |pderiv4 d2 (pderiv4 d1 H) Y| ≤ S.C / (muNeck n * Rk) ^ 2 := fun d1 d2 => by
    rw [le_div_iff₀ (sq_pos_of_pos hmuRk_pos)]
    have h1 : (muNeck n * Rk) ^ 2 ≤ Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) ^ 2 := by
      have hsq : (muNeck n * Rk) ^ 2 ≤ (1 + rad4 Y) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hmuRk_pos) hradY 2
      calc (muNeck n * Rk) ^ 2 = 1 * (muNeck n * Rk) ^ 2 := (one_mul _).symm
        _ ≤ Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) ^ 2 :=
            mul_le_mul h1_sqrt hsq (by positivity) (by positivity)
    calc |pderiv4 d2 (pderiv4 d1 H) Y| * (muNeck n * Rk) ^ 2
        ≤ |pderiv4 d2 (pderiv4 d1 H) Y| * (Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = Real.sqrt (1 + rad4 Y) * (1 + rad4 Y) ^ 2 * |pderiv4 d2 (pderiv4 d1 H) Y| := by ring
      _ ≤ S.C := S.G4_decay2 a b d1 d2 Y
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hΛ_le_one : lambdaCore n ≤ 1 := by
    unfold lambdaCore; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hΛ2_le_Λ : (lambdaCore n) ^ 2 ≤ lambdaCore n :=
    pow_le_of_le_one (le_of_lt hΛ_pos) hΛ_le_one two_ne_zero
  have hC_nn : 0 ≤ S.C := le_trans zero_le_one S.C_ge_one
  have hRk2_le_1 : Rk ^ 2 ≤ 1 := by nlinarith
  have hRk2_le_Rk : Rk ^ 2 ≤ Rk := by nlinarith
  have hmu_pos : 0 < muNeck n := muNeck_pos n
  have h0' : |FG2_term S n i j a b p| ≤ S.C * lambdaCore n / Rk ^ 2 := by
    calc |FG2_term S n i j a b p|
        ≤ (lambdaCore n) ^ 2 * S.C := le_trans hb0 (mul_le_mul_of_nonneg_left hH0 (sq_nonneg _))
      _ ≤ lambdaCore n * S.C := mul_le_mul_of_nonneg_right hΛ2_le_Λ hC_nn
      _ ≤ S.C * lambdaCore n / Rk ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hRk_pos)]
          calc (lambdaCore n * S.C) * Rk ^ 2
              ≤ (lambdaCore n * S.C) * 1 :=
                mul_le_mul_of_nonneg_left hRk2_le_1 (mul_nonneg (le_of_lt hΛ_pos) hC_nn)
            _ = S.C * lambdaCore n := by ring
  have h1' : ∀ d : Dir4,
      |pderiv4 d (FG2_term S n i j a b) p| ≤ S.C * lambdaCore n / Rk ^ 2 := fun d => by
    calc |pderiv4 d (FG2_term S n i j a b) p|
        ≤ (lambdaCore n) ^ 2 * muNeck n * (S.C / (muNeck n * Rk)) :=
          le_trans (hb1 d) (mul_le_mul_of_nonneg_left (hH1 d) (by positivity))
      _ = S.C * (lambdaCore n) ^ 2 / Rk := by
          field_simp [ne_of_gt (muNeck_pos n), ne_of_gt hRk_pos]
      _ ≤ S.C * lambdaCore n / Rk :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ2_le_Λ hC_nn) (le_of_lt hRk_pos)
      _ ≤ S.C * lambdaCore n / Rk ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hC_nn (le_of_lt hΛ_pos))
            (sq_pos_of_pos hRk_pos) hRk2_le_Rk
  have h2' : ∀ d1 d2 : Dir4,
      |pderiv4 d2 (pderiv4 d1 (FG2_term S n i j a b)) p| ≤
        S.C * lambdaCore n / Rk ^ 2 := fun d1 d2 => by
    calc |pderiv4 d2 (pderiv4 d1 (FG2_term S n i j a b)) p|
        ≤ (lambdaCore n) ^ 2 * (muNeck n) ^ 2 * (S.C / (muNeck n * Rk) ^ 2) :=
          le_trans (hb2 d1 d2) (mul_le_mul_of_nonneg_left (hH2 d1 d2) (by positivity))
      _ = S.C * (lambdaCore n) ^ 2 / Rk ^ 2 := by
          field_simp [ne_of_gt (muNeck_pos n), ne_of_gt hRk_pos]
      _ ≤ S.C * lambdaCore n / Rk ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hΛ2_le_Λ hC_nn) (sq_nonneg Rk)
  calc lift4Energy2 (FG2_term S n i j a b) p
      ≤ 25 * (S.C * lambdaCore n / Rk ^ 2) ^ 2 := lift4Energy2_le_of_uniform h0' h1' h2'
    _ = 25 * (S.C * lambdaCore n) ^ 2 / ((2 : ℝ) ^ k * r0Neck n) ^ 4 := by
        dsimp only [Rk]
        have hne : (2 : ℝ) ^ k * r0Neck n ≠ 0 := ne_of_gt hRk_pos
        field_simp [hne]

private lemma FG2_term_neckOuter_pointwise_bound (S : SeedDecay4) (n : ℕ)
    (i j a b : Fin 3) {p : Vec4} (hr1 : r1Neck n ≤ rad4 p) (hp4 : rad4 p ≤ 4) :
    lift4Energy2 (FG2_term S n i j a b) p ≤
      6400 * (368640 * tauDerivBound * jyDerivConst ^ 4 * S.C * lambdaCore n) ^ 2 /
        (rad4 p) ^ 4 := by
  have hp_pos : 0 < rad4 p := lt_of_lt_of_le (r1Neck_pos n) hr1
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hC_pos : 0 < S.C := lt_of_lt_of_le zero_lt_one S.C_ge_one
  have hjy_ge1 : 1 ≤ jyDerivConst := one_le_jyDerivConst
  let H : Vec4 → ℝ := fun Y => S.G4 Y a b - (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
  have hH_cd : ContDiff ℝ 2 H := (S.G4_smooth a b).sub contDiff_const
  obtain ⟨hsqrt1, _, hLAρ⟩ := rad4_Y4_decay_factors n hr1
  have hA_pos : 0 < neckScale n (radSq4 p) :=
    lt_of_lt_of_le hΛ_pos (neckScale_bounds n (radSq4 p)).1
  have hLA_pos : 0 < lamNeck n * neckScale n (radSq4 p) := mul_pos (lamNeck_pos n) hA_pos
  have hLAρ_pos : 0 < lamNeck n * neckScale n (radSq4 p) * rad4 p := mul_pos hLA_pos hp_pos
  have hH0_Y : |H (Y4 n p)| ≤ S.C * lambdaCore n := by
    have hmul : (lambdaCore n)⁻¹ * |H (Y4 n p)| ≤ S.C :=
      le_trans (mul_le_mul_of_nonneg_right hsqrt1 (abs_nonneg _)) (S.G4_decay0 a b (Y4 n p))
    calc |H (Y4 n p)|
        = lambdaCore n * ((lambdaCore n)⁻¹ * |H (Y4 n p)|) := by field_simp [ne_of_gt hΛ_pos]
      _ ≤ lambdaCore n * S.C := mul_le_mul_of_nonneg_left hmul (le_of_lt hΛ_pos)
      _ = S.C * lambdaCore n := mul_comm _ _
  have hH1_Y : ∀ e : Dir4,
      |pderiv4 e H (Y4 n p)| ≤
        S.C * lambdaCore n / (lamNeck n * neckScale n (radSq4 p) * rad4 p) := fun e => by
    rw [le_div_iff₀ hLAρ_pos]
    have hprod : (lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) ≤
        Real.sqrt (1 + rad4 (Y4 n p)) * (1 + rad4 (Y4 n p)) :=
      mul_le_mul hsqrt1 hLAρ (le_of_lt hLAρ_pos) (by positivity)
    have hmul : (lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) *
        |pderiv4 e H (Y4 n p)| ≤ S.C :=
      le_trans (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)) (S.G4_decay1 a b e (Y4 n p))
    calc |pderiv4 e H (Y4 n p)| * (lamNeck n * neckScale n (radSq4 p) * rad4 p)
        = lambdaCore n *
            ((lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) *
              |pderiv4 e H (Y4 n p)|) := by field_simp [ne_of_gt hΛ_pos]
      _ ≤ lambdaCore n * S.C := mul_le_mul_of_nonneg_left hmul (le_of_lt hΛ_pos)
      _ = S.C * lambdaCore n := mul_comm _ _
  have hH2_Y : ∀ e f : Dir4,
      |pderiv4 f (pderiv4 e H) (Y4 n p)| ≤
        S.C * lambdaCore n / (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2 := fun e f => by
    rw [le_div_iff₀ (sq_pos_of_pos hLAρ_pos)]
    have hprod : (lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2 ≤
        Real.sqrt (1 + rad4 (Y4 n p)) * (1 + rad4 (Y4 n p)) ^ 2 :=
      mul_le_mul hsqrt1 (pow_le_pow_left₀ (le_of_lt hLAρ_pos) hLAρ 2)
        (by positivity) (by positivity)
    have hmul : (lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2 *
        |pderiv4 f (pderiv4 e H) (Y4 n p)| ≤ S.C :=
      le_trans (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)) (S.G4_decay2 a b e f (Y4 n p))
    calc |pderiv4 f (pderiv4 e H) (Y4 n p)| *
          (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2
        = lambdaCore n *
            ((lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2 *
              |pderiv4 f (pderiv4 e H) (Y4 n p)|) := by field_simp [ne_of_gt hΛ_pos]
      _ ≤ lambdaCore n * S.C := mul_le_mul_of_nonneg_left hmul (le_of_lt hΛ_pos)
      _ = S.C * lambdaCore n := mul_comm _ _
  have hHom_HY : HomogBound2 (fun z => H (Y4 n z)) p
      (20 * jyDerivConst ^ 2 * S.C * lambdaCore n) := by
    refine ⟨by positivity, ?_, fun d => ?_, fun d1 d2 => ?_⟩
    · have h1 : 1 ≤ 20 * jyDerivConst ^ 2 := by nlinarith
      calc |H (Y4 n p)|
          ≤ 1 * (S.C * lambdaCore n) := by rw [one_mul]; exact hH0_Y
        _ ≤ (20 * jyDerivConst ^ 2) * (S.C * lambdaCore n) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = 20 * jyDerivConst ^ 2 * S.C * lambdaCore n := by ring
    · have hd := abs_pderiv4_comp_Y4_le n (hH_cd.of_le one_le_two) hp_pos
        (by positivity) hH1_Y d
      calc |pderiv4 d (fun z => H (Y4 n z)) p|
          ≤ 4 * jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) *
              (S.C * lambdaCore n / (lamNeck n * neckScale n (radSq4 p) * rad4 p)) := hd
        _ = (4 * jyDerivConst) * (S.C * lambdaCore n) / rad4 p := by
            field_simp [ne_of_gt (lamNeck_pos n), ne_of_gt hA_pos, ne_of_gt hp_pos]
        _ ≤ ((20 * jyDerivConst ^ 2) * (S.C * lambdaCore n)) / rad4 p := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hp_pos)
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = (20 * jyDerivConst ^ 2 * S.C * lambdaCore n) / rad4 p := by ring
    · have hd := abs_pderiv4_two_comp_Y4_le n hH_cd hp_pos
        (by positivity) (by positivity) hH1_Y hH2_Y d1 d2
      calc |pderiv4 d2 (pderiv4 d1 (fun z => H (Y4 n z))) p|
          ≤ 16 * jyDerivConst ^ 2 * (lamNeck n * neckScale n (radSq4 p)) ^ 2 *
              (S.C * lambdaCore n / (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2) +
            4 * jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) *
              (S.C * lambdaCore n / (lamNeck n * neckScale n (radSq4 p) * rad4 p)) / rad4 p := hd
        _ = (16 * jyDerivConst ^ 2 + 4 * jyDerivConst) * (S.C * lambdaCore n) /
              (rad4 p) ^ 2 := by
            field_simp [ne_of_gt (lamNeck_pos n), ne_of_gt hA_pos, ne_of_gt hp_pos]
        _ ≤ ((20 * jyDerivConst ^ 2) * (S.C * lambdaCore n)) / (rad4 p) ^ 2 := by
            refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = (20 * jyDerivConst ^ 2 * S.C * lambdaCore n) / (rad4 p) ^ 2 := by ring
  have hHY_cd : ContDiff ℝ 2 (fun z => H (Y4 n z)) := hH_cd.comp (contDiff_Y4 n)
  have hHom1 := HomogBound2.mul (contDiff_J4 n a i) hHY_cd hp_pos
    (homogBound2_J4 n a i hp_pos) hHom_HY
  have hHom2 := HomogBound2.mul ((contDiff_J4 n a i).mul hHY_cd) (contDiff_J4 n b j) hp_pos
    hHom1 (homogBound2_J4 n b j hp_pos)
  have hHomF := HomogBound2.mul (contDiff_cutoff4 (n := 2))
    (((contDiff_J4 n a i).mul hHY_cd).mul (contDiff_J4 n b j)) hp_pos
    (homogBound2_cutoff4 hp_pos hp4) hHom2
  have hM_eq : 4 * (288 * tauDerivBound) *
      (4 * (4 * jyDerivConst * (20 * jyDerivConst ^ 2 * S.C * lambdaCore n)) * jyDerivConst) =
      368640 * tauDerivBound * jyDerivConst ^ 4 * S.C * lambdaCore n := by ring
  rw [hM_eq] at hHomF
  exact lift4Energy2_le_of_homogBound2 hp_pos hp4 hHomF

/-- **Lemma B (`FG2_term` integral decay)**:
each metric perturbation term `FG2_term S n i j a b` satisfies
`∫ lift4Energy2 (FG2_term S n i j a b) ≤ C_G2(S) * lambdaCore n` for all `n ≥ 1`. -/
private lemma integral_lift4Energy2_FG2_term_le (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j a b : Fin 3) :
    (∫ p : Vec4, lift4Energy2 (FG2_term S n i j a b) p) ≤
      unitBoxVol4 *
        (25 * S.C ^ 2 +
          8 * (102400 * (368640 * tauDerivBound * jyDerivConst ^ 4 * S.C) ^ 2)) *
        lambdaCore n := by
  let F := FG2_term S n i j a b
  have hE_int : Integrable (lift4Energy2 F) volume :=
    integrable_lift4Energy2 (contDiff_FG2_term S n i j a b) (FG2_term_supp S n i j a b)
  have hvanish : ∀ p : Vec4, (2 : ℝ) ^ (K_tot n) * r0Neck n ≤ rad4 p → lift4Energy2 F p = 0 := by
    intro p hp
    rw [two_pow_K_tot_mul_r0Neck] at hp
    exact lift4Energy2_eq_zero_of_four_le_rad4 (FG2_term_supp S n i j a b) hp
  let M_core : ℝ := 25 * (S.C * (lambdaCore n) ^ 2 * (muNeck n) ^ 2) ^ 2
  let cM2 : ℝ := 368640 * tauDerivBound * jyDerivConst ^ 4 * S.C
  let M : ℕ → ℝ := fun k => 6400 * (cM2 * lambdaCore n) ^ 2 / ((2 : ℝ) ^ k * r0Neck n) ^ 4
  have hshell : ∀ k < K_tot n, ∀ p : Vec4,
      (2 : ℝ) ^ k * r0Neck n ≤ rad4 p → rad4 p < (2 : ℝ) ^ (k + 1) * r0Neck n →
        lift4Energy2 F p ≤ M k := by
    intro k hk p hlo hhi
    have hRk_pos : 0 < (2 : ℝ) ^ k * r0Neck n := mul_pos (pow_pos zero_lt_two k) (r0Neck_pos n)
    by_cases hk4 : k < 4 * n
    · refine le_trans (FG2_term_coreII_shell_bound S hn i j a b hk4 hlo hhi) ?_
      dsimp only [M, cM2]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hC_le : S.C ≤ 368640 * tauDerivBound * jyDerivConst ^ 4 * S.C := by
        have h1 : 1 ≤ 368640 * (tauDerivBound * jyDerivConst ^ 4) := by
          have hp1 : 1 ≤ tauDerivBound * jyDerivConst ^ 4 :=
            one_le_mul_of_one_le_of_one_le one_le_tauDerivBound (one_le_pow₀ one_le_jyDerivConst)
          linarith
        calc S.C = 1 * S.C := (one_mul _).symm
          _ ≤ (368640 * (tauDerivBound * jyDerivConst ^ 4)) * S.C :=
              mul_le_mul_of_nonneg_right h1 (by linarith [S.C_ge_one])
          _ = 368640 * tauDerivBound * jyDerivConst ^ 4 * S.C := by ring
      have hsq : (S.C * lambdaCore n) ^ 2 ≤
          (368640 * tauDerivBound * jyDerivConst ^ 4 * S.C * lambdaCore n) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith [S.C_ge_one]) (le_of_lt (lambdaCore_pos n)))
          (mul_le_mul_of_nonneg_right hC_le (le_of_lt (lambdaCore_pos n))) 2
      linarith [sq_nonneg (S.C * lambdaCore n)]
    · push Not at hk4
      have hr1_le_p : r1Neck n ≤ rad4 p := by
        refine le_trans ?_ hlo
        rw [r1Neck_eq_pow_mul_r0Neck]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk4)
          (le_of_lt (r0Neck_pos n))
      have hp_le_4 : rad4 p ≤ 4 := by
        have hle_K : (2 : ℝ) ^ (k + 1) * r0Neck n ≤ (2 : ℝ) ^ (K_tot n) * r0Neck n :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hk)) (le_of_lt (r0Neck_pos n))
        rw [two_pow_K_tot_mul_r0Neck] at hle_K
        linarith
      refine le_trans (FG2_term_neckOuter_pointwise_bound S n i j a b hr1_le_p hp_le_4) ?_
      have hnum_nn : 0 ≤ 6400 * (cM2 * lambdaCore n) ^ 2 := by positivity
      exact div_le_div_of_nonneg_left hnum_nn (pow_pos hRk_pos 4)
        (pow_le_pow_left₀ (le_of_lt hRk_pos) hlo 4)
  have hdyad := integral_le_dyadic_rad4_shells hE_int (r0Neck_pos n) (K_tot n)
    hvanish (by positivity)
    (fun p hp => FG2_term_core0_bound S hn i j a b hp)
    (fun _ _ => by positivity) hshell
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hΛ_le_one : lambdaCore n ≤ 1 := by
    unfold lambdaCore; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcore_term : M_core * (r0Neck n) ^ 4 ≤ 25 * S.C ^ 2 * lambdaCore n := by
    dsimp only [M_core]
    have h1 : 25 * (S.C * (lambdaCore n) ^ 2 * (muNeck n) ^ 2) ^ 2 * (r0Neck n) ^ 4 =
        25 * S.C ^ 2 * (lambdaCore n) ^ 4 * (muNeck n * r0Neck n) ^ 4 := by ring
    rw [h1, muNeck_mul_r0Neck, one_pow, mul_one]
    have hΛ4 : (lambdaCore n) ^ 4 ≤ lambdaCore n :=
      pow_le_of_le_one (le_of_lt hΛ_pos) hΛ_le_one (by norm_num)
    exact mul_le_mul_of_nonneg_left hΛ4 (by positivity)
  have hsum_le : (∑ k ∈ Finset.range (K_tot n), 16 * M k * ((2 : ℝ) ^ k * r0Neck n) ^ 4) ≤
      8 * (102400 * cM2 ^ 2) * lambdaCore n := by
    have hterm : ∀ k ∈ Finset.range (K_tot n),
        16 * M k * ((2 : ℝ) ^ k * r0Neck n) ^ 4 =
          (102400 * cM2 ^ 2) * (lambdaCore n) ^ 2 := by
      intro k _
      dsimp only [M]
      have hr0_ne : r0Neck n ≠ 0 := ne_of_gt (r0Neck_pos n)
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hr0_ne, h2k_ne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (K_tot n : ℝ) * (102400 * cM2 ^ 2 * (lambdaCore n) ^ 2)
        = (102400 * cM2 ^ 2) * ((K_tot n : ℝ) * (lambdaCore n) ^ 2) := by ring
      _ ≤ (102400 * cM2 ^ 2) * (8 * lambdaCore n) :=
          mul_le_mul_of_nonneg_left (K_tot_mul_lambdaCore_sq_le n) (by positivity)
      _ = 8 * (102400 * cM2 ^ 2) * lambdaCore n := by ring
  calc (∫ p : Vec4, lift4Energy2 F p)
      ≤ unitBoxVol4 *
          (25 * S.C ^ 2 * lambdaCore n + 8 * (102400 * cM2 ^ 2) * lambdaCore n) :=
        le_trans hdyad (mul_le_mul_of_nonneg_left (add_le_add hcore_term hsum_le)
          unitBoxVol4_nonneg)
    _ = unitBoxVol4 *
          (25 * S.C ^ 2 +
            8 * (102400 * (368640 * tauDerivBound * jyDerivConst ^ 4 * S.C) ^ 2)) *
          lambdaCore n := by
        dsimp only [cM2]; ring

/-- Elementary extrinsic-curvature 4D lift component
`FK_term S n i j a b (p) = χ₄(p) (λ_n J4_n(p)_{ai} K4(Y4_n p)_{ab} J4_n(p)_{bj})`. -/
private def FK_term (S : SeedDecay4) (n : ℕ) (i j a b : Fin 3) (p : Vec4) : ℝ :=
  cutoff4 p * ((J4 n p a i * (lamNeck n * S.K4 (Y4 n p) a b)) * J4 n p b j)

private lemma contDiff_FK_term (S : SeedDecay4) (n : ℕ) (i j a b : Fin 3) :
    ContDiff ℝ 1 (FK_term S n i j a b) := by
  unfold FK_term
  have hY1 : ContDiff ℝ 1 (Y4 n) := (contDiff_Y4 n).of_le one_le_two
  have hJ1_i : ContDiff ℝ 1 (fun p : Vec4 => J4 n p a i) := (contDiff_J4 n a i).of_le one_le_two
  have hJ1_j : ContDiff ℝ 1 (fun p : Vec4 => J4 n p b j) := (contDiff_J4 n b j).of_le one_le_two
  exact (contDiff_cutoff4 (n := 1)).mul
    ((hJ1_i.mul (contDiff_const.mul ((S.K4_smooth a b).comp hY1))).mul hJ1_j)

private lemma FK_term_supp (S : SeedDecay4) (n : ℕ) (i j a b : Fin 3) :
    ∀ p : Vec4, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| →
      FK_term S n i j a b p = 0 := by
  intro p hp
  unfold FK_term
  rw [cutoff4_eq_zero_outside hp, zero_mul]

private lemma FK_term_core_derivs (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j a b : Fin 3) {p : Vec4} (hp : rad4 p < r1Neck n) :
    |FK_term S n i j a b p| ≤
        muNeck n * lambdaCore n * |S.K4 (muNeck n • p) a b| ∧
      (∀ d : Dir4, |pderiv4 d (FK_term S n i j a b) p| ≤
        (muNeck n) ^ 2 * lambdaCore n *
          |pderiv4 d (fun Y => S.K4 Y a b) (muNeck n • p)|) := by
  let F := FK_term S n i j a b
  let Kfn : Vec4 → ℝ := fun Y => S.K4 Y a b
  have hK_cd : ContDiff ℝ 1 Kfn := S.K4_smooth a b
  have hF_cd : ContDiff ℝ 1 F := contDiff_FK_term S n i j a b
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hmu_pos : 0 < muNeck n := muNeck_pos n
  let cK : ℝ :=
    lamNeck n * (lambdaCore n * if a = i then 1 else 0) *
      (lambdaCore n * if b = j then 1 else 0)
  have hcK_le : |cK| ≤ muNeck n * lambdaCore n := by
    dsimp only [cK]
    have hrel : lamNeck n * lambdaCore n = muNeck n := lamNeck_mul_lambdaCore n
    by_cases hai : a = i <;> by_cases hbj : b = j
    · simp only [hai, hbj, ↓reduceIte, mul_one, hrel]
      rw [abs_of_pos (mul_pos hmu_pos hΛ_pos)]
    · simp only [hai, hbj, ↓reduceIte, mul_zero, abs_zero]; positivity
    · simp only [hai, hbj, ↓reduceIte, mul_zero, zero_mul, abs_zero]; positivity
    · simp only [hai, hbj, ↓reduceIte, mul_zero, abs_zero]; positivity
  let Fc : Vec4 → ℝ := fun z => cK * Kfn (muNeck n • z)
  have hFc_cd : ContDiff ℝ 1 Fc :=
    contDiff_const.mul (hK_cd.comp (contDiff_smul_vec4 1 (muNeck n)))
  obtain ⟨hcz, hJz, hYz⟩ := eventuallyEq_core_ball hn hp
  have hev0 : F =ᶠ[nhds p] Fc := by
    filter_upwards [hcz, hJz a i, hJz b j, hYz] with z hc hJi hJj hY
    dsimp only [F, FK_term, Fc, cK, Kfn]
    rw [hc, hJi, hJj, hY]
    ring
  refine ⟨?_, fun d => ?_⟩
  · change |F p| ≤ muNeck n * lambdaCore n * |Kfn (muNeck n • p)|
    rw [hev0.self_of_nhds]
    dsimp only [Fc]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hcK_le (abs_nonneg _)
  · change |pderiv4 d F p| ≤ (muNeck n) ^ 2 * lambdaCore n * |pderiv4 d Kfn (muNeck n • p)|
    rw [pderiv4_eq_fderiv_apply d (hF_cd.differentiable one_ne_zero p),
        hev0.fderiv_eq,
        ← pderiv4_eq_fderiv_apply d (hFc_cd.differentiable one_ne_zero p)]
    have hK_smul : DifferentiableAt ℝ (fun z => Kfn (muNeck n • z)) p :=
      (hK_cd.comp (contDiff_smul_vec4 1 (muNeck n))).differentiable one_ne_zero p
    dsimp only [Fc]
    rw [pderiv4_const_mul d cK hK_smul,
        pderiv4_comp_smul hK_cd (muNeck n) d p,
        abs_mul cK, abs_mul (muNeck n), abs_of_pos hmu_pos]
    calc |cK| * (muNeck n * |pderiv4 d Kfn (muNeck n • p)|)
        ≤ (muNeck n * lambdaCore n) * (muNeck n * |pderiv4 d Kfn (muNeck n • p)|) :=
          mul_le_mul_of_nonneg_right hcK_le (by positivity)
      _ = (muNeck n) ^ 2 * lambdaCore n * |pderiv4 d Kfn (muNeck n • p)| := by ring

private lemma FK_term_core0_bound (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j a b : Fin 3) {p : Vec4} (hp : rad4 p < r0Neck n) :
    lift4Energy1 (FK_term S n i j a b) p ≤
      5 * (S.C * lambdaCore n * (muNeck n) ^ 2) ^ 2 := by
  have hp_r1 : rad4 p < r1Neck n := by
    rw [r1Neck_eq_pow_mul_r0Neck]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (4 * n) := one_le_pow₀ (by norm_num)
    nlinarith [r0Neck_pos n]
  obtain ⟨hb0, hb1⟩ := FK_term_core_derivs S hn i j a b hp_r1
  let Kfn : Vec4 → ℝ := fun Y => S.K4 Y a b
  let Y := muNeck n • p
  have h1_rad : 1 ≤ 1 + rad4 Y := by linarith [rad4_nonneg Y]
  have h1_sqrt4 : 1 ≤ Real.sqrt (Real.sqrt (1 + rad4 Y)) :=
    one_le_sqrt_sqrt_one_add (rad4_nonneg Y)
  have hK0 : |Kfn Y| ≤ S.C := by
    have hprod : 1 ≤ Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) :=
      one_le_mul_of_one_le_of_one_le h1_sqrt4 h1_rad
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hprod) (S.K4_decay0 a b Y)
  have hK1 : ∀ d : Dir4, |pderiv4 d Kfn Y| ≤ S.C := fun d => by
    have hprod : 1 ≤ Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) ^ 2 :=
      one_le_mul_of_one_le_of_one_le h1_sqrt4 (one_le_pow₀ h1_rad)
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hprod) (S.K4_decay1 a b d Y)
  have hmu_pos : 0 < muNeck n := muNeck_pos n
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hmu_ge1 : 1 ≤ muNeck n := by unfold muNeck; exact one_le_pow₀ (by norm_num)
  have hmu_le_sq : muNeck n ≤ (muNeck n) ^ 2 := by nlinarith
  have h0' : |FK_term S n i j a b p| ≤ S.C * lambdaCore n * (muNeck n) ^ 2 := by
    calc |FK_term S n i j a b p|
        ≤ muNeck n * lambdaCore n * S.C :=
          le_trans hb0 (mul_le_mul_of_nonneg_left hK0 (by positivity))
      _ = (S.C * lambdaCore n) * muNeck n := by ring
      _ ≤ (S.C * lambdaCore n) * (muNeck n) ^ 2 :=
          mul_le_mul_of_nonneg_left hmu_le_sq
            (mul_nonneg (by linarith [S.C_ge_one]) (le_of_lt hΛ_pos))
  have h1' : ∀ d : Dir4,
      |pderiv4 d (FK_term S n i j a b) p| ≤ S.C * lambdaCore n * (muNeck n) ^ 2 := fun d => by
    calc |pderiv4 d (FK_term S n i j a b) p|
        ≤ (muNeck n) ^ 2 * lambdaCore n * S.C :=
          le_trans (hb1 d) (mul_le_mul_of_nonneg_left (hK1 d) (by positivity))
      _ = S.C * lambdaCore n * (muNeck n) ^ 2 := by ring
  exact lift4Energy1_le_of_uniform h0' h1'

private lemma FK_term_coreII_shell_bound (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j a b : Fin 3) {k : ℕ} (hk4 : k < 4 * n) {p : Vec4}
    (hlo : (2 : ℝ) ^ k * r0Neck n ≤ rad4 p)
    (hhi : rad4 p < (2 : ℝ) ^ (k + 1) * r0Neck n) :
    lift4Energy1 (FK_term S n i j a b) p ≤
      5 * (S.C * lambdaCore n) ^ 2 / ((2 : ℝ) ^ k * r0Neck n) ^ 4 := by
  let Rk := (2 : ℝ) ^ k * r0Neck n
  have hRk_pos : 0 < Rk := mul_pos (pow_pos zero_lt_two k) (r0Neck_pos n)
  have hRk1_le_r1 : (2 : ℝ) ^ (k + 1) * r0Neck n ≤ r1Neck n := by
    rw [r1Neck_eq_pow_mul_r0Neck]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hk4)) (le_of_lt (r0Neck_pos n))
  have hp_r1 : rad4 p < r1Neck n := lt_of_lt_of_le hhi hRk1_le_r1
  have hRk_le_one : Rk ≤ 1 := by
    have hr1_le : r1Neck n ≤ 1 := by
      unfold r1Neck; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    have hRk_le_r1 : Rk ≤ r1Neck n := by
      calc Rk ≤ (2 : ℝ) ^ (k + 1) * r0Neck n := by
            dsimp only [Rk]; rw [pow_succ]; nlinarith [hRk_pos]
        _ ≤ r1Neck n := hRk1_le_r1
    linarith
  obtain ⟨hb0, hb1⟩ := FK_term_core_derivs S hn i j a b hp_r1
  let Kfn : Vec4 → ℝ := fun Y => S.K4 Y a b
  let Y := muNeck n • p
  have hradY : muNeck n * Rk ≤ 1 + rad4 Y := by
    have hYeq : rad4 Y = muNeck n * rad4 p := rad4_smul (le_of_lt (muNeck_pos n)) p
    have hmul : muNeck n * Rk ≤ muNeck n * rad4 p :=
      mul_le_mul_of_nonneg_left hlo (le_of_lt (muNeck_pos n))
    linarith
  have h1_sqrt4 : 1 ≤ Real.sqrt (Real.sqrt (1 + rad4 Y)) :=
    one_le_sqrt_sqrt_one_add (rad4_nonneg Y)
  have hmuRk_pos : 0 < muNeck n * Rk := mul_pos (muNeck_pos n) hRk_pos
  have hK0 : |Kfn Y| ≤ S.C / (muNeck n * Rk) := by
    rw [le_div_iff₀ hmuRk_pos]
    have h1 : muNeck n * Rk ≤ Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) := by
      calc muNeck n * Rk = 1 * (muNeck n * Rk) := (one_mul _).symm
        _ ≤ Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) :=
            mul_le_mul h1_sqrt4 hradY (le_of_lt hmuRk_pos) (by positivity)
    calc |Kfn Y| * (muNeck n * Rk)
        ≤ |Kfn Y| * (Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) * |Kfn Y| := by ring
      _ ≤ S.C := S.K4_decay0 a b Y
  have hK1 : ∀ d : Dir4, |pderiv4 d Kfn Y| ≤ S.C / (muNeck n * Rk) ^ 2 := fun d => by
    rw [le_div_iff₀ (sq_pos_of_pos hmuRk_pos)]
    have h1 : (muNeck n * Rk) ^ 2 ≤
        Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) ^ 2 := by
      have hsq : (muNeck n * Rk) ^ 2 ≤ (1 + rad4 Y) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hmuRk_pos) hradY 2
      calc (muNeck n * Rk) ^ 2 = 1 * (muNeck n * Rk) ^ 2 := (one_mul _).symm
        _ ≤ Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) ^ 2 :=
            mul_le_mul h1_sqrt4 hsq (by positivity) (by positivity)
    calc |pderiv4 d Kfn Y| * (muNeck n * Rk) ^ 2
        ≤ |pderiv4 d Kfn Y| * (Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = Real.sqrt (Real.sqrt (1 + rad4 Y)) * (1 + rad4 Y) ^ 2 * |pderiv4 d Kfn Y| := by ring
      _ ≤ S.C := S.K4_decay1 a b d Y
  have hRk2_le_Rk : Rk ^ 2 ≤ Rk := by nlinarith
  have hC_nn : 0 ≤ S.C := le_trans zero_le_one S.C_ge_one
  have hmu_pos : 0 < muNeck n := muNeck_pos n
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have h0' : |FK_term S n i j a b p| ≤ S.C * lambdaCore n / Rk ^ 2 := by
    calc |FK_term S n i j a b p|
        ≤ muNeck n * lambdaCore n * (S.C / (muNeck n * Rk)) :=
          le_trans hb0 (mul_le_mul_of_nonneg_left hK0 (by positivity))
      _ = S.C * lambdaCore n / Rk := by
          field_simp [ne_of_gt hmu_pos, ne_of_gt hRk_pos]
      _ ≤ S.C * lambdaCore n / Rk ^ 2 :=
          div_le_div_of_nonneg_left (mul_nonneg hC_nn (le_of_lt hΛ_pos))
            (sq_pos_of_pos hRk_pos) hRk2_le_Rk
  have h1' : ∀ d : Dir4,
      |pderiv4 d (FK_term S n i j a b) p| ≤ S.C * lambdaCore n / Rk ^ 2 := fun d => by
    calc |pderiv4 d (FK_term S n i j a b) p|
        ≤ (muNeck n) ^ 2 * lambdaCore n * (S.C / (muNeck n * Rk) ^ 2) :=
          le_trans (hb1 d) (mul_le_mul_of_nonneg_left (hK1 d) (by positivity))
      _ = S.C * lambdaCore n / Rk ^ 2 := by
          field_simp [ne_of_gt (muNeck_pos n), ne_of_gt hRk_pos]
  calc lift4Energy1 (FK_term S n i j a b) p
      ≤ 5 * (S.C * lambdaCore n / Rk ^ 2) ^ 2 := lift4Energy1_le_of_uniform h0' h1'
    _ = 5 * (S.C * lambdaCore n) ^ 2 / ((2 : ℝ) ^ k * r0Neck n) ^ 4 := by
        dsimp only [Rk]
        have hne : (2 : ℝ) ^ k * r0Neck n ≠ 0 := ne_of_gt hRk_pos
        field_simp [hne]

private lemma FK_term_neckOuter_pointwise_bound (S : SeedDecay4) (n : ℕ)
    (i j a b : Fin 3) {p : Vec4} (hr1 : r1Neck n ≤ rad4 p) (hp4 : rad4 p ≤ 4) :
    lift4Energy1 (FK_term S n i j a b) p ≤
      5 * (24 * tauDerivBound * jyDerivConst ^ 3 * S.C * lambdaCore n) ^ 2 /
        (rad4 p) ^ 4 := by
  have hp_pos : 0 < rad4 p := lt_of_lt_of_le (r1Neck_pos n) hr1
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hΛ_le_one : lambdaCore n ≤ 1 := by
    unfold lambdaCore; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hC_pos : 0 < S.C := lt_of_lt_of_le zero_lt_one S.C_ge_one
  have hjy_ge1 : 1 ≤ jyDerivConst := one_le_jyDerivConst
  have htb_ge1 : 1 ≤ tauDerivBound := one_le_tauDerivBound
  let Kfn : Vec4 → ℝ := fun Y => S.K4 Y a b
  have hK_cd : ContDiff ℝ 1 Kfn := S.K4_smooth a b
  obtain ⟨_, hsqrt2, hLAρ⟩ := rad4_Y4_decay_factors n hr1
  have hA_bounds := neckScale_bounds n (radSq4 p)
  have hA_pos : 0 < neckScale n (radSq4 p) := lt_of_lt_of_le hΛ_pos hA_bounds.1
  have hLA_pos : 0 < lamNeck n * neckScale n (radSq4 p) := mul_pos (lamNeck_pos n) hA_pos
  have hLAρ_pos : 0 < lamNeck n * neckScale n (radSq4 p) * rad4 p := mul_pos hLA_pos hp_pos
  have hK0_Y : |Kfn (Y4 n p)| ≤
      S.C * lambdaCore n / (lamNeck n * neckScale n (radSq4 p) * rad4 p) := by
    rw [le_div_iff₀ hLAρ_pos]
    have hprod : (lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) ≤
        Real.sqrt (Real.sqrt (1 + rad4 (Y4 n p))) * (1 + rad4 (Y4 n p)) :=
      mul_le_mul hsqrt2 hLAρ (le_of_lt hLAρ_pos) (by positivity)
    have hmul : (lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) *
        |Kfn (Y4 n p)| ≤ S.C :=
      le_trans (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)) (S.K4_decay0 a b (Y4 n p))
    calc |Kfn (Y4 n p)| * (lamNeck n * neckScale n (radSq4 p) * rad4 p)
        = lambdaCore n *
            ((lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) *
              |Kfn (Y4 n p)|) := by field_simp [ne_of_gt hΛ_pos]
      _ ≤ lambdaCore n * S.C := mul_le_mul_of_nonneg_left hmul (le_of_lt hΛ_pos)
      _ = S.C * lambdaCore n := mul_comm _ _
  have hK1_Y : ∀ e : Dir4,
      |pderiv4 e Kfn (Y4 n p)| ≤
        S.C * lambdaCore n / (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2 := fun e => by
    rw [le_div_iff₀ (sq_pos_of_pos hLAρ_pos)]
    have hprod : (lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2 ≤
        Real.sqrt (Real.sqrt (1 + rad4 (Y4 n p))) * (1 + rad4 (Y4 n p)) ^ 2 :=
      mul_le_mul hsqrt2 (pow_le_pow_left₀ (le_of_lt hLAρ_pos) hLAρ 2)
        (by positivity) (by positivity)
    have hmul : (lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2 *
        |pderiv4 e Kfn (Y4 n p)| ≤ S.C :=
      le_trans (mul_le_mul_of_nonneg_right hprod (abs_nonneg _)) (S.K4_decay1 a b e (Y4 n p))
    calc |pderiv4 e Kfn (Y4 n p)| *
          (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2
        = lambdaCore n *
            ((lambdaCore n)⁻¹ * (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2 *
              |pderiv4 e Kfn (Y4 n p)|) := by field_simp [ne_of_gt hΛ_pos]
      _ ≤ lambdaCore n * S.C := mul_le_mul_of_nonneg_left hmul (le_of_lt hΛ_pos)
      _ = S.C * lambdaCore n := mul_comm _ _
  obtain ⟨hJi0, hJi1, _⟩ := J4_and_derivs_bounds n a i hp_pos
  obtain ⟨hJj0, hJj1, _⟩ := J4_and_derivs_bounds n b j hp_pos
  have hJj0' : |J4 n p b j| ≤ jyDerivConst := by
    calc |J4 n p b j| ≤ jyDerivConst * neckScale n (radSq4 p) := hJj0
      _ ≤ jyDerivConst * 1 := mul_le_mul_of_nonneg_left hA_bounds.2 (by positivity)
      _ = jyDerivConst := mul_one _
  have hJj1' : ∀ d : Dir4, |pderiv4 d (fun z => J4 n z b j) p| ≤ jyDerivConst / rad4 p :=
    fun d => le_trans (hJj1 d) (div_le_div_of_nonneg_right
      (by nlinarith [hjy_ge1]) (le_of_lt hp_pos))
  let uK : Vec4 → ℝ := fun z => lamNeck n * Kfn (Y4 n z)
  let vK : Vec4 → ℝ := fun z => J4 n z a i * uK z
  let wK : Vec4 → ℝ := fun z => vK z * J4 n z b j
  have hKY_diff : DifferentiableAt ℝ (fun z => Kfn (Y4 n z)) p :=
    (hK_cd.comp ((contDiff_Y4 n).of_le one_le_two)).differentiable one_ne_zero p
  have huK_diff : DifferentiableAt ℝ uK p := hKY_diff.const_mul (lamNeck n)
  have hJi_diff : DifferentiableAt ℝ (fun z => J4 n z a i) p :=
    ((contDiff_J4 n a i).of_le one_le_two).differentiable one_ne_zero p
  have hJj_diff : DifferentiableAt ℝ (fun z => J4 n z b j) p :=
    ((contDiff_J4 n b j).of_le one_le_two).differentiable one_ne_zero p
  have hvK_diff : DifferentiableAt ℝ vK p := hJi_diff.fun_mul huK_diff
  have hwK_diff : DifferentiableAt ℝ wK p := hvK_diff.fun_mul hJj_diff
  have hchi_diff : DifferentiableAt ℝ cutoff4 p :=
    (contDiff_cutoff4 (n := 1)).differentiable one_ne_zero p
  have huK0 : |uK p| ≤ S.C * lambdaCore n / (neckScale n (radSq4 p) * rad4 p) := by
    dsimp only [uK]
    rw [abs_mul, abs_of_pos (lamNeck_pos n)]
    calc lamNeck n * |Kfn (Y4 n p)|
        ≤ lamNeck n *
            (S.C * lambdaCore n / (lamNeck n * neckScale n (radSq4 p) * rad4 p)) :=
          mul_le_mul_of_nonneg_left hK0_Y (le_of_lt (lamNeck_pos n))
      _ = S.C * lambdaCore n / (neckScale n (radSq4 p) * rad4 p) := by
          field_simp [ne_of_gt (lamNeck_pos n), ne_of_gt hA_pos, ne_of_gt hp_pos]
  have huK1 : ∀ d : Dir4,
      |pderiv4 d uK p| ≤
        4 * jyDerivConst * S.C * lambdaCore n /
          (neckScale n (radSq4 p) * (rad4 p) ^ 2) := by
    intro d
    dsimp only [uK]
    rw [pderiv4_const_mul d (lamNeck n) hKY_diff, abs_mul, abs_of_pos (lamNeck_pos n)]
    have hdY := abs_pderiv4_comp_Y4_le n hK_cd hp_pos (by positivity) hK1_Y d
    calc lamNeck n * |pderiv4 d (fun z => Kfn (Y4 n z)) p|
        ≤ lamNeck n *
            (4 * jyDerivConst * (lamNeck n * neckScale n (radSq4 p)) *
              (S.C * lambdaCore n / (lamNeck n * neckScale n (radSq4 p) * rad4 p) ^ 2)) :=
          mul_le_mul_of_nonneg_left hdY (le_of_lt (lamNeck_pos n))
      _ = 4 * jyDerivConst * S.C * lambdaCore n /
            (neckScale n (radSq4 p) * (rad4 p) ^ 2) := by
          field_simp [ne_of_gt (lamNeck_pos n), ne_of_gt hA_pos, ne_of_gt hp_pos]
  have hvK0 : |vK p| ≤ jyDerivConst * S.C * lambdaCore n / rad4 p := by
    dsimp only [vK]
    rw [abs_mul]
    calc |J4 n p a i| * |uK p|
        ≤ (jyDerivConst * neckScale n (radSq4 p)) *
            (S.C * lambdaCore n / (neckScale n (radSq4 p) * rad4 p)) :=
          mul_le_mul hJi0 huK0 (abs_nonneg _) (by positivity)
      _ = jyDerivConst * S.C * lambdaCore n / rad4 p := by
          field_simp [ne_of_gt hA_pos, ne_of_gt hp_pos]
  have hvK1 : ∀ d : Dir4,
      |pderiv4 d vK p| ≤ 5 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
    intro d
    dsimp only [vK]
    rw [pderiv4_mul d hJi_diff huK_diff]
    have habs := abs_add_le
      (J4 n p a i * pderiv4 d uK p)
      (pderiv4 d (fun z => J4 n z a i) p * uK p)
    rw [abs_mul, abs_mul] at habs
    have ht1 : |J4 n p a i| * |pderiv4 d uK p| ≤
        4 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
      calc |J4 n p a i| * |pderiv4 d uK p|
          ≤ (jyDerivConst * neckScale n (radSq4 p)) *
              (4 * jyDerivConst * S.C * lambdaCore n /
                (neckScale n (radSq4 p) * (rad4 p) ^ 2)) :=
            mul_le_mul hJi0 (huK1 d) (abs_nonneg _) (by positivity)
        _ = 4 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
            field_simp [ne_of_gt hA_pos, ne_of_gt hp_pos]
    have hJi1_A : |pderiv4 d (fun z => J4 n z a i) p| ≤
        jyDerivConst * neckScale n (radSq4 p) / rad4 p :=
      le_trans (hJi1 d) (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA_bounds.1 (by positivity)) (le_of_lt hp_pos))
    have ht2 : |pderiv4 d (fun z => J4 n z a i) p| * |uK p| ≤
        jyDerivConst * S.C * lambdaCore n / (rad4 p) ^ 2 := by
      calc |pderiv4 d (fun z => J4 n z a i) p| * |uK p|
          ≤ (jyDerivConst * neckScale n (radSq4 p) / rad4 p) *
              (S.C * lambdaCore n / (neckScale n (radSq4 p) * rad4 p)) :=
            mul_le_mul hJi1_A huK0 (abs_nonneg _) (by positivity)
        _ = jyDerivConst * S.C * lambdaCore n / (rad4 p) ^ 2 := by
            field_simp [ne_of_gt hA_pos, ne_of_gt hp_pos]
    have hsum : 4 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 +
        jyDerivConst * S.C * lambdaCore n / (rad4 p) ^ 2 ≤
        5 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
      have hEq : 4 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 +
          jyDerivConst * S.C * lambdaCore n / (rad4 p) ^ 2 =
          ((4 * jyDerivConst ^ 2 + jyDerivConst) * (S.C * lambdaCore n)) / (rad4 p) ^ 2 := by ring
      rw [hEq]
      calc ((4 * jyDerivConst ^ 2 + jyDerivConst) * (S.C * lambdaCore n)) / (rad4 p) ^ 2
          ≤ ((5 * jyDerivConst ^ 2) * (S.C * lambdaCore n)) / (rad4 p) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)) (sq_nonneg _)
        _ = 5 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by ring
    linarith
  have hwK0 : |wK p| ≤ jyDerivConst ^ 2 * S.C * lambdaCore n / rad4 p := by
    dsimp only [wK]
    rw [abs_mul]
    calc |vK p| * |J4 n p b j|
        ≤ (jyDerivConst * S.C * lambdaCore n / rad4 p) * jyDerivConst :=
          mul_le_mul hvK0 hJj0' (abs_nonneg _) (by positivity)
      _ = jyDerivConst ^ 2 * S.C * lambdaCore n / rad4 p := by ring
  have hwK1 : ∀ d : Dir4,
      |pderiv4 d wK p| ≤ 6 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
    intro d
    dsimp only [wK]
    rw [pderiv4_mul d hvK_diff hJj_diff]
    have habs := abs_add_le
      (vK p * pderiv4 d (fun z => J4 n z b j) p)
      (pderiv4 d vK p * J4 n p b j)
    rw [abs_mul (vK p), abs_mul (pderiv4 d vK p)] at habs
    have ht1 : |vK p| * |pderiv4 d (fun z => J4 n z b j) p| ≤
        jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
      calc |vK p| * |pderiv4 d (fun z => J4 n z b j) p|
          ≤ (jyDerivConst * S.C * lambdaCore n / rad4 p) * (jyDerivConst / rad4 p) :=
            mul_le_mul hvK0 (hJj1' d) (abs_nonneg _) (by positivity)
        _ = jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
            field_simp [ne_of_gt hp_pos]
    have ht2 : |pderiv4 d vK p| * |J4 n p b j| ≤
        5 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
      calc |pderiv4 d vK p| * |J4 n p b j|
          ≤ (5 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2) * jyDerivConst :=
            mul_le_mul (hvK1 d) hJj0' (abs_nonneg _) (by positivity)
        _ = 5 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 := by ring
    have hsum : jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 +
        5 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 ≤
        6 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
      have hEq : jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 +
          5 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 =
          ((jyDerivConst ^ 2 + 5 * jyDerivConst ^ 3) * (S.C * lambdaCore n)) /
            (rad4 p) ^ 2 := by ring
      rw [hEq]
      calc ((jyDerivConst ^ 2 + 5 * jyDerivConst ^ 3) * (S.C * lambdaCore n)) / (rad4 p) ^ 2
          ≤ ((6 * jyDerivConst ^ 3) * (S.C * lambdaCore n)) / (rad4 p) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg jyDerivConst])
                (by positivity))
              (sq_nonneg _)
        _ = 6 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 := by ring
    linarith
  have h1_div_ρ : 1 / rad4 p ≤ 4 / (rad4 p) ^ 2 := by
    rw [div_le_div_iff₀ hp_pos (sq_pos_of_pos hp_pos)]
    nlinarith
  let B : ℝ := 24 * tauDerivBound * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2
  have hF_eq : FK_term S n i j a b = fun z => cutoff4 z * wK z := rfl
  have h0' : |FK_term S n i j a b p| ≤ B := by
    rw [hF_eq, abs_mul]
    dsimp only [B]
    have h1 : |cutoff4 p| * |wK p| ≤ 4 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
      calc |cutoff4 p| * |wK p|
          ≤ 1 * (jyDerivConst ^ 2 * S.C * lambdaCore n / rad4 p) :=
            mul_le_mul (abs_cutoff4_le_one p) hwK0 (abs_nonneg _) zero_le_one
        _ = jyDerivConst ^ 2 * S.C * lambdaCore n * (1 / rad4 p) := by ring
        _ ≤ jyDerivConst ^ 2 * S.C * lambdaCore n * (4 / (rad4 p) ^ 2) :=
            mul_le_mul_of_nonneg_left h1_div_ρ (by positivity)
        _ = 4 * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by ring
    refine le_trans h1 ?_
    have hcoeff : 4 * jyDerivConst ^ 2 ≤ 24 * tauDerivBound * jyDerivConst ^ 3 := by
      have : 1 ≤ tauDerivBound * jyDerivConst :=
        one_le_mul_of_one_le_of_one_le htb_ge1 hjy_ge1
      nlinarith [sq_nonneg jyDerivConst]
    calc (4 * jyDerivConst ^ 2) * S.C * lambdaCore n / (rad4 p) ^ 2
        = ((4 * jyDerivConst ^ 2) * (S.C * lambdaCore n)) / (rad4 p) ^ 2 := by ring
      _ ≤ ((24 * tauDerivBound * jyDerivConst ^ 3) * (S.C * lambdaCore n)) / (rad4 p) ^ 2 :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (sq_nonneg _)
      _ = 24 * tauDerivBound * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 := by ring
  have h1' : ∀ d : Dir4, |pderiv4 d (FK_term S n i j a b) p| ≤ B := fun d => by
    rw [hF_eq, pderiv4_mul d hchi_diff hwK_diff]
    dsimp only [B]
    have habs := abs_add_le (cutoff4 p * pderiv4 d wK p) (pderiv4 d cutoff4 p * wK p)
    rw [abs_mul, abs_mul] at habs
    have ht1 : |cutoff4 p| * |pderiv4 d wK p| ≤
        6 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
      calc |cutoff4 p| * |pderiv4 d wK p|
          ≤ 1 * (6 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2) :=
            mul_le_mul (abs_cutoff4_le_one p) (hwK1 d) (abs_nonneg _) zero_le_one
        _ = 6 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 := one_mul _
    have ht2 : |pderiv4 d cutoff4 p| * |wK p| ≤
        16 * tauDerivBound * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by
      calc |pderiv4 d cutoff4 p| * |wK p|
          ≤ (4 * tauDerivBound) * (jyDerivConst ^ 2 * S.C * lambdaCore n / rad4 p) :=
            mul_le_mul (abs_pderiv4_cutoff4_le d p) hwK0 (abs_nonneg _) (by positivity)
        _ = 4 * tauDerivBound * jyDerivConst ^ 2 * S.C * lambdaCore n * (1 / rad4 p) := by ring
        _ ≤ 4 * tauDerivBound * jyDerivConst ^ 2 * S.C * lambdaCore n * (4 / (rad4 p) ^ 2) :=
            mul_le_mul_of_nonneg_left h1_div_ρ (by positivity)
        _ = 16 * tauDerivBound * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 := by ring
    have hcoeff : 6 * jyDerivConst ^ 3 + 16 * tauDerivBound * jyDerivConst ^ 2 ≤
        24 * tauDerivBound * jyDerivConst ^ 3 := by
      have h6 : jyDerivConst ^ 3 ≤ tauDerivBound * jyDerivConst ^ 3 :=
        le_mul_of_one_le_left (by positivity) htb_ge1
      have h16 : tauDerivBound * jyDerivConst ^ 2 ≤ tauDerivBound * jyDerivConst ^ 3 :=
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg jyDerivConst]) (by positivity)
      have hnn : 0 ≤ tauDerivBound * jyDerivConst ^ 3 := by positivity
      linarith
    have hsum : 6 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 +
        16 * tauDerivBound * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2 ≤ B := by
      dsimp only [B]
      calc 6 * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 +
            16 * tauDerivBound * jyDerivConst ^ 2 * S.C * lambdaCore n / (rad4 p) ^ 2
          = ((6 * jyDerivConst ^ 3 + 16 * tauDerivBound * jyDerivConst ^ 2) *
              (S.C * lambdaCore n)) / (rad4 p) ^ 2 := by ring
        _ ≤ ((24 * tauDerivBound * jyDerivConst ^ 3) * (S.C * lambdaCore n)) / (rad4 p) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (sq_nonneg _)
        _ = 24 * tauDerivBound * jyDerivConst ^ 3 * S.C * lambdaCore n / (rad4 p) ^ 2 := by ring
    linarith
  calc lift4Energy1 (FK_term S n i j a b) p
      ≤ 5 * B ^ 2 := lift4Energy1_le_of_uniform h0' h1'
    _ = 5 * (24 * tauDerivBound * jyDerivConst ^ 3 * S.C * lambdaCore n) ^ 2 /
          (rad4 p) ^ 4 := by
        dsimp only [B]
        field_simp [ne_of_gt hp_pos]

/-- **Lemma C (`FK_term` integral decay)**:
each extrinsic curvature term `FK_term S n i j a b` satisfies
`∫ lift4Energy1 (FK_term S n i j a b) ≤ C_K(S) * lambdaCore n` for all `n ≥ 1`. -/
private lemma integral_lift4Energy1_FK_term_le (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j a b : Fin 3) :
    (∫ p : Vec4, lift4Energy1 (FK_term S n i j a b) p) ≤
      unitBoxVol4 *
        (5 * S.C ^ 2 +
          8 * (80 * (24 * tauDerivBound * jyDerivConst ^ 3 * S.C) ^ 2)) *
        lambdaCore n := by
  let F := FK_term S n i j a b
  have hsupp15 := vanish_fifteen_eighths_of_seven_fourths (FK_term_supp S n i j a b)
  have hE_int : Integrable (lift4Energy1 F) volume :=
    integrable_lift4Energy1 (contDiff_FK_term S n i j a b) hsupp15
  have hvanish : ∀ p : Vec4, (2 : ℝ) ^ (K_tot n) * r0Neck n ≤ rad4 p → lift4Energy1 F p = 0 := by
    intro p hp
    rw [two_pow_K_tot_mul_r0Neck] at hp
    exact lift4Energy1_eq_zero_of_outside_two hsupp15 (outside_two_of_four_le_rad4 hp)
  let M_core : ℝ := 5 * (S.C * lambdaCore n * (muNeck n) ^ 2) ^ 2
  let cMK : ℝ := 24 * tauDerivBound * jyDerivConst ^ 3 * S.C
  let M : ℕ → ℝ := fun k => 5 * (cMK * lambdaCore n) ^ 2 / ((2 : ℝ) ^ k * r0Neck n) ^ 4
  have hshell : ∀ k < K_tot n, ∀ p : Vec4,
      (2 : ℝ) ^ k * r0Neck n ≤ rad4 p → rad4 p < (2 : ℝ) ^ (k + 1) * r0Neck n →
        lift4Energy1 F p ≤ M k := by
    intro k hk p hlo hhi
    have hRk_pos : 0 < (2 : ℝ) ^ k * r0Neck n := mul_pos (pow_pos zero_lt_two k) (r0Neck_pos n)
    by_cases hk4 : k < 4 * n
    · refine le_trans (FK_term_coreII_shell_bound S hn i j a b hk4 hlo hhi) ?_
      dsimp only [M, cMK]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have hC_le : S.C ≤ 24 * tauDerivBound * jyDerivConst ^ 3 * S.C := by
        have h1 : 1 ≤ 24 * (tauDerivBound * jyDerivConst ^ 3) := by
          have hp1 : 1 ≤ tauDerivBound * jyDerivConst ^ 3 :=
            one_le_mul_of_one_le_of_one_le one_le_tauDerivBound (one_le_pow₀ one_le_jyDerivConst)
          linarith
        calc S.C = 1 * S.C := (one_mul _).symm
          _ ≤ (24 * (tauDerivBound * jyDerivConst ^ 3)) * S.C :=
              mul_le_mul_of_nonneg_right h1 (by linarith [S.C_ge_one])
          _ = 24 * tauDerivBound * jyDerivConst ^ 3 * S.C := by ring
      have hsq : (S.C * lambdaCore n) ^ 2 ≤
          (24 * tauDerivBound * jyDerivConst ^ 3 * S.C * lambdaCore n) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (by linarith [S.C_ge_one]) (le_of_lt (lambdaCore_pos n)))
          (mul_le_mul_of_nonneg_right hC_le (le_of_lt (lambdaCore_pos n))) 2
      linarith
    · push Not at hk4
      have hr1_le_p : r1Neck n ≤ rad4 p := by
        refine le_trans ?_ hlo
        rw [r1Neck_eq_pow_mul_r0Neck]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hk4)
          (le_of_lt (r0Neck_pos n))
      have hp_le_4 : rad4 p ≤ 4 := by
        have hle_K : (2 : ℝ) ^ (k + 1) * r0Neck n ≤ (2 : ℝ) ^ (K_tot n) * r0Neck n :=
          mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ one_le_two (Nat.succ_le_of_lt hk)) (le_of_lt (r0Neck_pos n))
        rw [two_pow_K_tot_mul_r0Neck] at hle_K
        linarith
      refine le_trans (FK_term_neckOuter_pointwise_bound S n i j a b hr1_le_p hp_le_4) ?_
      have hnum_nn : 0 ≤ 5 * (cMK * lambdaCore n) ^ 2 := by positivity
      exact div_le_div_of_nonneg_left hnum_nn (pow_pos hRk_pos 4)
        (pow_le_pow_left₀ (le_of_lt hRk_pos) hlo 4)
  have hdyad := integral_le_dyadic_rad4_shells hE_int (r0Neck_pos n) (K_tot n)
    hvanish (by positivity)
    (fun p hp => FK_term_core0_bound S hn i j a b hp)
    (fun _ _ => by positivity) hshell
  have hΛ_pos : 0 < lambdaCore n := lambdaCore_pos n
  have hΛ_le_one : lambdaCore n ≤ 1 := by
    unfold lambdaCore; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hcore_term : M_core * (r0Neck n) ^ 4 ≤ 5 * S.C ^ 2 * lambdaCore n := by
    dsimp only [M_core]
    have h1 : 5 * (S.C * lambdaCore n * (muNeck n) ^ 2) ^ 2 * (r0Neck n) ^ 4 =
        5 * S.C ^ 2 * (lambdaCore n) ^ 2 * (muNeck n * r0Neck n) ^ 4 := by ring
    rw [h1, muNeck_mul_r0Neck, one_pow, mul_one]
    have hΛ2 : (lambdaCore n) ^ 2 ≤ lambdaCore n :=
      pow_le_of_le_one (le_of_lt hΛ_pos) hΛ_le_one two_ne_zero
    exact mul_le_mul_of_nonneg_left hΛ2 (by positivity)
  have hsum_le : (∑ k ∈ Finset.range (K_tot n), 16 * M k * ((2 : ℝ) ^ k * r0Neck n) ^ 4) ≤
      8 * (80 * cMK ^ 2) * lambdaCore n := by
    have hterm : ∀ k ∈ Finset.range (K_tot n),
        16 * M k * ((2 : ℝ) ^ k * r0Neck n) ^ 4 =
          (80 * cMK ^ 2) * (lambdaCore n) ^ 2 := by
      intro k _
      dsimp only [M]
      have hr0_ne : r0Neck n ≠ 0 := ne_of_gt (r0Neck_pos n)
      have h2k_ne : (2 : ℝ) ^ k ≠ 0 := by positivity
      field_simp [hr0_ne, h2k_ne]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (K_tot n : ℝ) * (80 * cMK ^ 2 * (lambdaCore n) ^ 2)
        = (80 * cMK ^ 2) * ((K_tot n : ℝ) * (lambdaCore n) ^ 2) := by ring
      _ ≤ (80 * cMK ^ 2) * (8 * lambdaCore n) :=
          mul_le_mul_of_nonneg_left (K_tot_mul_lambdaCore_sq_le n) (by positivity)
      _ = 8 * (80 * cMK ^ 2) * lambdaCore n := by ring
  calc (∫ p : Vec4, lift4Energy1 F p)
      ≤ unitBoxVol4 *
          (5 * S.C ^ 2 * lambdaCore n + 8 * (80 * cMK ^ 2) * lambdaCore n) :=
        le_trans hdyad (mul_le_mul_of_nonneg_left (add_le_add hcore_term hsum_le)
          unitBoxVol4_nonneg)
    _ = unitBoxVol4 *
          (5 * S.C ^ 2 +
            8 * (80 * (24 * tauDerivBound * jyDerivConst ^ 3 * S.C) ^ 2)) *
          lambdaCore n := by
        dsimp only [cMK]; ring

/-! ### 6. Full 4D-lifted slice assembly and `H^{3/2}(B(0, 1)) × H^{1/2}(B(0, 1))` compression -/

private def FG_lift (S : SeedDecay4) (n : ℕ) (i j : Fin 3) (p : Vec4) : ℝ :=
  (∑ a : Fin 3, FG1_term n i j a p) +
    ∑ ab : Fin 3 × Fin 3, FG2_term S n i j ab.1 ab.2 p

private def FK_lift (S : SeedDecay4) (n : ℕ) (i j : Fin 3) (p : Vec4) : ℝ :=
  ∑ ab : Fin 3 × Fin 3, FK_term S n i j ab.1 ab.2 p

private lemma contDiff_FG_lift (S : SeedDecay4) (n : ℕ) (i j : Fin 3) :
    ContDiff ℝ 2 (FG_lift S n i j) :=
  (ContDiff.sum fun a _ => contDiff_FG1_term n i j a).add
    (ContDiff.sum fun ab _ => contDiff_FG2_term S n i j ab.1 ab.2)

private lemma FG_lift_supp (S : SeedDecay4) (n : ℕ) (i j : Fin 3) :
    ∀ p : Vec4, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| → FG_lift S n i j p = 0 := by
  intro p hp
  unfold FG_lift
  rw [Finset.sum_eq_zero (fun a _ => FG1_term_supp n i j a p hp),
      Finset.sum_eq_zero (fun ab _ => FG2_term_supp S n i j ab.1 ab.2 p hp),
      add_zero]

private lemma contDiff_FK_lift (S : SeedDecay4) (n : ℕ) (i j : Fin 3) :
    ContDiff ℝ 1 (FK_lift S n i j) :=
  ContDiff.sum fun ab _ => contDiff_FK_term S n i j ab.1 ab.2

private lemma FK_lift_supp (S : SeedDecay4) (n : ℕ) (i j : Fin 3) :
    ∀ p : Vec4, (7 / 4 : ℝ) ≤ ‖p.1‖ ∨ (7 / 4 : ℝ) ≤ |p.2| → FK_lift S n i j p = 0 := by
  intro p hp
  unfold FK_lift
  exact Finset.sum_eq_zero fun ab _ => FK_term_supp S n i j ab.1 ab.2 p hp

private lemma Y4_slice_eq_neckDiffeo3 (n : ℕ) (x : Vec3) :
    Y4 n (x, 0) = (neckDiffeo3 n x, 0) := by
  unfold Y4 neckDiffeo3 radSq4
  ext k
  · simp
  · simp

private lemma jacobianMat3_neckDiffeo3_eq_J4_slice (n : ℕ) (x : Vec3) (a b : Fin 3) :
    jacobianMat3 (neckDiffeo3 n) x a b = lamNeck n * J4 n (x, 0) a b := by
  rw [jacobianMat3_neckDiffeo3]
  unfold J4 radSq4 coord4
  simp

private lemma FG_lift_eqOn_unitBall3 (S : SeedDecay4) (n : ℕ) (i j : Fin 3) :
    Set.EqOn (fun x : Vec3 => FG_lift S n i j (x, 0))
      (fun x : Vec3 => (gNeck n S.gSeed - euclidMetric3) x i j)
      (Metric.ball (0 : Vec3) 1) := by
  intro x hx
  dsimp only
  have hchi : cutoff4 (x, 0) = 1 := cutoff4_eq_one_on_unitBall3 hx
  have hY : Y4 n (x, 0) = (neckDiffeo3 n x, 0) := Y4_slice_eq_neckDiffeo3 n x
  have hG : S.G4 (Y4 n (x, 0)) = S.gSeed (neckDiffeo3 n x) := by rw [hY, S.G4_slice]
  have hL_ne : lamNeck n ≠ 0 := ne_of_gt (lamNeck_pos n)
  have hRHS : (gNeck n S.gSeed - euclidMetric3) x i j =
      (∑ a : Fin 3, ∑ b : Fin 3,
        J4 n (x, 0) a i * S.gSeed (neckDiffeo3 n x) a b * J4 n (x, 0) b j) -
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    change gNeck n S.gSeed x i j - euclidMetric3 x i j = _
    unfold gNeck euclidMetric3
    rw [Matrix.smul_apply, smul_eq_mul, pullbackSym2_3_apply]
    congr 1
    simp_rw [jacobianMat3_neckDiffeo3_eq_J4_slice]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp [hL_ne]
  rw [hRHS]
  unfold FG_lift FG1_term FG2_term
  simp only [hchi, hG, one_mul]
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma FK_lift_eqOn_unitBall3 (S : SeedDecay4) (n : ℕ) (i j : Fin 3) :
    Set.EqOn (fun x : Vec3 => FK_lift S n i j (x, 0))
      (fun x : Vec3 => kNeck n S.kSeed x i j)
      (Metric.ball (0 : Vec3) 1) := by
  intro x hx
  dsimp only
  have hchi : cutoff4 (x, 0) = 1 := cutoff4_eq_one_on_unitBall3 hx
  have hY : Y4 n (x, 0) = (neckDiffeo3 n x, 0) := Y4_slice_eq_neckDiffeo3 n x
  have hK : S.K4 (Y4 n (x, 0)) = S.kSeed (neckDiffeo3 n x) := by rw [hY, S.K4_slice]
  have hL_ne : lamNeck n ≠ 0 := ne_of_gt (lamNeck_pos n)
  unfold FK_lift FK_term kNeck
  simp only [hchi, hK, one_mul, Matrix.smul_apply, smul_eq_mul, pullbackSym2_3_apply,
    jacobianMat3_neckDiffeo3_eq_J4_slice]
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  field_simp [hL_ne]

private def CG_seed (S : SeedDecay4) : ℝ :=
  18 * (unitBoxVol4 * (1 + 400 * (4 * jyDerivConst ^ 2 + 1) ^ 2)) +
    162 *
      (unitBoxVol4 *
        (25 * S.C ^ 2 +
          8 * (102400 * (368640 * tauDerivBound * jyDerivConst ^ 4 * S.C) ^ 2)))

private def CK_seed (S : SeedDecay4) : ℝ :=
  81 *
    (unitBoxVol4 *
      (5 * S.C ^ 2 +
        8 * (80 * (24 * tauDerivBound * jyDerivConst ^ 3 * S.C) ^ 2)))

private lemma CG_seed_nonneg (S : SeedDecay4) : 0 ≤ CG_seed S := by
  unfold CG_seed
  have := unitBoxVol4_nonneg
  positivity

private lemma CK_seed_nonneg (S : SeedDecay4) : 0 ≤ CK_seed S := by
  unfold CK_seed
  have := unitBoxVol4_nonneg
  positivity

private lemma integral_lift4Energy2_FG_lift_le (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j : Fin 3) :
    (∫ p : Vec4, lift4Energy2 (FG_lift S n i j) p) ≤ CG_seed S * lambdaCore n := by
  let U1 : Vec4 → ℝ := fun p => ∑ a : Fin 3, FG1_term n i j a p
  let U2 : Vec4 → ℝ := fun p => ∑ ab : Fin 3 × Fin 3, FG2_term S n i j ab.1 ab.2 p
  have hU1_cd : ContDiff ℝ 2 U1 := ContDiff.sum fun a _ => contDiff_FG1_term n i j a
  have hU2_cd : ContDiff ℝ 2 U2 := ContDiff.sum fun ab _ => contDiff_FG2_term S n i j ab.1 ab.2
  have hFG_int : Integrable (lift4Energy2 (FG_lift S n i j)) volume :=
    integrable_lift4Energy2 (contDiff_FG_lift S n i j) (FG_lift_supp S n i j)
  have h1_int : ∀ a : Fin 3, Integrable (lift4Energy2 (FG1_term n i j a)) volume :=
    fun a => integrable_lift4Energy2 (contDiff_FG1_term n i j a) (FG1_term_supp n i j a)
  have h2_int : ∀ ab : Fin 3 × Fin 3,
      Integrable (lift4Energy2 (FG2_term S n i j ab.1 ab.2)) volume :=
    fun ab => integrable_lift4Energy2 (contDiff_FG2_term S n i j ab.1 ab.2)
      (FG2_term_supp S n i j ab.1 ab.2)
  let dom : Vec4 → ℝ := fun p =>
    6 * (∑ a : Fin 3, lift4Energy2 (FG1_term n i j a) p) +
      18 * (∑ ab : Fin 3 × Fin 3, lift4Energy2 (FG2_term S n i j ab.1 ab.2) p)
  have hdom_int : Integrable dom volume :=
    ((integrable_finsetSum _ fun a _ => h1_int a).const_mul 6).add
      ((integrable_finsetSum _ fun ab _ => h2_int ab).const_mul 18)
  have hc3_nat : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have hc3 : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by exact_mod_cast hc3_nat
  have hc9_nat : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
  have hc9 : ((Finset.univ : Finset (Fin 3 × Fin 3)).card : ℝ) = 9 := by exact_mod_cast hc9_nat
  have hpw : ∀ p : Vec4, lift4Energy2 (FG_lift S n i j) p ≤ dom p := by
    intro p
    have hadd := lift4Energy2_add_le hU1_cd hU2_cd p
    have hs1 := lift4Energy2_finset_sum_le (Finset.univ : Finset (Fin 3))
      (fun a _ => contDiff_FG1_term n i j a) p
    have hs2 := lift4Energy2_finset_sum_le (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun ab _ => contDiff_FG2_term S n i j ab.1 ab.2) p
    rw [hc3] at hs1
    rw [hc9] at hs2
    change lift4Energy2 (fun z => U1 z + U2 z) p ≤ dom p
    dsimp only [dom]
    linarith
  have hint_le : (∫ p : Vec4, lift4Energy2 (FG_lift S n i j) p) ≤ ∫ p : Vec4, dom p :=
    integral_mono hFG_int hdom_int hpw
  have hdom_eq : (∫ p : Vec4, dom p) =
      6 * (∑ a : Fin 3, ∫ p : Vec4, lift4Energy2 (FG1_term n i j a) p) +
        18 * (∑ ab : Fin 3 × Fin 3, ∫ p : Vec4, lift4Energy2 (FG2_term S n i j ab.1 ab.2) p) := by
    dsimp only [dom]
    rw [integral_add
          ((integrable_finsetSum _ fun a _ => h1_int a).const_mul 6)
          ((integrable_finsetSum _ fun ab _ => h2_int ab).const_mul 18),
        integral_const_mul, integral_const_mul,
        integral_finsetSum _ (fun a _ => h1_int a),
        integral_finsetSum _ (fun ab _ => h2_int ab)]
  let B1 := unitBoxVol4 * (1 + 400 * (4 * jyDerivConst ^ 2 + 1) ^ 2)
  let B2 := unitBoxVol4 *
    (25 * S.C ^ 2 +
      8 * (102400 * (368640 * tauDerivBound * jyDerivConst ^ 4 * S.C) ^ 2))
  have hsum1 : (∑ a : Fin 3, ∫ p : Vec4, lift4Energy2 (FG1_term n i j a) p) ≤
      3 * (B1 * lambdaCore n) := by
    calc (∑ a : Fin 3, ∫ p : Vec4, lift4Energy2 (FG1_term n i j a) p)
        ≤ ∑ _a : Fin 3, B1 * lambdaCore n :=
          Finset.sum_le_sum fun a _ => integral_lift4Energy2_FG1_term_le hn i j a
      _ = 3 * (B1 * lambdaCore n) := by rw [Finset.sum_const, nsmul_eq_mul, hc3]
  have hsum2 : (∑ ab : Fin 3 × Fin 3, ∫ p : Vec4, lift4Energy2 (FG2_term S n i j ab.1 ab.2) p) ≤
      9 * (B2 * lambdaCore n) := by
    calc (∑ ab : Fin 3 × Fin 3, ∫ p : Vec4, lift4Energy2 (FG2_term S n i j ab.1 ab.2) p)
        ≤ ∑ _ab : Fin 3 × Fin 3, B2 * lambdaCore n :=
          Finset.sum_le_sum fun ab _ => integral_lift4Energy2_FG2_term_le S hn i j ab.1 ab.2
      _ = 9 * (B2 * lambdaCore n) := by rw [Finset.sum_const, nsmul_eq_mul, hc9]
  rw [hdom_eq] at hint_le
  unfold CG_seed
  dsimp only [B1, B2] at hsum1 hsum2
  linarith

private lemma integral_lift4Energy1_FK_lift_le (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n)
    (i j : Fin 3) :
    (∫ p : Vec4, lift4Energy1 (FK_lift S n i j) p) ≤ CK_seed S * lambdaCore n := by
  have hFK_int : Integrable (lift4Energy1 (FK_lift S n i j)) volume :=
    integrable_lift4Energy1 (contDiff_FK_lift S n i j)
      (vanish_fifteen_eighths_of_seven_fourths (FK_lift_supp S n i j))
  have ht_int : ∀ ab : Fin 3 × Fin 3,
      Integrable (lift4Energy1 (FK_term S n i j ab.1 ab.2)) volume :=
    fun ab => integrable_lift4Energy1 (contDiff_FK_term S n i j ab.1 ab.2)
      (vanish_fifteen_eighths_of_seven_fourths (FK_term_supp S n i j ab.1 ab.2))
  let dom : Vec4 → ℝ := fun p =>
    9 * ∑ ab : Fin 3 × Fin 3, lift4Energy1 (FK_term S n i j ab.1 ab.2) p
  have hdom_int : Integrable dom volume :=
    (integrable_finsetSum _ fun ab _ => ht_int ab).const_mul 9
  have hc9_nat : (Finset.univ : Finset (Fin 3 × Fin 3)).card = 9 := by decide
  have hc9 : ((Finset.univ : Finset (Fin 3 × Fin 3)).card : ℝ) = 9 := by exact_mod_cast hc9_nat
  have hpw : ∀ p : Vec4, lift4Energy1 (FK_lift S n i j) p ≤ dom p := by
    intro p
    have hs := lift4Energy1_finset_sum_le (Finset.univ : Finset (Fin 3 × Fin 3))
      (fun ab _ => contDiff_FK_term S n i j ab.1 ab.2) p
    rw [hc9] at hs
    exact hs
  have hint_le : (∫ p : Vec4, lift4Energy1 (FK_lift S n i j) p) ≤ ∫ p : Vec4, dom p :=
    integral_mono hFK_int hdom_int hpw
  have hdom_eq : (∫ p : Vec4, dom p) =
      9 * ∑ ab : Fin 3 × Fin 3, ∫ p : Vec4, lift4Energy1 (FK_term S n i j ab.1 ab.2) p := by
    dsimp only [dom]
    rw [integral_const_mul, integral_finsetSum _ (fun ab _ => ht_int ab)]
  let BK := unitBoxVol4 *
    (5 * S.C ^ 2 +
      8 * (80 * (24 * tauDerivBound * jyDerivConst ^ 3 * S.C) ^ 2))
  have hsum : (∑ ab : Fin 3 × Fin 3, ∫ p : Vec4, lift4Energy1 (FK_term S n i j ab.1 ab.2) p) ≤
      9 * (BK * lambdaCore n) := by
    calc (∑ ab : Fin 3 × Fin 3, ∫ p : Vec4, lift4Energy1 (FK_term S n i j ab.1 ab.2) p)
        ≤ ∑ _ab : Fin 3 × Fin 3, BK * lambdaCore n :=
          Finset.sum_le_sum fun ab _ => integral_lift4Energy1_FK_term_le S hn i j ab.1 ab.2
      _ = 9 * (BK * lambdaCore n) := by rw [Finset.sum_const, nsmul_eq_mul, hc9]
  rw [hdom_eq] at hint_le
  unfold CK_seed
  dsimp only [BK] at hsum
  linarith

private lemma contDiff_infty_deriv_neckScale (n : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (deriv (neckScale n)) := by
  rw [contDiff_infty]
  intro m
  have hc : ContDiff ℝ ((m : ℕ∞ω) + 1) (neckScale n) := by
    simpa using (contDiff_neckScale n (k := ((m + 1 : ℕ) : ℕ∞))).of_le le_rfl
  exact (contDiff_succ_iff_deriv.mp hc).2.2

private lemma contDiff_infty_jacobianMat3_neckDiffeo3 (n : ℕ) (a b : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => jacobianMat3 (neckDiffeo3 n) x a b) := by
  have hfn : (fun x : Vec3 => jacobianMat3 (neckDiffeo3 n) x a b) =
      fun x : Vec3 =>
        lamNeck n *
          (neckScale n (‖x‖ ^ 2) * (if a = b then 1 else 0) +
            2 * deriv (neckScale n) (‖x‖ ^ 2) * coordCLM3 a x * coordCLM3 b x) :=
    funext fun x => jacobianMat3_neckDiffeo3 n x a b
  rw [hfn]
  have hA : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => neckScale n (‖x‖ ^ 2)) :=
    (contDiff_neckScale n).comp contDiff_vec3_norm_sq
  have hdA : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => deriv (neckScale n) (‖x‖ ^ 2)) :=
    (contDiff_infty_deriv_neckScale n).comp contDiff_vec3_norm_sq
  exact contDiff_const.mul
    ((hA.mul contDiff_const).add
      (((contDiff_const.mul hdA).mul (coordCLM3 a).contDiff).mul (coordCLM3 b).contDiff))

lemma contDiff_infty_gNeck_entry (S : SeedDecay4) (n : ℕ) (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => gNeck n S.gSeed x i j) := by
  have hfn : (fun x : Vec3 => gNeck n S.gSeed x i j) =
      fun x : Vec3 => (((lamNeck n)⁻¹) ^ 2) *
        ∑ a : Fin 3, ∑ b : Fin 3,
          jacobianMat3 (neckDiffeo3 n) x a i *
            S.gSeed (neckDiffeo3 n x) a b *
            jacobianMat3 (neckDiffeo3 n) x b j := by
    ext x
    unfold gNeck
    rw [Matrix.smul_apply, smul_eq_mul, pullbackSym2_3_apply]
  rw [hfn]
  exact contDiff_const.mul
    (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      ((contDiff_infty_jacobianMat3_neckDiffeo3 n a i).mul
        ((S.g_smooth a b).comp (contDiff_neckDiffeo3 n))).mul
        (contDiff_infty_jacobianMat3_neckDiffeo3 n b j))

lemma contDiff_infty_kNeck_entry (S : SeedDecay4) (n : ℕ) (i j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => kNeck n S.kSeed x i j) := by
  have hfn : (fun x : Vec3 => kNeck n S.kSeed x i j) =
      fun x : Vec3 => ((lamNeck n)⁻¹) *
        ∑ a : Fin 3, ∑ b : Fin 3,
          jacobianMat3 (neckDiffeo3 n) x a i *
            S.kSeed (neckDiffeo3 n x) a b *
            jacobianMat3 (neckDiffeo3 n) x b j := by
    ext x
    unfold kNeck
    rw [Matrix.smul_apply, smul_eq_mul, pullbackSym2_3_apply]
  rw [hfn]
  exact contDiff_const.mul
    (ContDiff.sum fun a _ => ContDiff.sum fun b _ =>
      ((contDiff_infty_jacobianMat3_neckDiffeo3 n a i).mul
        ((S.k_smooth a b).comp (contDiff_neckDiffeo3 n))).mul
        (contDiff_infty_jacobianMat3_neckDiffeo3 n b j))

/-- Quantitative `O(2^{-n/2})` decay of
`‖g_n - e‖_{H^{3/2}(B(0, 1))} + ‖k_n‖_{H^{1/2}(B(0, 1))}` for any `S : SeedLift4` and `n ≥ 1`. -/
private theorem compressed_restrict_norm_bound (S : SeedDecay4) {n : ℕ} (hn : 1 ≤ n) :
    (∀ i j : Fin 3,
      MemH32Restrict3 (Metric.ball (0 : Vec3) 1)
        (fun x => (gNeck n S.gSeed - euclidMetric3) x i j)) ∧
    (∀ i j : Fin 3,
      MemH12Restrict3 (Metric.ball (0 : Vec3) 1)
        (fun x => kNeck n S.kSeed x i j)) ∧
    sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (gNeck n S.gSeed - euclidMetric3) +
      sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) (kNeck n S.kSeed) ≤
        (9 * Real.sqrt (CG_seed S) + 9 * Real.sqrt (CK_seed S)) *
          Real.sqrt (lambdaCore n) := by
  have hG_entry : ∀ i j : Fin 3,
      MemH32Restrict3 (Metric.ball (0 : Vec3) 1)
          (fun x => (gNeck n S.gSeed - euclidMetric3) x i j) ∧
        h32RestrictNorm3 (Metric.ball (0 : Vec3) 1)
          (fun x => (gNeck n S.gSeed - euclidMetric3) x i j) ≤
            Real.sqrt (CG_seed S) * Real.sqrt (lambdaCore n) := by
    intro i j
    obtain ⟨hmem, hsq⟩ := memH32_3_of_lift4
      (contDiff_FG_lift S n i j) (FG_lift_supp S n i j)
    have heq := FG_lift_eqOn_unitBall3 S n i j
    have hint := integral_lift4Energy2_FG_lift_le S hn i j
    refine ⟨⟨_, hmem, heq⟩, ?_⟩
    calc h32RestrictNorm3 (Metric.ball (0 : Vec3) 1)
            (fun x => (gNeck n S.gSeed - euclidMetric3) x i j)
        ≤ h32Norm3 (fun x => FG_lift S n i j (x, 0)) := h32RestrictNorm3_le_of_eqOn hmem heq
      _ ≤ Real.sqrt (CG_seed S * lambdaCore n) :=
          Real.sqrt_le_sqrt (le_trans hsq hint)
      _ = Real.sqrt (CG_seed S) * Real.sqrt (lambdaCore n) :=
          Real.sqrt_mul (CG_seed_nonneg S) _
  have hK_entry : ∀ i j : Fin 3,
      MemH12Restrict3 (Metric.ball (0 : Vec3) 1)
          (fun x => kNeck n S.kSeed x i j) ∧
        h12RestrictNorm3 (Metric.ball (0 : Vec3) 1)
          (fun x => kNeck n S.kSeed x i j) ≤
            Real.sqrt (CK_seed S) * Real.sqrt (lambdaCore n) := by
    intro i j
    obtain ⟨hmem, hsq⟩ := memH12_3_of_lift4
      (contDiff_FK_lift S n i j)
      (vanish_fifteen_eighths_of_seven_fourths (FK_lift_supp S n i j))
    have heq := FK_lift_eqOn_unitBall3 S n i j
    have hint := integral_lift4Energy1_FK_lift_le S hn i j
    refine ⟨⟨_, hmem, heq⟩, ?_⟩
    calc h12RestrictNorm3 (Metric.ball (0 : Vec3) 1) (fun x => kNeck n S.kSeed x i j)
        ≤ h12Norm3 (fun x => FK_lift S n i j (x, 0)) := h12RestrictNorm3_le_of_eqOn hmem heq
      _ ≤ Real.sqrt (CK_seed S * lambdaCore n) :=
          Real.sqrt_le_sqrt (le_trans hsq hint)
      _ = Real.sqrt (CK_seed S) * Real.sqrt (lambdaCore n) :=
          Real.sqrt_mul (CK_seed_nonneg S) _
  refine ⟨fun i j => (hG_entry i j).1, fun i j => (hK_entry i j).1, ?_⟩
  have hc3_nat : (Finset.univ : Finset (Fin 3)).card = 3 := by decide
  have hc3 : ((Finset.univ : Finset (Fin 3)).card : ℝ) = 3 := by exact_mod_cast hc3_nat
  have hsumG : sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1)
      (gNeck n S.gSeed - euclidMetric3) ≤
      9 * (Real.sqrt (CG_seed S) * Real.sqrt (lambdaCore n)) := by
    unfold sym2H32RestrictNorm3
    calc (∑ i : Fin 3, ∑ j : Fin 3,
          h32RestrictNorm3 (Metric.ball (0 : Vec3) 1)
            (fun x => (gNeck n S.gSeed - euclidMetric3) x i j))
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
            Real.sqrt (CG_seed S) * Real.sqrt (lambdaCore n) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hG_entry i j).2
      _ = 9 * (Real.sqrt (CG_seed S) * Real.sqrt (lambdaCore n)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hc3]
          ring
  have hsumK : sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) (kNeck n S.kSeed) ≤
      9 * (Real.sqrt (CK_seed S) * Real.sqrt (lambdaCore n)) := by
    unfold sym2H12RestrictNorm3
    calc (∑ i : Fin 3, ∑ j : Fin 3,
          h12RestrictNorm3 (Metric.ball (0 : Vec3) 1) (fun x => kNeck n S.kSeed x i j))
        ≤ ∑ _i : Fin 3, ∑ _j : Fin 3,
            Real.sqrt (CK_seed S) * Real.sqrt (lambdaCore n) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hK_entry i j).2
      _ = 9 * (Real.sqrt (CK_seed S) * Real.sqrt (lambdaCore n)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, hc3]
          ring
  linarith

/-- **Seed-to-counterexample compression theorem**:
from any `S : SeedLift4`, for every `ε > 0` there exist globally `C^∞` smooth 3D Einstein vacuum
initial data `(g, k)` on all of `ℝ³` and a radius `0 < r < 1` such that the explicit `C^∞` smooth
connected compact embedded round `2`-sphere `roundSphere3 r hr` (`{x ∈ ℝ³ | ‖x‖ = r} ⊂ B(0, 1)`)
is a trapped surface for `(g, k)` inside `B(0, 1)` while satisfying
`‖g - e‖_{H^{3/2}(B(0, 1))} + ‖k‖_{H^{1/2}(B(0, 1))} < ε`. -/
theorem exists_compressed_vacuum_trapped_surface (S : SeedLift4) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g k : Sym2Field3) (r : ℝ) (hr : 0 < r),
      r < 1 ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => g x i j)) ∧
      (∀ i j : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec3 => k x i j)) ∧
      SatisfiesVacuumConstraints3 g k Set.univ ∧
      IsTrappedSurface3 g k (roundSphere3 r hr) (Metric.ball (0 : Vec3) 1) ∧
      (∀ i j : Fin 3,
        MemH32Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => (g - euclidMetric3) x i j)) ∧
      (∀ i j : Fin 3,
        MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => k x i j)) ∧
      sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (g - euclidMetric3) +
        sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) k < ε := by
  let Ctot : ℝ := 9 * Real.sqrt (CG_seed S) + 9 * Real.sqrt (CK_seed S)
  have hCtot_nn : 0 ≤ Ctot := by dsimp only [Ctot]; positivity
  let m : ℕ := Nat.ceil ((Ctot + 1) / ε) + 1
  let n : ℕ := 2 * m
  have hn : 1 ≤ n := by dsimp only [n, m]; omega
  obtain ⟨hmemG, hmemK, hnorm⟩ := compressed_restrict_norm_bound S hn
  obtain ⟨hr_lt_one, htrap⟩ := isTrappedSurface3_gNeck_kNeck hn S.core_g S.core_k
  have hvac := satisfiesVacuumConstraints3_gNeck_kNeck n
    (fun p q => ((S.g_smooth p q).of_le (by simp)))
    (fun p q => ((S.k_smooth p q).of_le (by simp)))
    S.vac
  have hsqrt_n : Real.sqrt (lambdaCore n) = ((2 : ℝ) ^ m)⁻¹ := by
    dsimp only [n]
    unfold lambdaCore
    have hpow : ((2 : ℝ) ^ (2 * m))⁻¹ = (((2 : ℝ) ^ m)⁻¹) ^ 2 := by
      have h2m : (2 : ℝ) ^ (2 * m) = ((2 : ℝ) ^ m) ^ 2 := by
        rw [← pow_mul]; congr 1; omega
      rw [h2m, inv_pow]
    rw [hpow, Real.sqrt_sq (by positivity)]
  have hpow_gt : (Ctot + 1) / ε < (2 : ℝ) ^ m := by
    have hceil : (Ctot + 1) / ε ≤ (Nat.ceil ((Ctot + 1) / ε) : ℝ) := Nat.le_ceil _
    have hm_gt : (Nat.ceil ((Ctot + 1) / ε) : ℝ) < (m : ℝ) := by
      dsimp only [m]; push_cast; linarith
    have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast (Nat.lt_two_pow_self : m < 2 ^ m)
    linarith
  have hlt_ε : Ctot * ((2 : ℝ) ^ m)⁻¹ < ε := by
    have h1 : Ctot + 1 < (2 : ℝ) ^ m * ε := by
      rwa [div_lt_iff₀ hε] at hpow_gt
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    rw [← div_eq_mul_inv, div_lt_iff₀ h2pos]
    linarith
  refine ⟨gNeck n S.gSeed, kNeck n S.kSeed,
    trappedRadiusNeck n, trappedRadiusNeck_pos n, hr_lt_one,
    contDiff_infty_gNeck_entry S n, contDiff_infty_kNeck_entry S n,
    hvac, htrap, hmemG, hmemK, ?_⟩
  rw [hsqrt_n] at hnorm
  exact lt_of_le_of_lt hnorm hlt_ε

/-- Quantitative `O(2^{-n/2})` global `H^{3/2}(ℝ³)` and `H^{1/2}(ℝ³)` bounds for the spatially
cutoff local neck perturbations `x ↦ cutoff4 (x, 0) * ((gNeck n S.gSeed - euclidMetric3) x i j)`
and `x ↦ cutoff4 (x, 0) * kNeck n S.kSeed x i j`, together with the open-ball `B(0, 1)`
restriction-norm bound for `(gNeck n S.gSeed, kNeck n S.kSeed)`. -/
theorem exists_cutoff_neck_local_bounds (S : SeedDecay4) :
    ∃ C_loc : ℝ, 0 ≤ C_loc ∧
      ∀ {n : ℕ}, 1 ≤ n →
        (∀ i j : Fin 3,
          MemH32_3 (fun x : Vec3 =>
            cutoff4 (x, 0) * ((gNeck n S.gSeed - euclidMetric3) x i j)) ∧
          h32Norm3 (fun x : Vec3 =>
            cutoff4 (x, 0) * ((gNeck n S.gSeed - euclidMetric3) x i j)) ≤
              C_loc * Real.sqrt (lambdaCore n) ∧
          MemH12_3 (fun x : Vec3 => cutoff4 (x, 0) * kNeck n S.kSeed x i j) ∧
          h12Norm3 (fun x : Vec3 => cutoff4 (x, 0) * kNeck n S.kSeed x i j) ≤
            C_loc * Real.sqrt (lambdaCore n)) ∧
        (∀ i j : Fin 3,
          MemH32Restrict3 (Metric.ball (0 : Vec3) 1)
            (fun x => (gNeck n S.gSeed - euclidMetric3) x i j)) ∧
        (∀ i j : Fin 3,
          MemH12Restrict3 (Metric.ball (0 : Vec3) 1) (fun x => kNeck n S.kSeed x i j)) ∧
        sym2H32RestrictNorm3 (Metric.ball (0 : Vec3) 1) (gNeck n S.gSeed - euclidMetric3) +
          sym2H12RestrictNorm3 (Metric.ball (0 : Vec3) 1) (kNeck n S.kSeed) ≤
            C_loc * Real.sqrt (lambdaCore n) := by
  let C_loc : ℝ := 9 * Real.sqrt (CG_seed S) + 9 * Real.sqrt (CK_seed S)
  refine ⟨C_loc, by dsimp only [C_loc]; positivity, fun {n} hn => ?_⟩
  have hFG_eq : ∀ i j : Fin 3,
      (fun x : Vec3 => FG_lift S n i j (x, 0)) =
        (fun x : Vec3 => cutoff4 (x, 0) * ((gNeck n S.gSeed - euclidMetric3) x i j)) := by
    intro i j
    ext x
    have hY : Y4 n (x, 0) = (neckDiffeo3 n x, 0) := Y4_slice_eq_neckDiffeo3 n x
    have hG : S.G4 (Y4 n (x, 0)) = S.gSeed (neckDiffeo3 n x) := by rw [hY, S.G4_slice]
    have hL_ne : lamNeck n ≠ 0 := ne_of_gt (lamNeck_pos n)
    have hRHS : (gNeck n S.gSeed - euclidMetric3) x i j =
        (∑ a : Fin 3, ∑ b : Fin 3,
          J4 n (x, 0) a i * S.gSeed (neckDiffeo3 n x) a b * J4 n (x, 0) b j) -
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
      change gNeck n S.gSeed x i j - euclidMetric3 x i j = _
      unfold gNeck euclidMetric3
      rw [Matrix.smul_apply, smul_eq_mul, pullbackSym2_3_apply]
      congr 1
      simp_rw [jacobianMat3_neckDiffeo3_eq_J4_slice]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      field_simp [hL_ne]
    rw [hRHS]
    unfold FG_lift FG1_term FG2_term
    simp only [hG]
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have hFK_eq : ∀ i j : Fin 3,
      (fun x : Vec3 => FK_lift S n i j (x, 0)) =
        (fun x : Vec3 => cutoff4 (x, 0) * kNeck n S.kSeed x i j) := by
    intro i j
    ext x
    have hY : Y4 n (x, 0) = (neckDiffeo3 n x, 0) := Y4_slice_eq_neckDiffeo3 n x
    have hK : S.K4 (Y4 n (x, 0)) = S.kSeed (neckDiffeo3 n x) := by rw [hY, S.K4_slice]
    have hL_ne : lamNeck n ≠ 0 := ne_of_gt (lamNeck_pos n)
    unfold FK_lift FK_term kNeck
    simp only [hK, Matrix.smul_apply, smul_eq_mul, pullbackSym2_3_apply,
      jacobianMat3_neckDiffeo3_eq_J4_slice]
    rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp [hL_ne]
  obtain ⟨hmemG, hmemK, hrest⟩ := compressed_restrict_norm_bound S hn
  refine ⟨fun i j => ?_, hmemG, hmemK, hrest⟩
  obtain ⟨hmG, hsqG⟩ := memH32_3_of_lift4 (contDiff_FG_lift S n i j) (FG_lift_supp S n i j)
  have hintG := integral_lift4Energy2_FG_lift_le S hn i j
  obtain ⟨hmK, hsqK⟩ := memH12_3_of_lift4 (contDiff_FK_lift S n i j)
    (vanish_fifteen_eighths_of_seven_fourths (FK_lift_supp S n i j))
  have hintK := integral_lift4Energy1_FK_lift_le S hn i j
  rw [hFG_eq i j] at hmG hsqG
  rw [hFK_eq i j] at hmK hsqK
  have hC1 : Real.sqrt (CG_seed S) ≤ C_loc := by
    have h1 := Real.sqrt_nonneg (CG_seed S)
    have h2 := Real.sqrt_nonneg (CK_seed S)
    change Real.sqrt (CG_seed S) ≤ 9 * Real.sqrt (CG_seed S) + 9 * Real.sqrt (CK_seed S)
    linarith
  have hC2 : Real.sqrt (CK_seed S) ≤ C_loc := by
    have h1 := Real.sqrt_nonneg (CG_seed S)
    have h2 := Real.sqrt_nonneg (CK_seed S)
    change Real.sqrt (CK_seed S) ≤ 9 * Real.sqrt (CG_seed S) + 9 * Real.sqrt (CK_seed S)
    linarith
  have hG_le : h32Norm3 (fun x : Vec3 =>
      cutoff4 (x, 0) * ((gNeck n S.gSeed - euclidMetric3) x i j)) ≤
      C_loc * Real.sqrt (lambdaCore n) := by
    calc h32Norm3 (fun x : Vec3 =>
          cutoff4 (x, 0) * ((gNeck n S.gSeed - euclidMetric3) x i j))
        ≤ Real.sqrt (CG_seed S * lambdaCore n) := Real.sqrt_le_sqrt (hsqG.trans hintG)
      _ = Real.sqrt (CG_seed S) * Real.sqrt (lambdaCore n) := Real.sqrt_mul (CG_seed_nonneg S) _
      _ ≤ C_loc * Real.sqrt (lambdaCore n) :=
          mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
  have hK_le : h12Norm3 (fun x : Vec3 => cutoff4 (x, 0) * kNeck n S.kSeed x i j) ≤
      C_loc * Real.sqrt (lambdaCore n) := by
    calc h12Norm3 (fun x : Vec3 => cutoff4 (x, 0) * kNeck n S.kSeed x i j)
        ≤ Real.sqrt (CK_seed S * lambdaCore n) := Real.sqrt_le_sqrt (hsqK.trans hintK)
      _ = Real.sqrt (CK_seed S) * Real.sqrt (lambdaCore n) := Real.sqrt_mul (CK_seed_nonneg S) _
      _ ≤ C_loc * Real.sqrt (lambdaCore n) :=
          mul_le_mul_of_nonneg_right hC2 (Real.sqrt_nonneg _)
  exact ⟨hmG, hG_le, hmK, hK_le⟩

end TruthMines.VacuumTrappedSurfaces
