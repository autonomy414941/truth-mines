module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.Core.Verification.PureKernelStreamSoundness
public import TruthMines.Results.NavierStokesLeiLinRadius.SolenoidalCertificateEngine
import TruthMines.Results.NavierStokesLeiLinRadius.SolenoidalCertificatePart1
import TruthMines.Results.NavierStokesLeiLinRadius.SolenoidalCertificatePart2

/-!
# Real-Arithmetic Soundness of the Pure-Kernel 3D Navier–Stokes Solenoidal Certificate

Bridges the pure-`Nat` fixed-point bitstream verifier (`scaleS = 2^24 = 16777216`) in
`SolenoidalCertificateEngine` and the 20 kernel-checked certificate chunks in
`SolenoidalCertificatePart1` and `SolenoidalCertificatePart2` to exact inequalities over `ℝ`,
culminating in the reduced global 3D solenoidal frequency-polarization bound
`reduced_solenoidal_bound_11_32` with constant `11 / 32 = 0.34375`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.NavierStokesLeiLinRadius

open TruthMines.Core.Verification.PureKernelStream
open TruthMines.Results.NavierStokesLeiLinRadius.CertEngine

/-! ## Reduced 5D/6D Solenoidal Kernel Definitions -/

/-- Squared norm `4 ‖S̃_{p+q}(a, b)‖₂²` in the adapted 3D orthonormal frame for
`ρ = |q| / |p| ∈ (0, 1]`, `c = p̂ · q̂ ∈ [0, 1]`, `X, Y ∈ [0, 1]`, and complex phase correlations
`τ, σ ∈ ℝ` (`c_+ = √(X(1-X)Y(1-Y)) (τ - σ)`). -/
noncomputable def qPlusKernel (ρ c X Y τ σ : ℝ) : ℝ :=
  let sTh2 := 1 - c ^ 2
  let hp2 := 1 + ρ ^ 2 + 2 * ρ * c
  let G := Real.sqrt (X * (1 - X) * Y * (1 - Y))
  let base := ρ ^ 2 * X * (1 - Y) + (1 - X) * Y
  ((1 - ρ ^ 2) ^ 2 * sTh2 / hp2 ^ 2) * (X * Y) +
    (sTh2 / hp2) * (base + 2 * ρ * (-τ + σ) * G)

/-- Squared norm `4 ‖S̃_{p-q}(a, b̄)‖₂²` in the adapted 3D orthonormal frame
(`0` when `h_-² = 1 + ρ² - 2 ρ c = 0`, i.e., `(ρ, c) = (1, 1)`). -/
noncomputable def qMinusKernel (ρ c X Y τ σ : ℝ) : ℝ :=
  let sTh2 := 1 - c ^ 2
  let hm2 := (1 - ρ) ^ 2 + 2 * ρ * (1 - c)
  if hm2 = 0 then 0
  else
    let G := Real.sqrt (X * (1 - X) * Y * (1 - Y))
    let base := ρ ^ 2 * X * (1 - Y) + (1 - X) * Y
    ((1 - ρ ^ 2) ^ 2 * sTh2 / hm2 ^ 2) * (X * Y) +
      (sTh2 / hm2) * (base + 2 * ρ * (τ + σ) * G)

/-- Frobenius inner product `tr(M(p, a) M(q, b))` for the traceless outer-product solenoidal dual
tensor `M(p, a) = (9 / 70)(p̂ ⊗ p̂ - I₃ / 3) - (29 / 100)(Re(â ⊗ â*) - I₃ / 3)` in the adapted
frame. -/
noncomputable def dualTraceKernel (c X Y τ : ℝ) : ℝ :=
  let u : ℝ := 9 / 70
  let v : ℝ := -29 / 100
  let sTh2 := 1 - c ^ 2
  let G := Real.sqrt (X * (1 - X) * Y * (1 - Y))
  u ^ 2 * (c ^ 2 - 1 / 3) +
    u * v * (sTh2 * (X + Y) - 2 / 3) +
    v ^ 2 * (c ^ 2 * X * Y + (1 - X) * (1 - Y) + 2 * c * G * τ - 1 / 3)

/-! ## Fixed-Point `INat` Soundness Primitives -/

def SR : ℝ := 16777216

private theorem SR_def : SR = (16777216 : ℝ) := rfl

attribute [irreducible] SR

@[norm_cast, simp] private theorem scaleS_cast : (scaleS : ℝ) = SR := by
  rw [SR_def]; norm_num [scaleS]

@[norm_cast, simp] private theorem scaleS2_cast : (scaleS2 : ℝ) = SR ^ 2 := by
  rw [SR_def]; norm_num [scaleS2]

@[norm_cast, simp] private theorem scaleS3_cast : (scaleS3 : ℝ) = SR ^ 3 := by
  rw [SR_def]; norm_num [scaleS3]

private theorem scaleS_pos : 0 < SR := by
  rw [SR_def]; norm_num

private theorem SR_ne : SR ≠ 0 := ne_of_gt scaleS_pos

private theorem scaleS_nat_pos : 0 < scaleS := by
  decide

/-- Real interval membership `[A.lo / SR, A.hi / SR]` for `A : INat` (`S = 2^24`). -/
def CertEngine.INat.Contains (A : INat) (x : ℝ) : Prop :=
  (A.lo : ℝ) / SR ≤ x ∧ x ≤ (A.hi : ℝ) / SR

private theorem nat_div_le_real {a b : ℕ} (hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hbR]
  exact_mod_cast Nat.div_mul_le_self a b

private theorem real_le_cdivNat {a b : ℕ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (cdivNat a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  have hnat : a ≤ cdivNat a b * b := by
    have hdm := Nat.div_add_mod (a + b - 1) b
    have hmod := Nat.mod_lt (a + b - 1) hb
    unfold cdivNat
    rw [Nat.mul_comm]
    omega
  exact_mod_cast hnat

private theorem nat_div_SR_le (a : ℕ) :
    ((a / scaleS : ℕ) : ℝ) ≤ (a : ℝ) / SR := by
  rw [← scaleS_cast]; exact nat_div_le_real scaleS_nat_pos

private theorem real_le_cdivNat_SR (a : ℕ) :
    (a : ℝ) / SR ≤ (cdivNat a scaleS : ℝ) := by
  rw [← scaleS_cast]; exact real_le_cdivNat scaleS_nat_pos

private theorem contains_nonneg {A : INat} {x : ℝ} (hx : A.Contains x) : 0 ≤ x :=
  le_trans (div_nonneg (Nat.cast_nonneg _) (le_of_lt scaleS_pos)) hx.1

private theorem nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false :=
  Bool.eq_false_iff.mpr fun heq => h (Nat.beq_eq.mp heq)

private theorem contains_npt (v : ℕ) : (npt v).Contains ((v : ℝ) / SR) :=
  ⟨le_rfl, le_rfl⟩

private theorem contains_nadd {A B : INat} {x y : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) : (nadd A B).Contains (x + y) := by
  unfold CertEngine.INat.Contains nadd
  push_cast
  rw [add_div, add_div]
  exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private theorem contains_nsubClamp {A B : INat} {x y : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) (hxy : 0 ≤ x - y) :
    (nsubClamp A B).Contains (x - y) := by
  unfold CertEngine.INat.Contains nsubClamp
  have hS := scaleS_pos
  constructor
  · by_cases h1 : B.hi ≤ A.lo
    · rw [Nat.cast_sub h1, sub_div]
      linarith [hx.1, hy.2]
    · have h0 : A.lo - B.hi = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge h1)
      rw [h0, Nat.cast_zero, zero_div]
      exact hxy
  · have hle : B.lo ≤ A.hi := by
      have hsub : (B.lo : ℝ) / SR ≤ (A.hi : ℝ) / SR := by
        linarith [hx.2, hy.1, hxy]
      have hmul : (B.lo : ℝ) ≤ (A.hi : ℝ) :=
        (div_le_div_iff_of_pos_right hS).mp hsub
      exact_mod_cast hmul
    rw [Nat.cast_sub hle, sub_div]
    linarith [hx.2, hy.1]

private theorem contains_nmul {A B : INat} {x y : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) : (nmul A B).Contains (x * y) := by
  unfold CertEngine.INat.Contains nmul
  have hS := scaleS_pos
  have hSn := scaleS_nat_pos
  have hx0 := contains_nonneg hx
  constructor
  · have h1 := nat_div_SR_le (A.lo * B.lo)
    have h2 : ((A.lo : ℝ) / SR) * ((B.lo : ℝ) / SR) ≤ x * y :=
      mul_le_mul hx.1 hy.1 (by positivity) hx0
    calc ((A.lo * B.lo / scaleS : ℕ) : ℝ) / SR
        ≤ (((A.lo * B.lo : ℕ) : ℝ) / SR) / SR :=
          div_le_div_of_nonneg_right h1 (le_of_lt hS)
      _ = ((A.lo : ℝ) / SR) * ((B.lo : ℝ) / SR) := by
          push_cast; ring
      _ ≤ x * y := h2
  · have h1 := real_le_cdivNat_SR (A.hi * B.hi)
    have h2 : x * y ≤ ((A.hi : ℝ) / SR) * ((B.hi : ℝ) / SR) :=
      mul_le_mul hx.2 hy.2 (contains_nonneg hy) (by positivity)
    calc x * y
        ≤ ((A.hi : ℝ) / SR) * ((B.hi : ℝ) / SR) := h2
      _ = (((A.hi * B.hi : ℕ) : ℝ) / SR) / SR := by
          push_cast; ring
      _ ≤ (cdivNat (A.hi * B.hi) scaleS : ℝ) / SR :=
          div_le_div_of_nonneg_right h1 (le_of_lt hS)

private theorem contains_nsq {A : INat} {x : ℝ} (hx : A.Contains x) :
    (nsq A).Contains (x ^ 2) := by
  simpa [sq, nsq, nmul] using contains_nmul hx hx

private theorem contains_nsqDiff {A B : INat} {x y : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) : (nsqDiff A B).Contains ((x - y) ^ 2) := by
  unfold nsqDiff CertEngine.INat.Contains
  have hS := scaleS_pos
  have hSn := scaleS_nat_pos
  set dLo : ℕ :=
    if natLt A.hi B.lo then B.lo - A.hi
    else if natLt B.hi A.lo then A.lo - B.hi
    else 0
  set dHi : ℕ := maxNat (A.hi - B.lo) (B.hi - A.lo)
  have hdLo : (dLo : ℝ) / SR ≤ |x - y| := by
    dsimp [dLo]
    split_ifs with h1 h2
    · have hlt : A.hi < B.lo := natLt_eq_true.mp h1
      rw [Nat.cast_sub (le_of_lt hlt), sub_div]
      have hxy : x < y := by
        have : (A.hi : ℝ) / SR < (B.lo : ℝ) / SR :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt) hS
        linarith [hx.2, hy.1]
      rw [abs_of_neg (sub_neg.mpr hxy)]
      linarith [hx.2, hy.1]
    · have hlt : B.hi < A.lo := natLt_eq_true.mp h2
      rw [Nat.cast_sub (le_of_lt hlt), sub_div]
      have hyx : y < x := by
        have : (B.hi : ℝ) / SR < (A.lo : ℝ) / SR :=
          div_lt_div_of_pos_right (by exact_mod_cast hlt) hS
        linarith [hx.1, hy.2]
      rw [abs_of_pos (sub_pos.mpr hyx)]
      linarith [hx.1, hy.2]
    · simp [abs_nonneg]
  have hdHi : |x - y| ≤ (dHi : ℝ) / SR := by
    have hm : (dHi : ℝ) = max ((A.hi - B.lo : ℕ) : ℝ) ((B.hi - A.lo : ℕ) : ℝ) := by
      dsimp [dHi]
      rw [maxNat_eq_max]
      exact_mod_cast rfl
    rw [abs_le]
    constructor
    · have hsub : x - y ≥ -(((B.hi - A.lo : ℕ) : ℝ) / SR) := by
        by_cases hle : A.lo ≤ B.hi
        · rw [Nat.cast_sub hle, sub_div]; linarith [hx.1, hy.2]
        · have : (A.lo : ℝ) / SR ≥ (B.hi : ℝ) / SR :=
            div_le_div_of_nonneg_right (by exact_mod_cast (le_of_not_ge hle)) (le_of_lt hS)
          have h0 : B.hi - A.lo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
          rw [h0]; simp; linarith [hx.1, hy.2, this]
      have hmax : ((B.hi - A.lo : ℕ) : ℝ) / SR ≤ (dHi : ℝ) / SR := by
        rw [hm]; exact div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hS)
      linarith
    · have hsub : x - y ≤ ((A.hi - B.lo : ℕ) : ℝ) / SR := by
        by_cases hle : B.lo ≤ A.hi
        · rw [Nat.cast_sub hle, sub_div]; linarith [hx.2, hy.1]
        · have : (B.lo : ℝ) / SR ≥ (A.hi : ℝ) / SR :=
            div_le_div_of_nonneg_right (by exact_mod_cast (le_of_not_ge hle)) (le_of_lt hS)
          have h0 : A.hi - B.lo = 0 := Nat.sub_eq_zero_of_le (le_of_not_ge hle)
          rw [h0]; simp; linarith [hx.2, hy.1, this]
      have hmax : ((A.hi - B.lo : ℕ) : ℝ) / SR ≤ (dHi : ℝ) / SR := by
        rw [hm]; exact div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hS)
      linarith
  rw [← sq_abs (x - y)]
  have hI : (⟨dLo, dHi⟩ : INat).Contains |x - y| := ⟨hdLo, hdHi⟩
  exact contains_nsq hI

private theorem contains_ndiv {A B : INat} {x y : ℝ}
    (hx : A.Contains x) (hy : B.Contains y) (hBlo : 0 < B.lo) :
    (ndiv A B).Contains (x / y) := by
  unfold CertEngine.INat.Contains ndiv
  have hS := scaleS_pos
  have hBloR : (0 : ℝ) < (B.lo : ℝ) := by exact_mod_cast hBlo
  have hy_pos : 0 < y := lt_of_lt_of_le (div_pos hBloR hS) hy.1
  have hBhi : 0 < B.hi := lt_of_lt_of_le hBlo (by
    have : (B.lo : ℝ) ≤ (B.hi : ℝ) :=
      (div_le_div_iff_of_pos_right hS).mp (le_trans hy.1 hy.2)
    exact_mod_cast this)
  have hBhiR : (0 : ℝ) < (B.hi : ℝ) := by exact_mod_cast hBhi
  constructor
  · calc ((A.lo * scaleS / B.hi : ℕ) : ℝ) / SR
        ≤ (((A.lo * scaleS : ℕ) : ℝ) / (B.hi : ℝ)) / SR :=
          div_le_div_of_nonneg_right (nat_div_le_real hBhi) (le_of_lt hS)
      _ = ((A.lo : ℝ) / SR) / ((B.hi : ℝ) / SR) := by
          push_cast; field_simp [SR_ne]
      _ ≤ x / y := by
          rw [div_le_div_iff₀ (div_pos hBhiR hS) hy_pos]
          exact mul_le_mul hx.1 hy.2 (le_of_lt hy_pos) (contains_nonneg hx)
  · calc x / y
        ≤ ((A.hi : ℝ) / SR) / ((B.lo : ℝ) / SR) := by
          rw [div_le_div_iff₀ hy_pos (div_pos hBloR hS)]
          exact mul_le_mul hx.2 hy.1 (by positivity) (by positivity)
      _ = (((A.hi * scaleS : ℕ) : ℝ) / (B.lo : ℝ)) / SR := by
          push_cast; field_simp [SR_ne]
      _ ≤ (cdivNat (A.hi * scaleS) B.lo : ℝ) / SR :=
          div_le_div_of_nonneg_right (real_le_cdivNat hBlo) (le_of_lt hS)

private theorem contains_nrat (num den : ℕ) (hden : 0 < den) :
    (nrat num den).Contains ((num : ℝ) / (den : ℝ)) := by
  unfold CertEngine.INat.Contains nrat
  have hS := scaleS_pos
  constructor
  · calc ((num * scaleS / den : ℕ) : ℝ) / SR
        ≤ (((num * scaleS : ℕ) : ℝ) / (den : ℝ)) / SR :=
          div_le_div_of_nonneg_right (nat_div_le_real hden) (le_of_lt hS)
      _ = (num : ℝ) / (den : ℝ) := by push_cast; field_simp [SR_ne]
  · calc (num : ℝ) / (den : ℝ)
        = (((num * scaleS : ℕ) : ℝ) / (den : ℝ)) / SR := by push_cast; field_simp [SR_ne]
      _ ≤ (cdivNat (num * scaleS) den : ℝ) / SR :=
          div_le_div_of_nonneg_right (real_le_cdivNat hden) (le_of_lt hS)

/-! ## Monotone `h_+²` Enclosure and `2 × 2` Block Quadratic Lemmas -/

set_option maxHeartbeats 800000 in
private theorem hpMonoNat_sound {rho cIv : INat} {ρ c : ℝ}
    (hr : rho.Contains ρ) (hc : cIv.Contains c)
    (hr1_le : rho.hi ≤ scaleS) (_hc1 : c ≤ 1) :
    let (f1, f3, f4, fg) := hpMonoNat rho cIv
    let hp2 := 1 + ρ ^ 2 + 2 * ρ * c
    f1.Contains (((1 - ρ ^ 2) / hp2) ^ 2) ∧
    f3.Contains (ρ ^ 2 / hp2) ∧
    f4.Contains (1 / hp2) ∧
    fg.Contains ((2 * ρ) / hp2) := by
  have hS := scaleS_pos
  have hρ0 : 0 ≤ ρ := contains_nonneg hr
  have hc0 : 0 ≤ c := contains_nonneg hc
  set r0 : ℝ := (rho.lo : ℝ) / SR
  set r1 : ℝ := (rho.hi : ℝ) / SR
  set c0 : ℝ := (cIv.lo : ℝ) / SR
  set c1 : ℝ := (cIv.hi : ℝ) / SR
  have hr0_0 : 0 ≤ r0 := by positivity
  have hr1_0 : 0 ≤ r1 := le_trans hρ0 hr.2
  have hr1_le1 : r1 ≤ 1 := by
    dsimp [r1]; rw [div_le_one hS, ← scaleS_cast]; exact_mod_cast hr1_le
  have hρ1 : ρ ≤ 1 := le_trans hr.2 hr1_le1
  have hc0_0 : 0 ≤ c0 := by positivity
  have hc1_0 : 0 ≤ c1 := le_trans hc0 hc.2
  have hr0_le_r1 : r0 ≤ r1 := le_trans hr.1 hr.2
  have hr0_le1 : r0 ≤ 1 := le_trans hr0_le_r1 hr1_le1
  -- Pure real polynomial inequalities proved BEFORE introducing any scaleS2 Nat terms
  set hp2 : ℝ := 1 + ρ ^ 2 + 2 * ρ * c
  have hhp2_pos : 0 < hp2 := by dsimp [hp2]; positivity
  have hp00_pos : 0 < 1 + r0 ^ 2 + 2 * r0 * c0 := by positivity
  have hp11_pos : 0 < 1 + r1 ^ 2 + 2 * r1 * c1 := by positivity
  have hp10_pos : 0 < 1 + r1 ^ 2 + 2 * r1 * c0 := by positivity
  have hp01_pos : 0 < 1 + r0 ^ 2 + 2 * r0 * c1 := by positivity
  have hp_lo : 1 + r0 ^ 2 + 2 * r0 * c0 ≤ hp2 := by
    dsimp [hp2]
    have h1 : r0 ^ 2 ≤ ρ ^ 2 := (by simpa only [sq] using mul_self_le_mul_self hr0_0 hr.1)
    have h2 : r0 * c0 ≤ ρ * c := mul_le_mul hr.1 hc.1 hc0_0 hρ0
    linarith
  have hp_hi : hp2 ≤ 1 + r1 ^ 2 + 2 * r1 * c1 := by
    dsimp [hp2]
    have h1 : ρ ^ 2 ≤ r1 ^ 2 := (by simpa only [sq] using mul_self_le_mul_self hρ0 hr.2)
    have h2 : ρ * c ≤ r1 * c1 := mul_le_mul hr.2 hc.2 hc0 hr1_0
    linarith
  have hnum_r1 : 1 - r1 ^ 2 ≤ 1 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ r1 ^ 2 := (by simpa only [sq] using mul_self_le_mul_self hρ0 hr.2)
    linarith
  have hnum_r0 : 1 - ρ ^ 2 ≤ 1 - r0 ^ 2 := by
    have : r0 ^ 2 ≤ ρ ^ 2 := (by simpa only [sq] using mul_self_le_mul_self hr0_0 hr.1)
    linarith
  have h1m_ρ_nn : 0 ≤ 1 - ρ ^ 2 := by
    have : ρ ^ 2 ≤ 1 ^ 2 := (by simpa only [sq] using mul_self_le_mul_self hρ0 hρ1)
    linarith
  have hf3_lo_mul : r0 ^ 2 * hp2 ≤ ρ ^ 2 * (1 + r0 ^ 2 + 2 * r0 * c1) := by
    dsimp [hp2]
    have hdiff : ρ ^ 2 * (1 + r0 ^ 2 + 2 * r0 * c1) - r0 ^ 2 * (1 + ρ ^ 2 + 2 * ρ * c) =
        (ρ - r0) * (ρ + r0) + 2 * r0 * ρ * ((ρ - r0) * c1 + r0 * (c1 - c)) := by ring
    have h1 : 0 ≤ (ρ - r0) * (ρ + r0) := mul_nonneg (by linarith [hr.1]) (by positivity)
    have h2 : 0 ≤ 2 * r0 * ρ * ((ρ - r0) * c1 + r0 * (c1 - c)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith [hr.1]) hc1_0)
        (mul_nonneg hr0_0 (by linarith [hc.2])))
    linarith
  have hf3_hi_mul : ρ ^ 2 * (1 + r1 ^ 2 + 2 * r1 * c0) ≤ r1 ^ 2 * hp2 := by
    dsimp [hp2]
    have hdiff : r1 ^ 2 * (1 + ρ ^ 2 + 2 * ρ * c) - ρ ^ 2 * (1 + r1 ^ 2 + 2 * r1 * c0) =
        (r1 - ρ) * (r1 + ρ) + 2 * ρ * r1 * ((r1 - ρ) * c0 + r1 * (c - c0)) := by ring
    have h1 : 0 ≤ (r1 - ρ) * (r1 + ρ) := mul_nonneg (by linarith [hr.2]) (by positivity)
    have h2 : 0 ≤ 2 * ρ * r1 * ((r1 - ρ) * c0 + r1 * (c - c0)) :=
      mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by linarith [hr.2]) hc0_0)
        (mul_nonneg hr1_0 (by linarith [hc.1])))
    linarith
  have hfg_lo_mul : 2 * r0 * hp2 ≤ 2 * ρ * (1 + r0 ^ 2 + 2 * r0 * c1) := by
    dsimp [hp2]
    have hdiff : 2 * ρ * (1 + r0 ^ 2 + 2 * r0 * c1) - 2 * r0 * (1 + ρ ^ 2 + 2 * ρ * c) =
        2 * (ρ - r0) * ((1 - r0) + r0 * (1 - ρ)) + 4 * r0 * ρ * (c1 - c) := by ring
    have h1 : 0 ≤ 2 * (ρ - r0) * ((1 - r0) + r0 * (1 - ρ)) :=
      mul_nonneg (by linarith [hr.1])
        (add_nonneg (by linarith [hr0_le1]) (mul_nonneg hr0_0 (by linarith [hρ1])))
    have h2 : 0 ≤ 4 * r0 * ρ * (c1 - c) :=
      mul_nonneg (by positivity) (by linarith [hc.2])
    linarith
  have hfg_hi_mul : 2 * ρ * (1 + r1 ^ 2 + 2 * r1 * c0) ≤ 2 * r1 * hp2 := by
    dsimp [hp2]
    have hdiff : 2 * r1 * (1 + ρ ^ 2 + 2 * ρ * c) - 2 * ρ * (1 + r1 ^ 2 + 2 * r1 * c0) =
        2 * (r1 - ρ) * ((1 - ρ) + ρ * (1 - r1)) + 4 * ρ * r1 * (c - c0) := by ring
    have h1 : 0 ≤ 2 * (r1 - ρ) * ((1 - ρ) + ρ * (1 - r1)) :=
      mul_nonneg (by linarith [hr.2])
        (add_nonneg (by linarith [hρ1]) (mul_nonneg hρ0 (by linarith [hr1_le1])))
    have h2 : 0 ≤ 4 * ρ * r1 * (c - c0) :=
      mul_nonneg (by positivity) (by linarith [hc.1])
    linarith
  -- Now Nat cast identities
  have hr0_nat_le : rho.lo ≤ scaleS := le_trans (by
    have : (rho.lo : ℝ) ≤ (rho.hi : ℝ) := (div_le_div_iff_of_pos_right hS).mp hr0_le_r1
    exact_mod_cast this) hr1_le
  have hr1_sq_le : rho.hi * rho.hi ≤ scaleS2 := by
    have : scaleS * scaleS = scaleS2 := by decide
    rw [← this]; exact Nat.mul_le_mul hr1_le hr1_le
  have hr0_sq_le : rho.lo * rho.lo ≤ scaleS2 := by
    have : scaleS * scaleS = scaleS2 := by decide
    rw [← this]; exact Nat.mul_le_mul hr0_nat_le hr0_nat_le
  set D00 := scaleS2 + rho.lo * rho.lo + 2 * rho.lo * cIv.lo
  set D11 := scaleS2 + rho.hi * rho.hi + 2 * rho.hi * cIv.hi
  set D10 := scaleS2 + rho.hi * rho.hi + 2 * rho.hi * cIv.lo
  set D01 := scaleS2 + rho.lo * rho.lo + 2 * rho.lo * cIv.hi
  have hS2_pos : 0 < scaleS2 := by decide
  have hD00_pos : 0 < D00 := Nat.add_pos_left (Nat.add_pos_left hS2_pos _) _
  have hD11_pos : 0 < D11 := Nat.add_pos_left (Nat.add_pos_left hS2_pos _) _
  have hD10_pos : 0 < D10 := Nat.add_pos_left (Nat.add_pos_left hS2_pos _) _
  have hD01_pos : 0 < D01 := Nat.add_pos_left (Nat.add_pos_left hS2_pos _) _
  have hD00_R : (D00 : ℝ) = SR ^ 2 * (1 + r0 ^ 2 + 2 * r0 * c0) := by
    dsimp [D00, r0, c0]; push_cast; field_simp [SR_ne]
  have hD11_R : (D11 : ℝ) = SR ^ 2 * (1 + r1 ^ 2 + 2 * r1 * c1) := by
    dsimp [D11, r1, c1]; push_cast; field_simp [SR_ne]
  have hD10_R : (D10 : ℝ) = SR ^ 2 * (1 + r1 ^ 2 + 2 * r1 * c0) := by
    dsimp [D10, r1, c0]; push_cast; field_simp [SR_ne]
  have hD01_R : (D01 : ℝ) = SR ^ 2 * (1 + r0 ^ 2 + 2 * r0 * c1) := by
    dsimp [D01, r0, c1]; push_cast; field_simp [SR_ne]
  dsimp only [hpMonoNat]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- f1: ((1 - ρ^2) / hp2)^2
    set q1Lo := ((scaleS2 - rho.hi * rho.hi) * scaleS) / D11
    set q1Hi := cdivNat ((scaleS2 - rho.lo * rho.lo) * scaleS) D00
    have hq_iv : (⟨q1Lo, q1Hi⟩ : INat).Contains ((1 - ρ ^ 2) / hp2) := by
      constructor
      · calc (q1Lo : ℝ) / SR
            ≤ ((((scaleS2 - rho.hi * rho.hi) * scaleS : ℕ) : ℝ) / (D11 : ℝ)) / SR :=
              div_le_div_of_nonneg_right (nat_div_le_real hD11_pos) (le_of_lt hS)
          _ = (1 - r1 ^ 2) / (1 + r1 ^ 2 + 2 * r1 * c1) := by
              push_cast; rw [Nat.cast_sub hr1_sq_le]; push_cast
              rw [hD11_R]; dsimp [r1]; field_simp [SR_ne]
          _ ≤ (1 - ρ ^ 2) / hp2 := by
              rw [div_le_div_iff₀ hp11_pos hhp2_pos]
              exact mul_le_mul hnum_r1 hp_hi (le_of_lt hhp2_pos) h1m_ρ_nn
      · calc (1 - ρ ^ 2) / hp2
            ≤ (1 - r0 ^ 2) / (1 + r0 ^ 2 + 2 * r0 * c0) := by
              rw [div_le_div_iff₀ hhp2_pos hp00_pos]
              exact mul_le_mul hnum_r0 hp_lo (le_of_lt hp00_pos) (le_trans h1m_ρ_nn hnum_r0)
          _ = ((((scaleS2 - rho.lo * rho.lo) * scaleS : ℕ) : ℝ) / (D00 : ℝ)) / SR := by
              push_cast; rw [Nat.cast_sub hr0_sq_le]; push_cast
              rw [hD00_R]; dsimp [r0]; field_simp [SR_ne]
          _ ≤ (q1Hi : ℝ) / SR :=
              div_le_div_of_nonneg_right (real_le_cdivNat hD00_pos) (le_of_lt hS)
    exact contains_nsq hq_iv
  · -- f3: ρ^2 / hp2
    constructor
    · calc ((rho.lo * rho.lo * scaleS / D01 : ℕ) : ℝ) / SR
          ≤ (((rho.lo * rho.lo * scaleS : ℕ) : ℝ) / (D01 : ℝ)) / SR :=
            div_le_div_of_nonneg_right (nat_div_le_real hD01_pos) (le_of_lt hS)
        _ = r0 ^ 2 / (1 + r0 ^ 2 + 2 * r0 * c1) := by
            push_cast; rw [hD01_R]; dsimp [r0]; field_simp [SR_ne]
        _ ≤ ρ ^ 2 / hp2 := (div_le_div_iff₀ hp01_pos hhp2_pos).mpr hf3_lo_mul
    · calc ρ ^ 2 / hp2
          ≤ r1 ^ 2 / (1 + r1 ^ 2 + 2 * r1 * c0) :=
            (div_le_div_iff₀ hhp2_pos hp10_pos).mpr hf3_hi_mul
        _ = (((rho.hi * rho.hi * scaleS : ℕ) : ℝ) / (D10 : ℝ)) / SR := by
            push_cast; rw [hD10_R]; dsimp [r1]; field_simp [SR_ne]
        _ ≤ (cdivNat (rho.hi * rho.hi * scaleS) D10 : ℝ) / SR :=
            div_le_div_of_nonneg_right (real_le_cdivNat hD10_pos) (le_of_lt hS)
  · -- f4: 1 / hp2
    constructor
    · calc ((scaleS3 / D11 : ℕ) : ℝ) / SR
          ≤ ((scaleS3 : ℝ) / (D11 : ℝ)) / SR :=
            div_le_div_of_nonneg_right (nat_div_le_real hD11_pos) (le_of_lt hS)
        _ = 1 / (1 + r1 ^ 2 + 2 * r1 * c1) := by
            push_cast; rw [hD11_R]; field_simp [SR_ne]
        _ ≤ 1 / hp2 := one_div_le_one_div_of_le hhp2_pos hp_hi
    · calc 1 / hp2
          ≤ 1 / (1 + r0 ^ 2 + 2 * r0 * c0) := one_div_le_one_div_of_le hp00_pos hp_lo
        _ = ((scaleS3 : ℝ) / (D00 : ℝ)) / SR := by
            push_cast; rw [hD00_R]; field_simp [SR_ne]
        _ ≤ (cdivNat scaleS3 D00 : ℝ) / SR :=
            div_le_div_of_nonneg_right (real_le_cdivNat hD00_pos) (le_of_lt hS)
  · -- fg: 2 * ρ / hp2
    constructor
    · calc ((2 * rho.lo * scaleS2 / D01 : ℕ) : ℝ) / SR
          ≤ (((2 * rho.lo * scaleS2 : ℕ) : ℝ) / (D01 : ℝ)) / SR :=
            div_le_div_of_nonneg_right (nat_div_le_real hD01_pos) (le_of_lt hS)
        _ = (2 * r0) / (1 + r0 ^ 2 + 2 * r0 * c1) := by
            push_cast; rw [hD01_R]; dsimp [r0]; field_simp [SR_ne]
        _ ≤ (2 * ρ) / hp2 := (div_le_div_iff₀ hp01_pos hhp2_pos).mpr hfg_lo_mul
    · calc (2 * ρ) / hp2
          ≤ (2 * r1) / (1 + r1 ^ 2 + 2 * r1 * c0) :=
            (div_le_div_iff₀ hhp2_pos hp10_pos).mpr hfg_hi_mul
        _ = (((2 * rho.hi * scaleS2 : ℕ) : ℝ) / (D10 : ℝ)) / SR := by
            push_cast; rw [hD10_R]; dsimp [r1]; field_simp [SR_ne]
        _ ≤ (cdivNat (2 * rho.hi * scaleS2) D10 : ℝ) / SR :=
            div_le_div_of_nonneg_right (real_le_cdivNat hD10_pos) (le_of_lt hS)

private theorem quad_block_bound {P R Q x y : ℝ}
    (hP : 0 < P) (_hR : 0 ≤ R) (hdisc : Q ^ 2 ≤ 4 * P * R) :
    0 ≤ P * x ^ 2 - Q * x * y + R * y ^ 2 := by
  have h4 : 0 ≤ 4 * P * (P * x ^ 2 - Q * x * y + R * y ^ 2) := by
    have hid : 4 * P * (P * x ^ 2 - Q * x * y + R * y ^ 2) =
        (2 * P * x - Q * y) ^ 2 + (4 * P * R - Q ^ 2) * y ^ 2 := by ring
    rw [hid]
    have hd0 : 0 ≤ 4 * P * R - Q ^ 2 := by linarith
    positivity
  nlinarith

private theorem sqrt_linear_upper {Q α : ℝ} (hQ : 0 ≤ Q) (hα : 0 < α) :
    (1 / 4 : ℝ) * Real.sqrt Q ≤ α / 8 + Q / (8 * α) := by
  have hsq : Real.sqrt Q ^ 2 = Q := Real.sq_sqrt hQ
  have hnn : 0 ≤ (Real.sqrt Q - α) ^ 2 := sq_nonneg _
  have hmul : 2 * α * Real.sqrt Q ≤ α ^ 2 + Q := by nlinarith
  have hdiv : (2 * α * Real.sqrt Q) / (8 * α) ≤ (α ^ 2 + Q) / (8 * α) :=
    div_le_div_of_nonneg_right hmul (by positivity)
  have hL : (2 * α * Real.sqrt Q) / (8 * α) = (1 / 4 : ℝ) * Real.sqrt Q := by
    field_simp; ring
  have hR : (α ^ 2 + Q) / (8 * α) = α / 8 + Q / (8 * α) := by
    field_simp
  linarith

private theorem absDiffNat_cast_sq (a b : ℕ) :
    ((absDiffNat a b : ℝ)) ^ 2 = ((a : ℝ) - (b : ℝ)) ^ 2 := by
  unfold absDiffNat
  cases h : Nat.ble a b
  · have hgt : b < a := by
      have : ¬ a ≤ b := fun hle => by rw [Nat.ble_eq.mpr hle] at h; cases h
      omega
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub (le_of_lt hgt)]
  · have hle : a ≤ b := Nat.ble_eq.mp h
    simp only [↓reduceIte, Nat.cast_sub hle]
    ring

set_option maxHeartbeats 800000 in
private theorem quad_relaxation_pointwise_sound
    {ρ c fac fpSthR ap am qm ratioHm1 : ℝ}
    {M_rem a11R a22R a33R a44R tpgR tmgR kapR lamR P1R R1R P2R R2R : ℝ}
    (hρ_pos : 0 < ρ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hfac_0 : 0 ≤ fac) (hfp_nn : 0 ≤ fpSthR) (hfac_id : fac * fpSthR = 1 - c ^ 2)
    (hfp0_of_fac0 : fac = 0 → fpSthR = 0)
    (hap_R : 0 < ap) (ham_R : 0 < am)
    (hhm_ne : (1 - ρ) ^ 2 + 2 * ρ * (1 - c) ≠ 0)
    (hqm_eq : qm = (1 - c ^ 2) / ((1 - ρ) ^ 2 + 2 * ρ * (1 - c)))
    (hhm1_eq : ratioHm1 = ((1 - ρ ^ 2) ^ 2 * (1 - c ^ 2)) /
        ((1 - ρ) ^ 2 + 2 * ρ * (1 - c)) ^ 2)
    (ha11_def : a11R = (((1 - ρ ^ 2) / (1 + ρ ^ 2 + 2 * ρ * c)) ^ 2 * fpSthR) * (1 / (8 * ap)) +
        ratioHm1 * (1 / (8 * am)) +
        2 * (9 / 70 : ℝ) * (-29 / 100 : ℝ) * (1 - c ^ 2) + (-29 / 100 : ℝ) ^ 2 * c ^ 2)
    (ha22_def : a22R = (-29 / 100 : ℝ) ^ 2)
    (ha33_def : a33R = ((ρ ^ 2 / (1 + ρ ^ 2 + 2 * ρ * c)) * fpSthR) * (1 / (8 * ap)) +
        (ρ ^ 2 * qm) * (1 / (8 * am)) + (9 / 70 : ℝ) * (-29 / 100 : ℝ) * (1 - c ^ 2))
    (ha44_def : a44R = ((1 / (1 + ρ ^ 2 + 2 * ρ * c)) * fpSthR) * (1 / (8 * ap)) +
        qm * (1 / (8 * am)) + (9 / 70 : ℝ) * (-29 / 100 : ℝ) * (1 - c ^ 2))
    (htpg_def : tpgR = (((2 * ρ) / (1 + ρ ^ 2 + 2 * ρ * c)) * fpSthR) * (1 / (8 * ap)))
    (htmg_def : tmgR = (2 * ρ * qm) * (1 / (8 * am)))
    (hM_rem_le : M_rem ≤
      (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) -
        (fac * ap / 8 + am / 8 + (9 / 70 : ℝ) ^ 2 * (c ^ 2 - 1 / 3) -
          (2 / 3 : ℝ) * ((9 / 70 : ℝ) * (-29 / 100 : ℝ)) -
          (1 / 3 : ℝ) * a22R))
    (hkap_le : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      tpgR * (1 - 2 * τ) + tmgR + 2 * (-29 / 100 : ℝ) ^ 2 * c * τ ≤ kapR)
    (hP1R_pos : 0 < P1R) (hR1R_nn : 0 ≤ R1R)
    (hP2R_pos : 0 < P2R) (hR2R_nn : 0 ≤ R2R)
    (hP1R_le : P1R ≤ M_rem - a11R) (hR1R_le : R1R ≤ M_rem - a22R)
    (hP2R_le : P2R ≤ M_rem - a33R) (hR2R_le : R2R ≤ M_rem - a44R)
    (hdisc1 : (kapR - lamR) ^ 2 ≤ 4 * P1R * R1R)
    (hdisc2 : lamR ^ 2 ≤ 4 * P2R * R2R) :
    ∀ (X Y τ : ℝ), 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ (1 - τ)) +
          Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ))) +
        dualTraceKernel c X Y τ ≤
      (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) := by
  set hp2 : ℝ := 1 + ρ ^ 2 + 2 * ρ * c
  have hhp2_pos : 0 < hp2 := by dsimp [hp2]; positivity
  have hsTh2_0 : 0 ≤ 1 - c ^ 2 := by
    have : c ^ 2 ≤ 1 ^ 2 := by simpa only [sq] using mul_self_le_mul_self hc0 hc1
    linarith
  have hhm2_pos : 0 < (1 - ρ) ^ 2 + 2 * ρ * (1 - c) :=
    lt_of_le_of_ne (add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (by linarith)))
      (Ne.symm hhm_ne)
  intro X Y τ hX0 hX1 hY0 hY1 hτ0 hτ1
  have h1X : 0 ≤ 1 - X := sub_nonneg.mpr hX1
  have h1Y : 0 ≤ 1 - Y := sub_nonneg.mpr hY1
  set ψ1 : ℝ := Real.sqrt (X * Y)
  set ψ2 : ℝ := Real.sqrt ((1 - X) * (1 - Y))
  set ψ3 : ℝ := Real.sqrt (X * (1 - Y))
  set ψ4 : ℝ := Real.sqrt ((1 - X) * Y)
  have hψ1_sq : ψ1 ^ 2 = X * Y := Real.sq_sqrt (mul_nonneg hX0 hY0)
  have hψ2_sq : ψ2 ^ 2 = (1 - X) * (1 - Y) := Real.sq_sqrt (mul_nonneg h1X h1Y)
  have hψ3_sq : ψ3 ^ 2 = X * (1 - Y) := Real.sq_sqrt (mul_nonneg hX0 h1Y)
  have hψ4_sq : ψ4 ^ 2 = (1 - X) * Y := Real.sq_sqrt (mul_nonneg h1X hY0)
  have hψ_unit : ψ1 ^ 2 + ψ2 ^ 2 + ψ3 ^ 2 + ψ4 ^ 2 = 1 := by
    rw [hψ1_sq, hψ2_sq, hψ3_sq, hψ4_sq]; ring
  set G : ℝ := Real.sqrt (X * (1 - X) * Y * (1 - Y))
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hG_12 : G = ψ1 * ψ2 := by
    dsimp [G, ψ1, ψ2]; rw [← Real.sqrt_mul (mul_nonneg hX0 hY0)]; congr 1; ring
  have hG_34 : G = ψ3 * ψ4 := by
    dsimp [G, ψ3, ψ4]; rw [← Real.sqrt_mul (mul_nonneg hX0 h1Y)]; congr 1; ring
  set baseR : ℝ := ρ ^ 2 * X * (1 - Y) + (1 - X) * Y
  have hbase_tau : 0 ≤ baseR + 2 * ρ * (1 - 2 * τ) * G := by
    have hlow : (ρ * ψ3 - ψ4) ^ 2 ≤ baseR + 2 * ρ * (1 - 2 * τ) * G := by
      have : (ρ * ψ3 - ψ4) ^ 2 = baseR - 2 * ρ * G := by
        calc (ρ * ψ3 - ψ4) ^ 2 = ρ ^ 2 * ψ3 ^ 2 + ψ4 ^ 2 - 2 * ρ * (ψ3 * ψ4) := by ring
          _ = baseR - 2 * ρ * G := by rw [hψ3_sq, hψ4_sq, ← hG_34]; dsimp [baseR]; ring
      rw [this]
      have : 0 ≤ 4 * ρ * (1 - τ) * G := by positivity
      linarith
    exact le_trans (sq_nonneg _) hlow
  have hbase_plus : 0 ≤ baseR + 2 * ρ * G := by
    have : baseR + 2 * ρ * G = (ρ * ψ3 + ψ4) ^ 2 := by
      calc baseR + 2 * ρ * G = ρ ^ 2 * ψ3 ^ 2 + ψ4 ^ 2 + 2 * ρ * (ψ3 * ψ4) := by
            rw [hψ3_sq, hψ4_sq, ← hG_34]; dsimp [baseR]; ring
        _ = (ρ * ψ3 + ψ4) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have hQp_bound : (1 / 4 : ℝ) * Real.sqrt (qPlusKernel ρ c X Y τ (1 - τ)) ≤
      fac * ap / 8 +
        ((((1 - ρ ^ 2) / hp2) ^ 2 * fpSthR) * (1 / (8 * ap))) * ψ1 ^ 2 +
        (((ρ ^ 2 / hp2) * fpSthR) * (1 / (8 * ap))) * ψ3 ^ 2 +
        (((1 / hp2) * fpSthR) * (1 / (8 * ap))) * ψ4 ^ 2 +
        tpgR * (1 - 2 * τ) * G := by
    by_cases hfac0 : fac = 0
    · have hs0 : 1 - c ^ 2 = 0 := by rw [← hfac_id, hfac0, zero_mul]
      have hq0 : qPlusKernel ρ c X Y τ (1 - τ) = 0 := by
        unfold qPlusKernel; dsimp only; rw [hs0]; ring
      rw [hq0, Real.sqrt_zero, mul_zero, hfac0, htpg_def, hfp0_of_fac0 hfac0]
      norm_num
    · have hfac_pos : 0 < fac := lt_of_le_of_ne hfac_0 (Ne.symm hfac0)
      set Qred : ℝ := (fpSthR / fac) *
          ((((1 - ρ ^ 2) / hp2) ^ 2) * (X * Y) +
            (1 / hp2) * (baseR + 2 * ρ * (1 - 2 * τ) * G))
      have hQred_nn : 0 ≤ Qred := by
        dsimp [Qred]
        exact mul_nonneg (div_nonneg hfp_nn hfac_0)
          (add_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
            (mul_nonneg (by positivity) hbase_tau))
      have hQp_eq : qPlusKernel ρ c X Y τ (1 - τ) = fac ^ 2 * Qred := by
        unfold qPlusKernel; dsimp only [Qred, baseR, hp2, G]
        rw [hfac_id.symm]
        field_simp [ne_of_gt hfac_pos, ne_of_gt hhp2_pos]
        ring
      rw [hQp_eq, Real.sqrt_mul (sq_nonneg fac), Real.sqrt_sq hfac_0]
      have hlin := sqrt_linear_upper hQred_nn hap_R
      have hmul := mul_le_mul_of_nonneg_left hlin hfac_0
      calc (1 / 4 : ℝ) * (fac * Real.sqrt Qred)
          = fac * ((1 / 4 : ℝ) * Real.sqrt Qred) := by ring
        _ ≤ fac * (ap / 8 + Qred / (8 * ap)) := hmul
        _ = fac * ap / 8 +
              ((((1 - ρ ^ 2) / hp2) ^ 2 * fpSthR) * (1 / (8 * ap))) * ψ1 ^ 2 +
              (((ρ ^ 2 / hp2) * fpSthR) * (1 / (8 * ap))) * ψ3 ^ 2 +
              (((1 / hp2) * fpSthR) * (1 / (8 * ap))) * ψ4 ^ 2 +
              tpgR * (1 - 2 * τ) * G := by
            rw [htpg_def]; dsimp [Qred, baseR, hp2]
            rw [hψ1_sq, hψ3_sq, hψ4_sq]
            field_simp [ne_of_gt hfac_pos, ne_of_gt hap_R, ne_of_gt hhp2_pos]
            ring
  have hQm_bound : (1 / 4 : ℝ) * Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ)) ≤
      am / 8 + (ratioHm1 * (1 / (8 * am))) * ψ1 ^ 2 +
        ((ρ ^ 2 * qm) * (1 / (8 * am))) * ψ3 ^ 2 +
        (qm * (1 / (8 * am))) * ψ4 ^ 2 + tmgR * G := by
    have hQm_eq : qMinusKernel ρ c X Y τ (1 - τ) =
        ratioHm1 * (X * Y) + qm * (baseR + 2 * ρ * G) := by
      unfold qMinusKernel
      simp only [hhm_ne, ↓reduceIte, hhm1_eq, hqm_eq]
      dsimp [baseR, G]; ring
    have hQm_nn : 0 ≤ qMinusKernel ρ c X Y τ (1 - τ) := by
      rw [hQm_eq, hhm1_eq, hqm_eq]
      exact add_nonneg (mul_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hsTh2_0) (sq_nonneg _))
        (by positivity)) (mul_nonneg (div_nonneg hsTh2_0 (le_of_lt hhm2_pos)) hbase_plus)
    have hlin := sqrt_linear_upper hQm_nn ham_R
    calc (1 / 4 : ℝ) * Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ))
        ≤ am / 8 + qMinusKernel ρ c X Y τ (1 - τ) / (8 * am) := hlin
      _ = am / 8 + (ratioHm1 * (1 / (8 * am))) * ψ1 ^ 2 +
            ((ρ ^ 2 * qm) * (1 / (8 * am))) * ψ3 ^ 2 +
            (qm * (1 / (8 * am))) * ψ4 ^ 2 + tmgR * G := by
          rw [hQm_eq, hψ1_sq, hψ3_sq, hψ4_sq, htmg_def]; dsimp [baseR]
          field_simp [ne_of_gt ham_R]; ring
  have htau_comb : (tpgR * (1 - 2 * τ) + tmgR + 2 * (-29 / 100 : ℝ) ^ 2 * c * τ) * G ≤
      kapR * G :=
    mul_le_mul_of_nonneg_right (hkap_le τ hτ0 hτ1) hG_nn
  have hquad_sum : a11R * ψ1 ^ 2 + a22R * ψ2 ^ 2 + a33R * ψ3 ^ 2 + a44R * ψ4 ^ 2 + kapR * G ≤
      M_rem := by
    have hb1 := quad_block_bound hP1R_pos hR1R_nn hdisc1 (x := ψ1) (y := ψ2)
    have hb2 := quad_block_bound hP2R_pos hR2R_nn hdisc2 (x := ψ3) (y := ψ4)
    have hb1' : 0 ≤ (M_rem - a11R) * ψ1 ^ 2 - (kapR - lamR) * ψ1 * ψ2 + (M_rem - a22R) * ψ2 ^ 2 := by
      have : P1R * ψ1 ^ 2 ≤ (M_rem - a11R) * ψ1 ^ 2 :=
        mul_le_mul_of_nonneg_right hP1R_le (sq_nonneg _)
      have : R1R * ψ2 ^ 2 ≤ (M_rem - a22R) * ψ2 ^ 2 :=
        mul_le_mul_of_nonneg_right hR1R_le (sq_nonneg _)
      linarith
    have hb2' : 0 ≤ (M_rem - a33R) * ψ3 ^ 2 - lamR * ψ3 * ψ4 + (M_rem - a44R) * ψ4 ^ 2 := by
      have : P2R * ψ3 ^ 2 ≤ (M_rem - a33R) * ψ3 ^ 2 :=
        mul_le_mul_of_nonneg_right hP2R_le (sq_nonneg _)
      have : R2R * ψ4 ^ 2 ≤ (M_rem - a44R) * ψ4 ^ 2 :=
        mul_le_mul_of_nonneg_right hR2R_le (sq_nonneg _)
      linarith
    have hsplit : kapR * G = (kapR - lamR) * ψ1 * ψ2 + lamR * ψ3 * ψ4 := by
      have : lamR * ψ3 * ψ4 = lamR * G := by rw [hG_34]; ring
      have : (kapR - lamR) * ψ1 * ψ2 = (kapR - lamR) * G := by rw [hG_12]; ring
      linarith
    have hsum : M_rem * (ψ1 ^ 2 + ψ2 ^ 2 + ψ3 ^ 2 + ψ4 ^ 2) -
        (a11R * ψ1 ^ 2 + a22R * ψ2 ^ 2 + a33R * ψ3 ^ 2 + a44R * ψ4 ^ 2 + kapR * G) =
        ((M_rem - a11R) * ψ1 ^ 2 - (kapR - lamR) * ψ1 * ψ2 + (M_rem - a22R) * ψ2 ^ 2) +
        ((M_rem - a33R) * ψ3 ^ 2 - lamR * ψ3 * ψ4 + (M_rem - a44R) * ψ4 ^ 2) := by
      rw [hsplit]; ring
    rw [hψ_unit, mul_one] at hsum
    linarith
  have htr_eq : dualTraceKernel c X Y τ =
      ((9 / 70 : ℝ) ^ 2 * (c ^ 2 - 1 / 3) -
        (2 / 3 : ℝ) * ((9 / 70 : ℝ) * (-29 / 100 : ℝ)) -
        (1 / 3 : ℝ) * a22R) +
      (2 * (9 / 70 : ℝ) * (-29 / 100 : ℝ) * (1 - c ^ 2) + (-29 / 100 : ℝ) ^ 2 * c ^ 2) * ψ1 ^ 2 +
      a22R * ψ2 ^ 2 +
      ((9 / 70 : ℝ) * (-29 / 100 : ℝ) * (1 - c ^ 2)) * ψ3 ^ 2 +
      ((9 / 70 : ℝ) * (-29 / 100 : ℝ) * (1 - c ^ 2)) * ψ4 ^ 2 +
      (2 * (-29 / 100 : ℝ) ^ 2 * c * τ) * G := by
    unfold dualTraceKernel
    dsimp only [G]
    rw [hψ1_sq, hψ2_sq, hψ3_sq, hψ4_sq, ha22_def]
    ring
  rw [ha11_def, ha33_def, ha44_def] at hquad_sum
  dsimp only [hp2] at hQp_bound
  linarith [hQp_bound, hQm_bound, htr_eq, htau_comb, hquad_sum, hM_rem_le]

/-! ## Common Leaf Verification Soundness -/

set_option maxHeartbeats 800000 in
private theorem checkLeafCommonNat_sound
    {B1 rho cIv c2Iv sTh2Iv sTh2RedIv qMOverHm2Iv hm1Iv : INat}
    {b1 ρ c sTh2Red qm ratioHm1 : ℝ}
    {apN amN lamB : ℕ} {factored : Bool}
    (hb1 : B1.Contains b1)
    (hr : rho.Contains ρ) (hρ_pos : 0 < ρ) (hr1_le : rho.hi ≤ scaleS)
    (hc : cIv.Contains c) (hc1 : c ≤ 1)
    (hc2 : c2Iv.Contains (c ^ 2))
    (hsTh2 : sTh2Iv.Contains (1 - c ^ 2))
    (hsTh2Red : sTh2RedIv.Contains sTh2Red)
    (hfam : factored = true → b1 ^ 2 * sTh2Red = 1 - c ^ 2)
    (hqm : qMOverHm2Iv.Contains qm)
    (hhm1 : hm1Iv.Contains ratioHm1)
    (hhm_ne : (1 - ρ) ^ 2 + 2 * ρ * (1 - c) ≠ 0)
    (hqm_eq : qm = (1 - c ^ 2) / ((1 - ρ) ^ 2 + 2 * ρ * (1 - c)))
    (hhm1_eq : ratioHm1 = ((1 - ρ ^ 2) ^ 2 * (1 - c ^ 2)) /
        ((1 - ρ) ^ 2 + 2 * ρ * (1 - c)) ^ 2)
    (hok : checkLeafCommonNat B1 rho cIv c2Iv sTh2Iv sTh2RedIv qMOverHm2Iv hm1Iv
      apN amN lamB factored = true) :
    ∀ (X Y τ : ℝ), 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ (1 - τ)) +
          Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ))) +
        dualTraceKernel c X Y τ ≤
      (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) := by
  have hS := scaleS_pos
  have hSn := scaleS_nat_pos
  unfold checkLeafCommonNat at hok
  have hap_ne : apN ≠ 0 := by
    intro h0; subst h0; simp at hok
  have ham_ne : amN ≠ 0 := by
    intro h0; subst h0; simp at hok
  have hap_pos : 0 < apN := Nat.pos_of_ne_zero hap_ne
  have ham_pos : 0 < amN := Nat.pos_of_ne_zero ham_ne
  have hguard : (Nat.beq apN 0 || Nat.beq amN 0) = false := by
    simp [nat_beq_false hap_ne, nat_beq_false ham_ne]
  rw [hguard] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hr_hi_pos : 0 < rho.hi := by
    have : 0 < (rho.hi : ℝ) / SR := lt_of_lt_of_le hρ_pos hr.2
    have : (0 : ℝ) < (rho.hi : ℝ) := (div_pos_iff_of_pos_right hS).mp this
    exact_mod_cast this
  have hρ_le1 : ρ ≤ 1 := by
    calc ρ ≤ (rho.hi : ℝ) / SR := hr.2
      _ ≤ 1 := (div_le_one hS).mpr (by rw [← scaleS_cast]; exact_mod_cast hr1_le)
  have hc0 : 0 ≤ c := contains_nonneg hc
  have hsTh2_0 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hb1_0 : 0 ≤ b1 := contains_nonneg hb1
  have hsTh2Red_0 : 0 ≤ sTh2Red := contains_nonneg hsTh2Red
  -- Monotone hp bounds (generalized to opaque INat variables so large Nat constants never unfold)
  have hhp_s := hpMonoNat_sound hr hc hr1_le hc1
  generalize hhp_tup : hpMonoNat rho cIv = hpTup at hok hhp_s
  rcases hpTup with ⟨f1Iv, f3Iv, f4Iv, fgIv⟩
  obtain ⟨hf1, hf3, hf4, hfg⟩ := hhp_s
  clear hhp_tup
  set hp2 : ℝ := 1 + ρ ^ 2 + 2 * ρ * c
  have hhp2_pos : 0 < hp2 := by dsimp [hp2]; nlinarith
  set hm2 : ℝ := (1 - ρ) ^ 2 + 2 * ρ * (1 - c)
  have hhm2_pos : 0 < hm2 := lt_of_le_of_ne (by dsimp [hm2]; nlinarith) (Ne.symm hhm_ne)
  -- Interval inclusions for hm3Iv, hm4Iv, hmGIv
  have hrho2 : (nsq rho).Contains (ρ ^ 2) := contains_nsq hr
  have htwo : (npt (2 * scaleS)).Contains 2 := by
    unfold CertEngine.INat.Contains npt; push_cast; rw [mul_div_cancel_right₀ _ SR_ne]
    exact ⟨le_rfl, le_rfl⟩
  have hhm3 : (nmul (nsq rho) qMOverHm2Iv).Contains (ρ ^ 2 * qm) := contains_nmul hrho2 hqm
  have hhmG : (nmul (nmul (npt (2 * scaleS)) rho) qMOverHm2Iv).Contains (2 * ρ * qm) := by
    simpa [mul_assoc] using contains_nmul (contains_nmul htwo hr) hqm
  -- Factored / unfactored factor & fpSth
  set fac : ℝ := if factored then b1 else 1
  set fpSthR : ℝ := if factored then b1 * sTh2Red else (1 - c ^ 2)
  have hfac_0 : 0 ≤ fac := by dsimp [fac]; split_ifs <;> linarith
  have hfac_hi : fac ≤ ((if factored then B1.hi else scaleS : ℕ) : ℝ) / SR := by
    dsimp [fac]
    cases factored
    · simp [scaleS_cast, div_self SR_ne]
    · simpa using hb1.2
  have hfpSth_iv : (if factored then nmul B1 sTh2RedIv else sTh2Iv).Contains fpSthR := by
    dsimp [fpSthR]
    cases factored
    · simpa using hsTh2
    · simpa using contains_nmul hb1 hsTh2Red
  have hfac_id : fac * fpSthR = 1 - c ^ 2 := by
    dsimp [fac, fpSthR]
    cases hfb : factored
    · simp
    · simp only [↓reduceIte]
      calc b1 * (b1 * sTh2Red) = b1 ^ 2 * sTh2Red := by ring
        _ = 1 - c ^ 2 := hfam hfb
  -- Witness rationals
  set ap : ℝ := (apN : ℝ) / 1024
  set am : ℝ := (amN : ℝ) / 1024
  have hap_R : 0 < ap := by dsimp [ap]; positivity
  have ham_R : 0 < am := by dsimp [am]; positivity
  have hiap_iv : (nrat 128 apN).Contains (1 / (8 * ap)) := by
    have heq : (128 : ℝ) / (apN : ℝ) = 1 / (8 * ap) := by dsimp [ap]; field_simp; ring
    rw [← heq]; exact contains_nrat 128 apN hap_pos
  have hiam_iv : (nrat 128 amN).Contains (1 / (8 * am)) := by
    have heq : (128 : ℝ) / (amN : ℝ) = 1 / (8 * am) := by dsimp [am]; field_simp; ring
    rw [← heq]; exact contains_nrat 128 amN ham_pos
  set hp1Iv := nmul f1Iv (if factored then nmul B1 sTh2RedIv else sTh2Iv)
  set hp3Iv := nmul f3Iv (if factored then nmul B1 sTh2RedIv else sTh2Iv)
  set hp4Iv := nmul f4Iv (if factored then nmul B1 sTh2RedIv else sTh2Iv)
  set hpGIv := nmul fgIv (if factored then nmul B1 sTh2RedIv else sTh2Iv)
  set tP1 := nmul hp1Iv (nrat 128 apN)
  set tP3 := nmul hp3Iv (nrat 128 apN)
  set tP4 := nmul hp4Iv (nrat 128 apN)
  set tPg := nmul hpGIv (nrat 128 apN)
  set tM1 := nmul hm1Iv (nrat 128 amN)
  set tM3 := nmul (nmul (nsq rho) qMOverHm2Iv) (nrat 128 amN)
  set tM4 := nmul qMOverHm2Iv (nrat 128 amN)
  set tMg := nmul (nmul (nmul (npt (2 * scaleS)) rho) qMOverHm2Iv) (nrat 128 amN)
  have htP1 : tP1.Contains ((((1 - ρ ^ 2) / hp2) ^ 2 * fpSthR) * (1 / (8 * ap))) :=
    contains_nmul (contains_nmul hf1 hfpSth_iv) hiap_iv
  have htP3 : tP3.Contains (((ρ ^ 2 / hp2) * fpSthR) * (1 / (8 * ap))) :=
    contains_nmul (contains_nmul hf3 hfpSth_iv) hiap_iv
  have htP4 : tP4.Contains (((1 / hp2) * fpSthR) * (1 / (8 * ap))) :=
    contains_nmul (contains_nmul hf4 hfpSth_iv) hiap_iv
  have htPg : tPg.Contains ((((2 * ρ) / hp2) * fpSthR) * (1 / (8 * ap))) :=
    contains_nmul (contains_nmul hfg hfpSth_iv) hiap_iv
  have htM1 : tM1.Contains (ratioHm1 * (1 / (8 * am))) := contains_nmul hhm1 hiam_iv
  have htM3 : tM3.Contains ((ρ ^ 2 * qm) * (1 / (8 * am))) := contains_nmul hhm3 hiam_iv
  have htM4 : tM4.Contains (qm * (1 / (8 * am))) := contains_nmul hqm hiam_iv
  have htMg : tMg.Contains ((2 * ρ * qm) * (1 / (8 * am))) := contains_nmul hhmG hiam_iv
  -- Lower bound on (11/32) * W(ρ) before generalizing cwLo to an opaque Nat variable
  have hcw_le : (((11 * (rho.hi * rho.hi + scaleS2)) / (64 * rho.hi) : ℕ) : ℝ) / SR ≤
      (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) := by
    set r1 : ℝ := (rho.hi : ℝ) / SR
    have hr1_pos : 0 < r1 := lt_of_lt_of_le hρ_pos hr.2
    have hr1_le1 : r1 ≤ 1 := (div_le_one hS).mpr (by rw [← scaleS_cast]; exact_mod_cast hr1_le)
    have hden_pos : 0 < 64 * rho.hi := Nat.mul_pos (by decide) hr_hi_pos
    calc (((11 * (rho.hi * rho.hi + scaleS2)) / (64 * rho.hi) : ℕ) : ℝ) / SR
        ≤ (((11 * (rho.hi * rho.hi + scaleS2) : ℕ) : ℝ) / ((64 * rho.hi : ℕ) : ℝ)) / SR :=
          div_le_div_of_nonneg_right (nat_div_le_real hden_pos) (le_of_lt hS)
      _ = (11 / 32 : ℝ) * ((r1 + 1 / r1) / 2) := by
          push_cast; dsimp [r1]; field_simp [SR_ne]; ring
      _ ≤ (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) := by
          have hW : (r1 + 1 / r1) / 2 ≤ (ρ + 1 / ρ) / 2 := by
            have hdiff : (ρ + 1 / ρ) / 2 - (r1 + 1 / r1) / 2 =
                (r1 - ρ) * (1 - ρ * r1) / (2 * ρ * r1) := by field_simp; ring
            have hnn : 0 ≤ (r1 - ρ) * (1 - ρ * r1) / (2 * ρ * r1) :=
              div_nonneg (mul_nonneg (by linarith [hr.2]) (by nlinarith)) (by positivity)
            linarith
          nlinarith
  generalize (11 * (rho.hi * rho.hi + scaleS2)) / (64 * rho.hi) = cwLo at hok hcw_le
  generalize htP1_g : tP1 = tP1v at hok htP1
  generalize htP3_g : tP3 = tP3v at hok htP3
  generalize htP4_g : tP4 = tP4v at hok htP4
  generalize htPg_g : tPg = tPgv at hok htPg
  generalize htM1_g : tM1 = tM1v at hok htM1
  generalize htM3_g : tM3 = tM3v at hok htM3
  generalize htM4_g : tM4 = tM4v at hok htM4
  generalize htMg_g : tMg = tMgv at hok htMg
  clear htP1_g htP3_g htP4_g htPg_g htM1_g htM3_g htM4_g htMg_g
  -- Extract boolean conditions from hok
  set facHi := if factored then B1.hi else scaleS
  set mPos := cwLo + u2Div3Lo + tailNegLo
  set mNeg := cdivNat (facHi * (apN * 2048)) scaleS + amN * 2048 + cdivNat (u2Hi * c2Iv.hi) scaleS
  set a11Pos := tP1v.hi + tM1v.hi + cdivNat (v2Hi * c2Iv.hi) scaleS
  set a11Neg := (twoUvAbsLo * sTh2Iv.lo) / scaleS
  set uvNeg := (uvAbsLo * sTh2Iv.lo) / scaleS
  set a33Pos := tP3v.hi + tM3v.hi
  set a44Pos := tP4v.hi + tM4v.hi
  by_cases hcP1 : Nat.ble (mPos + a11Neg) (mNeg + a11Pos)
  · simp [hcP1] at hok
  simp only [hcP1, Bool.false_eq_true, ↓reduceIte] at hok
  have hP1_nat : mNeg + a11Pos < mPos + a11Neg := by
    have : ¬ mPos + a11Neg ≤ mNeg + a11Pos := fun h => hcP1 (Nat.ble_eq.mpr h)
    omega
  set P1n := (mPos + a11Neg) - (mNeg + a11Pos)
  by_cases hcR1 : natLt mPos (mNeg + v2Hi)
  · simp [hcR1] at hok
  simp only [hcR1, Bool.false_eq_true, ↓reduceIte] at hok
  have hR1_nat : mNeg + v2Hi ≤ mPos := natLt_eq_false.mp (Bool.eq_false_iff.mpr hcR1)
  set R1n := mPos - (mNeg + v2Hi)
  by_cases hcP2 : Nat.ble (mPos + uvNeg) (mNeg + a33Pos)
  · simp [hcP2] at hok
  simp only [hcP2, Bool.false_eq_true, ↓reduceIte] at hok
  have hP2_nat : mNeg + a33Pos < mPos + uvNeg := by
    have : ¬ mPos + uvNeg ≤ mNeg + a33Pos := fun h => hcP2 (Nat.ble_eq.mpr h)
    omega
  set P2n := (mPos + uvNeg) - (mNeg + a33Pos)
  by_cases hcR2 : natLt (mPos + uvNeg) (mNeg + a44Pos)
  · simp [hcR2] at hok
  simp only [hcR2, Bool.false_eq_true, ↓reduceIte] at hok
  have hR2_nat : mNeg + a44Pos ≤ mPos + uvNeg := natLt_eq_false.mp (Bool.eq_false_iff.mpr hcR2)
  set R2n := (mPos + uvNeg) - (mNeg + a44Pos)
  set twoV2CHi := cdivNat (twoV2Hi * cIv.hi) scaleS
  set twoTpgLo := 2 * tPgv.lo
  set extraHi := if Nat.ble twoTpgLo twoV2CHi then twoV2CHi - twoTpgLo else 0
  set kappaHi := tPgv.hi + tMgv.hi + extraHi
  set lamScaled := lamB * 16384
  set q1Abs := absDiffNat (kappaHi + lamBias) lamScaled
  set q2Abs := absDiffNat lamScaled lamBias
  obtain ⟨hd1_b, hd2_b⟩ := Bool.and_eq_true_iff.mp hok
  have hd1_nat : q1Abs * q1Abs ≤ 4 * P1n * R1n := Nat.ble_eq.mp hd1_b
  have hd2_nat : q2Abs * q2Abs ≤ 4 * P2n * R2n := Nat.ble_eq.mp hd2_b
  -- Numeric constant bounds
  have hu2Hi_le : (9 / 70 : ℝ) ^ 2 ≤ (u2Hi : ℝ) / SR := by
    rw [SR_def]; norm_num [u2Hi]
  have hu2Div3_le : (u2Div3Lo : ℝ) / SR ≤ (9 / 70 : ℝ) ^ 2 * (1 / 3) := by
    rw [SR_def]; norm_num [u2Div3Lo]
  have hv2Hi_le : (-29 / 100 : ℝ) ^ 2 ≤ (v2Hi : ℝ) / SR := by
    rw [SR_def]; norm_num [v2Hi]
  have htwoV2Hi_le : 2 * (-29 / 100 : ℝ) ^ 2 ≤ (twoV2Hi : ℝ) / SR := by
    rw [SR_def]; norm_num [twoV2Hi]
  have huvAbs_le : (uvAbsLo : ℝ) / SR ≤ (9 / 70 : ℝ) * (29 / 100 : ℝ) := by
    rw [SR_def]; norm_num [uvAbsLo]
  have htwoUvAbs_le : (twoUvAbsLo : ℝ) / SR ≤ 2 * (9 / 70 : ℝ) * (29 / 100 : ℝ) := by
    rw [SR_def]; norm_num [twoUvAbsLo]
  have htail_le : (tailNegLo : ℝ) / SR ≤
      (2 / 3 : ℝ) * ((9 / 70 : ℝ) * (-29 / 100 : ℝ)) + (1 / 3 : ℝ) * (-29 / 100 : ℝ) ^ 2 := by
    rw [SR_def]; norm_num [tailNegLo]
  -- Translate Nat inequalities to ℝ at scale S
  set M_rem : ℝ := ((mPos : ℝ) - (mNeg : ℝ)) / SR
  have hM_rem_le : M_rem ≤
      (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) -
        (fac * ap / 8 + am / 8 + (9 / 70 : ℝ) ^ 2 * (c ^ 2 - 1 / 3) -
          (2 / 3 : ℝ) * ((9 / 70 : ℝ) * (-29 / 100 : ℝ)) -
          (1 / 3 : ℝ) * (-29 / 100 : ℝ) ^ 2) := by
    have h1 : fac * ap / 8 ≤ (cdivNat (facHi * (apN * 2048)) scaleS : ℝ) / SR := by
      have hmul : fac * ap / 8 ≤ (((facHi * (apN * 2048) : ℕ) : ℝ) / SR) / SR := by
        have heq : (((facHi * (apN * 2048) : ℕ) : ℝ) / SR) / SR =
            ((facHi : ℝ) / SR) * ((apN : ℝ) * 2048 / SR) := by push_cast; ring
        have hap_eq : (apN : ℝ) * 2048 / SR = ap / 8 := by
          dsimp [ap]; rw [SR_def]; ring
        rw [heq, hap_eq]
        have : fac * (ap / 8) ≤ ((facHi : ℝ) / SR) * (ap / 8) :=
          mul_le_mul_of_nonneg_right hfac_hi (by positivity)
        linarith
      exact le_trans hmul
        (div_le_div_of_nonneg_right (real_le_cdivNat_SR _) (le_of_lt hS))
    have h2 : am / 8 = ((amN * 2048 : ℕ) : ℝ) / SR := by
      dsimp [am]; rw [SR_def]; push_cast; ring
    have h3 : (9 / 70 : ℝ) ^ 2 * c ^ 2 ≤ (cdivNat (u2Hi * c2Iv.hi) scaleS : ℝ) / SR := by
      have hm : (9 / 70 : ℝ) ^ 2 * c ^ 2 ≤ (((u2Hi * c2Iv.hi : ℕ) : ℝ) / SR) / SR := by
        have heq : (((u2Hi * c2Iv.hi : ℕ) : ℝ) / SR) / SR =
            ((u2Hi : ℝ) / SR) * ((c2Iv.hi : ℝ) / SR) := by push_cast; ring
        rw [heq]
        exact mul_le_mul hu2Hi_le hc2.2 (sq_nonneg c) (by positivity)
      exact le_trans hm (div_le_div_of_nonneg_right (real_le_cdivNat_SR _) (le_of_lt hS))
    have hmPos_R : (mPos : ℝ) / SR = (cwLo : ℝ) / SR + (u2Div3Lo : ℝ) / SR + (tailNegLo : ℝ) / SR := by
      dsimp [mPos]; push_cast; ring
    have hmNeg_R : (mNeg : ℝ) / SR =
        (cdivNat (facHi * (apN * 2048)) scaleS : ℝ) / SR +
        ((amN * 2048 : ℕ) : ℝ) / SR +
        (cdivNat (u2Hi * c2Iv.hi) scaleS : ℝ) / SR := by
      dsimp [mNeg]; push_cast; ring
    have hM_eq : M_rem = (mPos : ℝ) / SR - (mNeg : ℝ) / SR := by dsimp [M_rem]; ring
    linarith
  -- Upper bounds on quadratic coefficients a11, a22, a33, a44, kappa
  set a11R : ℝ := (((1 - ρ ^ 2) / hp2) ^ 2 * fpSthR) * (1 / (8 * ap)) +
      ratioHm1 * (1 / (8 * am)) +
      2 * (9 / 70 : ℝ) * (-29 / 100 : ℝ) * (1 - c ^ 2) + (-29 / 100 : ℝ) ^ 2 * c ^ 2
  set a22R : ℝ := (-29 / 100 : ℝ) ^ 2
  set a33R : ℝ := ((ρ ^ 2 / hp2) * fpSthR) * (1 / (8 * ap)) +
      (ρ ^ 2 * qm) * (1 / (8 * am)) + (9 / 70 : ℝ) * (-29 / 100 : ℝ) * (1 - c ^ 2)
  set a44R : ℝ := ((1 / hp2) * fpSthR) * (1 / (8 * ap)) +
      qm * (1 / (8 * am)) + (9 / 70 : ℝ) * (-29 / 100 : ℝ) * (1 - c ^ 2)
  set tpgR : ℝ := (((2 * ρ) / hp2) * fpSthR) * (1 / (8 * ap))
  set tmgR : ℝ := (2 * ρ * qm) * (1 / (8 * am))
  have ha11_le : a11R ≤ ((a11Pos : ℝ) - (a11Neg : ℝ)) / SR := by
    have hv2c2 : (-29 / 100 : ℝ) ^ 2 * c ^ 2 ≤ (cdivNat (v2Hi * c2Iv.hi) scaleS : ℝ) / SR := by
      have hm : (-29 / 100 : ℝ) ^ 2 * c ^ 2 ≤ (((v2Hi * c2Iv.hi : ℕ) : ℝ) / SR) / SR := by
        have heq : (((v2Hi * c2Iv.hi : ℕ) : ℝ) / SR) / SR =
            ((v2Hi : ℝ) / SR) * ((c2Iv.hi : ℝ) / SR) := by push_cast; ring
        rw [heq]; exact mul_le_mul hv2Hi_le hc2.2 (sq_nonneg c) (by positivity)
      exact le_trans hm (div_le_div_of_nonneg_right (real_le_cdivNat_SR _) (le_of_lt hS))
    have huv2 : (a11Neg : ℝ) / SR ≤ 2 * (9 / 70 : ℝ) * (29 / 100 : ℝ) * (1 - c ^ 2) := by
      calc (a11Neg : ℝ) / SR
          ≤ (((twoUvAbsLo * sTh2Iv.lo : ℕ) : ℝ) / SR) / SR :=
            div_le_div_of_nonneg_right (nat_div_SR_le _) (le_of_lt hS)
        _ = ((twoUvAbsLo : ℝ) / SR) * ((sTh2Iv.lo : ℝ) / SR) := by push_cast; ring
        _ ≤ (2 * (9 / 70 : ℝ) * (29 / 100 : ℝ)) * (1 - c ^ 2) :=
            mul_le_mul htwoUvAbs_le hsTh2.1 (by positivity) (by positivity)
    have hpos_eq : (a11Pos : ℝ) / SR =
        (tP1v.hi : ℝ) / SR + (tM1v.hi : ℝ) / SR + (cdivNat (v2Hi * c2Iv.hi) scaleS : ℝ) / SR := by
      dsimp [a11Pos]; push_cast; ring
    have hsub_eq : ((a11Pos : ℝ) - (a11Neg : ℝ)) / SR = (a11Pos : ℝ) / SR - (a11Neg : ℝ) / SR := by
      ring
    dsimp [a11R]
    linarith [htP1.2, htM1.2]
  have huv1 : (uvNeg : ℝ) / SR ≤ (9 / 70 : ℝ) * (29 / 100 : ℝ) * (1 - c ^ 2) := by
    calc (uvNeg : ℝ) / SR
        ≤ (((uvAbsLo * sTh2Iv.lo : ℕ) : ℝ) / SR) / SR :=
          div_le_div_of_nonneg_right (nat_div_SR_le _) (le_of_lt hS)
      _ = ((uvAbsLo : ℝ) / SR) * ((sTh2Iv.lo : ℝ) / SR) := by push_cast; ring
      _ ≤ ((9 / 70 : ℝ) * (29 / 100 : ℝ)) * (1 - c ^ 2) :=
          mul_le_mul huvAbs_le hsTh2.1 (by positivity) (by positivity)
  have ha33_le : a33R ≤ ((a33Pos : ℝ) - (uvNeg : ℝ)) / SR := by
    have hpos_eq : ((a33Pos : ℝ) - (uvNeg : ℝ)) / SR =
        (tP3v.hi : ℝ) / SR + (tM3v.hi : ℝ) / SR - (uvNeg : ℝ) / SR := by
      dsimp [a33Pos]; push_cast; ring
    rw [hpos_eq]; dsimp [a33R]; linarith [htP3.2, htM3.2, huv1]
  have ha44_le : a44R ≤ ((a44Pos : ℝ) - (uvNeg : ℝ)) / SR := by
    have hpos_eq : ((a44Pos : ℝ) - (uvNeg : ℝ)) / SR =
        (tP4v.hi : ℝ) / SR + (tM4v.hi : ℝ) / SR - (uvNeg : ℝ) / SR := by
      dsimp [a44Pos]; push_cast; ring
    rw [hpos_eq]; dsimp [a44R]; linarith [htP4.2, htM4.2, huv1]
  -- Extra slope & kappa bound
  have hextra_le : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      (2 * (-29 / 100 : ℝ) ^ 2 * c - 2 * tpgR) * τ ≤ (extraHi : ℝ) / SR := by
    intro τ hτ0 hτ1
    have h2v2c : 2 * (-29 / 100 : ℝ) ^ 2 * c ≤ (twoV2CHi : ℝ) / SR := by
      have hm : 2 * (-29 / 100 : ℝ) ^ 2 * c ≤ (((twoV2Hi * cIv.hi : ℕ) : ℝ) / SR) / SR := by
        have heq : (((twoV2Hi * cIv.hi : ℕ) : ℝ) / SR) / SR =
            ((twoV2Hi : ℝ) / SR) * ((cIv.hi : ℝ) / SR) := by push_cast; ring
        rw [heq]; exact mul_le_mul htwoV2Hi_le hc.2 hc0 (by positivity)
      exact le_trans hm (div_le_div_of_nonneg_right (real_le_cdivNat_SR _) (le_of_lt hS))
    have h2tpg : (twoTpgLo : ℝ) / SR ≤ 2 * tpgR := by
      have heq : (twoTpgLo : ℝ) / SR = 2 * ((tPgv.lo : ℝ) / SR) := by
        dsimp [twoTpgLo]; push_cast; ring
      rw [heq]; linarith [htPg.1]
    have hextra_nn : 0 ≤ (extraHi : ℝ) / SR := by positivity
    have hdiff_le : 2 * (-29 / 100 : ℝ) ^ 2 * c - 2 * tpgR ≤ (extraHi : ℝ) / SR := by
      dsimp [extraHi]
      cases hble : Nat.ble twoTpgLo twoV2CHi
      · have hgt : twoV2CHi < twoTpgLo := by
          have : ¬ twoTpgLo ≤ twoV2CHi := fun h => by rw [Nat.ble_eq.mpr h] at hble; cases hble
          omega
        have : (twoV2CHi : ℝ) / SR < (twoTpgLo : ℝ) / SR :=
          div_lt_div_of_pos_right (by exact_mod_cast hgt) hS
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_zero, zero_div]
        linarith
      · have hle_n : twoTpgLo ≤ twoV2CHi := Nat.ble_eq.mp hble
        simp only [↓reduceIte, Nat.cast_sub hle_n, sub_div]
        linarith
    by_cases hsl : 0 ≤ 2 * (-29 / 100 : ℝ) ^ 2 * c - 2 * tpgR
    · calc (2 * (-29 / 100 : ℝ) ^ 2 * c - 2 * tpgR) * τ
          ≤ (2 * (-29 / 100 : ℝ) ^ 2 * c - 2 * tpgR) * 1 :=
            mul_le_mul_of_nonneg_left hτ1 hsl
        _ ≤ (extraHi : ℝ) / SR := by linarith
    · calc (2 * (-29 / 100 : ℝ) ^ 2 * c - 2 * tpgR) * τ ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hsl) hτ0
        _ ≤ (extraHi : ℝ) / SR := hextra_nn
  -- 2x2 PSD certificates
  set P1R : ℝ := (P1n : ℝ) / SR
  set R1R : ℝ := (R1n : ℝ) / SR
  set P2R : ℝ := (P2n : ℝ) / SR
  set R2R : ℝ := (R2n : ℝ) / SR
  set kapR : ℝ := (kappaHi : ℝ) / SR
  set lamR : ℝ := ((lamScaled : ℝ) - (lamBias : ℝ)) / SR
  have hP1R_pos : 0 < P1R := div_pos (by exact_mod_cast (Nat.sub_pos_of_lt hP1_nat)) hS
  have hR1R_nn : 0 ≤ R1R := by positivity
  have hP2R_pos : 0 < P2R := div_pos (by exact_mod_cast (Nat.sub_pos_of_lt hP2_nat)) hS
  have hR2R_nn : 0 ≤ R2R := by positivity
  have hP1R_le : P1R ≤ M_rem - a11R := by
    have : P1R = M_rem - ((a11Pos : ℝ) - (a11Neg : ℝ)) / SR := by
      dsimp [P1R, P1n, M_rem]; rw [Nat.cast_sub (le_of_lt hP1_nat)]; push_cast; ring
    linarith [ha11_le]
  have hR1R_le : R1R ≤ M_rem - a22R := by
    have : R1R = M_rem - (v2Hi : ℝ) / SR := by
      dsimp [R1R, R1n, M_rem]; rw [Nat.cast_sub hR1_nat]; push_cast; ring
    dsimp [a22R] at *; linarith [hv2Hi_le]
  have hP2R_le : P2R ≤ M_rem - a33R := by
    have : P2R = M_rem - ((a33Pos : ℝ) - (uvNeg : ℝ)) / SR := by
      dsimp [P2R, P2n, M_rem]; rw [Nat.cast_sub (le_of_lt hP2_nat)]; push_cast; ring
    linarith [ha33_le]
  have hR2R_le : R2R ≤ M_rem - a44R := by
    have : R2R = M_rem - ((a44Pos : ℝ) - (uvNeg : ℝ)) / SR := by
      dsimp [R2R, R2n, M_rem]; rw [Nat.cast_sub hR2_nat]; push_cast; ring
    linarith [ha44_le]
  have hdisc1 : (kapR - lamR) ^ 2 ≤ 4 * P1R * R1R := by
    have hcast : ((q1Abs : ℝ) / SR) ^ 2 ≤ 4 * P1R * R1R := by
      dsimp [P1R, R1R]
      have hmul : (q1Abs : ℝ) ^ 2 ≤ 4 * (P1n : ℝ) * (R1n : ℝ) := by
        have : ((q1Abs * q1Abs : ℕ) : ℝ) ≤ ((4 * P1n * R1n : ℕ) : ℝ) := by exact_mod_cast hd1_nat
        push_cast at this; linarith
      rw [div_pow]
      calc (q1Abs : ℝ) ^ 2 / SR ^ 2 ≤ (4 * (P1n : ℝ) * (R1n : ℝ)) / SR ^ 2 :=
            div_le_div_of_nonneg_right hmul (by positivity)
        _ = 4 * ((P1n : ℝ) / SR) * ((R1n : ℝ) / SR) := by ring
    have hqeq : ((q1Abs : ℝ) / SR) ^ 2 = (kapR - lamR) ^ 2 := by
      rw [div_pow]; dsimp [q1Abs, kapR, lamR]
      rw [absDiffNat_cast_sq]; push_cast; field_simp [SR_ne]; ring
    linarith
  have hdisc2 : lamR ^ 2 ≤ 4 * P2R * R2R := by
    have hcast : ((q2Abs : ℝ) / SR) ^ 2 ≤ 4 * P2R * R2R := by
      dsimp [P2R, R2R]
      have hmul : (q2Abs : ℝ) ^ 2 ≤ 4 * (P2n : ℝ) * (R2n : ℝ) := by
        have : ((q2Abs * q2Abs : ℕ) : ℝ) ≤ ((4 * P2n * R2n : ℕ) : ℝ) := by exact_mod_cast hd2_nat
        push_cast at this; linarith
      rw [div_pow]
      calc (q2Abs : ℝ) ^ 2 / SR ^ 2 ≤ (4 * (P2n : ℝ) * (R2n : ℝ)) / SR ^ 2 :=
            div_le_div_of_nonneg_right hmul (by positivity)
        _ = 4 * ((P2n : ℝ) / SR) * ((R2n : ℝ) / SR) := by ring
    have hqeq : ((q2Abs : ℝ) / SR) ^ 2 = lamR ^ 2 := by
      rw [div_pow]; dsimp [q2Abs, lamR]
      rw [absDiffNat_cast_sq, div_pow]
    linarith
  have hfp_nn : 0 ≤ fpSthR := by dsimp [fpSthR]; split_ifs <;> positivity
  have hfp0_of_fac0 : fac = 0 → fpSthR = 0 := by
    intro hfac0
    dsimp [fac] at hfac0
    cases hfb : factored
    · simp [hfb] at hfac0
    · simp [hfb] at hfac0; dsimp [fpSthR]; simp [hfb, hfac0]
  have hkap_le : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      tpgR * (1 - 2 * τ) + tmgR + 2 * (-29 / 100 : ℝ) ^ 2 * c * τ ≤ kapR := by
    intro τ hτ0 hτ1
    have hex := hextra_le τ hτ0 hτ1
    have hkap_eq : kapR = (tPgv.hi : ℝ) / SR + (tMgv.hi : ℝ) / SR + (extraHi : ℝ) / SR := by
      dsimp [kapR, kappaHi]; push_cast; ring
    linarith [htPg.2, htMg.2]
  exact quad_relaxation_pointwise_sound hρ_pos hc0 hc1 hfac_0 hfp_nn hfac_id hfp0_of_fac0
    hap_R ham_R hhm_ne hqm_eq hhm1_eq rfl rfl rfl rfl rfl rfl hM_rem_le hkap_le
    hP1R_pos hR1R_nn hP2R_pos hR2R_nn hP1R_le hR1R_le hP2R_le hR2R_le hdisc1 hdisc2

/-! ## Chart 1, Chart 2, and Stream Recursion Soundness -/

private theorem checkLeafChart1Nat_sound {B1 B2 : INat} {s t : ℝ}
    {apN amN lamB : ℕ} {factored : Bool}
    (hs : B1.Contains s) (ht : B2.Contains t)
    (hs_pos : 0 < s) (hs_lt1 : s < 1) (ht1 : t ≤ 1)
    (hok : checkLeafChart1Nat B1 B2 apN amN lamB factored = true) :
    let ρ := 1 - s
    let c := 1 - t * s ^ 2
    ∀ (X Y τ : ℝ), 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ (1 - τ)) +
          Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ))) +
        dualTraceKernel c X Y τ ≤
      (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) := by
  have hS := scaleS_pos
  have hSn := scaleS_nat_pos
  unfold checkLeafChart1Nat at hok
  have hB1_lt : ¬ scaleS ≤ B1.lo := by
    intro hge
    have : (1 : ℝ) ≤ (B1.lo : ℝ) / SR := (one_le_div hS).mpr (by rw [← scaleS_cast]; exact_mod_cast hge)
    linarith [hs.1]
  have hble1 : Nat.ble scaleS B1.lo = false :=
    Bool.eq_false_iff.mpr fun h => hB1_lt (Nat.ble_eq.mp h)
  rw [hble1] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  set one := npt scaleS
  set two := npt (2 * scaleS)
  have hone : one.Contains 1 := by
    dsimp [one]; unfold CertEngine.INat.Contains npt; rw [scaleS_cast, div_self SR_ne]
    exact ⟨le_rfl, le_rfl⟩
  have htwo : two.Contains 2 := by
    dsimp [two]; unfold CertEngine.INat.Contains npt; push_cast; rw [mul_div_cancel_right₀ _ SR_ne]
    exact ⟨le_rfl, le_rfl⟩
  set ρ : ℝ := 1 - s
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  set rho := nsubClamp one B1
  have hr : rho.Contains ρ := contains_nsubClamp hone hs (le_of_lt hρ_pos)
  have hr_hi_ne : rho.hi ≠ 0 := by
    intro h0
    have : ρ ≤ 0 := by have := hr.2; rw [h0] at this; simpa using this
    linarith
  have hbeq_r : Nat.beq rho.hi 0 = false := nat_beq_false hr_hi_ne
  rw [hbeq_r] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hr1_le : rho.hi ≤ scaleS := Nat.sub_le _ _
  have ht0 : 0 ≤ t := contains_nonneg ht
  set ts2R : ℝ := t * s ^ 2
  have hts2_le1 : ts2R ≤ 1 := by dsimp [ts2R]; nlinarith
  have hts2_0 : 0 ≤ ts2R := by dsimp [ts2R]; positivity
  set s2Var := nsq B1
  set ts2 := nmul B2 s2Var
  have hts2 : ts2.Contains ts2R := contains_nmul ht (contains_nsq hs)
  set c : ℝ := 1 - ts2R
  have hc0 : 0 ≤ c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 := by dsimp [c]; linarith
  set cIv := nsubClamp one ts2
  have hc : cIv.Contains c := contains_nsubClamp hone hts2 hc0
  set c2Iv := nsq cIv
  have hc2 : c2Iv.Contains (c ^ 2) := contains_nsq hc
  set sTh2Iv := nsubClamp one c2Iv
  have hsTh2 : sTh2Iv.Contains (1 - c ^ 2) :=
    contains_nsubClamp hone hc2 (by nlinarith)
  set twoMTs2 := nsubClamp two ts2
  have htwoMTs2 : twoMTs2.Contains (2 - ts2R) :=
    contains_nsubClamp htwo hts2 (by linarith)
  set sTh2RedIv := nmul B2 twoMTs2
  set sTh2RedR : ℝ := t * (2 - ts2R)
  have hsTh2Red : sTh2RedIv.Contains sTh2RedR := contains_nmul ht htwoMTs2
  have hfam : factored = true → s ^ 2 * sTh2RedR = 1 - c ^ 2 := by
    intro _; dsimp [sTh2RedR, c, ts2R]; ring
  set hm2RedIv := nadd one (nmul (nmul two rho) B2)
  set hm2RedR : ℝ := 1 + 2 * ρ * t
  have hhm2Red : hm2RedIv.Contains hm2RedR :=
    contains_nadd hone (contains_nmul (contains_nmul htwo hr) ht)
  have hhm2Red_lo : 0 < hm2RedIv.lo := by
    dsimp [hm2RedIv, nadd, one, npt]; exact Nat.add_pos_left hSn _
  -- Monotone t / (1 + 2 * ρ * t) enclosure
  set tOverHm : INat :=
    ⟨(B2.lo * scaleS2) / (scaleS2 + 2 * rho.hi * B2.lo),
     cdivNat (B2.hi * scaleS2) (scaleS2 + 2 * rho.lo * B2.hi)⟩
  have hS2_pos : 0 < scaleS2 := by decide
  have htOverHm : tOverHm.Contains (t / hm2RedR) := by
    set dLo := scaleS2 + 2 * rho.hi * B2.lo
    set dHi := scaleS2 + 2 * rho.lo * B2.hi
    have hdLo_pos : 0 < dLo := Nat.add_pos_left hS2_pos _
    have hdHi_pos : 0 < dHi := Nat.add_pos_left hS2_pos _
    set t0 : ℝ := (B2.lo : ℝ) / SR
    set t1 : ℝ := (B2.hi : ℝ) / SR
    set r0 : ℝ := (rho.lo : ℝ) / SR
    set r1 : ℝ := (rho.hi : ℝ) / SR
    have ht0_0 : 0 ≤ t0 := by positivity
    have hr0_0 : 0 ≤ r0 := by positivity
    have hhm_pos : 0 < hm2RedR := by dsimp [hm2RedR]; positivity
    constructor
    · calc ((B2.lo * scaleS2 / dLo : ℕ) : ℝ) / SR
          ≤ (((B2.lo * scaleS2 : ℕ) : ℝ) / (dLo : ℝ)) / SR :=
            div_le_div_of_nonneg_right (nat_div_le_real hdLo_pos) (le_of_lt hS)
        _ = t0 / (1 + 2 * r1 * t0) := by
            dsimp [dLo, t0, r1]; push_cast; field_simp [SR_ne]
        _ ≤ t / hm2RedR := by
            rw [div_le_div_iff₀ (by positivity) hhm_pos]
            dsimp [hm2RedR]
            have hcub : 0 ≤ (r1 - ρ) * (t * t0) :=
              mul_nonneg (by linarith [hr.2]) (mul_nonneg ht0 ht0_0)
            linarith [ht.1]
    · calc t / hm2RedR
          ≤ t1 / (1 + 2 * r0 * t1) := by
            rw [div_le_div_iff₀ hhm_pos (by positivity)]
            dsimp [hm2RedR]
            have hcub : 0 ≤ (ρ - r0) * (t * t1) :=
              mul_nonneg (by linarith [hr.1]) (mul_nonneg ht0 (le_trans ht0 ht.2))
            linarith [ht.2]
        _ = (((B2.hi * scaleS2 : ℕ) : ℝ) / (dHi : ℝ)) / SR := by
            dsimp [dHi, t1, r0]; push_cast; field_simp [SR_ne]
        _ ≤ (cdivNat (B2.hi * scaleS2) dHi : ℝ) / SR :=
            div_le_div_of_nonneg_right (real_le_cdivNat hdHi_pos) (le_of_lt hS)
  set qMOverHm2Iv := nmul tOverHm twoMTs2
  set qmR : ℝ := (t / hm2RedR) * (2 - ts2R)
  have hqm : qMOverHm2Iv.Contains qmR := contains_nmul htOverHm htwoMTs2
  set hm1Iv := ndiv (nmul (nsq (nsubClamp two B1)) qMOverHm2Iv) hm2RedIv
  set ratioHm1R : ℝ := ((2 - s) ^ 2 * qmR) / hm2RedR
  have htwoB1 : (nsubClamp two B1).Contains (2 - s) :=
    contains_nsubClamp htwo hs (by linarith)
  have hhm1 : hm1Iv.Contains ratioHm1R :=
    contains_ndiv (contains_nmul (contains_nsq htwoB1) hqm) hhm2Red hhm2Red_lo
  have hhm_eq : (1 - ρ) ^ 2 + 2 * ρ * (1 - c) = s ^ 2 * hm2RedR := by
    dsimp [ρ, c, ts2R, hm2RedR]; ring
  have hhm_ne : (1 - ρ) ^ 2 + 2 * ρ * (1 - c) ≠ 0 := by
    rw [hhm_eq]; exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hs_pos)) (by dsimp [hm2RedR]; positivity)
  have hqm_eq : qmR = (1 - c ^ 2) / ((1 - ρ) ^ 2 + 2 * ρ * (1 - c)) := by
    rw [hhm_eq]; dsimp [qmR, c, ts2R]
    field_simp [ne_of_gt hs_pos, show hm2RedR ≠ 0 by dsimp [hm2RedR]; positivity]
    ring
  have hhm1_eq : ratioHm1R = ((1 - ρ ^ 2) ^ 2 * (1 - c ^ 2)) /
      ((1 - ρ) ^ 2 + 2 * ρ * (1 - c)) ^ 2 := by
    rw [hhm_eq]; dsimp [ratioHm1R, qmR, ρ, c, ts2R]
    field_simp [ne_of_gt hs_pos, show hm2RedR ≠ 0 by dsimp [hm2RedR]; positivity]
    ring
  exact checkLeafCommonNat_sound hs hr hρ_pos hr1_le hc hc1 hc2 hsTh2 hsTh2Red hfam
    hqm hhm1 hhm_ne hqm_eq hhm1_eq hok

private theorem checkLeafChart2Nat_sound {B1 B2 : INat} {w t : ℝ}
    {apN amN lamB : ℕ} {factored : Bool}
    (hw : B1.Contains w) (ht : B2.Contains t)
    (hw_pos : 0 < w) (hw1 : w ≤ 1) (_ht1 : t ≤ 1) (hρ_pos_in : 0 < 1 - t * w)
    (hok : checkLeafChart2Nat B1 B2 apN amN lamB factored = true) :
    let ρ := 1 - t * w
    let c := 1 - w ^ 2
    ∀ (X Y τ : ℝ), 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ (1 - τ)) +
          Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ))) +
        dualTraceKernel c X Y τ ≤
      (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) := by
  have hS := scaleS_pos
  have hSn := scaleS_nat_pos
  unfold checkLeafChart2Nat at hok
  set one := npt scaleS
  set two := npt (2 * scaleS)
  have hone : one.Contains 1 := by
    dsimp [one]; unfold CertEngine.INat.Contains npt; rw [scaleS_cast, div_self SR_ne]
    exact ⟨le_rfl, le_rfl⟩
  have htwo : two.Contains 2 := by
    dsimp [two]; unfold CertEngine.INat.Contains npt; push_cast; rw [mul_div_cancel_right₀ _ SR_ne]
    exact ⟨le_rfl, le_rfl⟩
  set tw := nmul B2 B1
  have htw : tw.Contains (t * w) := contains_nmul ht hw
  have htw_lt : ¬ scaleS ≤ tw.lo := by
    intro hge
    have : (1 : ℝ) ≤ (tw.lo : ℝ) / SR := (one_le_div hS).mpr (by rw [← scaleS_cast]; exact_mod_cast hge)
    linarith [htw.1]
  have hble_tw : Nat.ble scaleS tw.lo = false :=
    Bool.eq_false_iff.mpr fun h => htw_lt (Nat.ble_eq.mp h)
  dsimp only at hok
  rw [hble_tw] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  set ρ : ℝ := 1 - t * w
  set rho := nsubClamp one tw
  have hr : rho.Contains ρ := contains_nsubClamp hone htw (le_of_lt hρ_pos_in)
  have hr_hi_ne : rho.hi ≠ 0 := by
    intro h0
    have : ρ ≤ 0 := by have := hr.2; rw [h0] at this; simpa using this
    linarith
  have hbeq_r : Nat.beq rho.hi 0 = false := nat_beq_false hr_hi_ne
  rw [hbeq_r] at hok
  simp only [Bool.false_eq_true, ↓reduceIte] at hok
  have hr1_le : rho.hi ≤ scaleS := Nat.sub_le _ _
  set w2 := nsq B1
  have hw2 : w2.Contains (w ^ 2) := contains_nsq hw
  set c : ℝ := 1 - w ^ 2
  have hc0 : 0 ≤ c := by dsimp [c]; nlinarith
  have hc1 : c ≤ 1 := by dsimp [c]; nlinarith
  set cIv := nsubClamp one w2
  have hc : cIv.Contains c := contains_nsubClamp hone hw2 hc0
  set c2Iv := nsq cIv
  have hc2 : c2Iv.Contains (c ^ 2) := contains_nsq hc
  set sTh2RedIv := nsubClamp two w2
  set sTh2RedR : ℝ := 2 - w ^ 2
  have hsTh2Red : sTh2RedIv.Contains sTh2RedR :=
    contains_nsubClamp htwo hw2 (by nlinarith)
  by_cases hsRed0 : Nat.beq sTh2RedIv.lo 0
  · simp [hsRed0] at hok
  simp only [hsRed0, Bool.false_eq_true, ↓reduceIte] at hok
  have hsRed_pos : 0 < sTh2RedIv.lo :=
    Nat.pos_of_ne_zero (fun h => hsRed0 (Nat.beq_eq.mpr h))
  set sTh2Iv := nsubClamp one c2Iv
  have hsTh2 : sTh2Iv.Contains (1 - c ^ 2) :=
    contains_nsubClamp hone hc2 (by nlinarith)
  have hfam : factored = true → w ^ 2 * sTh2RedR = 1 - c ^ 2 := by
    intro _; dsimp [sTh2RedR, c]; ring
  set ratioTwIv := ndiv (nsqDiff B2 B1) sTh2RedIv
  set ratioTwR : ℝ := (t - w) ^ 2 / sTh2RedR
  have hratioTw : ratioTwIv.Contains ratioTwR :=
    contains_ndiv (contains_nsqDiff ht hw) hsTh2Red hsRed_pos
  set denomIv := nadd one ratioTwIv
  have hdenom : denomIv.Contains (1 + ratioTwR) := contains_nadd hone hratioTw
  have hdenom_lo : 0 < denomIv.lo := by
    dsimp [denomIv, nadd, one, npt]; exact Nat.add_pos_left hSn _
  set qMOverHm2Iv := ndiv one denomIv
  set qmR : ℝ := 1 / (1 + ratioTwR)
  have hqm : qMOverHm2Iv.Contains qmR := contains_ndiv hone hdenom hdenom_lo
  have htw_0 : 0 ≤ t * w := mul_nonneg (contains_nonneg ht) (le_of_lt hw_pos)
  have htwo_tw : (nsubClamp two tw).Contains (2 - t * w) :=
    contains_nsubClamp htwo htw (by linarith)
  set hm1Iv := ndiv (nmul (nsq (nmul B2 (nsubClamp two tw))) (nsq qMOverHm2Iv)) sTh2RedIv
  set ratioHm1R : ℝ := ((t * (2 - t * w)) ^ 2 * qmR ^ 2) / sTh2RedR
  have hhm1 : hm1Iv.Contains ratioHm1R :=
    contains_ndiv (contains_nmul (contains_nsq (contains_nmul ht htwo_tw)) (contains_nsq hqm))
      hsTh2Red hsRed_pos
  have hsRedR_pos : 0 < sTh2RedR := by dsimp [sTh2RedR]; nlinarith
  have hsRedR_ne : sTh2RedR ≠ 0 := ne_of_gt hsRedR_pos
  set hm2RedR : ℝ := (t - w) ^ 2 + sTh2RedR
  have hhm2RedR_pos : 0 < hm2RedR := by dsimp [hm2RedR]; positivity
  have hhm2RedR_ne : hm2RedR ≠ 0 := ne_of_gt hhm2RedR_pos
  have hw_ne : w ≠ 0 := ne_of_gt hw_pos
  have hhm_eq : (1 - ρ) ^ 2 + 2 * ρ * (1 - c) = w ^ 2 * hm2RedR := by
    dsimp [ρ, c, hm2RedR, sTh2RedR]; ring
  have hhm_ne : (1 - ρ) ^ 2 + 2 * ρ * (1 - c) ≠ 0 := by
    rw [hhm_eq]; exact mul_ne_zero (pow_ne_zero 2 hw_ne) hhm2RedR_ne
  have h1p : 1 + ratioTwR = hm2RedR / sTh2RedR := by
    dsimp only [ratioTwR, hm2RedR]
    field_simp [hsRedR_ne]; ring
  have hqm_simp : qmR = sTh2RedR / hm2RedR := by
    dsimp only [qmR]; rw [h1p, one_div_div]
  have hsTh2_w : 1 - c ^ 2 = w ^ 2 * sTh2RedR := by
    dsimp [c, sTh2RedR]; ring
  have h1mrho2 : 1 - ρ ^ 2 = w * (t * (2 - t * w)) := by
    dsimp [ρ]; ring
  have hqm_eq : qmR = (1 - c ^ 2) / ((1 - ρ) ^ 2 + 2 * ρ * (1 - c)) := by
    rw [hqm_simp, hhm_eq, hsTh2_w]
    field_simp [hw_ne, hhm2RedR_ne]
  have hhm1_eq : ratioHm1R = ((1 - ρ ^ 2) ^ 2 * (1 - c ^ 2)) /
      ((1 - ρ) ^ 2 + 2 * ρ * (1 - c)) ^ 2 := by
    dsimp only [ratioHm1R]
    rw [hqm_simp, hhm_eq, hsTh2_w, h1mrho2]
    field_simp [hw_ne, hsRedR_ne, hhm2RedR_ne]
  exact checkLeafCommonNat_sound hw hr hρ_pos_in hr1_le hc hc1 hc2 hsTh2 hsTh2Red hfam
    hqm hhm1 hhm_ne hqm_eq hhm1_eq hok

private theorem verifyNatStream_sound (chart1 : Bool) :
    ∀ (fuel : ℕ) (B1 B2 : INat) (stream : ℕ),
      verifyNatStream chart1 fuel B1 B2 stream ≠ 0 →
      ∀ (x y : ℝ), B1.Contains x → B2.Contains y →
        (if chart1 then
          0 < x → x < 1 → y ≤ 1 →
            let ρ := 1 - x
            let c := 1 - y * x ^ 2
            ∀ (X Y τ : ℝ), 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → 0 ≤ τ → τ ≤ 1 →
              (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ (1 - τ)) +
                  Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ))) +
                dualTraceKernel c X Y τ ≤
              (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2)
        else
          0 < x → x ≤ 1 → y ≤ 1 → 0 < 1 - y * x →
            let ρ := 1 - y * x
            let c := 1 - x ^ 2
            ∀ (X Y τ : ℝ), 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → 0 ≤ τ → τ ≤ 1 →
              (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ (1 - τ)) +
                  Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ))) +
                dualTraceKernel c X Y τ ≤
              (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [verifyNatStream] at h
  | succ fuel ih =>
    intro B1 B2 stream hne x y hx hy
    unfold verifyNatStream at hne
    simp only [forceNatK_eq] at hne
    by_cases h1 : Nat.beq (stream % 4) 1
    · simp only [h1, ↓reduceIte] at hne
      set s1 := stream / 4
      set s2 := verifyNatStream chart1 fuel ⟨B1.lo, (B1.lo + B1.hi) / 2⟩ B2 s1
      have hs2_ne : s2 ≠ 0 := by
        intro h0; simp [s2, h0] at hne
      have hs2_beq : Nat.beq s2 0 = false := nat_beq_false hs2_ne
      simp only [s2, hs2_beq, Bool.false_eq_true, ↓reduceIte] at hne
      rcases le_total x ((((B1.lo + B1.hi) / 2 : ℕ) : ℝ) / SR) with hxl | hxr
      · exact ih ⟨B1.lo, (B1.lo + B1.hi) / 2⟩ B2 s1 hs2_ne x y ⟨hx.1, hxl⟩ hy
      · exact ih ⟨(B1.lo + B1.hi) / 2, B1.hi⟩ B2 s2 hne x y ⟨hxr, hx.2⟩ hy
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hne
      by_cases h2 : Nat.beq (stream % 4) 2
      · simp only [h2, ↓reduceIte] at hne
        set s1 := stream / 4
        set s2 := verifyNatStream chart1 fuel B1 ⟨B2.lo, (B2.lo + B2.hi) / 2⟩ s1
        have hs2_ne : s2 ≠ 0 := by
          intro h0; simp [s2, h0] at hne
        have hs2_beq : Nat.beq s2 0 = false := nat_beq_false hs2_ne
        simp only [s2, hs2_beq, Bool.false_eq_true, ↓reduceIte] at hne
        rcases le_total y ((((B2.lo + B2.hi) / 2 : ℕ) : ℝ) / SR) with hyl | hyr
        · exact ih B1 ⟨B2.lo, (B2.lo + B2.hi) / 2⟩ s1 hs2_ne x y hx ⟨hy.1, hyl⟩
        · exact ih B1 ⟨(B2.lo + B2.hi) / 2, B2.hi⟩ s2 hne x y hx ⟨hyr, hy.2⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hne
        by_cases h3 : Nat.beq (stream % 4) 3
        · simp only [h3, ↓reduceIte] at hne
          set payload := (stream / 4) % 274877906944
          set factored := Nat.beq (payload % 2) 1
          set apN := (payload / 2) % 4096
          set amN := (payload / 8192) % 4096
          set lamB := (payload / 33554432) % 8192
          cases chart1
          · simp only [Bool.false_eq_true, ↓reduceIte] at hne ⊢
            have hok : checkLeafChart2Nat B1 B2 apN amN lamB factored = true := by
              cases hck : checkLeafChart2Nat B1 B2 apN amN lamB factored
              · simp [hck] at hne
              · rfl
            intro hx_pos hx1 hy1 hρ_pos
            exact checkLeafChart2Nat_sound hx hy hx_pos hx1 hy1 hρ_pos hok
          · simp only [↓reduceIte] at hne ⊢
            have hok : checkLeafChart1Nat B1 B2 apN amN lamB factored = true := by
              cases hck : checkLeafChart1Nat B1 B2 apN amN lamB factored
              · simp [hck] at hne
              · rfl
            intro hx_pos hx_lt1 hy1
            exact checkLeafChart1Nat_sound hx hy hx_pos hx_lt1 hy1 hok
        · simp [h3] at hne

private theorem checkNatChunk_ne_zero {chart1 : Bool} {B1 B2 : INat}
    (h : ∃ st : ℕ, checkNatChunk chart1 B1 B2 st = true) :
    ∃ st : ℕ, verifyNatStream chart1 26 B1 B2 st ≠ 0 := by
  obtain ⟨st, hst⟩ := h
  refine ⟨st, ?_⟩
  have heq : verifyNatStream chart1 26 B1 B2 st = 1 := Nat.beq_eq.mp hst
  omega

private theorem cover_unit_square_2x2 {x y : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (INat.Contains ⟨0, 8388608⟩ x ∧ INat.Contains ⟨0, 8388608⟩ y) ∨
    (INat.Contains ⟨0, 8388608⟩ x ∧ INat.Contains ⟨8388608, 16777216⟩ y) ∨
    (INat.Contains ⟨8388608, 16777216⟩ x ∧ INat.Contains ⟨0, 8388608⟩ y) ∨
    (INat.Contains ⟨8388608, 16777216⟩ x ∧ INat.Contains ⟨8388608, 16777216⟩ y) := by
  unfold CertEngine.INat.Contains
  rw [SR_def]; norm_num
  rcases le_total x (1 / 2 : ℝ) with hxl | hxr <;>
    rcases le_total y (1 / 2 : ℝ) with hyl | hyr
  · exact Or.inl ⟨⟨hx0, hxl⟩, ⟨hy0, hyl⟩⟩
  · exact Or.inr (Or.inl ⟨⟨hx0, hxl⟩, ⟨hyr, hy1⟩⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨⟨hxr, hx1⟩, ⟨hy0, hyl⟩⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨⟨hxr, hx1⟩, ⟨hyr, hy1⟩⟩))

private theorem cover_unit_interval_4 {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    INat.Contains ⟨0, 4194304⟩ z ∨
    INat.Contains ⟨4194304, 8388608⟩ z ∨
    INat.Contains ⟨8388608, 12582912⟩ z ∨
    INat.Contains ⟨12582912, 16777216⟩ z := by
  unfold CertEngine.INat.Contains
  rw [SR_def]; norm_num
  rcases le_total z (1 / 4 : ℝ) with h1 | h1
  · exact Or.inl ⟨hz0, h1⟩
  · rcases le_total z (1 / 2 : ℝ) with h2 | h2
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · rcases le_total z (3 / 4 : ℝ) with h3 | h3
      · exact Or.inr (Or.inr (Or.inl ⟨h2, h3⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h3, hz1⟩))

private theorem chart1_global_sound {s t : ℝ}
    (hs_pos : 0 < s) (hs_lt1 : s < 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let ρ := 1 - s
    let c := 1 - t * s ^ 2
    ∀ (X Y τ : ℝ), 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ (1 - τ)) +
          Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ))) +
        dualTraceKernel c X Y τ ≤
      (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) := by
  rcases cover_unit_square_2x2 (le_of_lt hs_pos) (le_of_lt hs_lt1) ht0 ht1 with
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c1Stream0_ok
    exact verifyNatStream_sound true 26 _ _ st hst s t hx hy hs_pos hs_lt1 ht1
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c1Stream1_ok
    exact verifyNatStream_sound true 26 _ _ st hst s t hx hy hs_pos hs_lt1 ht1
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c1Stream2_ok
    exact verifyNatStream_sound true 26 _ _ st hst s t hx hy hs_pos hs_lt1 ht1
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c1Stream3_ok
    exact verifyNatStream_sound true 26 _ _ st hst s t hx hy hs_pos hs_lt1 ht1

private theorem chart2_global_sound {w t : ℝ}
    (hw_pos : 0 < w) (hw1 : w ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hρ_pos : 0 < 1 - t * w) :
    let ρ := 1 - t * w
    let c := 1 - w ^ 2
    ∀ (X Y τ : ℝ), 0 ≤ X → X ≤ 1 → 0 ≤ Y → Y ≤ 1 → 0 ≤ τ → τ ≤ 1 →
      (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ (1 - τ)) +
          Real.sqrt (qMinusKernel ρ c X Y τ (1 - τ))) +
        dualTraceKernel c X Y τ ≤
      (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) := by
  rcases cover_unit_interval_4 (le_of_lt hw_pos) hw1 with hwA | hwB | hwC | hwD <;>
    rcases cover_unit_interval_4 ht0 ht1 with htA | htB | htC | htD
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream0_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwA htA hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream1_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwA htB hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream2_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwA htC hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream3_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwA htD hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream4_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwB htA hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream5_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwB htB hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream6_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwB htC hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream7_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwB htD hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream8_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwC htA hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream9_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwC htB hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream10_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwC htC hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream11_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwC htD hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream12_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwD htA hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream13_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwD htB hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream14_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwD htC hw_pos hw1 ht1 hρ_pos
  · obtain ⟨st, hst⟩ := checkNatChunk_ne_zero c2Stream15_ok
    exact verifyNatStream_sound false 26 _ _ st hst w t hwD htD hw_pos hw1 ht1 hρ_pos

/-! ## Global Reduced 6D Solenoidal Kernel Bound (`11 / 32 = 0.34375`) -/

/-- **Global Reduced Solenoidal Duality Inequality (`C_star = 11 / 32 = 0.34375`)**:
For all frequency ratios `ρ ∈ (0, 1]`, directional cosines `c ∈ [0, 1]`, in-plane polarization
weights `X, Y ∈ [0, 1]`, and complex phase correlations `τ, σ ∈ ℝ` with `|τ| + |σ| ≤ 1`,
`(1 / 4) (√Q_+ + √Q_-) + T_{9/70, -29/100}(c, X, Y, τ) ≤ (11 / 32) ((ρ + 1 / ρ) / 2)`. -/
theorem reduced_solenoidal_bound_11_32
    {ρ c X Y τ σ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hX0 : 0 ≤ X) (hX1 : X ≤ 1) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1)
    (hphase : |τ| + |σ| ≤ 1) :
    (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ σ) +
        Real.sqrt (qMinusKernel ρ c X Y τ σ)) +
      dualTraceKernel c X Y τ ≤
    (11 / 32 : ℝ) * ((ρ + 1 / ρ) / 2) := by
  have hσ_le : σ ≤ 1 - |τ| := by linarith [le_abs_self σ]
  have hτ_abs : |τ| ≤ 1 := by linarith [abs_nonneg σ]
  have hsTh2_0 : 0 ≤ 1 - c ^ 2 := by nlinarith
  have hhp2_pos : 0 < 1 + ρ ^ 2 + 2 * ρ * c := by nlinarith
  have hG_0 : 0 ≤ Real.sqrt (X * (1 - X) * Y * (1 - Y)) := Real.sqrt_nonneg _
  -- Step 1: monotonicity in σ ≤ 1 - |τ|, then monotonicity on τ ∈ [-1, 0] up to τ = 0
  set τ' : ℝ := max 0 τ
  have hτ'0 : 0 ≤ τ' := le_max_left _ _
  have hτ'1 : τ' ≤ 1 := max_le (by norm_num) (le_trans (le_abs_self τ) hτ_abs)
  have hQp_mono : qPlusKernel ρ c X Y τ σ ≤ qPlusKernel ρ c X Y τ' (1 - τ') := by
    unfold qPlusKernel; dsimp only
    have h1 : -τ + σ ≤ -τ' + (1 - τ') := by
      dsimp [τ']
      rcases le_total 0 τ with hpos | hneg
      · rw [max_eq_right hpos]; rw [abs_of_nonneg hpos] at hσ_le; linarith
      · rw [max_eq_left hneg]; rw [abs_of_nonpos hneg] at hσ_le; linarith
    have hcoef : 0 ≤ ((1 - c ^ 2) / (1 + ρ ^ 2 + 2 * ρ * c)) *
        (2 * ρ * Real.sqrt (X * (1 - X) * Y * (1 - Y))) := by positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hcoef
    linarith
  have hQm_mono : qMinusKernel ρ c X Y τ σ ≤ qMinusKernel ρ c X Y τ' (1 - τ') := by
    unfold qMinusKernel; dsimp only
    split_ifs with hhm0
    · exact le_rfl
    · have hhm_pos : 0 < (1 - ρ) ^ 2 + 2 * ρ * (1 - c) :=
        lt_of_le_of_ne (by nlinarith) (Ne.symm hhm0)
      have h1 : τ + σ ≤ τ' + (1 - τ') := by
        dsimp [τ']
        rcases le_total 0 τ with hpos | hneg
        · rw [max_eq_right hpos]; rw [abs_of_nonneg hpos] at hσ_le; linarith
        · rw [max_eq_left hneg]; rw [abs_of_nonpos hneg] at hσ_le; linarith
      have hcoef : 0 ≤ ((1 - c ^ 2) / ((1 - ρ) ^ 2 + 2 * ρ * (1 - c))) *
          (2 * ρ * Real.sqrt (X * (1 - X) * Y * (1 - Y))) := by positivity
      have hmul := mul_le_mul_of_nonneg_left h1 hcoef
      linarith
  have htr_mono : dualTraceKernel c X Y τ ≤ dualTraceKernel c X Y τ' := by
    unfold dualTraceKernel; dsimp only
    have h1 : τ ≤ τ' := le_max_right _ _
    have hcoef : 0 ≤ (-29 / 100 : ℝ) ^ 2 * (2 * c * Real.sqrt (X * (1 - X) * Y * (1 - Y))) := by
      positivity
    have hmul := mul_le_mul_of_nonneg_left h1 hcoef
    linarith
  have hred : (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ σ) +
        Real.sqrt (qMinusKernel ρ c X Y τ σ)) + dualTraceKernel c X Y τ ≤
      (1 / 4 : ℝ) * (Real.sqrt (qPlusKernel ρ c X Y τ' (1 - τ')) +
        Real.sqrt (qMinusKernel ρ c X Y τ' (1 - τ'))) + dualTraceKernel c X Y τ' := by
    have hs1 := Real.sqrt_le_sqrt hQp_mono
    have hs2 := Real.sqrt_le_sqrt hQm_mono
    linarith
  refine le_trans hred ?_
  -- Step 2: dispatch (ρ, c) ∈ (0, 1] × [0, 1] to degenerate (1, 1), Chart 1, or Chart 2
  by_cases hdeg : ρ = 1 ∧ c = 1
  · obtain ⟨rfl, rfl⟩ := hdeg
    have hQp0 : qPlusKernel 1 1 X Y τ' (1 - τ') = 0 := by unfold qPlusKernel; norm_num
    have hQm0 : qMinusKernel 1 1 X Y τ' (1 - τ') = 0 := by unfold qMinusKernel; norm_num
    rw [hQp0, hQm0, Real.sqrt_zero, add_zero, mul_zero, zero_add]
    unfold dualTraceKernel; dsimp only
    have hG_amgm : 2 * Real.sqrt (X * (1 - X) * Y * (1 - Y)) ≤
        X * (1 - Y) + (1 - X) * Y := by
      have h1 : Real.sqrt (X * (1 - X) * Y * (1 - Y)) =
          Real.sqrt (X * (1 - Y)) * Real.sqrt ((1 - X) * Y) := by
        rw [← Real.sqrt_mul (by nlinarith)]; congr 1; ring
      rw [h1]
      have hsq1 : Real.sqrt (X * (1 - Y)) ^ 2 = X * (1 - Y) := Real.sq_sqrt (by nlinarith)
      have hsq2 : Real.sqrt ((1 - X) * Y) ^ 2 = (1 - X) * Y := Real.sq_sqrt (by nlinarith)
      nlinarith [sq_nonneg (Real.sqrt (X * (1 - Y)) - Real.sqrt ((1 - X) * Y))]
    have hG_tau : 2 * 1 * Real.sqrt (X * (1 - X) * Y * (1 - Y)) * τ' ≤
        X * (1 - Y) + (1 - X) * Y := by
      calc 2 * 1 * Real.sqrt (X * (1 - X) * Y * (1 - Y)) * τ'
          ≤ 2 * Real.sqrt (X * (1 - X) * Y * (1 - Y)) * 1 := by
            nlinarith [Real.sqrt_nonneg (X * (1 - X) * Y * (1 - Y))]
        _ ≤ X * (1 - Y) + (1 - X) * Y := by linarith
    have hsum1 : 1 ^ 2 * X * Y + (1 - X) * (1 - Y) + (X * (1 - Y) + (1 - X) * Y) = 1 := by ring
    nlinarith
  · rcases le_total (1 - c) ((1 - ρ) ^ 2) with hchart1 | hchart2
    · -- Chart 1: 1 - c ≤ (1 - ρ)^2 (note ρ < 1 since if ρ = 1 then 1 - c ≤ 0 → c = 1, contradicting hdeg)
      have hρ_lt1 : ρ < 1 := by
        by_contra hge
        have hr_eq : ρ = 1 := le_antisymm hρ1 (le_of_not_gt hge)
        rw [hr_eq] at hchart1
        have hc_eq : c = 1 := by nlinarith
        exact hdeg ⟨hr_eq, hc_eq⟩
      set s : ℝ := 1 - ρ
      have hs_pos : 0 < s := by dsimp [s]; linarith
      have hs_lt1 : s < 1 := by dsimp [s]; linarith
      set t : ℝ := (1 - c) / s ^ 2
      have ht0 : 0 ≤ t := div_nonneg (by linarith) (sq_nonneg s)
      have ht1 : t ≤ 1 := (div_le_one (sq_pos_of_pos hs_pos)).mpr hchart1
      have hρ_eq : ρ = 1 - s := by dsimp [s]; ring
      have hc_eq : c = 1 - t * s ^ 2 := by
        dsimp [t]; field_simp [ne_of_gt hs_pos]; ring
      rw [hρ_eq, hc_eq]
      exact chart1_global_sound hs_pos hs_lt1 ht0 ht1 X Y τ' hX0 hX1 hY0 hY1 hτ'0 hτ'1
    · -- Chart 2: (1 - ρ)^2 ≤ 1 - c
      by_cases hc_eq1 : c = 1
      · -- If c = 1, (1 - ρ)^2 ≤ 0 → ρ = 1, contradicting hdeg
        have hr_eq : ρ = 1 := by nlinarith
        exact False.elim (hdeg ⟨hr_eq, hc_eq1⟩)
      · have hc_lt1 : c < 1 := lt_of_le_of_ne hc1 hc_eq1
        set w : ℝ := Real.sqrt (1 - c)
        have hw_pos : 0 < w := Real.sqrt_pos.mpr (by linarith)
        have hw1 : w ≤ 1 := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
        have hw_sq : w ^ 2 = 1 - c := Real.sq_sqrt (by linarith)
        set t : ℝ := (1 - ρ) / w
        have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hw_pos)
        have ht1 : t ≤ 1 := by
          rw [div_le_one hw_pos]
          have : 1 - ρ ≤ Real.sqrt ((1 - ρ) ^ 2) := by
            rw [Real.sqrt_sq (by linarith)]
          exact le_trans this (Real.sqrt_le_sqrt hchart2)
        have hρ_eq : ρ = 1 - t * w := by
          dsimp [t]; field_simp [ne_of_gt hw_pos]; ring
        have hc_eq : c = 1 - w ^ 2 := by rw [hw_sq]; ring
        have hρ_pos' : 0 < 1 - t * w := by linarith
        rw [hρ_eq, hc_eq]
        exact chart2_global_sound hw_pos hw1 ht0 ht1 hρ_pos' X Y τ' hX0 hX1 hY0 hY1 hτ'0 hτ'1

end TruthMines.Results.NavierStokesLeiLinRadius

