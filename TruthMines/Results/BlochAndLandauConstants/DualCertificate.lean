module

public import TruthMines.Results.BlochAndLandauConstants.CertCore
public import TruthMines.Results.BlochAndLandauConstants.TaylorBounds

/-!
# Soundness of Biased-`Nat` Dual-LP Certificates and Analytic Near-Strip Centers

Proves mathematical soundness over `ℝ` and `ℂ` for all `2 ^ 160` biased-`Nat` dual linear-programming
checkers defined in the zero-Mathlib `CertCore.lean` module:

1. `norm_taylorCoeff_three_le_of_cert`: certifies universal third-coefficient upper bounds
   `‖taylorCoeff f 3‖ ≤ c_num / c_den` via `checkThirdCoeffUpperCached`.
2. `radial_integral_ge_affine_of_cert` and `checkMinorantListCached_sound`: certify affine lower
   bounds on $\int_0^r \operatorname{Re} G'(t u)\,dt$ from `evalIntegralMinorantCached`.
3. `shifted_affine_ge_of_explicit_center` and `schlicht_disk_of_analytic_strip_cert`: certify open
   schlicht disks directly on the inner and lower-middle `‖a₃‖` strips via the explicit analytic
   center $c = q(u_3 - 3 i v_3)$ (`checkAnalyticMinorant`, zero 3D branch-and-bound boxes).
4. `checkSliceChainCached_sound` and `re_pos_on_ball_of_slice_fn`: combine `bonk_re_pos` with
   contiguous radial midpoint slices and the `125 / 9` derivative bound on `closedBall 0 (3 / 5)`
   to certify `0 < (f z).re` on `ball 0 (r_num / r_den)`.
5. `bloch_linear_cut_bound`: closed-form rational Bloch coefficient-body exclusion inequality.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.BlochAndLandauConstants

open Metric Set Filter

/-! ## Primitive `Int` / `Nat` Bridge Lemmas -/

lemma certScaleNat_eq_pow : certScaleNat = 2 ^ 160 := by
  unfold certScaleNat; norm_num

lemma certScaleNat_pos : 0 < certScaleNat := by
  rw [certScaleNat_eq_pow]; positivity

@[simp] private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
@[simp] private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
@[simp] private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
@[simp] private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
@[simp] private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl
@[simp] private lemma int_add_eq (a b : ℤ) : Int.add a b = a + b := rfl
@[simp] private lemma int_sub_eq (a b : ℤ) : Int.sub a b = a - b := rfl
@[simp] private lemma int_neg_eq (a : ℤ) : Int.neg a = -a := rfl

lemma certScale_eq_pow : certScale = (2 : ℤ) ^ 160 := by
  unfold certScale; rw [certScaleNat_eq_pow]; push_cast

lemma certScale_pos : (0 : ℤ) < certScale := by
  rw [certScale_eq_pow]; positivity

lemma certScale_real_pos : (0 : ℝ) < (certScale : ℝ) := by
  exact_mod_cast certScale_pos

lemma certScale_real_eq_nat : (certScale : ℝ) = (certScaleNat : ℝ) := by
  unfold certScale; simp

lemma biasNat_eq_pow : biasNat = 2 ^ 180 := by
  unfold biasNat; norm_num

lemma bias2Nat_eq : bias2Nat = 2 * biasNat := rfl

lemma intBle_eq_true_iff (a b : ℤ) : intBle a b = true ↔ a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [intBle, Nat.ble_eq]
    | negSucc n => simp [intBle]; omega
  | negSucc m =>
    cases b with
    | ofNat n => simp [intBle]; omega
    | negSucc n =>
      simp only [intBle, Nat.ble_eq]
      omega

lemma intBlt_eq_true_iff (a b : ℤ) : intBlt a b = true ↔ a < b := by
  unfold intBlt
  rw [intBle_eq_true_iff]
  change a + 1 ≤ b ↔ a < b
  omega

lemma fastMulInt_eq (a b : ℤ) : fastMulInt a b = a * b := by
  cases a <;> cases b <;> rfl

lemma imin_eq_min (a b : ℤ) : imin a b = min a b := by
  unfold imin
  by_cases h : a ≤ b
  · rw [(intBle_eq_true_iff a b).mpr h, min_eq_left h]; rfl
  · have hf : intBle a b = false := Bool.eq_false_iff.mpr fun ht => h ((intBle_eq_true_iff a b).mp ht)
    rw [hf, min_eq_right (le_of_not_ge h)]; rfl

lemma imax_eq_max (a b : ℤ) : imax a b = max a b := by
  unfold imax
  by_cases h : a ≤ b
  · rw [(intBle_eq_true_iff a b).mpr h, max_eq_right h]; rfl
  · have hf : intBle a b = false := Bool.eq_false_iff.mpr fun ht => h ((intBle_eq_true_iff a b).mp ht)
    rw [hf, max_eq_left (le_of_not_ge h)]; rfl

lemma intAbsNat_eq (a : ℤ) : (intAbsNat a : ℤ) = |a| := by
  cases a with
  | ofNat m =>
    simp [intAbsNat]
  | negSucc m =>
    change ((m + 1 : ℕ) : ℤ) = |Int.negSucc m|
    rw [Int.abs_eq_natAbs]
    rfl

lemma divFloor_mul_le (a : ℤ) {b : ℤ} (hb : 0 < b) : divFloor a b * b ≤ a := by
  change (a / b) * b ≤ a
  exact Int.ediv_mul_le a hb.ne'

lemma le_divCeil_mul (a : ℤ) {b : ℤ} (hb : 0 < b) : a ≤ divCeil a b * b := by
  change a ≤ -((-a) / b) * b
  have h := divFloor_mul_le (-a) hb
  change ((-a) / b) * b ≤ -a at h
  linarith

lemma natDivCeil_mul_ge (a : ℕ) {d : ℕ} (hd : 0 < d) : a ≤ natDivCeil a d * d := by
  unfold natDivCeil
  change a ≤ ((a + (d - 1)) / d) * d
  have hdiv := Nat.div_add_mod (a + (d - 1)) d
  have hmod := Nat.mod_lt (a + (d - 1)) hd
  have hcomm : d * ((a + (d - 1)) / d) = ((a + (d - 1)) / d) * d := Nat.mul_comm _ _
  omega

lemma biasToInt_cast (u : ℕ) : ((biasToInt u : ℤ) : ℝ) = (u : ℝ) - (biasNat : ℝ) := by
  unfold biasToInt
  change (((u : ℤ) - (biasNat : ℤ) : ℤ) : ℝ) = (u : ℝ) - (biasNat : ℝ)
  push_cast; rfl

/-! ## Biased-`Nat` Interval Representation (`BiasedContains`) -/

def BiasedContains (uLo uHi : ℕ) (x : ℝ) : Prop :=
  uLo ≤ uHi ∧
    ((uLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) ≤ x ∧
    x ≤ ((uHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)

lemma biasedContains_zero : BiasedContains biasNat biasNat 0 := by
  refine ⟨le_rfl, ?_, ?_⟩ <;> simp

lemma biasedContains_one : BiasedContains (Nat.add biasNat certScaleNat) (Nat.add biasNat certScaleNat) 1 := by
  have hS : (certScaleNat : ℝ) ≠ 0 := (Nat.cast_pos.mpr certScaleNat_pos).ne'
  refine ⟨le_rfl, ?_, ?_⟩
  · change (((biasNat + certScaleNat : ℕ) : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) ≤ 1
    push_cast; rw [add_sub_cancel_left, div_self hS]
  · change 1 ≤ (((biasNat + certScaleNat : ℕ) : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)
    push_cast; rw [add_sub_cancel_left, div_self hS]

lemma biasedAbsHiNat_sound {uLo uHi : ℕ} {x : ℝ} (hx : BiasedContains uLo uHi x) :
    |x| ≤ (biasedAbsHiNat uLo uHi : ℝ) / (certScaleNat : ℝ) := by
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  unfold biasedAbsHiNat
  dsimp only
  set a1 : ℕ := if Nat.ble biasNat uHi then Nat.sub uHi biasNat else 0
  set a2 : ℕ := if Nat.ble uLo biasNat then Nat.sub biasNat uLo else 0
  set m : ℕ := if Nat.ble a1 a2 then a2 else a1
  have ha1_le : a1 ≤ m := by
    dsimp [m]; split_ifs with h
    · exact Nat.ble_eq.mp h
    · exact le_rfl
  have ha2_le : a2 ≤ m := by
    dsimp [m]; split_ifs with h
    · exact le_rfl
    · have : ¬ a1 ≤ a2 := fun hle => h (Nat.ble_eq.mpr hle)
      omega
  have hhi_le : (uHi : ℝ) - (biasNat : ℝ) ≤ (m : ℝ) := by
    have h1 : (uHi : ℝ) - (biasNat : ℝ) ≤ (a1 : ℝ) := by
      dsimp [a1]; split_ifs with h
      · have hle : biasNat ≤ uHi := Nat.ble_eq.mp h
        change (uHi : ℝ) - (biasNat : ℝ) ≤ ((uHi - biasNat : ℕ) : ℝ)
        rw [Nat.cast_sub hle]
      · have : ¬ biasNat ≤ uHi := fun hle => h (Nat.ble_eq.mpr hle)
        have hlt : (uHi : ℝ) < (biasNat : ℝ) := by exact_mod_cast (Nat.lt_of_not_le this)
        simp; linarith
    exact h1.trans (by exact_mod_cast ha1_le)
  have hlo_ge : -(m : ℝ) ≤ (uLo : ℝ) - (biasNat : ℝ) := by
    have h2 : (biasNat : ℝ) - (uLo : ℝ) ≤ (a2 : ℝ) := by
      dsimp [a2]; split_ifs with h
      · have hle : uLo ≤ biasNat := Nat.ble_eq.mp h
        change (biasNat : ℝ) - (uLo : ℝ) ≤ ((biasNat - uLo : ℕ) : ℝ)
        rw [Nat.cast_sub hle]
      · have : ¬ uLo ≤ biasNat := fun hle => h (Nat.ble_eq.mpr hle)
        have hlt : (biasNat : ℝ) < (uLo : ℝ) := by exact_mod_cast (Nat.lt_of_not_le this)
        simp; linarith
    have hm : (biasNat : ℝ) - (uLo : ℝ) ≤ (m : ℝ) := h2.trans (by exact_mod_cast ha2_le)
    linarith
  rw [abs_le]
  constructor
  · calc -((m : ℝ) / (certScaleNat : ℝ))
        = (-(m : ℝ)) / (certScaleNat : ℝ) := (neg_div (certScaleNat : ℝ) (m : ℝ)).symm
      _ ≤ ((uLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) :=
          div_le_div_of_nonneg_right hlo_ge hS.le
      _ ≤ x := hx.2.1
  · exact hx.2.2.trans (div_le_div_of_nonneg_right hhi_le hS.le)

/-! ## Stereographic Unit-Circle Points and `stereoNumDen` -/

noncomputable def stereoUnit (t : ℤ) : ℂ :=
  if t = stereoInfTag then (-1 : ℂ)
  else
    let den : ℝ := ((stereoMSq + t ^ 2 : ℤ) : ℝ)
    ((((stereoMSq - t ^ 2 : ℤ) : ℝ) / den : ℝ) : ℂ) +
      ((((2 * stereoM * t : ℤ) : ℝ) / den : ℝ) : ℂ) * Complex.I

lemma norm_stereoUnit (t : ℤ) : ‖stereoUnit t‖ = 1 := by
  unfold stereoUnit
  split_ifs with ht
  · simp
  · have hden_pos : (0 : ℝ) < ((stereoMSq + t ^ 2 : ℤ) : ℝ) := by
      have : (0 : ℤ) < stereoMSq + t ^ 2 := by unfold stereoMSq; nlinarith [sq_nonneg t]
      exact_mod_cast this
    have hsq : ‖((((stereoMSq - t ^ 2 : ℤ) : ℝ) / ((stereoMSq + t ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) +
        ((((2 * stereoM * t : ℤ) : ℝ) / ((stereoMSq + t ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [complex_norm_sq_eq]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
        sub_zero, add_zero, zero_add]
      push_cast; unfold stereoMSq stereoM; field_simp [hden_pos.ne']; ring
    dsimp only
    have hnn := norm_nonneg (((((stereoMSq - t ^ 2 : ℤ) : ℝ) / ((stereoMSq + t ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) +
        ((((2 * stereoM * t : ℤ) : ℝ) / ((stereoMSq + t ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I)
    nlinarith

def sgnReal (s : Bool) (m : ℕ) : ℝ :=
  if s then (m : ℝ) else -(m : ℝ)

lemma sgnReal_not (s : Bool) (m : ℕ) : sgnReal (!s) m = -sgnReal s m := by
  cases s <;> simp [sgnReal]

lemma stereoNumDen_spec (t : ℤ) :
    let nd := stereoNumDen t
    0 < nd.2.2 ∧
      nd.1.2 + nd.2.1.2 ≤ 2 * nd.2.2 ∧
      (stereoUnit t).re = sgnReal nd.1.1 nd.1.2 / (nd.2.2 : ℝ) ∧
      (stereoUnit t).im = sgnReal nd.2.1.1 nd.2.1.2 / (nd.2.2 : ℝ) := by
  by_cases ht : t = stereoInfTag
  · subst ht
    have hnd : stereoNumDen stereoInfTag = ((false, 1), (true, 0), 1) := rfl
    have hsu : stereoUnit stereoInfTag = -1 := by unfold stereoUnit; simp
    dsimp only
    rw [hnd, hsu]
    simp [sgnReal]
  · have hbeq : (t == stereoInfTag) = false := beq_eq_false_iff_ne.mpr ht
    have hnd : stereoNumDen t =
        let tAbs := intAbsNat t
        let t2 := tAbs * tAbs
        let den := 1048576 + t2
        let zx := if Nat.ble t2 1048576 then (true, 1048576 - t2) else (false, t2 - 1048576)
        let zy := (intBle 0 t, 2048 * tAbs)
        (zx, zy, den) := by
      unfold stereoNumDen
      rw [hbeq]
      rfl
    have hsu : stereoUnit t =
        ((((stereoMSq - t ^ 2 : ℤ) : ℝ) / ((stereoMSq + t ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) +
          ((((2 * stereoM * t : ℤ) : ℝ) / ((stereoMSq + t ^ 2 : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      unfold stereoUnit; simp [ht]
    dsimp only
    rw [hnd, hsu]
    dsimp only
    have hzx_snd : (if Nat.ble (intAbsNat t * intAbsNat t) 1048576 = true
        then (true, 1048576 - intAbsNat t * intAbsNat t)
        else (false, intAbsNat t * intAbsNat t - 1048576)).2 =
        (if Nat.ble (intAbsNat t * intAbsNat t) 1048576 = true
          then 1048576 - intAbsNat t * intAbsNat t
          else intAbsNat t * intAbsNat t - 1048576) := by
      split_ifs <;> rfl
    have hzx_fst : (if Nat.ble (intAbsNat t * intAbsNat t) 1048576 = true
        then (true, 1048576 - intAbsNat t * intAbsNat t)
        else (false, intAbsNat t * intAbsNat t - 1048576)).1 =
        (if Nat.ble (intAbsNat t * intAbsNat t) 1048576 = true then true else false) := by
      split_ifs <;> rfl
    rw [hzx_snd, hzx_fst]
    set tAbs : ℕ := intAbsNat t
    set t2 : ℕ := tAbs * tAbs
    set den : ℕ := 1048576 + t2
    have hden_pos : 0 < den := by dsimp [den]; omega
    have ht2_cast : ((t2 : ℕ) : ℤ) = t ^ 2 := by
      dsimp [t2, tAbs]
      have habs := intAbsNat_eq t
      rw [habs, ← sq, sq_abs]
    have hden_cast : (den : ℝ) = ((stereoMSq + t ^ 2 : ℤ) : ℝ) := by
      have : ((den : ℕ) : ℤ) = stereoMSq + t ^ 2 := by
        dsimp [den]; unfold stereoMSq; push_cast [← ht2_cast]; omega
      exact_mod_cast this
    have hsum_le : (if Nat.ble t2 1048576 then 1048576 - t2 else t2 - 1048576) + 2048 * tAbs ≤
        2 * den := by
      have hsq_ineq : 2048 * tAbs ≤ 1048576 + t2 := by
        have : (tAbs : ℤ) ^ 2 - 2048 * (tAbs : ℤ) + 1048576 = ((tAbs : ℤ) - 1024) ^ 2 := by ring
        have hnn : (0 : ℤ) ≤ ((tAbs : ℤ) - 1024) ^ 2 := sq_nonneg _
        have h1 : (2048 * tAbs : ℤ) ≤ 1048576 + (tAbs : ℤ) ^ 2 := by linarith
        have h2 : (tAbs : ℤ) ^ 2 = (t2 : ℤ) := by dsimp [t2]; ring
        rw [h2] at h1
        exact_mod_cast h1
      split_ifs with hle <;> dsimp [den] <;> omega
    refine ⟨hden_pos, hsum_le, ?_, ?_⟩
    · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero]
      ring_nf
      rw [← hden_cast]
      congr 1
      split_ifs with hle
      · have hle' : t2 ≤ 1048576 := Nat.ble_eq.mp hle
        simp only [sgnReal, ↓reduceIte]
        rw [Nat.cast_sub hle']
        have : ((stereoMSq - t ^ 2 : ℤ) : ℝ) = 1048576 - (t2 : ℝ) := by
          rw [← ht2_cast]; unfold stereoMSq; push_cast; norm_num
        exact this
      · have hgt : 1048576 ≤ t2 := by
          have : ¬ t2 ≤ 1048576 := fun h => hle (Nat.ble_eq.mpr h)
          omega
        simp only [sgnReal, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.cast_sub hgt]
        have : ((stereoMSq - t ^ 2 : ℤ) : ℝ) = -((t2 : ℝ) - 1048576) := by
          rw [← ht2_cast]; unfold stereoMSq; push_cast; norm_num
        exact this
    · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]
      rw [← hden_cast]
      congr 1
      by_cases h0t : 0 ≤ t
      · have hble : intBle 0 t = true := (intBle_eq_true_iff 0 t).mpr h0t
        rw [hble]
        simp only [sgnReal, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
        have ht_eq : (tAbs : ℝ) = (t : ℝ) := by
          have := intAbsNat_eq t
          rw [abs_of_nonneg h0t] at this
          exact_mod_cast this
        rw [ht_eq]; unfold stereoM; push_cast; ring
      · have hble : intBle 0 t = false :=
          Bool.eq_false_iff.mpr fun h => h0t ((intBle_eq_true_iff 0 t).mp h)
        rw [hble]
        simp only [sgnReal, Bool.false_eq_true, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat]
        have ht_neg : t < 0 := lt_of_not_ge h0t
        have ht_eq : (tAbs : ℝ) = -(t : ℝ) := by
          have := intAbsNat_eq t
          rw [abs_of_neg ht_neg] at this
          have hR : ((tAbs : ℤ) : ℝ) = ((-t : ℤ) : ℝ) := by exact_mod_cast this
          push_cast at hR; exact hR
        rw [ht_eq]; unfold stereoM; push_cast; ring

/-! ## Symmetrized LP Row Inequality -/

noncomputable def rowReal (ρ : ℝ) (ζ ω : ℂ) (k : ℕ) : ℝ :=
  (1 - ρ ^ 2) * ρ ^ k * (star ω * ζ ^ k).re

lemma abs_rowReal_le {ρ : ℝ} {ζ ω : ℂ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hζ : ‖ζ‖ = 1) (hω : ‖ω‖ = 1) (k : ℕ) :
    |rowReal ρ ζ ω k| ≤ (1 - ρ ^ 2) * ρ ^ k := by
  unfold rowReal
  have h1 : 0 ≤ (1 - ρ ^ 2) * ρ ^ k := by
    have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
    positivity
  rw [abs_mul, abs_of_nonneg h1]
  have h2 : |(star ω * ζ ^ k).re| ≤ 1 := by
    calc |(star ω * ζ ^ k).re| ≤ ‖star ω * ζ ^ k‖ := Complex.abs_re_le_norm _
      _ = 1 := by rw [norm_mul, norm_star, norm_pow, hω, hζ, one_pow, mul_one]
  calc (1 - ρ ^ 2) * ρ ^ k * |(star ω * ζ ^ k).re|
      ≤ (1 - ρ ^ 2) * ρ ^ k * 1 := mul_le_mul_of_nonneg_left h2 h1
    _ = (1 - ρ ^ 2) * ρ ^ k := mul_one _

theorem hasSum_dirRealCoeff_row_le_one {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {u ζ ω : ℂ} (hu : ‖u‖ = 1) (hζ : ‖ζ‖ = 1) (hω : ‖ω‖ = 1)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ s : ℝ, HasSum (fun k : ℕ => dirRealCoeff f u k * rowReal ρ ζ ω k) s ∧ s ≤ 1 := by
  let z₁ : ℂ := (ρ : ℂ) * u * ζ
  let z₂ : ℂ := (ρ : ℂ) * u * star ζ
  have hz₁_norm : ‖z₁‖ = ρ := by
    change ‖(ρ : ℂ) * u * ζ‖ = ρ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, hu, hζ, mul_one, mul_one]
  have hz₂_norm : ‖z₂‖ = ρ := by
    change ‖(ρ : ℂ) * u * star ζ‖ = ρ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0, hu, norm_star, hζ,
      mul_one, mul_one]
  have hz₁ : z₁ ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right, hz₁_norm]; exact hρ1
  have hz₂ : z₂ ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right, hz₂_norm]; exact hρ1
  have hs₁ := Complex.hasSum_re ((hasSum_taylorCoeff hf.differentiableOn hz₁).const_smul (star ω))
  have hs₂ := Complex.hasSum_re ((hasSum_taylorCoeff hf.differentiableOn hz₂).const_smul ω)
  simp only [smul_eq_mul] at hs₁ hs₂
  have hsum := (hs₁.add hs₂).mul_left ((1 - ρ ^ 2) / 2)
  have hterm_eq : ∀ k : ℕ,
      ((1 - ρ ^ 2) / 2) *
        ((star ω * (taylorCoeff f k * z₁ ^ k)).re + (ω * (taylorCoeff f k * z₂ ^ k)).re) =
      dirRealCoeff f u k * rowReal ρ ζ ω k := by
    intro k
    unfold dirRealCoeff rowReal
    change ((1 - ρ ^ 2) / 2) *
        ((star ω * (taylorCoeff f k * ((ρ : ℂ) * u * ζ) ^ k)).re +
          (ω * (taylorCoeff f k * ((ρ : ℂ) * u * star ζ) ^ k)).re) =
      (taylorCoeff f k * u ^ k).re * ((1 - ρ ^ 2) * ρ ^ k * (star ω * ζ ^ k).re)
    have hconj_re : (ω * (taylorCoeff f k * ((ρ : ℂ) * u * star ζ) ^ k)).re =
        (star ω * (star (taylorCoeff f k * u ^ k) * ζ ^ k) * ((ρ ^ k : ℝ) : ℂ)).re := by
      have h1 : (ω * (taylorCoeff f k * ((ρ : ℂ) * u * star ζ) ^ k)).re =
          (star (ω * (taylorCoeff f k * ((ρ : ℂ) * u * star ζ) ^ k))).re :=
        (Complex.conj_re _).symm
      rw [h1]; congr 1
      have hρ_star : star ((ρ ^ k : ℝ) : ℂ) = ((ρ ^ k : ℝ) : ℂ) := Complex.conj_ofReal _
      simp only [mul_pow, ← Complex.ofReal_pow, star_mul, star_pow, star_star]
      rw [hρ_star]; ring
    have hpos_re : (star ω * (taylorCoeff f k * ((ρ : ℂ) * u * ζ) ^ k)).re =
        (star ω * ((taylorCoeff f k * u ^ k) * ζ ^ k) * ((ρ ^ k : ℝ) : ℂ)).re := by
      congr 1; rw [mul_pow, mul_pow, ← Complex.ofReal_pow]; ring
    rw [hpos_re, hconj_re, ← Complex.add_re]
    have haddC : star ω * ((taylorCoeff f k * u ^ k) * ζ ^ k) * ((ρ ^ k : ℝ) : ℂ) +
        star ω * (star (taylorCoeff f k * u ^ k) * ζ ^ k) * ((ρ ^ k : ℝ) : ℂ) =
        (star ω * ζ ^ k) * (((2 * (taylorCoeff f k * u ^ k).re * ρ ^ k : ℝ) : ℂ)) := by
      have hre2 : ∀ w : ℂ, w + star w = ((2 * w.re : ℝ) : ℂ) := fun w => by
        apply Complex.ext <;> simp [two_mul]
      calc star ω * ((taylorCoeff f k * u ^ k) * ζ ^ k) * ((ρ ^ k : ℝ) : ℂ) +
              star ω * (star (taylorCoeff f k * u ^ k) * ζ ^ k) * ((ρ ^ k : ℝ) : ℂ)
          = (star ω * ζ ^ k) * (taylorCoeff f k * u ^ k + star (taylorCoeff f k * u ^ k)) *
              ((ρ ^ k : ℝ) : ℂ) := by ring
        _ = (star ω * ζ ^ k) * (((2 * (taylorCoeff f k * u ^ k).re : ℝ) : ℂ)) *
              ((ρ ^ k : ℝ) : ℂ) := by rw [hre2 (taylorCoeff f k * u ^ k)]
        _ = (star ω * ζ ^ k) * (((2 * (taylorCoeff f k * u ^ k).re * ρ ^ k : ℝ) : ℂ)) := by
            push_cast; ring
    rw [haddC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  refine ⟨((1 - ρ ^ 2) / 2) * ((star ω * f z₁).re + (ω * f z₂).re),
    hsum.congr_fun (fun k => (hterm_eq k).symm), ?_⟩
  have h1mρ2 : 0 ≤ 1 - ρ ^ 2 := by nlinarith
  have hb₁ : (1 - ρ ^ 2) * (star ω * f z₁).re ≤ 1 := by
    have hle : (star ω * f z₁).re ≤ ‖f z₁‖ := by
      calc (star ω * f z₁).re ≤ ‖star ω * f z₁‖ := Complex.re_le_norm _
        _ = ‖f z₁‖ := by rw [norm_mul, norm_star, hω, one_mul]
    have hb := hf.hyperbolic_bound z₁ hz₁
    rw [hz₁_norm] at hb
    exact (mul_le_mul_of_nonneg_left hle h1mρ2).trans hb
  have hb₂ : (1 - ρ ^ 2) * (ω * f z₂).re ≤ 1 := by
    have hle : (ω * f z₂).re ≤ ‖f z₂‖ := by
      calc (ω * f z₂).re ≤ ‖ω * f z₂‖ := Complex.re_le_norm _
        _ = ‖f z₂‖ := by rw [norm_mul, hω, one_mul]
    have hb := hf.hyperbolic_bound z₂ hz₂
    rw [hz₂_norm] at hb
    exact (mul_le_mul_of_nonneg_left hle h1mρ2).trans hb
  linarith

/-! ## Closed-Form `sigTailDenLo` and `buildCauchyTableAux` Soundness -/

lemma sigTailDenLo_le (K : ℕ) :
    let σ : ℝ := (995 : ℝ) / 1000
    (sigTailDenLo K : ℝ) / (certScaleNat : ℝ) ≤ σ ^ (K + 1) * (1 - σ ^ 2) := by
  intro σ
  unfold sigTailDenLo
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  have hden_pos : (0 : ℝ) < (1000 : ℝ) ^ (K + 3) := by positivity
  have hdiv : ((Nat.div (Nat.mul (Nat.mul certScaleNat 9975) (Nat.pow 995 (K + 1)))
      (Nat.pow 1000 (K + 3)) : ℕ) : ℝ) * (1000 : ℝ) ^ (K + 3) ≤
      (certScaleNat : ℝ) * 9975 * (995 : ℝ) ^ (K + 1) := by
    have hnat := Nat.div_mul_le_self (certScaleNat * 9975 * 995 ^ (K + 1)) (1000 ^ (K + 3))
    exact_mod_cast hnat
  have hrhs_eq : σ ^ (K + 1) * (1 - σ ^ 2) =
      (9975 * (995 : ℝ) ^ (K + 1)) / (1000 : ℝ) ^ (K + 3) := by
    dsimp [σ]
    rw [div_pow, pow_add (1000 : ℝ) (K + 1) 2]
    field_simp
    ring
  rw [hrhs_eq, div_le_div_iff₀ hS hden_pos]
  nlinarith

lemma cauchyBoundHi_sound {rc_num k bhi : ℕ} (h : cauchyBoundHi rc_num k = some bhi)
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) {u : ℂ} (hu : ‖u‖ = 1) :
    |dirRealCoeff f u k| ≤ (bhi : ℝ) / (certScaleNat : ℝ) := by
  unfold cauchyBoundHi at h
  simp only [Bool.and_eq_true, Nat.blt_eq, nat_mul_eq, nat_pow_eq, nat_sub_eq] at h
  split_ifs at h with hrc hden_pos
  injection h with hbhi
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  let rc : ℝ := (rc_num : ℝ) / 1000
  have hrc0 : 0 < rc := div_pos (Nat.cast_pos.mpr hrc.1) (by norm_num)
  have hrc1 : rc < 1 := by
    dsimp [rc]
    have : (rc_num : ℝ) < 1000 := by exact_mod_cast hrc.2
    linarith
  have habs := abs_dirRealCoeff_le hf hu k hrc0 hrc1
  refine habs.trans ?_
  have hrc_sq : rc_num * rc_num ≤ 1000000 := by nlinarith [hrc.2]
  have hdenR_pos : (0 : ℝ) < ((rc_num ^ k * (1000000 - rc_num * rc_num) : ℕ) : ℝ) := by
    exact_mod_cast hden_pos
  have hfrac_eq : 1 / (rc ^ k * (1 - rc ^ 2)) =
      ((1000 : ℝ) ^ (k + 2)) /
        (((rc_num ^ k * (1000000 - rc_num * rc_num) : ℕ) : ℝ)) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hrc_sq, Nat.cast_mul]
    dsimp [rc]
    rw [div_pow, pow_add (1000 : ℝ) k 2]
    have h1 : (rc_num : ℝ) ^ k * (1000000 - (rc_num : ℝ) * (rc_num : ℝ)) ≠ 0 := by
      have : (((rc_num ^ k * (1000000 - rc_num * rc_num) : ℕ) : ℝ)) ≠ 0 := hdenR_pos.ne'
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hrc_sq, Nat.cast_mul] at this
      exact this
    field_simp [h1]
    ring
  rw [hfrac_eq, div_le_div_iff₀ hdenR_pos hS]
  have hcl := natDivCeil_mul_ge (certScaleNat * 1000 ^ (k + 2)) hden_pos
  rw [hbhi] at hcl
  have hclR : (certScaleNat : ℝ) * (1000 : ℝ) ^ (k + 2) ≤
      (bhi : ℝ) * (((rc_num ^ k * (1000000 - rc_num * rc_num) : ℕ) : ℝ)) := by
    have h1 : ((certScaleNat * 1000 ^ (k + 2) : ℕ) : ℝ) ≤
        ((bhi * (rc_num ^ k * (1000000 - rc_num * rc_num)) : ℕ) : ℝ) := by
      exact_mod_cast hcl
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    rw [Nat.cast_mul] at h1
    exact h1
  linarith

lemma buildCauchyTableAux_sound {K : ℕ} {rc_fn : ℕ → ℕ} :
    ∀ (n : ℕ) {bTable : List ℕ},
      n ≤ K + 1 →
      buildCauchyTableAux K rc_fn n = some bTable →
      bTable.length = n ∧
        ∀ m < n, 4 ≤ K + 1 - n + m →
          ∀ {f : ℂ → ℂ}, IsNormalizedBlochDeriv f → ∀ {u : ℂ}, ‖u‖ = 1 →
            |dirRealCoeff f u (K + 1 - n + m)| ≤
              (bTable.getD m 0 : ℝ) / (certScaleNat : ℝ) := by
  intro n
  induction n with
  | zero =>
      intro bTable _ h
      simp only [buildCauchyTableAux, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | succ n ih =>
      intro bTable hn h
      unfold buildCauchyTableAux at h
      dsimp only at h
      split_ifs at h with hk4
      · cases hrest : buildCauchyTableAux K rc_fn n with
        | none => rw [hrest] at h; simp at h
        | some rest =>
            rw [hrest] at h
            injection h with htb
            subst htb
            rcases ih (by omega) hrest with ⟨hlen, hget⟩
            refine ⟨by simp [hlen], ?_⟩
            intro m hm hge4 f hf u hu
            cases m with
            | zero =>
                have : K + 1 - (n + 1) < 4 := Nat.blt_eq.mp hk4
                omega
            | succ m' =>
                have hm' : m' < n := Nat.lt_of_succ_lt_succ hm
                have hidx : K + 1 - (n + 1) + (m' + 1) = K + 1 - n + m' := by omega
                rw [hidx] at hge4 ⊢
                exact hget m' hm' hge4 hf hu
      · cases hc : cauchyBoundHi (rc_fn (K + 1 - (n + 1))) (K + 1 - (n + 1)) with
        | none => rw [hc] at h; simp at h
        | some bhi =>
            rw [hc] at h
            cases hrest : buildCauchyTableAux K rc_fn n with
            | none => rw [hrest] at h; simp at h
            | some rest =>
                rw [hrest] at h
                injection h with htb
                subst htb
                rcases ih (by omega) hrest with ⟨hlen, hget⟩
                refine ⟨by simp [hlen], ?_⟩
                intro m hm hge4 f hf u hu
                cases m with
                | zero =>
                    simpa using cauchyBoundHi_sound hc hf hu
                | succ m' =>
                    have hm' : m' < n := Nat.lt_of_succ_lt_succ hm
                    have hidx : K + 1 - (n + 1) + (m' + 1) = K + 1 - n + m' := by omega
                    rw [hidx] at hge4 ⊢
                    exact hget m' hm' hge4 hf hu

/-! ## Biased-`Nat` Row Stepping Soundness (`addRowInPlace` and `evalRowsBiasedCached`) -/

private lemma pBound_props :
    pBoundLoNat = biasNat - 4 * certScaleNat ∧
      pBoundHiNat = biasNat + 4 * certScaleNat ∧
      bias2Nat = 2 * biasNat ∧
      biasNat = 1048576 * certScaleNat ∧
      biasNat / 2 = 524288 * certScaleNat ∧
      aBoundLoNat = biasNat / 2 ∧
      wMaxNat = 256 * certScaleNat ∧
      scaleMinus1Nat = certScaleNat - 1 := by
  unfold pBoundLoNat pBoundHiNat aBoundLoNat wMaxNat scaleMinus1Nat bias2Nat biasNat certScaleNat
  decide

private lemma linCombDiv_sound
    {s1 : Bool} {m1 : ℕ} {s2 : Bool} {m2 den : ℕ}
    (hden : 0 < den) (hm12 : m1 + m2 ≤ 2 * den)
    {u1Lo u1Hi u2Lo u2Hi : ℕ} {x1 x2 : ℝ}
    (hb1_lo : pBoundLoNat ≤ u1Lo) (hb1_hi : u1Hi ≤ pBoundHiNat)
    (hb2_lo : pBoundLoNat ≤ u2Lo) (hb2_hi : u2Hi ≤ pBoundHiNat)
    (hx1 : BiasedContains u1Lo u1Hi x1) (hx2 : BiasedContains u2Lo u2Hi x2) :
    let denM1 := den - 1
    let denB := den * biasNat
    let m12B := (m1 + m2) * biasNat
    let lo := linCombDivLo s1 m1 s2 m2 den denB m12B u1Lo u1Hi u2Lo u2Hi
    let hi := linCombDivHi s1 m1 s2 m2 den denM1 denB m12B u1Lo u1Hi u2Lo u2Hi
    lo ≤ hi →
      BiasedContains lo hi ((sgnReal s1 m1 * x1 + sgnReal s2 m2 * x2) / (den : ℝ)) ∧
        biasNat - 16 * certScaleNat ≤ lo ∧ hi ≤ biasNat + 16 * certScaleNat := by
  rcases pBound_props with ⟨hpLo, hpHi, hb2, hBS, _, _, _, _⟩
  have hS_pos : 0 < certScaleNat := certScaleNat_pos
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr hS_pos
  have hD : (0 : ℝ) < (den : ℝ) := Nat.cast_pos.mpr hden
  intro denM1 denB m12B lo hi hlohi
  have hsmul : ∀ (s : Bool) (m uLo uHi : ℕ) (x : ℝ),
      pBoundLoNat ≤ uLo → uHi ≤ pBoundHiNat → BiasedContains uLo uHi x →
      m * pBoundLoNat ≤ smulBiasedLo s m uLo uHi ∧
        smulBiasedHi s m uLo uHi ≤ m * pBoundHiNat ∧
        ((smulBiasedLo s m uLo uHi : ℕ) : ℝ) - (m : ℝ) * (biasNat : ℝ) ≤
          sgnReal s m * x * (certScaleNat : ℝ) ∧
        sgnReal s m * x * (certScaleNat : ℝ) ≤
          ((smulBiasedHi s m uLo uHi : ℕ) : ℝ) - (m : ℝ) * (biasNat : ℝ) := by
    intro s m uLo uHi x hlo hhi hbx
    have hulh := hbx.1
    have huHi_2B : uHi ≤ bias2Nat := by omega
    have huLo_2B : uLo ≤ bias2Nat := hulh.trans huHi_2B
    have hx_loR : (uLo : ℝ) - (biasNat : ℝ) ≤ x * (certScaleNat : ℝ) :=
      (div_le_iff₀ hS).mp hbx.2.1
    have hx_hiR : x * (certScaleNat : ℝ) ≤ (uHi : ℝ) - (biasNat : ℝ) :=
      (le_div_iff₀ hS).mp hbx.2.2
    cases s with
    | true =>
        simp only [smulBiasedLo, smulBiasedHi, ↓reduceIte, sgnReal, nat_mul_eq]
        refine ⟨Nat.mul_le_mul_left m hlo, Nat.mul_le_mul_left m hhi, ?_, ?_⟩
        · push_cast
          have := mul_le_mul_of_nonneg_left hx_loR (Nat.cast_nonneg m)
          linarith
        · push_cast
          have := mul_le_mul_of_nonneg_left hx_hiR (Nat.cast_nonneg m)
          linarith
    | false =>
        simp only [smulBiasedLo, smulBiasedHi, Bool.false_eq_true, ↓reduceIte, sgnReal,
          nat_mul_eq, nat_sub_eq]
        have hsub_hi : pBoundLoNat ≤ bias2Nat - uHi := by omega
        have hsub_lo : bias2Nat - uLo ≤ pBoundHiNat := by omega
        refine ⟨Nat.mul_le_mul_left m hsub_hi, Nat.mul_le_mul_left m hsub_lo, ?_, ?_⟩
        · rw [Nat.cast_mul, Nat.cast_sub huHi_2B, hb2]; push_cast
          have := mul_le_mul_of_nonneg_left hx_hiR (Nat.cast_nonneg m)
          linarith
        · rw [Nat.cast_mul, Nat.cast_sub huLo_2B, hb2]; push_cast
          have := mul_le_mul_of_nonneg_left hx_loR (Nat.cast_nonneg m)
          linarith
  rcases hsmul s1 m1 u1Lo u1Hi x1 hb1_lo hb1_hi hx1 with ⟨h1_nlo, h1_nhi, h1_rlo, h1_rhi⟩
  rcases hsmul s2 m2 u2Lo u2Hi x2 hb2_lo hb2_hi hx2 with ⟨h2_nlo, h2_nhi, h2_rlo, h2_rhi⟩
  set rawLo : ℕ := smulBiasedLo s1 m1 u1Lo u1Hi + smulBiasedLo s2 m2 u2Lo u2Hi + denB
  set rawHi : ℕ := smulBiasedHi s1 m1 u1Lo u1Hi + smulBiasedHi s2 m2 u2Lo u2Hi + denB
  have h4S : (m1 + m2) * (4 * certScaleNat) ≤ den * (8 * certScaleNat) := by
    calc (m1 + m2) * (4 * certScaleNat)
        ≤ (2 * den) * (4 * certScaleNat) := Nat.mul_le_mul_right _ hm12
      _ = den * (8 * certScaleNat) := by ring
  have hB_ge4 : 4 * certScaleNat ≤ biasNat := by omega
  have hB_ge8 : 8 * certScaleNat ≤ biasNat := by omega
  have hrawLo_ge : m12B + den * (biasNat - 8 * certScaleNat) ≤ rawLo := by
    dsimp [rawLo, denB, m12B]
    have hsum12 : (m1 + m2) * pBoundLoNat ≤
        smulBiasedLo s1 m1 u1Lo u1Hi + smulBiasedLo s2 m2 u2Lo u2Hi := by
      rw [Nat.add_mul]; exact Nat.add_le_add h1_nlo h2_nlo
    have hsplit1 : (m1 + m2) * biasNat =
        (m1 + m2) * pBoundLoNat + (m1 + m2) * (4 * certScaleNat) := by
      rw [hpLo, ← Nat.mul_add, Nat.sub_add_cancel hB_ge4]
    have hsplit2 : den * biasNat =
        den * (biasNat - 8 * certScaleNat) + den * (8 * certScaleNat) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hB_ge8]
    omega
  have hm12B_le_lo : m12B ≤ rawLo := le_trans (Nat.le_add_right _ _) hrawLo_ge
  have hsmul_le1 : smulBiasedLo s1 m1 u1Lo u1Hi ≤ smulBiasedHi s1 m1 u1Lo u1Hi := by
    cases s1 <;> simp only [smulBiasedLo, smulBiasedHi, ↓reduceIte, Bool.false_eq_true,
      nat_mul_eq, nat_sub_eq]
    · exact Nat.mul_le_mul_left m1 (by have := hx1.1; omega)
    · exact Nat.mul_le_mul_left m1 hx1.1
  have hsmul_le2 : smulBiasedLo s2 m2 u2Lo u2Hi ≤ smulBiasedHi s2 m2 u2Lo u2Hi := by
    cases s2 <;> simp only [smulBiasedLo, smulBiasedHi, ↓reduceIte, Bool.false_eq_true,
      nat_mul_eq, nat_sub_eq]
    · exact Nat.mul_le_mul_left m2 (by have := hx2.1; omega)
    · exact Nat.mul_le_mul_left m2 hx2.1
  have hm12B_le_hi : m12B ≤ rawHi := hm12B_le_lo.trans (by dsimp [rawLo, rawHi]; omega)
  have hlo_eq : lo = (rawLo - m12B) / den := rfl
  have hhi_eq : hi = natDivCeil (rawHi - m12B) den := rfl
  have hloR : ((lo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) ≤
      (sgnReal s1 m1 * x1 + sgnReal s2 m2 * x2) / (den : ℝ) := by
    rw [div_le_div_iff₀ hS hD]
    have hdiv := Nat.div_mul_le_self (rawLo - m12B) den
    rw [← hlo_eq] at hdiv
    have hdivR : (lo : ℝ) * (den : ℝ) ≤ ((rawLo - m12B : ℕ) : ℝ) := by exact_mod_cast hdiv
    rw [Nat.cast_sub hm12B_le_lo] at hdivR
    dsimp [rawLo, denB, m12B] at hdivR
    push_cast at hdivR
    linarith
  have hhiR : (sgnReal s1 m1 * x1 + sgnReal s2 m2 * x2) / (den : ℝ) ≤
      ((hi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) := by
    rw [div_le_div_iff₀ hD hS]
    have hcl := natDivCeil_mul_ge (rawHi - m12B) hden
    rw [← hhi_eq] at hcl
    have hclR : ((rawHi - m12B : ℕ) : ℝ) ≤ (hi : ℝ) * (den : ℝ) := by exact_mod_cast hcl
    rw [Nat.cast_sub hm12B_le_hi] at hclR
    dsimp [rawHi, denB, m12B] at hclR
    push_cast at hclR
    linarith
  have hlo_bound : biasNat - 16 * certScaleNat ≤ lo := by
    rw [hlo_eq]
    have h1 : den * (biasNat - 16 * certScaleNat) ≤ rawLo - m12B := by
      have : biasNat - 16 * certScaleNat ≤ biasNat - 8 * certScaleNat := by omega
      have hmul := Nat.mul_le_mul_left den this
      omega
    exact (Nat.le_div_iff_mul_le hden).mpr (by rw [Nat.mul_comm]; exact h1)
  have hhi_bound : hi ≤ biasNat + 16 * certScaleNat := by
    have hrawHi_le : rawHi - m12B ≤ den * (biasNat + 8 * certScaleNat) := by
      dsimp [rawHi, denB, m12B]
      have hsum12 : smulBiasedHi s1 m1 u1Lo u1Hi + smulBiasedHi s2 m2 u2Lo u2Hi ≤
          (m1 + m2) * pBoundHiNat := by
        rw [Nat.add_mul]; exact Nat.add_le_add h1_nhi h2_nhi
      have hsplit1 : (m1 + m2) * pBoundHiNat =
          (m1 + m2) * biasNat + (m1 + m2) * (4 * certScaleNat) := by
        rw [hpHi, Nat.mul_add]
      have hsplit2 : den * (biasNat + 8 * certScaleNat) =
          den * biasNat + den * (8 * certScaleNat) := Nat.mul_add _ _ _
      omega
    rw [hhi_eq]; unfold natDivCeil; simp only [nat_add_eq, nat_sub_eq, nat_div_eq]
    have hden_le : den - 1 ≤ den * (8 * certScaleNat) := by
      have h1 : 1 ≤ 8 * certScaleNat := by omega
      calc den - 1 ≤ den * 1 := by omega
        _ ≤ den * (8 * certScaleNat) := Nat.mul_le_mul_left den h1
    have hadd : (rawHi - m12B) + (den - 1) ≤ den * (biasNat + 16 * certScaleNat) := by
      have hsplit3 : den * (biasNat + 16 * certScaleNat) =
          den * (biasNat + 8 * certScaleNat) + den * (8 * certScaleNat) := by
        rw [← Nat.mul_add, Nat.add_assoc]
        have : 8 * certScaleNat + 8 * certScaleNat = 16 * certScaleNat := by omega
        rw [this]
      omega
    exact Nat.div_le_of_le_mul hadd
  exact ⟨⟨hlohi, hloR, hhiR⟩, hlo_bound, hhi_bound⟩

private lemma scaleSigned_div_bound {w d sm1 S : ℕ}
    (_hS : 0 < S) (hsm1 : sm1 = S - 1) (hw : w ≤ 256 * S) (hd : d ≤ 16 * S) :
    (w * d + sm1) / S ≤ 4097 * S := by
  have h1 : w * d + sm1 ≤ S * (4097 * S) := by
    subst hsm1
    have hsub : S - 1 ≤ S := Nat.sub_le S 1
    have hmul : w * d ≤ (256 * S) * (16 * S) := Nat.mul_le_mul hw hd
    nlinarith
  exact Nat.div_le_of_le_mul h1

private lemma scaleSigned_half_bound {mag B2 S : ℕ}
    (hB2 : B2 = 524288 * S) (hm : mag ≤ 4097 * S) : mag ≤ B2 := by
  subst hB2; omega

private lemma scaleSigned_full_bound {w d B S : ℕ}
    (hB : B = 1048576 * S) (hw : w ≤ 256 * S) (hd : d ≤ 16 * S) :
    (w * d) / S ≤ B := by
  subst hB
  have h1 : w * d ≤ S * (4096 * S) := by
    have hmul := Nat.mul_le_mul hw hd
    nlinarith
  have h2 : (w * d) / S ≤ 4096 * S := Nat.div_le_of_le_mul h1
  omega

private lemma nwMax_div_bound {w r W S : ℕ}
    (hS : 0 < S) (hW : W = 256 * S) (hw : w ≤ W) (hr : r < 995) :
    (w * r + 999) / 1000 ≤ W := by
  subst hW
  have hmul : w * r ≤ (256 * S) * 994 := Nat.mul_le_mul hw (by omega)
  exact Nat.div_le_of_le_mul (by omega)

private lemma scaleSigned_sound
    {wLo wHi reLo reHi : ℕ} {w re : ℝ}
    (hw0 : 0 ≤ w)
    (hwLo : (wLo : ℝ) / (certScaleNat : ℝ) ≤ w)
    (hwHi : w ≤ (wHi : ℝ) / (certScaleNat : ℝ))
    (hwMax : wHi ≤ wMaxNat)
    (hre : BiasedContains reLo reHi re)
    (hre_lo : biasNat - 16 * certScaleNat ≤ reLo)
    (hre_hi : reHi ≤ biasNat + 16 * certScaleNat) :
    let tLo := scaleSignedLo wLo wHi reLo
    let tHi := scaleSignedHi wLo wHi reHi
    tLo ≤ tHi ∧
      biasNat / 2 ≤ tLo ∧
      tHi ≤ 3 * (biasNat / 2) ∧
      BiasedContains tLo tHi (w * re) := by
  rcases pBound_props with ⟨_, _, _, hBS, hB2S, _, hwM, hSm1⟩
  have hS_pos : 0 < certScaleNat := certScaleNat_pos
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr hS_pos
  have hwLo_le_Hi : wLo ≤ wHi := by
    have : (wLo : ℝ) ≤ (wHi : ℝ) := by
      have h := hwLo.trans hwHi
      rwa [div_le_div_iff_of_pos_right hS] at h
    exact_mod_cast this
  intro tLo tHi
  have h2half : biasNat = biasNat / 2 + biasNat / 2 := by
    rw [hB2S, hBS, ← Nat.add_mul]
  have h3half : 3 * (biasNat / 2) = biasNat + biasNat / 2 := by
    rw [hB2S, hBS, ← Nat.add_mul, ← Nat.mul_assoc]

  have htLo_spec : biasNat / 2 ≤ tLo ∧ ((tLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) ≤ w * re := by
    dsimp [tLo]; unfold scaleSignedLo
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
    split_ifs with hble
    · have hge : biasNat ≤ reLo := Nat.ble_eq.mp hble
      refine ⟨(Nat.div_le_self biasNat 2).trans (Nat.le_add_right _ _), ?_⟩
      push_cast
      rw [add_sub_cancel_left]
      have hdiv := Nat.div_mul_le_self (wLo * (reLo - biasNat)) certScaleNat
      have hdivR : (((wLo * (reLo - biasNat)) / certScaleNat : ℕ) : ℝ) * (certScaleNat : ℝ) ≤
          (wLo : ℝ) * ((reLo : ℝ) - (biasNat : ℝ)) := by
        have h1 : (((wLo * (reLo - biasNat)) / certScaleNat : ℕ) : ℝ) * (certScaleNat : ℝ) ≤
            ((wLo * (reLo - biasNat) : ℕ) : ℝ) := by exact_mod_cast hdiv
        rwa [Nat.cast_mul, Nat.cast_sub hge] at h1
      have hre_nn : 0 ≤ ((reLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast hge)) hS.le
      calc (((wLo * (reLo - biasNat)) / certScaleNat : ℕ) : ℝ) / (certScaleNat : ℝ)
          ≤ ((wLo : ℝ) / (certScaleNat : ℝ)) * (((reLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hS), ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hdivR hS.le
        _ ≤ w * re := mul_le_mul hwLo hre.2.1 hre_nn hw0
    · have hlt : reLo < biasNat := Nat.lt_of_not_ge fun h => hble (Nat.ble_eq.mpr h)
      set mag : ℕ := (wHi * (biasNat - reLo) + scaleMinus1Nat) / certScaleNat
      have hmag_eq : mag = natDivCeil (wHi * (biasNat - reLo)) certScaleNat := by
        dsimp [mag]; rw [hSm1]; unfold natDivCeil; simp only [nat_add_eq, nat_sub_eq, nat_div_eq]
      have hmag_bound : mag ≤ 4097 * certScaleNat :=
        scaleSigned_div_bound hS_pos hSm1 (hwM ▸ hwMax)
          (Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact Nat.le_add_of_sub_le hre_lo))
      have hmag_half : mag ≤ biasNat / 2 := scaleSigned_half_bound hB2S hmag_bound
      refine ⟨Nat.le_sub_of_add_le (by rw [h2half]; exact Nat.add_le_add_left hmag_half _), ?_⟩
      have hmag_le_B : mag ≤ biasNat := hmag_half.trans (Nat.div_le_self _ _)
      rw [Nat.cast_sub hmag_le_B]
      have hcl := natDivCeil_mul_ge (wHi * (biasNat - reLo)) hS_pos
      rw [← hmag_eq] at hcl
      have hclR : (wHi : ℝ) * ((biasNat : ℝ) - (reLo : ℝ)) ≤ (mag : ℝ) * (certScaleNat : ℝ) := by
        have h1 : ((wHi * (biasNat - reLo) : ℕ) : ℝ) ≤ (mag : ℝ) * (certScaleNat : ℝ) := by
          exact_mod_cast hcl
        rwa [Nat.cast_mul, Nat.cast_sub hlt.le] at h1
      have h1 : -((mag : ℝ) / (certScaleNat : ℝ)) ≤
          ((wHi : ℝ) / (certScaleNat : ℝ)) * (((reLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)) := by
        rw [← neg_div, div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hS)]
        have hm1 := mul_le_mul_of_nonneg_right hclR hS.le
        have heq1 : -(mag : ℝ) * ((certScaleNat : ℝ) * (certScaleNat : ℝ)) =
            -((mag : ℝ) * (certScaleNat : ℝ) * (certScaleNat : ℝ)) := by ring
        have heq2 : (wHi : ℝ) * ((reLo : ℝ) - (biasNat : ℝ)) * (certScaleNat : ℝ) =
            -((wHi : ℝ) * ((biasNat : ℝ) - (reLo : ℝ)) * (certScaleNat : ℝ)) := by ring
        rw [heq1, heq2]; exact neg_le_neg hm1
      have hre_neg : ((reLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hlt.le)) hS.le
      have h2 : ((wHi : ℝ) / (certScaleNat : ℝ)) *
          (((reLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)) ≤ w * re := by
        calc ((wHi : ℝ) / (certScaleNat : ℝ)) * (((reLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ))
            ≤ w * (((reLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)) :=
              mul_le_mul_of_nonpos_right hwHi hre_neg
          _ ≤ w * re := mul_le_mul_of_nonneg_left hre.2.1 hw0
      have hsub_eq : ((biasNat : ℝ) - (mag : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) =
          -((mag : ℝ) / (certScaleNat : ℝ)) := by ring
      rw [hsub_eq]
      exact h1.trans h2
  have htHi_spec : tHi ≤ 3 * (biasNat / 2) ∧
      w * re ≤ ((tHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) := by
    dsimp [tHi]; unfold scaleSignedHi
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
    split_ifs with hble
    · have hge : biasNat ≤ reHi := Nat.ble_eq.mp hble
      set mag : ℕ := (wHi * (reHi - biasNat) + scaleMinus1Nat) / certScaleNat
      have hmag_eq : mag = natDivCeil (wHi * (reHi - biasNat)) certScaleNat := by
        dsimp [mag]; rw [hSm1]; unfold natDivCeil; simp only [nat_add_eq, nat_sub_eq, nat_div_eq]
      have hmag_bound : mag ≤ 4097 * certScaleNat :=
        scaleSigned_div_bound hS_pos hSm1 (hwM ▸ hwMax)
          (Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact hre_hi))
      have hmag_half : mag ≤ biasNat / 2 := scaleSigned_half_bound hB2S hmag_bound
      refine ⟨by rw [h3half]; exact Nat.add_le_add_left hmag_half biasNat, ?_⟩
      push_cast; rw [add_sub_cancel_left]
      have hcl := natDivCeil_mul_ge (wHi * (reHi - biasNat)) hS_pos
      rw [← hmag_eq] at hcl
      have hclR : (wHi : ℝ) * ((reHi : ℝ) - (biasNat : ℝ)) ≤ (mag : ℝ) * (certScaleNat : ℝ) := by
        have h1 : ((wHi * (reHi - biasNat) : ℕ) : ℝ) ≤ (mag : ℝ) * (certScaleNat : ℝ) := by
          exact_mod_cast hcl
        rwa [Nat.cast_mul, Nat.cast_sub hge] at h1
      have hre_nn : 0 ≤ ((reHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) :=
        div_nonneg (sub_nonneg.mpr (by exact_mod_cast hge)) hS.le
      calc w * re ≤ w * (((reHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)) :=
            mul_le_mul_of_nonneg_left hre.2.2 hw0
        _ ≤ ((wHi : ℝ) / (certScaleNat : ℝ)) * (((reHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)) :=
            mul_le_mul_of_nonneg_right hwHi hre_nn
        _ ≤ (mag : ℝ) / (certScaleNat : ℝ) := by
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS, ← mul_assoc]
            exact mul_le_mul_of_nonneg_right hclR hS.le
    · have hlt : reHi < biasNat := Nat.lt_of_not_ge fun h => hble (Nat.ble_eq.mpr h)
      set mag : ℕ := (wLo * (biasNat - reHi)) / certScaleNat
      have hmag_le_B : mag ≤ biasNat :=
        scaleSigned_full_bound hBS (hwLo_le_Hi.trans (hwM ▸ hwMax))
          (Nat.sub_le_of_le_add (by rw [Nat.add_comm]; exact (Nat.le_add_of_sub_le hre_lo).trans (Nat.add_le_add_right hre.1 _)))
      refine ⟨(Nat.sub_le biasNat mag).trans (by rw [h3half]; exact Nat.le_add_right _ _), ?_⟩
      rw [Nat.cast_sub hmag_le_B]
      have hdiv := Nat.div_mul_le_self (wLo * (biasNat - reHi)) certScaleNat
      have hdivR : (mag : ℝ) * (certScaleNat : ℝ) ≤ (wLo : ℝ) * ((biasNat : ℝ) - (reHi : ℝ)) := by
        have h1 : (mag : ℝ) * (certScaleNat : ℝ) ≤ ((wLo * (biasNat - reHi) : ℕ) : ℝ) := by
          exact_mod_cast hdiv
        rwa [Nat.cast_mul, Nat.cast_sub hlt.le] at h1
      have hre_neg : ((reHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hlt.le)) hS.le
      have hsub_eq : ((biasNat : ℝ) - (mag : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) =
          -((mag : ℝ) / (certScaleNat : ℝ)) := by ring
      rw [hsub_eq]
      calc w * re ≤ w * (((reHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)) :=
            mul_le_mul_of_nonneg_left hre.2.2 hw0
        _ ≤ ((wLo : ℝ) / (certScaleNat : ℝ)) * (((reHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)) :=
            mul_le_mul_of_nonpos_right hwLo hre_neg
        _ ≤ -((mag : ℝ) / (certScaleNat : ℝ)) := by
            rw [← neg_div, div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
            have hm1 := mul_le_mul_of_nonneg_right hdivR hS.le
            have heq1 : (wLo : ℝ) * ((reHi : ℝ) - (biasNat : ℝ)) * (certScaleNat : ℝ) =
                -((wLo : ℝ) * ((biasNat : ℝ) - (reHi : ℝ)) * (certScaleNat : ℝ)) := by ring
            have heq2 : -(mag : ℝ) * ((certScaleNat : ℝ) * (certScaleNat : ℝ)) =
                -((mag : ℝ) * (certScaleNat : ℝ) * (certScaleNat : ℝ)) := by ring
            rw [heq1, heq2]; exact neg_le_neg hm1
  have ht_le : tLo ≤ tHi := by
    have : ((tLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) ≤
        ((tHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) := htLo_spec.2.trans htHi_spec.2
    rw [div_le_div_iff_of_pos_right hS] at this
    have hR : (tLo : ℝ) ≤ (tHi : ℝ) := by linarith
    exact_mod_cast hR
  exact ⟨ht_le, htLo_spec.1, htHi_spec.1, ⟨ht_le, htLo_spec.2, htHi_spec.2⟩⟩

private lemma addRowInPlace_sound
    {rhoNum : ℕ} (hrho : rhoNum < 995)
    {szx : Bool} {mzx : ℕ} {szy : Bool} {mzy denZ : ℕ}
    (hdenZ : 0 < denZ) (hmzz : mzx + mzy ≤ 2 * denZ)
    {ζ : ℂ} (hζ_re : ζ.re = sgnReal szx mzx / (denZ : ℝ))
    (hζ_im : ζ.im = sgnReal szy mzy / (denZ : ℝ))
    {swx : Bool} {mwx : ℕ} {swy : Bool} {mwy denW : ℕ}
    (hdenW : 0 < denW) (hmww : mwx + mwy ≤ 2 * denW)
    {ω : ℂ} (hω_re : ω.re = sgnReal swx mwx / (denW : ℝ))
    (hω_im : ω.im = sgnReal swy mwy / (denW : ℝ))
    {lam_r : ℝ} (hlam0 : 0 ≤ lam_r) :
    let ρ : ℝ := (rhoNum : ℝ) / 1000
    let denZm1 := denZ - 1
    let denZB := denZ * biasNat
    let mzzB := (mzx + mzy) * biasNat
    let denWm1 := denW - 1
    let denWB := denW * biasNat
    let mwwB := (mwx + mwy) * biasNat
    ∀ (accQ : List (ℕ × ℕ)) (k₀ : ℕ) (fAcc : ℕ → ℝ)
      (wLo wHi pxLo pxHi pyLo pyHi : ℕ),
      (∀ m < accQ.length, BiasedContains (accQ.getD m (biasNat, biasNat)).1
        (accQ.getD m (biasNat, biasNat)).2 (fAcc m)) →
      (wLo : ℝ) / (certScaleNat : ℝ) ≤ lam_r * (1 - ρ ^ 2) * ρ ^ k₀ →
      lam_r * (1 - ρ ^ 2) * ρ ^ k₀ ≤ (wHi : ℝ) / (certScaleNat : ℝ) →
      wHi ≤ wMaxNat →
      BiasedContains pxLo pxHi ((ζ ^ k₀).re) →
      BiasedContains pyLo pyHi ((ζ ^ k₀).im) →
      let res := addRowInPlace rhoNum szx mzx szy mzy (!szy) denZ denZm1 denZB mzzB
        swx mwx swy mwy denW denWm1 denWB mwwB accQ wLo wHi pxLo pxHi pyLo pyHi
      res.1.length = accQ.length →
      (∀ m < accQ.length,
        BiasedContains (res.1.getD m (biasNat, biasNat)).1
          (res.1.getD m (biasNat, biasNat)).2
          (fAcc m + lam_r * rowReal ρ ζ ω (k₀ + m))) ∧
        lam_r * (1 - ρ ^ 2) * ρ ^ (k₀ + accQ.length) ≤ (res.2 : ℝ) / (certScaleNat : ℝ) := by
  intro ρ denZm1 denZB mzzB denWm1 denWB mwwB accQ
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]; have : (rhoNum : ℝ) < 995 := by exact_mod_cast hrho
    linarith
  induction accQ with
  | nil =>
      intro k₀ fAcc wLo wHi pxLo pxHi pyLo pyHi _ _ hwHi _ _ _ res _
      dsimp only [res]
      refine ⟨fun m hm => absurd hm (Nat.not_lt_zero m), by simpa [addRowInPlace] using hwHi⟩
  | cons aPair rest ih =>
      rcases aPair with ⟨aLo, aHi⟩
      intro k₀ fAcc wLo wHi pxLo pxHi pyLo pyHi hacc hwLo hwHi hwMax hpx hpy res hlen
      dsimp only [res] at hlen ⊢
      unfold addRowInPlace at hlen
      dsimp only at hlen
      split_ifs at hlen with hguard
      have hguard_orig := hguard
      simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq, nat_sub_eq] at hguard
      rcases hguard with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨haLo_min, _⟩, _⟩, hpx_min⟩, _⟩, hpx_max⟩,
        hpy_min⟩, _⟩, hpy_max⟩, hn_le⟩, hnpx_le⟩, hnpy_le⟩
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have hre_eq : (star ω * ζ ^ k₀).re =
          (sgnReal swx mwx * (ζ ^ k₀).re + sgnReal swy mwy * (ζ ^ k₀).im) / (denW : ℝ) := by
        simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
          neg_mul, sub_neg_eq_add]
        rw [hω_re, hω_im]; ring
      let reLo := linCombDivLo swx mwx swy mwy denW denWB mwwB pxLo pxHi pyLo pyHi
      let reHi := linCombDivHi swx mwx swy mwy denW denWm1 denWB mwwB pxLo pxHi pyLo pyHi
      have hreLo_le_Hi : reLo ≤ reHi := by
        dsimp [reLo, reHi]; unfold linCombDivLo linCombDivHi
        simp only [nat_add_eq, nat_sub_eq, nat_div_eq]
        have hs1 : smulBiasedLo swx mwx pxLo pxHi ≤ smulBiasedHi swx mwx pxLo pxHi := by
          cases swx <;> simp only [smulBiasedLo, smulBiasedHi, ↓reduceIte, Bool.false_eq_true,
            nat_mul_eq, nat_sub_eq]
          · exact Nat.mul_le_mul_left mwx (by have := hpx.1; omega)
          · exact Nat.mul_le_mul_left mwx hpx.1
        have hs2 : smulBiasedLo swy mwy pyLo pyHi ≤ smulBiasedHi swy mwy pyLo pyHi := by
          cases swy <;> simp only [smulBiasedLo, smulBiasedHi, ↓reduceIte, Bool.false_eq_true,
            nat_mul_eq, nat_sub_eq]
          · exact Nat.mul_le_mul_left mwy (by have := hpy.1; omega)
          · exact Nat.mul_le_mul_left mwy hpy.1
        exact Nat.div_le_div_right (by omega)
      rcases linCombDiv_sound hdenW hmww hpx_min hpx_max hpy_min hpy_max hpx hpy hreLo_le_Hi with
        ⟨hre_cont, hre_b1, hre_b2⟩
      rw [← hre_eq] at hre_cont
      have hw_real_nn : 0 ≤ lam_r * (1 - ρ ^ 2) * ρ ^ k₀ := by
        have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
        positivity
      rcases scaleSigned_sound hw_real_nn hwLo hwHi hwMax hre_cont hre_b1 hre_b2 with
        ⟨_, htLo_half, _, ht_cont⟩
      have hterm_eq : (lam_r * (1 - ρ ^ 2) * ρ ^ k₀) * (star ω * ζ ^ k₀).re =
          lam_r * rowReal ρ ζ ω k₀ := by
        unfold rowReal; ring
      rw [hterm_eq] at ht_cont
      let tLo := scaleSignedLo wLo wHi reLo
      let tHi := scaleSignedHi wLo wHi reHi
      let nLo := aLo + tLo - biasNat
      let nHi := aHi + tHi - biasNat
      have ha0_cont := hacc 0 (by simp)
      have haLo_add_ge : biasNat ≤ aLo + tLo := by
        rcases pBound_props with ⟨_, _, _, hBS, hB2S, haB, _, _⟩
        have h2half : biasNat = biasNat / 2 + biasNat / 2 := by
          rw [hB2S, hBS, ← Nat.add_mul]
        rw [h2half]
        exact Nat.add_le_add (haB ▸ haLo_min) htLo_half
      have haHi_add_ge : biasNat ≤ aHi + tHi := haLo_add_ge.trans (Nat.add_le_add ha0_cont.1 ht_cont.1)
      have hn_cont : BiasedContains nLo nHi (fAcc 0 + lam_r * rowReal ρ ζ ω k₀) := by
        refine ⟨hn_le, ?_, ?_⟩
        · dsimp [nLo]; rw [Nat.cast_sub haLo_add_ge, Nat.cast_add]
          have : ((aLo : ℝ) + (tLo : ℝ) - (biasNat : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) =
              ((aLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) +
                ((tLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) := by ring
          rw [this]; exact add_le_add ha0_cont.2.1 ht_cont.2.1
        · dsimp [nHi]; rw [Nat.cast_sub haHi_add_ge, Nat.cast_add]
          have : ((aHi : ℝ) + (tHi : ℝ) - (biasNat : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) =
              ((aHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) +
                ((tHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) := by ring
          rw [this]; exact add_le_add ha0_cont.2.2 ht_cont.2.2
      have hnpx_eq : (ζ ^ (k₀ + 1)).re =
          (sgnReal szx mzx * (ζ ^ k₀).re + sgnReal (!szy) mzy * (ζ ^ k₀).im) / (denZ : ℝ) := by
        rw [pow_succ, Complex.mul_re, hζ_re, hζ_im, sgnReal_not]; ring
      have hnpy_eq : (ζ ^ (k₀ + 1)).im =
          (sgnReal szy mzy * (ζ ^ k₀).re + sgnReal szx mzx * (ζ ^ k₀).im) / (denZ : ℝ) := by
        rw [pow_succ, Complex.mul_im, hζ_re, hζ_im]; ring
      have hnpx_cont := (linCombDiv_sound hdenZ hmzz hpx_min hpx_max hpy_min hpy_max hpx hpy hnpx_le).1
      rw [← hnpx_eq] at hnpx_cont
      have hmzz_comm : (mzy + mzx) * biasNat = mzzB := by dsimp [mzzB]; rw [Nat.add_comm]
      have hnpy_le' :
          linCombDivLo szy mzy szx mzx denZ denZB ((mzy + mzx) * biasNat) pxLo pxHi pyLo pyHi ≤
          linCombDivHi szy mzy szx mzx denZ denZm1 denZB ((mzy + mzx) * biasNat) pxLo pxHi pyLo pyHi := by
        simpa only [hmzz_comm] using hnpy_le
      have hnpy_cont : BiasedContains
          (linCombDivLo szy mzy szx mzx denZ denZB mzzB pxLo pxHi pyLo pyHi)
          (linCombDivHi szy mzy szx mzx denZ denZm1 denZB mzzB pxLo pxHi pyLo pyHi)
          ((ζ ^ (k₀ + 1)).im) := by
        have hc := (linCombDiv_sound hdenZ (Nat.add_comm mzy mzx ▸ hmzz)
          hpx_min hpx_max hpy_min hpy_max hpx hpy hnpy_le').1
        rw [← hnpy_eq] at hc
        simpa only [hmzz_comm] using hc
      let nwLo := (wLo * rhoNum) / 1000
      let nwHi := (wHi * rhoNum + 999) / 1000
      have hnwLo : (nwLo : ℝ) / (certScaleNat : ℝ) ≤ lam_r * (1 - ρ ^ 2) * ρ ^ (k₀ + 1) := by
        have hdiv := Nat.div_mul_le_self (wLo * rhoNum) 1000
        have hdivR : (nwLo : ℝ) * 1000 ≤ (wLo : ℝ) * (rhoNum : ℝ) := by exact_mod_cast hdiv
        calc (nwLo : ℝ) / (certScaleNat : ℝ)
            ≤ ((wLo : ℝ) / (certScaleNat : ℝ)) * ρ := by
              dsimp [ρ]; rw [div_mul_div_comm, div_le_div_iff₀ hS (by positivity)]; nlinarith
          _ ≤ (lam_r * (1 - ρ ^ 2) * ρ ^ k₀) * ρ := mul_le_mul_of_nonneg_right hwLo hρ0
          _ = lam_r * (1 - ρ ^ 2) * ρ ^ (k₀ + 1) := by rw [pow_succ]; ring
      have hnwHi : lam_r * (1 - ρ ^ 2) * ρ ^ (k₀ + 1) ≤ (nwHi : ℝ) / (certScaleNat : ℝ) := by
        have hnw_eq : nwHi = natDivCeil (wHi * rhoNum) 1000 := rfl
        have hcl := natDivCeil_mul_ge (wHi * rhoNum) (by norm_num : 0 < 1000)
        rw [← hnw_eq] at hcl
        have hclR : (wHi : ℝ) * (rhoNum : ℝ) ≤ (nwHi : ℝ) * 1000 := by exact_mod_cast hcl
        calc lam_r * (1 - ρ ^ 2) * ρ ^ (k₀ + 1)
            = (lam_r * (1 - ρ ^ 2) * ρ ^ k₀) * ρ := by rw [pow_succ]; ring
          _ ≤ ((wHi : ℝ) / (certScaleNat : ℝ)) * ρ := mul_le_mul_of_nonneg_right hwHi hρ0
          _ ≤ (nwHi : ℝ) / (certScaleNat : ℝ) := by
              dsimp [ρ]; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]; nlinarith
      have hnwMax : nwHi ≤ wMaxNat :=
        nwMax_div_bound certScaleNat_pos pBound_props.2.2.2.2.2.2.1 hwMax hrho
      have hih := ih (k₀ + 1) (fun m => fAcc (m + 1)) nwLo nwHi _ _ _ _
        (fun m hm => hacc (m + 1) (Nat.succ_lt_succ hm))
        hnwLo hnwHi hnwMax hnpx_cont hnpy_cont hlen
      unfold addRowInPlace
      dsimp only
      split_ifs
      refine ⟨?_, ?_⟩
      · intro m hm
        cases m with
        | zero => simpa using hn_cont
        | succ m' =>
            have hm' : m' < rest.length := Nat.lt_of_succ_lt_succ hm
            have hidx : k₀ + (m' + 1) = (k₀ + 1) + m' := by omega
            simpa [hidx] using hih.1 m' hm'
      · have hidx : k₀ + (rest.length + 1) = (k₀ + 1) + rest.length := by omega
        simpa [hidx] using hih.2

private lemma evalRowStep_sound {K sden : ℕ}
    (hsden : (sden : ℝ) / (certScaleNat : ℝ) ≤
      ((995 : ℝ) / 1000) ^ (K + 1) * (1 - ((995 : ℝ) / 1000) ^ 2))
    {accQ : List (ℕ × ℕ)} (hlenQ : accQ.length = K + 1)
    {accCost : ℕ} {fAcc : ℕ → ℝ}
    (hacc : ∀ k < K + 1,
      BiasedContains (accQ.getD k (biasNat, biasNat)).1
        (accQ.getD k (biasNat, biasNat)).2 (fAcc k))
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) {u : ℂ} (hu : ‖u‖ = 1)
    (hsumAcc : ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * fAcc k ≤
      (accCost : ℝ) / (certScaleNat : ℝ))
    {row : RowSpec} {nextQ : List (ℕ × ℕ)} {nextCost : ℕ}
    (hstep : evalRowStep sden accQ accCost row = some (nextQ, nextCost)) :
    ∃ fNext : ℕ → ℝ,
      nextQ.length = K + 1 ∧
      (∀ k < K + 1,
        BiasedContains (nextQ.getD k (biasNat, biasNat)).1
          (nextQ.getD k (biasNat, biasNat)).2 (fNext k)) ∧
      ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * fNext k ≤
        (nextCost : ℝ) / (certScaleNat : ℝ) := by
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  unfold evalRowStep at hstep
  dsimp only at hstep
  split_ifs at hstep with h1 hwMax hlen_beq htd_pos hnc_le
  injection hstep with hpair
  rcases Prod.mk.inj hpair with ⟨hnextQ, hnextCost⟩
  subst hnextQ; subst hnextCost
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h1 hwMax hlen_beq htd_pos
  rcases h1 with ⟨hrho_lt, hsden_pos⟩
  let ρ : ℝ := (row.rho_num : ℝ) / 1000
  let σ : ℝ := (995 : ℝ) / 1000
  let lam_r : ℝ := (row.lam : ℝ) / (certScaleNat : ℝ)
  have hlam_nn : 0 ≤ lam_r := by dsimp [lam_r]; positivity
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ_lt_σ : ρ < σ := by
    dsimp [ρ, σ]; have : (row.rho_num : ℝ) < 995 := by exact_mod_cast hrho_lt
    linarith
  have hσ0 : 0 < σ := by dsimp [σ]; norm_num
  have hσ1 : σ < 1 := by dsimp [σ]; norm_num
  have hρ1 : ρ < 1 := lt_trans hρ_lt_σ hσ1
  let omrNum : ℕ := 1000000 - row.rho_num * row.rho_num
  have hrr_le : row.rho_num * row.rho_num ≤ 1000000 := by nlinarith [hrho_lt]
  have homr_eq : 1 - ρ ^ 2 = (omrNum : ℝ) / 1000000 := by
    dsimp [omrNum, ρ]; rw [Nat.cast_sub hrr_le, Nat.cast_mul]; ring
  let w0Lo : ℕ := (row.lam * omrNum) / 1000000
  let w0Hi : ℕ := natDivCeil (row.lam * omrNum) 1000000
  have hw0Lo : (w0Lo : ℝ) / (certScaleNat : ℝ) ≤ lam_r * (1 - ρ ^ 2) * ρ ^ 0 := by
    rw [pow_zero, mul_one, homr_eq]; dsimp [lam_r]
    rw [div_mul_div_comm, div_le_div_iff₀ hS (by positivity)]
    have hdiv := Nat.div_mul_le_self (row.lam * omrNum) 1000000
    have hdivR : (w0Lo : ℝ) * 1000000 ≤ (row.lam : ℝ) * (omrNum : ℝ) := by exact_mod_cast hdiv
    nlinarith
  have hw0Hi : lam_r * (1 - ρ ^ 2) * ρ ^ 0 ≤ (w0Hi : ℝ) / (certScaleNat : ℝ) := by
    rw [pow_zero, mul_one, homr_eq]; dsimp [lam_r]
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) hS]
    have hcl := natDivCeil_mul_ge (row.lam * omrNum) (by norm_num : 0 < 1000000)
    have hclR : (row.lam : ℝ) * (omrNum : ℝ) ≤ (w0Hi : ℝ) * 1000000 := by exact_mod_cast hcl
    nlinarith
  rcases stereoNumDen_spec row.tz with ⟨hdenZ, hmzz, hζ_re, hζ_im⟩
  rcases stereoNumDen_spec row.tw with ⟨hdenW, hmww, hω_re, hω_im⟩
  let ζ := stereoUnit row.tz
  let ω := stereoUnit row.tw
  have h1z : BiasedContains (Nat.add biasNat certScaleNat) (Nat.add biasNat certScaleNat) ((ζ ^ 0).re) := by
    simpa using biasedContains_one
  have h0z : BiasedContains biasNat biasNat ((ζ ^ 0).im) := by
    simpa using biasedContains_zero
  have hadd := addRowInPlace_sound hrho_lt hdenZ hmzz hζ_re hζ_im hdenW hmww hω_re hω_im hlam_nn
    accQ 0 fAcc w0Lo w0Hi (Nat.add biasNat certScaleNat) (Nat.add biasNat certScaleNat)
    biasNat biasNat (fun m hm => hacc m (hlenQ ▸ hm)) hw0Lo hw0Hi hwMax h1z h0z hlen_beq
  simp only [zero_add] at hadd
  refine ⟨fun k => fAcc k + lam_r * rowReal ρ ζ ω k, hlen_beq.trans hlenQ,
    fun k hk => hadd.1 k (hlenQ.symm ▸ hk), ?_⟩
  rcases hasSum_dirRealCoeff_row_le_one hf hu (norm_stereoUnit row.tz) (norm_stereoUnit row.tw)
      hρ0 hρ1 with ⟨s, hs_sum, hs_le1⟩
  have hs_lam := hs_sum.mul_left lam_r
  have hs_shift := (hasSum_nat_add_iff'
    (f := fun k : ℕ => lam_r * (dirRealCoeff f u k * rowReal ρ ζ ω k)) (K + 1)).mpr hs_lam
  let q_ratio : ℝ := ρ / σ
  have hqr0 : 0 ≤ q_ratio := div_nonneg hρ0 hσ0.le
  have hqr1 : q_ratio < 1 := (div_lt_one hσ0).mpr hρ_lt_σ
  let C_tail : ℝ := (1 - ρ ^ 2) * ρ ^ (K + 1) / (σ ^ (K + 1) * (1 - σ ^ 2))
  have hgeom := ((hasSum_geometric_of_lt_one hqr0 hqr1).mul_left (lam_r * C_tail)).neg
  have htail_ge : ∀ m : ℕ,
      -(lam_r * C_tail * q_ratio ^ m) ≤
        lam_r * (dirRealCoeff f u (m + (K + 1)) * rowReal ρ ζ ω (m + (K + 1))) := by
    intro m
    have habs_b := abs_dirRealCoeff_le hf hu (m + (K + 1)) hσ0 hσ1
    have habs_r := abs_rowReal_le hρ0 hρ1 (norm_stereoUnit row.tz) (norm_stereoUnit row.tw)
      (m + (K + 1))
    have hprod_abs :
        |dirRealCoeff f u (m + (K + 1)) * rowReal ρ ζ ω (m + (K + 1))| ≤ C_tail * q_ratio ^ m := by
      rw [abs_mul]
      calc |dirRealCoeff f u (m + (K + 1))| * |rowReal ρ ζ ω (m + (K + 1))|
          ≤ (1 / (σ ^ (m + (K + 1)) * (1 - σ ^ 2))) * ((1 - ρ ^ 2) * ρ ^ (m + (K + 1))) :=
            mul_le_mul habs_b habs_r (abs_nonneg _) (by
              have : 0 < 1 - σ ^ 2 := by nlinarith
              positivity)
        _ = C_tail * q_ratio ^ m := by
            dsimp [C_tail, q_ratio]
            have h1mσ2_ne : 1 - σ ^ 2 ≠ 0 := by nlinarith
            have hσm_ne : σ ^ m ≠ 0 := pow_ne_zero m hσ0.ne'
            have hσK1_ne : σ ^ (K + 1) ≠ 0 := pow_ne_zero (K + 1) hσ0.ne'
            rw [pow_add σ m (K + 1), pow_add ρ m (K + 1), div_pow ρ σ m]
            field_simp [hσm_ne, hσK1_ne, h1mσ2_ne]
    exact by
      have := mul_le_mul_of_nonneg_left (abs_le.mp hprod_abs).1 hlam_nn
      linarith
  have htail_sum_ge := hasSum_le htail_ge hgeom hs_shift
  have hrow_fin :
      ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * (lam_r * rowReal ρ ζ ω k) ≤
        lam_r + (lam_r * C_tail) * (1 - q_ratio)⁻¹ := by
    have hsum_eq : ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * (lam_r * rowReal ρ ζ ω k) =
        ∑ k ∈ Finset.range (K + 1), lam_r * (dirRealCoeff f u k * rowReal ρ ζ ω k) :=
      Finset.sum_congr rfl fun _ _ => by ring
    have hls : lam_r * s ≤ lam_r := by
      calc lam_r * s ≤ lam_r * 1 := mul_le_mul_of_nonneg_left hs_le1 hlam_nn
        _ = lam_r := mul_one _
    rw [hsum_eq]; linarith
  set res := addRowInPlace row.rho_num (stereoNumDen row.tz).1.1 (stereoNumDen row.tz).1.2
    (stereoNumDen row.tz).2.1.1 (stereoNumDen row.tz).2.1.2 (!(stereoNumDen row.tz).2.1.1)
    (stereoNumDen row.tz).2.2 ((stereoNumDen row.tz).2.2 - 1)
    ((stereoNumDen row.tz).2.2 * biasNat)
    (((stereoNumDen row.tz).1.2 + (stereoNumDen row.tz).2.1.2) * biasNat)
    (stereoNumDen row.tw).1.1 (stereoNumDen row.tw).1.2
    (stereoNumDen row.tw).2.1.1 (stereoNumDen row.tw).2.1.2
    (stereoNumDen row.tw).2.2 ((stereoNumDen row.tw).2.2 - 1)
    ((stereoNumDen row.tw).2.2 * biasNat)
    (((stereoNumDen row.tw).1.2 + (stereoNumDen row.tw).2.1.2) * biasNat)
    accQ w0Lo w0Hi (Nat.add biasNat certScaleNat) (Nat.add biasNat certScaleNat) biasNat biasNat
  have hres2 : lam_r * (1 - ρ ^ 2) * ρ ^ (K + 1) ≤ (res.2 : ℝ) / (certScaleNat : ℝ) := by
    simpa [hlenQ] using hadd.2
  let tailDen : ℕ := sden * (995 - row.rho_num)
  let tailCostHi : ℕ := natDivCeil (995 * res.2 * certScaleNat) tailDen
  have htailCost_le : (lam_r * C_tail) * (1 - q_ratio)⁻¹ ≤
      (tailCostHi : ℝ) / (certScaleNat : ℝ) := by
    have h1mqr_eq : 1 - q_ratio = ((995 - row.rho_num : ℕ) : ℝ) / 995 := by
      rw [Nat.cast_sub hrho_lt.le]; dsimp [q_ratio, ρ, σ]; ring
    have hden_posR : (0 : ℝ) < (tailDen : ℝ) / (995 * (certScaleNat : ℝ)) := by
      have : (0 : ℝ) < (tailDen : ℝ) := by exact_mod_cast htd_pos
      positivity
    have hden_le : (tailDen : ℝ) / (995 * (certScaleNat : ℝ)) ≤
        (σ ^ (K + 1) * (1 - σ ^ 2)) * (1 - q_ratio) := by
      rw [h1mqr_eq]
      have h1 : (tailDen : ℝ) / (995 * (certScaleNat : ℝ)) =
          ((sden : ℝ) / (certScaleNat : ℝ)) * (((995 - row.rho_num : ℕ) : ℝ) / 995) := by
        dsimp [tailDen]; push_cast; ring
      rw [h1]
      exact mul_le_mul_of_nonneg_right hsden (by positivity)
    have hnum_nn : 0 ≤ lam_r * (1 - ρ ^ 2) * ρ ^ (K + 1) := by
      have : 0 ≤ 1 - ρ ^ 2 := by nlinarith
      positivity
    calc (lam_r * C_tail) * (1 - q_ratio)⁻¹
        = (lam_r * (1 - ρ ^ 2) * ρ ^ (K + 1)) /
            ((σ ^ (K + 1) * (1 - σ ^ 2)) * (1 - q_ratio)) := by
            dsimp [C_tail]; rw [← div_eq_mul_inv, mul_div_assoc', div_div]; ring_nf
      _ ≤ ((res.2 : ℝ) / (certScaleNat : ℝ)) /
            ((tailDen : ℝ) / (995 * (certScaleNat : ℝ))) :=
            div_le_div₀ (hnum_nn.trans hres2) hres2 hden_posR hden_le
      _ = (995 * (res.2 : ℝ)) / (tailDen : ℝ) := by
            have htdR : (tailDen : ℝ) ≠ 0 := (Nat.cast_pos.mpr htd_pos).ne'
            field_simp [hS.ne', htdR]
      _ ≤ (tailCostHi : ℝ) / (certScaleNat : ℝ) := by
            have htdR : (0 : ℝ) < (tailDen : ℝ) := Nat.cast_pos.mpr htd_pos
            rw [div_le_div_iff₀ htdR hS]
            have hcl := natDivCeil_mul_ge (995 * res.2 * certScaleNat) htd_pos
            have hclR : ((995 * res.2 * certScaleNat : ℕ) : ℝ) ≤
                (tailCostHi : ℝ) * (tailDen : ℝ) := by exact_mod_cast hcl
            push_cast at hclR; linarith
  have hsplit_sum :
      ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * (fAcc k + lam_r * rowReal ρ ζ ω k) =
      (∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * fAcc k) +
        (∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * (lam_r * rowReal ρ ζ ω k)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsplit_sum]
  change (∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * fAcc k) +
      (∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * (lam_r * rowReal ρ ζ ω k)) ≤
    ((accCost + (row.lam + tailCostHi) : ℕ) : ℝ) / (certScaleNat : ℝ)
  push_cast
  have hrhs_eq : ((accCost : ℝ) + ((row.lam : ℝ) + (tailCostHi : ℝ))) / (certScaleNat : ℝ) =
      (accCost : ℝ) / (certScaleNat : ℝ) + lam_r + (tailCostHi : ℝ) / (certScaleNat : ℝ) := by
    dsimp [lam_r]; ring
  rw [hrhs_eq]
  linarith

private lemma evalRowsLoop_sound {K sden : ℕ}
    (hsden : (sden : ℝ) / (certScaleNat : ℝ) ≤
      ((995 : ℝ) / 1000) ^ (K + 1) * (1 - ((995 : ℝ) / 1000) ^ 2))
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) {u : ℂ} (hu : ‖u‖ = 1) :
    ∀ (rows : List RowSpec) (accQ : List (ℕ × ℕ)) (accCost : ℕ) (fAcc : ℕ → ℝ)
      {qList : List (ℕ × ℕ)} {costHi : ℕ},
      accQ.length = K + 1 →
      (∀ k < K + 1,
        BiasedContains (accQ.getD k (biasNat, biasNat)).1
          (accQ.getD k (biasNat, biasNat)).2 (fAcc k)) →
      ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * fAcc k ≤
        (accCost : ℝ) / (certScaleNat : ℝ) →
      evalRowsLoop sden rows accQ accCost = some (qList, costHi) →
      ∃ q : ℕ → ℝ,
        qList.length = K + 1 ∧
        (∀ k < K + 1,
          BiasedContains (qList.getD k (biasNat, biasNat)).1
            (qList.getD k (biasNat, biasNat)).2 (q k)) ∧
        ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * q k ≤
          (costHi : ℝ) / (certScaleNat : ℝ) := by
  intro rows
  induction rows with
  | nil =>
      intro accQ accCost fAcc qList costHi hlen hacc hsum heval
      simp only [evalRowsLoop, Option.some.injEq, Prod.mk.injEq] at heval
      rcases heval with ⟨rfl, rfl⟩
      exact ⟨fAcc, hlen, hacc, hsum⟩
  | cons r rs ih =>
      intro accQ accCost fAcc qList costHi hlen hacc hsum heval
      unfold evalRowsLoop at heval
      cases hstep : evalRowStep sden accQ accCost r with
      | none => rw [hstep] at heval; simp at heval
      | some nPair =>
          rw [hstep] at heval
          rcases nPair with ⟨nextQ, nextCost⟩
          rcases evalRowStep_sound hsden hlen hacc hf hu hsum hstep with
            ⟨fNext, hlenN, haccN, hsumN⟩
          exact ih nextQ nextCost fNext hlenN haccN hsumN heval

theorem evalRowsBiasedCached_sound {K sden : ℕ} (hsden : sigTailDenLo K = sden)
    {rows : List RowSpec} {qList : List (ℕ × ℕ)} {costHi : ℕ}
    (heval : evalRowsBiasedCached K sden rows = some (qList, costHi))
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ q : ℕ → ℝ,
      qList.length = K + 1 ∧
      (∀ k < K + 1,
        BiasedContains (qList.getD k (biasNat, biasNat)).1
          (qList.getD k (biasNat, biasNat)).2 (q k)) ∧
      ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * q k ≤
        (costHi : ℝ) / (certScaleNat : ℝ) := by
  unfold evalRowsBiasedCached at heval
  split_ifs at heval with hs_pos
  have hsden_le : (sden : ℝ) / (certScaleNat : ℝ) ≤
      ((995 : ℝ) / 1000) ^ (K + 1) * (1 - ((995 : ℝ) / 1000) ^ 2) := by
    rw [← hsden]; exact sigTailDenLo_le K
  refine evalRowsLoop_sound hsden_le hf hu rows (List.replicate (K + 1) (biasNat, biasNat)) 0
    (fun _ => 0) (by simp) ?_ (by simp) heval
  intro k hk
  have hget : (List.replicate (K + 1) (biasNat, biasNat)).getD k (biasNat, biasNat) =
      (biasNat, biasNat) := by simp [List.getD, hk]
  rw [hget]
  exact biasedContains_zero

/-! ## Tail Penalty, Third-Coefficient Certificate, and Radial Integral Minorants -/

private lemma tailPenaltyBiasedAux_sound {f : ℂ → ℂ} {u : ℂ} :
    ∀ (bs : List ℕ) (k : ℕ) (ds : List (ℕ × ℕ)) (acc : ℕ) (g : ℕ → ℝ),
      bs.length = ds.length →
      (∀ m < bs.length, 4 ≤ k + m →
        |dirRealCoeff f u (k + m)| ≤ (bs.getD m 0 : ℝ) / (certScaleNat : ℝ)) →
      (∀ m < ds.length,
        BiasedContains (ds.getD m (biasNat, biasNat)).1
          (ds.getD m (biasNat, biasNat)).2 (g m)) →
      (acc : ℝ) / (certScaleNat : ℝ) +
        ∑ m ∈ Finset.range bs.length,
          (if 4 ≤ k + m then |dirRealCoeff f u (k + m) * g m| else 0) ≤
        (tailPenaltyBiasedAux k bs ds acc : ℝ) / (certScaleNat : ℝ) := by
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  intro bs
  induction bs with
  | nil =>
      intro k ds acc g hlen _ _
      cases ds with
      | nil => simp [tailPenaltyBiasedAux]
      | cons _ _ => simp at hlen
  | cons b bs ih =>
      intro k ds acc g hlen hb hd
      cases ds with
      | nil => simp at hlen
      | cons dPair ds =>
          rcases dPair with ⟨dLo, dHi⟩
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          unfold tailPenaltyBiasedAux
          dsimp only
          simp only [nat_add_eq, nat_mul_eq]
          let nextAcc : ℕ :=
            if Nat.blt k 4 then acc
            else acc + natDivCeil (b * biasedAbsHiNat dLo dHi) certScaleNat
          have hih := ih (k + 1) ds nextAcc (fun m => g (m + 1)) hlen
            (fun m hm h4 => by
              have hidx : (k + 1) + m = k + (m + 1) := by omega
              rw [hidx] at h4 ⊢
              exact hb (m + 1) (Nat.succ_lt_succ hm) h4)
            (fun m hm => hd (m + 1) (Nat.succ_lt_succ hm))
          simp only [List.length_cons]
          rw [Finset.sum_range_succ']
          have hshift_sum :
              ∑ m ∈ Finset.range bs.length,
                (if 4 ≤ k + (m + 1) then |dirRealCoeff f u (k + (m + 1)) * g (m + 1)| else 0) =
              ∑ m ∈ Finset.range bs.length,
                (if 4 ≤ (k + 1) + m then |dirRealCoeff f u ((k + 1) + m) * g (m + 1)| else 0) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            have hidx : k + (m + 1) = (k + 1) + m := by omega
            rw [hidx]
          rw [hshift_sum]
          simp only [Nat.add_zero]
          have h0_term :
              (acc : ℝ) / (certScaleNat : ℝ) +
                (if 4 ≤ k then |dirRealCoeff f u k * g 0| else 0) ≤
              (nextAcc : ℝ) / (certScaleNat : ℝ) := by
            by_cases hk4 : k < 4
            · have hb1 : Nat.blt k 4 = true := Nat.blt_eq.mpr hk4
              have hn4 : ¬ (4 ≤ k) := by omega
              dsimp [nextAcc]
              simp [hb1, hn4]
            · have hb1 : Nat.blt k 4 = false :=
                Bool.eq_false_iff.mpr fun h => hk4 (Nat.blt_eq.mp h)
              have hg4 : 4 ≤ k := by omega
              dsimp [nextAcc]
              simp only [hb1, hg4, Bool.false_eq_true, ↓reduceIte, Nat.cast_add, add_div]
              refine add_le_add le_rfl ?_
              rw [abs_mul]
              have hb0 : |dirRealCoeff f u k| ≤ (b : ℝ) / (certScaleNat : ℝ) := by
                simpa using hb 0 (by simp) hg4
              have hd0 : |g 0| ≤ (biasedAbsHiNat dLo dHi : ℝ) / (certScaleNat : ℝ) :=
                biasedAbsHiNat_sound (by simpa using hd 0 (by simp))
              calc |dirRealCoeff f u k| * |g 0|
                  ≤ ((b : ℝ) / (certScaleNat : ℝ)) *
                      ((biasedAbsHiNat dLo dHi : ℝ) / (certScaleNat : ℝ)) :=
                    mul_le_mul hb0 hd0 (abs_nonneg _) (by positivity)
                _ ≤ (natDivCeil (b * biasedAbsHiNat dLo dHi) certScaleNat : ℝ) /
                      (certScaleNat : ℝ) := by
                    rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hS) hS]
                    have hcl := natDivCeil_mul_ge (b * biasedAbsHiNat dLo dHi) certScaleNat_pos
                    have hclR : ((b * biasedAbsHiNat dLo dHi : ℕ) : ℝ) ≤
                        (natDivCeil (b * biasedAbsHiNat dLo dHi) certScaleNat : ℝ) *
                          (certScaleNat : ℝ) := by exact_mod_cast hcl
                    push_cast at hclR; nlinarith
          have hih' : (nextAcc : ℝ) / (certScaleNat : ℝ) +
              ∑ m ∈ Finset.range bs.length,
                (if 4 ≤ (k + 1) + m then |dirRealCoeff f u ((k + 1) + m) * g (m + 1)| else 0) ≤
              (tailPenaltyBiasedAux (k + 1) bs ds
                (if Nat.blt k 4 = true then acc
                  else acc + natDivCeil (b * biasedAbsHiNat dLo dHi) certScaleNat) : ℝ) /
                (certScaleNat : ℝ) := hih
          linarith

lemma tailPenalty_lower_bound {K : ℕ} {rc_fn : ℕ → ℕ} {bTable : List ℕ}
    (hb : buildCauchyTableAux K rc_fn (K + 1) = some bTable)
    {dList : List (ℕ × ℕ)} (hlenD : dList.length = K + 1)
    {g : ℕ → ℝ}
    (hd : ∀ k < K + 1,
      BiasedContains (dList.getD k (biasNat, biasNat)).1
        (dList.getD k (biasNat, biasNat)).2 (g k))
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) {u : ℂ} (hu : ‖u‖ = 1) :
    -((tailPenaltyBiasedAux 0 bTable dList 0 : ℝ) / (certScaleNat : ℝ)) ≤
      ∑ k ∈ (Finset.range (K + 1)).filter (fun k => 4 ≤ k),
        dirRealCoeff f u k * g k := by
  rcases buildCauchyTableAux_sound (K + 1) le_rfl hb with ⟨hlenB, hb_get⟩
  have haux := tailPenaltyBiasedAux_sound (f := f) (u := u) bTable 0 dList 0 g (hlenB.trans hlenD.symm)
    (fun m hm h4 => by
      have h1 := hb_get m (hlenB ▸ hm) (by omega) hf hu
      have hidx : K + 1 - (K + 1) + m = 0 + m := by omega
      rwa [hidx] at h1)
    (fun m hm => hd m (hlenD ▸ hm))
  simp only [Nat.cast_zero, zero_div, zero_add] at haux
  rw [hlenB, ← Finset.sum_filter] at haux
  have habs_sum :
      |∑ k ∈ (Finset.range (K + 1)).filter (fun k => 4 ≤ k), dirRealCoeff f u k * g k| ≤
        (tailPenaltyBiasedAux 0 bTable dList 0 : ℝ) / (certScaleNat : ℝ) :=
    (Finset.abs_sum_le_sum_abs _ _).trans haux
  exact (abs_le.mp habs_sum).1

private lemma split_range_four {K : ℕ} (hK : 3 ≤ K) (g : ℕ → ℝ) :
    ∑ k ∈ Finset.range (K + 1), g k =
      g 0 + g 1 + g 2 + g 3 +
        ∑ k ∈ (Finset.range (K + 1)).filter (fun k => 4 ≤ k), g k := by
  have hdisj : Disjoint ((Finset.range (K + 1)).filter (fun k => k < 4))
      ((Finset.range (K + 1)).filter (fun k => 4 ≤ k)) := by
    refine Finset.disjoint_filter.mpr ?_
    intro x _ h1 h2; omega
  have hunion : ((Finset.range (K + 1)).filter (fun k => k < 4)) ∪
      ((Finset.range (K + 1)).filter (fun k => 4 ≤ k)) = Finset.range (K + 1) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h4 : x < 4
      · exact Or.inl ⟨hx, h4⟩
      · exact Or.inr ⟨hx, by omega⟩
  have hlt4 : (Finset.range (K + 1)).filter (fun k => k < 4) = Finset.range 4 := by
    ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
  conv_lhs => rw [← hunion]
  rw [Finset.sum_union hdisj, hlt4,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]

/-- **Soundness of `checkThirdCoeffUpperCached`**: certifies `‖taylorCoeff f 3‖ ≤ c_num / c_den`
for every `f ∈ IsNormalizedBlochDeriv`. -/
theorem norm_taylorCoeff_three_le_of_cert
    {K sden : ℕ} {rc_fn : ℕ → ℕ} {bTable : List ℕ}
    (hsden : sigTailDenLo K = sden)
    (hb : buildCauchyTableAux K rc_fn (K + 1) = some bTable)
    {rows : List RowSpec} {c_num c_den : ℕ}
    (hcert : checkThirdCoeffUpperCached K sden bTable rows c_num c_den = true)
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f) :
    ‖taylorCoeff f 3‖ ≤ (c_num : ℝ) / (c_den : ℝ) := by
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  unfold checkThirdCoeffUpperCached at hcert
  split_ifs at hcert with hguard
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hguard
  rcases hguard with ⟨⟨hK3, hcden_pos⟩, _⟩
  cases hq : evalRowsBiasedCached K sden rows with
  | none => rw [hq] at hcert; simp at hcert
  | some qPair =>
      rw [hq] at hcert
      rcases qPair with ⟨qList, costHi⟩
      simp only [Bool.and_eq_true, intBlt_eq_true_iff, intBle_eq_true_iff, fastMulInt_eq] at hcert
      rcases hcert with ⟨hq3_pos, hcross⟩
      have hcdenR : (0 : ℝ) < (c_den : ℝ) := Nat.cast_pos.mpr hcden_pos
      have hc_nn : 0 ≤ (c_num : ℝ) / (c_den : ℝ) := by positivity
      have hdir3 : ∀ {u : ℂ}, ‖u‖ = 1 → dirRealCoeff f u 3 ≤ (c_num : ℝ) / (c_den : ℝ) := by
        intro u hu
        rcases evalRowsBiasedCached_sound hsden hq hf hu with ⟨q, hlenQ, hq_cont, hq_sum⟩
        rw [split_range_four hK3, hf.dirRealCoeff_zero u, hf.dirRealCoeff_one u,
          one_mul, zero_mul, add_zero] at hq_sum
        have hpen := tailPenalty_lower_bound hb hlenQ hq_cont hf hu
        have hq0 : ((biasToInt (qList.getD 0 (biasNat, biasNat)).1 : ℤ) : ℝ) / (certScaleNat : ℝ) ≤
            q 0 := by
          rw [biasToInt_cast]; exact (hq_cont 0 (by omega)).2.1
        set q2 := qList.getD 2 (biasNat, biasNat)
        have hq2_abs : -((biasedAbsHiNat q2.1 q2.2 : ℝ) / (certScaleNat : ℝ)) ≤
            dirRealCoeff f u 2 * q 2 := by
          have hb2 : |dirRealCoeff f u 2| ≤ 1 := by
            unfold dirRealCoeff
            calc |(taylorCoeff f 2 * u ^ 2).re| ≤ ‖taylorCoeff f 2 * u ^ 2‖ :=
                  Complex.abs_re_le_norm _
              _ = ‖taylorCoeff f 2‖ := by rw [norm_mul, norm_pow, hu, one_pow, mul_one]
              _ ≤ 1 := norm_taylorCoeff_two_le_one hf
          have hq2 := biasedAbsHiNat_sound (hq_cont 2 (by omega))
          have hp : |dirRealCoeff f u 2 * q 2| ≤
              (biasedAbsHiNat q2.1 q2.2 : ℝ) / (certScaleNat : ℝ) := by
            rw [abs_mul]
            calc |dirRealCoeff f u 2| * |q 2|
                ≤ 1 * ((biasedAbsHiNat q2.1 q2.2 : ℝ) / (certScaleNat : ℝ)) :=
                  mul_le_mul hb2 hq2 (abs_nonneg _) zero_le_one
              _ = _ := one_mul _
          exact (abs_le.mp hp).1
        set q0Int : ℤ := biasToInt (qList.getD 0 (biasNat, biasNat)).1
        set q3LoInt : ℤ := biasToInt (qList.getD 3 (biasNat, biasNat)).1
        set pen : ℕ := tailPenaltyBiasedAux 0 bTable qList 0
        set numHiInt : ℤ :=
          Int.add (Int.add (Int.sub (Int.ofNat costHi) q0Int)
            (Int.ofNat (biasedAbsHiNat q2.1 q2.2))) (Int.ofNat pen)
        have hnum_cast : (numHiInt : ℝ) / (certScaleNat : ℝ) =
            (costHi : ℝ) / (certScaleNat : ℝ) - (q0Int : ℝ) / (certScaleNat : ℝ) +
              (biasedAbsHiNat q2.1 q2.2 : ℝ) / (certScaleNat : ℝ) +
              (pen : ℝ) / (certScaleNat : ℝ) := by
          change (((costHi : ℤ) - q0Int + (biasedAbsHiNat q2.1 q2.2 : ℤ) + (pen : ℤ) : ℤ) : ℝ) /
              (certScaleNat : ℝ) = _
          push_cast; ring
        have hq3_mul_le : dirRealCoeff f u 3 * q 3 ≤ (numHiInt : ℝ) / (certScaleNat : ℝ) := by
          rw [hnum_cast]; linarith
        have hq3_lo : (q3LoInt : ℝ) / (certScaleNat : ℝ) ≤ q 3 := by
          dsimp [q3LoInt]; rw [biasToInt_cast]; exact (hq_cont 3 (by omega)).2.1
        have hq3_posR : (0 : ℝ) < (q3LoInt : ℝ) / (certScaleNat : ℝ) := by
          have : (0 : ℝ) < (q3LoInt : ℝ) := by exact_mod_cast hq3_pos
          positivity
        have hq3_real_pos : 0 < q 3 := lt_of_lt_of_le hq3_posR hq3_lo
        have hcrossR : (numHiInt : ℝ) * (c_den : ℝ) ≤ (c_num : ℝ) * (q3LoInt : ℝ) := by
          exact_mod_cast hcross
        have hnum_le_c : (numHiInt : ℝ) / (certScaleNat : ℝ) ≤
            ((c_num : ℝ) / (c_den : ℝ)) * q 3 := by
          have h1 : (numHiInt : ℝ) / (certScaleNat : ℝ) ≤
              ((c_num : ℝ) / (c_den : ℝ)) * ((q3LoInt : ℝ) / (certScaleNat : ℝ)) := by
            rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hcdenR hS)]; nlinarith
          exact h1.trans (mul_le_mul_of_nonneg_left hq3_lo hc_nn)
        exact le_of_mul_le_mul_right (hq3_mul_le.trans hnum_le_c) hq3_real_pos
      by_cases hr3 : ‖taylorCoeff f 3‖ = 0
      · rw [hr3]; exact hc_nn
      · let θ : ℝ := -(Complex.arg (taylorCoeff f 3)) / 3
        let u : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
        have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
        have hu_cube : u ^ 3 = Complex.exp ((-(Complex.arg (taylorCoeff f 3) : ℝ) : ℂ) * Complex.I) := by
          dsimp [u, θ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
        have hprod : taylorCoeff f 3 * u ^ 3 = ((‖taylorCoeff f 3‖ : ℝ) : ℂ) := by
          have hpolar := Complex.norm_mul_exp_arg_mul_I (taylorCoeff f 3)
          rw [hu_cube]
          calc taylorCoeff f 3 * Complex.exp ((-(Complex.arg (taylorCoeff f 3) : ℝ) : ℂ) * Complex.I)
              = (((‖taylorCoeff f 3‖ : ℝ) : ℂ) *
                  Complex.exp ((Complex.arg (taylorCoeff f 3) : ℂ) * Complex.I)) *
                  Complex.exp ((-(Complex.arg (taylorCoeff f 3) : ℝ) : ℂ) * Complex.I) := by
                  rw [hpolar]
            _ = ((‖taylorCoeff f 3‖ : ℝ) : ℂ) *
                  Complex.exp ((Complex.arg (taylorCoeff f 3) : ℂ) * Complex.I +
                    (-(Complex.arg (taylorCoeff f 3) : ℝ) : ℂ) * Complex.I) := by
                  rw [mul_assoc, ← Complex.exp_add]
            _ = ((‖taylorCoeff f 3‖ : ℝ) : ℂ) := by
                  have : (Complex.arg (taylorCoeff f 3) : ℂ) * Complex.I +
                      (-(Complex.arg (taylorCoeff f 3) : ℝ) : ℂ) * Complex.I = 0 := by ring
                  rw [this, Complex.exp_zero, mul_one]
        have hre3 : dirRealCoeff f u 3 = ‖taylorCoeff f 3‖ := by
          unfold dirRealCoeff; rw [hprod, Complex.ofReal_re]
        rw [← hre3]
        exact hdir3 hu_norm

private lemma buildIntegralDList_sound {r_num r_den : ℕ} (hrd : 0 < r_den) :
    let r : ℝ := (r_num : ℝ) / (r_den : ℝ)
    ∀ (qs : List (ℕ × ℕ)) (k₀ rLo rHi : ℕ) (fQ : ℕ → ℝ)
      {ds : List (ℕ × ℕ)} {rEndHi : ℕ},
      (rLo : ℝ) / (certScaleNat : ℝ) ≤ r ^ (k₀ + 1) →
      r ^ (k₀ + 1) ≤ (rHi : ℝ) / (certScaleNat : ℝ) →
      (∀ m < qs.length,
        BiasedContains (qs.getD m (biasNat, biasNat)).1
          (qs.getD m (biasNat, biasNat)).2 (fQ m)) →
      buildIntegralDList r_num r_den k₀ rLo rHi qs = some (ds, rEndHi) →
      ds.length = qs.length ∧
        (∀ m < qs.length,
          BiasedContains (ds.getD m (biasNat, biasNat)).1
            (ds.getD m (biasNat, biasNat)).2
            (r ^ (k₀ + m + 1) / ((k₀ + m : ℕ) + 1 : ℝ) + fQ m)) ∧
        r ^ (k₀ + qs.length + 1) ≤ (rEndHi : ℝ) / (certScaleNat : ℝ) := by
  intro r qs
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  have hrdR : (0 : ℝ) < (r_den : ℝ) := Nat.cast_pos.mpr hrd
  have hr0 : 0 ≤ r := by dsimp [r]; positivity
  induction qs with
  | nil =>
      intro k₀ rLo rHi fQ ds rEndHi _ hrHi _ h
      simp only [buildIntegralDList, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero m), by simpa using hrHi⟩
  | cons qPair qs ih =>
      rcases qPair with ⟨qLo, qHi⟩
      intro k₀ rLo rHi fQ ds rEndHi hrLo hrHi hq h
      unfold buildIntegralDList at h
      dsimp only at h
      simp only [nat_add_eq, nat_mul_eq, nat_div_eq] at h
      split_ifs at h with hguard
      simp only [Bool.and_eq_true, Nat.ble_eq] at hguard
      let nrLo := (rLo * r_num) / r_den
      let nrHi := natDivCeil (rHi * r_num) r_den
      cases hrest : buildIntegralDList r_num r_den (k₀ + 1) nrLo nrHi qs with
      | none => rw [hrest] at h; simp at h
      | some restPair =>
          rw [hrest] at h
          rcases restPair with ⟨rest, rEndHi'⟩
          injection h with hp
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          have hnrLo : (nrLo : ℝ) / (certScaleNat : ℝ) ≤ r ^ ((k₀ + 1) + 1) := by
            have hdiv := Nat.div_mul_le_self (rLo * r_num) r_den
            have hdivR : (nrLo : ℝ) * (r_den : ℝ) ≤ (rLo : ℝ) * (r_num : ℝ) := by
              exact_mod_cast hdiv
            calc (nrLo : ℝ) / (certScaleNat : ℝ)
                ≤ ((rLo : ℝ) / (certScaleNat : ℝ)) * r := by
                  dsimp [r]; rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hrdR)]; nlinarith
              _ ≤ r ^ (k₀ + 1) * r := mul_le_mul_of_nonneg_right hrLo hr0
              _ = r ^ ((k₀ + 1) + 1) := (pow_succ r (k₀ + 1)).symm
          have hnrHi : r ^ ((k₀ + 1) + 1) ≤ (nrHi : ℝ) / (certScaleNat : ℝ) := by
            have hcl := natDivCeil_mul_ge (rHi * r_num) hrd
            have hclR : (rHi : ℝ) * (r_num : ℝ) ≤ (nrHi : ℝ) * (r_den : ℝ) := by
              exact_mod_cast hcl
            calc r ^ ((k₀ + 1) + 1) = r ^ (k₀ + 1) * r := pow_succ r (k₀ + 1)
              _ ≤ ((rHi : ℝ) / (certScaleNat : ℝ)) * r := mul_le_mul_of_nonneg_right hrHi hr0
              _ ≤ (nrHi : ℝ) / (certScaleNat : ℝ) := by
                  dsimp [r]; rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hrdR) hS]; nlinarith
          rcases ih (k₀ + 1) nrLo nrHi (fun m => fQ (m + 1)) hnrLo hnrHi
              (fun m hm => hq (m + 1) (Nat.succ_lt_succ hm)) hrest with
            ⟨hlenR, hdR, hrEnd⟩
          refine ⟨by simp [hlenR], ?_, ?_⟩
          · intro m hm
            cases m with
            | zero =>
                have hq0 := hq 0 (by simp)
                have hkp_pos : 0 < k₀ + 1 := Nat.succ_pos k₀
                have hkpR : (0 : ℝ) < ((k₀ : ℝ) + 1) := by positivity
                let wLo := rLo / (k₀ + 1)
                let wHi := natDivCeil rHi (k₀ + 1)
                have hwLo : (wLo : ℝ) / (certScaleNat : ℝ) ≤ r ^ (k₀ + 1) / ((k₀ : ℝ) + 1) := by
                  have hdiv := Nat.div_mul_le_self rLo (k₀ + 1)
                  have hdivR : (wLo : ℝ) * ((k₀ : ℝ) + 1) ≤ (rLo : ℝ) := by exact_mod_cast hdiv
                  calc (wLo : ℝ) / (certScaleNat : ℝ)
                      ≤ ((rLo : ℝ) / (certScaleNat : ℝ)) / ((k₀ : ℝ) + 1) := by
                        rw [div_div, div_le_div_iff₀ hS (mul_pos hS hkpR)]; nlinarith
                    _ ≤ r ^ (k₀ + 1) / ((k₀ : ℝ) + 1) := div_le_div_of_nonneg_right hrLo hkpR.le
                have hwHi : r ^ (k₀ + 1) / ((k₀ : ℝ) + 1) ≤ (wHi : ℝ) / (certScaleNat : ℝ) := by
                  have hcl := natDivCeil_mul_ge rHi hkp_pos
                  have hclR : (rHi : ℝ) ≤ (wHi : ℝ) * ((k₀ : ℝ) + 1) := by exact_mod_cast hcl
                  calc r ^ (k₀ + 1) / ((k₀ : ℝ) + 1)
                      ≤ ((rHi : ℝ) / (certScaleNat : ℝ)) / ((k₀ : ℝ) + 1) :=
                        div_le_div_of_nonneg_right hrHi hkpR.le
                    _ ≤ (wHi : ℝ) / (certScaleNat : ℝ) := by
                        rw [div_div, div_le_div_iff₀ (mul_pos hS hkpR) hS]; nlinarith
                refine ⟨hguard.1, ?_, ?_⟩
                · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
                  change (((qLo + wLo : ℕ) : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) ≤ _
                  push_cast
                  have : ((qLo : ℝ) + (wLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) =
                      (wLo : ℝ) / (certScaleNat : ℝ) +
                        ((qLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) := by ring
                  rw [this]; exact add_le_add hwLo hq0.2.1
                · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
                  change _ ≤ (((qHi + wHi : ℕ) : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ)
                  push_cast
                  have : ((qHi : ℝ) + (wHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) =
                      (wHi : ℝ) / (certScaleNat : ℝ) +
                        ((qHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) := by ring
                  rw [this]; exact add_le_add hwHi hq0.2.2
            | succ m' =>
                have hm' : m' < qs.length := Nat.lt_of_succ_lt_succ hm
                have hidx : k₀ + (m' + 1) = (k₀ + 1) + m' := by omega
                simpa [hidx] using hdR m' hm'
          · have hidx : k₀ + (qs.length + 1) + 1 = (k₀ + 1) + qs.length + 1 := by omega
            simpa [hidx] using hrEnd

/-- **Soundness of `evalIntegralMinorantCached`**: certifies an affine lower bound on the radial
integral $\int_0^r \operatorname{Re} G'(t u)\,dt$. -/
theorem radial_integral_ge_affine_of_cert
    {K sden : ℕ} {rc_fn : ℕ → ℕ} {bTable : List ℕ}
    (hsden : sigTailDenLo K = sden)
    (hb : buildCauchyTableAux K rc_fn (K + 1) = some bTable)
    {r_num r_den : ℕ} {rows : List RowSpec} {eInt pInt qInt : ℤ}
    (hcert : evalIntegralMinorantCached K sden bTable r_num r_den rows = some (eInt, pInt, qInt))
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (hG0 : G 0 = 0)
    (hf : IsNormalizedBlochDeriv (deriv G))
    (ha3_bound : ‖taylorCoeff (deriv G) 3‖ ≤ (33 : ℝ) / 10)
    {u : ℂ} (hu : ‖u‖ = 1) :
    ((eInt : ℝ) + (pInt : ℝ) * dirRealCoeff (deriv G) u 2 +
      (qInt : ℝ) * dirRealCoeff (deriv G) u 3) / (certScale : ℝ) ≤
      ∫ t in (0 : ℝ)..((r_num : ℝ) / (r_den : ℝ)), (deriv G ((t : ℂ) * u)).re := by
  rw [certScale_real_eq_nat]
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  unfold evalIntegralMinorantCached at hcert
  dsimp only at hcert
  simp only [nat_sub_eq, nat_mul_eq, nat_div_eq] at hcert
  split at hcert
  swap
  · simp at hcert
  rename_i hguard
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hguard
  rcases hguard with ⟨⟨⟨⟨⟨hK3, hrn_pos⟩, hr_lt1_nat⟩, hr_lt_sig_nat⟩, _⟩, _⟩
  have hrd_pos : 0 < r_den := lt_trans hrn_pos hr_lt1_nat
  cases hq : evalRowsBiasedCached K sden rows with
  | none => rw [hq] at hcert; simp at hcert
  | some qPair =>
      rw [hq] at hcert
      rcases qPair with ⟨qList, costHi⟩
      simp only at hcert
      let r1Lo := (r_num * certScaleNat) / r_den
      let r1Hi := natDivCeil (r_num * certScaleNat) r_den
      cases hd : buildIntegralDList r_num r_den 0 ((r_num * certScaleNat) / r_den)
          (natDivCeil (r_num * certScaleNat) r_den) qList with
      | none => rw [hd] at hcert; simp at hcert
      | some dPair =>
          rw [hd] at hcert
          rcases dPair with ⟨dList, rK2Hi⟩
          simp only at hcert
          split_ifs at hcert with ht0_pos
          simp only [Nat.blt_eq] at ht0_pos
          injection hcert with htriple
          rcases Prod.mk.inj htriple with ⟨he_eq, hpq⟩
          rcases Prod.mk.inj hpq with ⟨hp_eq, hq_eq⟩
          let r : ℝ := (r_num : ℝ) / (r_den : ℝ)
          let σ : ℝ := (995 : ℝ) / 1000
          have hrdR : (0 : ℝ) < (r_den : ℝ) := Nat.cast_pos.mpr hrd_pos
          have hrnR : (0 : ℝ) < (r_num : ℝ) := Nat.cast_pos.mpr hrn_pos
          have hr0 : 0 < r := div_pos hrnR hrdR
          have hr1 : r < 1 := by
            dsimp [r]; rw [div_lt_one hrdR]; exact_mod_cast hr_lt1_nat
          have hσ0 : 0 < σ := by dsimp [σ]; norm_num
          have hσ1 : σ < 1 := by dsimp [σ]; norm_num
          have hr_lt_σ : r < σ := by
            dsimp [r, σ]; rw [div_lt_div_iff₀ hrdR (by norm_num)]
            have : (1000 : ℝ) * (r_num : ℝ) < 995 * (r_den : ℝ) := by exact_mod_cast hr_lt_sig_nat
            linarith
          have hr1Lo : (r1Lo : ℝ) / (certScaleNat : ℝ) ≤ r ^ 1 := by
            rw [pow_one]; dsimp [r]; rw [div_le_div_iff₀ hS hrdR]
            have hdiv := Nat.div_mul_le_self (r_num * certScaleNat) r_den
            have hdivR : (r1Lo : ℝ) * (r_den : ℝ) ≤ (r_num : ℝ) * (certScaleNat : ℝ) := by
              exact_mod_cast hdiv
            linarith
          have hr1Hi : r ^ 1 ≤ (r1Hi : ℝ) / (certScaleNat : ℝ) := by
            rw [pow_one]; dsimp [r]; rw [div_le_div_iff₀ hrdR hS]
            have hcl := natDivCeil_mul_ge (r_num * certScaleNat) hrd_pos
            have hclR : (r_num : ℝ) * (certScaleNat : ℝ) ≤ (r1Hi : ℝ) * (r_den : ℝ) := by
              exact_mod_cast hcl
            linarith
          rcases evalRowsBiasedCached_sound hsden hq hf hu with ⟨q, hlenQ, hq_cont, hq_sum⟩
          rcases buildIntegralDList_sound hrd_pos qList 0 r1Lo r1Hi q hr1Lo hr1Hi
              (fun m hm => hq_cont m (hlenQ ▸ hm)) hd with ⟨hlenD, hd_cont, hrK2⟩
          simp only [zero_add] at hd_cont hrK2
          rw [hlenQ] at hlenD hrK2
          have hint_sum := hasSum_dirRealCoeff_radial_integral hG hG0 hu hr0 hr1
          have hint_shift := (hasSum_nat_add_iff'
            (f := fun k : ℕ => dirRealCoeff (deriv G) u k * (r ^ (k + 1) / (k + 1 : ℝ)))
            (K + 1)).mpr hint_sum
          let q_rs : ℝ := r / σ
          have hqrs0 : 0 ≤ q_rs := div_nonneg hr0.le hσ0.le
          have hqrs1 : q_rs < 1 := (div_lt_one hσ0).mpr hr_lt_σ
          let C_t0 : ℝ := r ^ (K + 2) / ((K + 2 : ℝ) * σ ^ (K + 1) * (1 - σ ^ 2))
          have hgeom0 := ((hasSum_geometric_of_lt_one hqrs0 hqrs1).mul_left C_t0).neg
          have ht0_term : ∀ m : ℕ,
              -(C_t0 * q_rs ^ m) ≤
                dirRealCoeff (deriv G) u (m + (K + 1)) *
                  (r ^ (m + (K + 1) + 1) / ((m + (K + 1) : ℕ) + 1 : ℝ)) := by
            intro m
            have habs_b := abs_dirRealCoeff_le hf hu (m + (K + 1)) hσ0 hσ1
            have hkp_ge : (K + 2 : ℝ) ≤ ((m + (K + 1) : ℕ) + 1 : ℝ) := by push_cast; linarith
            have hkp_pos : (0 : ℝ) < (K + 2 : ℝ) := by positivity
            have h1mσ2_pos : 0 < 1 - σ ^ 2 := by nlinarith
            have hdiv_nn : 0 ≤ r ^ (m + (K + 1) + 1) / ((m + (K + 1) : ℕ) + 1 : ℝ) :=
              div_nonneg (pow_nonneg hr0.le _) (by linarith)
            have habs_prod :
                |dirRealCoeff (deriv G) u (m + (K + 1)) *
                  (r ^ (m + (K + 1) + 1) / ((m + (K + 1) : ℕ) + 1 : ℝ))| ≤ C_t0 * q_rs ^ m := by
              rw [abs_mul, abs_of_nonneg hdiv_nn]
              have hr_div_le : r ^ (m + (K + 1) + 1) / ((m + (K + 1) : ℕ) + 1 : ℝ) ≤
                  r ^ (m + (K + 1) + 1) / (K + 2 : ℝ) :=
                div_le_div_of_nonneg_left (pow_nonneg hr0.le _) hkp_pos hkp_ge
              calc |dirRealCoeff (deriv G) u (m + (K + 1))| *
                      (r ^ (m + (K + 1) + 1) / ((m + (K + 1) : ℕ) + 1 : ℝ))
                  ≤ (1 / (σ ^ (m + (K + 1)) * (1 - σ ^ 2))) *
                      (r ^ (m + (K + 1) + 1) / (K + 2 : ℝ)) :=
                    mul_le_mul habs_b hr_div_le hdiv_nn
                      (div_nonneg zero_le_one (mul_nonneg (pow_nonneg hσ0.le _) h1mσ2_pos.le))
                _ = C_t0 * q_rs ^ m := by
                    dsimp [C_t0, q_rs]
                    have hσm_ne : σ ^ m ≠ 0 := pow_ne_zero m hσ0.ne'
                    have hσK1_ne : σ ^ (K + 1) ≠ 0 := pow_ne_zero (K + 1) hσ0.ne'
                    have hpow_r : r ^ (m + (K + 1) + 1) = r ^ m * r ^ (K + 2) := by ring
                    rw [hpow_r, pow_add σ m (K + 1), div_pow r σ m]
                    field_simp [hσm_ne, hσK1_ne, h1mσ2_pos.ne', hkp_pos.ne']
            exact (abs_le.mp habs_prod).1
          have ht0_sum_ge := hasSum_le ht0_term hgeom0 hint_shift
          let t0Den : ℕ := sden * (995 * r_den - 1000 * r_num) * (K + 2)
          let t0Hi : ℕ := natDivCeil (995 * r_den * rK2Hi * certScaleNat) t0Den
          have hT0_le : C_t0 * (1 - q_rs)⁻¹ ≤ (t0Hi : ℝ) / (certScaleNat : ℝ) := by
            have h1mqrs_eq : 1 - q_rs =
                ((995 * r_den - 1000 * r_num : ℕ) : ℝ) / (995 * (r_den : ℝ)) := by
              rw [Nat.cast_sub hr_lt_sig_nat.le, Nat.cast_mul, Nat.cast_mul]
              dsimp [q_rs, r, σ]; field_simp [hrdR.ne']
            have hden_posR : (0 : ℝ) < (t0Den : ℝ) / (995 * (r_den : ℝ) * (certScaleNat : ℝ)) := by
              have : (0 : ℝ) < (t0Den : ℝ) := Nat.cast_pos.mpr ht0_pos
              positivity
            have hsden_le : (sden : ℝ) / (certScaleNat : ℝ) ≤ σ ^ (K + 1) * (1 - σ ^ 2) := by
              rw [← hsden]; exact sigTailDenLo_le K
            have hden_le : (t0Den : ℝ) / (995 * (r_den : ℝ) * (certScaleNat : ℝ)) ≤
                ((K + 2 : ℝ) * σ ^ (K + 1) * (1 - σ ^ 2)) * (1 - q_rs) := by
              rw [h1mqrs_eq]
              have heq1 : (t0Den : ℝ) / (995 * (r_den : ℝ) * (certScaleNat : ℝ)) =
                  (K + 2 : ℝ) * ((sden : ℝ) / (certScaleNat : ℝ)) *
                    (((995 * r_den - 1000 * r_num : ℕ) : ℝ) / (995 * (r_den : ℝ))) := by
                dsimp [t0Den]; push_cast; ring
              rw [heq1]
              have hmul1 : (K + 2 : ℝ) * ((sden : ℝ) / (certScaleNat : ℝ)) ≤
                  (K + 2 : ℝ) * (σ ^ (K + 1) * (1 - σ ^ 2)) :=
                mul_le_mul_of_nonneg_left hsden_le (by positivity)
              have hmul2 := mul_le_mul_of_nonneg_right hmul1
                (show 0 ≤ ((995 * r_den - 1000 * r_num : ℕ) : ℝ) / (995 * (r_den : ℝ)) by positivity)
              linarith
            calc C_t0 * (1 - q_rs)⁻¹
                = (r ^ (K + 2)) / (((K + 2 : ℝ) * σ ^ (K + 1) * (1 - σ ^ 2)) * (1 - q_rs)) := by
                    dsimp [C_t0]; rw [← div_eq_mul_inv, div_div]
              _ ≤ ((rK2Hi : ℝ) / (certScaleNat : ℝ)) /
                    ((t0Den : ℝ) / (995 * (r_den : ℝ) * (certScaleNat : ℝ))) :=
                  div_le_div₀ ((pow_nonneg hr0.le _).trans hrK2) hrK2 hden_posR hden_le
              _ = (995 * (r_den : ℝ) * (rK2Hi : ℝ)) / (t0Den : ℝ) := by
                  have htdR : (t0Den : ℝ) ≠ 0 := (Nat.cast_pos.mpr ht0_pos).ne'
                  field_simp [hS.ne', htdR]
              _ ≤ (t0Hi : ℝ) / (certScaleNat : ℝ) := by
                  have htdR : (0 : ℝ) < (t0Den : ℝ) := Nat.cast_pos.mpr ht0_pos
                  rw [div_le_div_iff₀ htdR hS]
                  have hcl := natDivCeil_mul_ge (995 * r_den * rK2Hi * certScaleNat) ht0_pos
                  have hclR : ((995 * r_den * rK2Hi * certScaleNat : ℕ) : ℝ) ≤
                      (t0Hi : ℝ) * (t0Den : ℝ) := by exact_mod_cast hcl
                  push_cast at hclR; linarith
          have hpen := tailPenalty_lower_bound hb hlenD (fun k hk => hd_cont k (hlenQ.symm ▸ hk))
            hf hu
          have hcomb_fin :
              ∑ k ∈ Finset.range (K + 1),
                dirRealCoeff (deriv G) u k * ((r ^ (k + 1) / (k + 1 : ℝ)) + q k) -
              (costHi : ℝ) / (certScaleNat : ℝ) - (t0Hi : ℝ) / (certScaleNat : ℝ) ≤
              ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re := by
            have hadd : ∑ k ∈ Finset.range (K + 1),
                dirRealCoeff (deriv G) u k * ((r ^ (k + 1) / (k + 1 : ℝ)) + q k) =
                (∑ k ∈ Finset.range (K + 1),
                  dirRealCoeff (deriv G) u k * (r ^ (k + 1) / (k + 1 : ℝ))) +
                (∑ k ∈ Finset.range (K + 1), dirRealCoeff (deriv G) u k * q k) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hadd]; linarith
          rw [split_range_four hK3, hf.dirRealCoeff_zero u, hf.dirRealCoeff_one u,
            one_mul, zero_mul, add_zero] at hcomb_fin
          have hd0 : ((biasToInt (dList.getD 0 (biasNat, biasNat)).1 : ℤ) : ℝ) /
              (certScaleNat : ℝ) ≤ r ^ (0 + 1) / ((0 : ℕ) + 1 : ℝ) + q 0 := by
            rw [biasToInt_cast]; exact (hd_cont 0 (by omega)).2.1
          set d2 := dList.getD 2 (biasNat, biasNat)
          set d3 := dList.getD 3 (biasNat, biasNat)
          have hd2_c := hd_cont 2 (by omega)
          have hd3_c := hd_cont 3 (by omega)
          let d2Lo : ℤ := biasToInt d2.1
          let d2Hi : ℤ := biasToInt d2.2
          let d3Lo : ℤ := biasToInt d3.1
          let d3Hi : ℤ := biasToInt d3.2
          have hd2_real : (d2Lo : ℝ) / (certScaleNat : ℝ) ≤ r ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) + q 2 ∧
              r ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) + q 2 ≤ (d2Hi : ℝ) / (certScaleNat : ℝ) := by
            dsimp [d2Lo, d2Hi]; rw [biasToInt_cast, biasToInt_cast]; exact ⟨hd2_c.2.1, hd2_c.2.2⟩
          have hd3_real : (d3Lo : ℝ) / (certScaleNat : ℝ) ≤ r ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ) + q 3 ∧
              r ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ) + q 3 ≤ (d3Hi : ℝ) / (certScaleNat : ℝ) := by
            dsimp [d3Lo, d3Hi]; rw [biasToInt_cast, biasToInt_cast]; exact ⟨hd3_c.2.1, hd3_c.2.2⟩
          let pMid : ℤ := divFloor (Int.add d2Lo d2Hi) 2
          let qMid : ℤ := divFloor (Int.add d3Lo d3Hi) 2
          let dp : ℤ := imax (Int.sub pMid d2Lo) (Int.sub d2Hi pMid)
          let dq : ℤ := imax (Int.sub qMid d3Lo) (Int.sub d3Hi qMid)
          have hdp_eq : dp = max (pMid - d2Lo) (d2Hi - pMid) := by
            dsimp [dp]; rw [imax_eq_max]
          have hdq_eq : dq = max (qMid - d3Lo) (d3Hi - qMid) := by
            dsimp [dq]; rw [imax_eq_max]
          have hb2_abs : |dirRealCoeff (deriv G) u 2| ≤ 1 := by
            unfold dirRealCoeff
            calc |(taylorCoeff (deriv G) 2 * u ^ 2).re|
                ≤ ‖taylorCoeff (deriv G) 2 * u ^ 2‖ := Complex.abs_re_le_norm _
              _ = ‖taylorCoeff (deriv G) 2‖ := by rw [norm_mul, norm_pow, hu, one_pow, mul_one]
              _ ≤ 1 := norm_taylorCoeff_two_le_one hf
          have hb3_abs : |dirRealCoeff (deriv G) u 3| ≤ (33 : ℝ) / 10 := by
            unfold dirRealCoeff
            calc |(taylorCoeff (deriv G) 3 * u ^ 3).re|
                ≤ ‖taylorCoeff (deriv G) 3 * u ^ 3‖ := Complex.abs_re_le_norm _
              _ = ‖taylorCoeff (deriv G) 3‖ := by rw [norm_mul, norm_pow, hu, one_pow, mul_one]
              _ ≤ (33 : ℝ) / 10 := ha3_bound
          have hp_diff :
              |(r ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) + q 2) - (pMid : ℝ) / (certScaleNat : ℝ)| ≤
                (dp : ℝ) / (certScaleNat : ℝ) := by
            rw [abs_le]
            have h1 : (pMid - d2Lo : ℝ) ≤ (dp : ℝ) := by rw [hdp_eq]; exact_mod_cast le_max_left _ _
            have h2 : (d2Hi - pMid : ℝ) ≤ (dp : ℝ) := by rw [hdp_eq]; exact_mod_cast le_max_right _ _
            constructor
            · have : -((dp : ℝ) / (certScaleNat : ℝ)) ≤ (d2Lo - pMid : ℝ) / (certScaleNat : ℝ) := by
                rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hS.le
              linarith [hd2_real.1, sub_div (d2Lo : ℝ) (pMid : ℝ) (certScaleNat : ℝ)]
            · have : (d2Hi - pMid : ℝ) / (certScaleNat : ℝ) ≤ (dp : ℝ) / (certScaleNat : ℝ) :=
                div_le_div_of_nonneg_right h2 hS.le
              linarith [hd2_real.2, sub_div (d2Hi : ℝ) (pMid : ℝ) (certScaleNat : ℝ)]
          have hq_diff :
              |(r ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ) + q 3) - (qMid : ℝ) / (certScaleNat : ℝ)| ≤
                (dq : ℝ) / (certScaleNat : ℝ) := by
            rw [abs_le]
            have h1 : (qMid - d3Lo : ℝ) ≤ (dq : ℝ) := by rw [hdq_eq]; exact_mod_cast le_max_left _ _
            have h2 : (d3Hi - qMid : ℝ) ≤ (dq : ℝ) := by rw [hdq_eq]; exact_mod_cast le_max_right _ _
            constructor
            · have : -((dq : ℝ) / (certScaleNat : ℝ)) ≤ (d3Lo - qMid : ℝ) / (certScaleNat : ℝ) := by
                rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hS.le
              linarith [hd3_real.1, sub_div (d3Lo : ℝ) (qMid : ℝ) (certScaleNat : ℝ)]
            · have : (d3Hi - qMid : ℝ) / (certScaleNat : ℝ) ≤ (dq : ℝ) / (certScaleNat : ℝ) :=
                div_le_div_of_nonneg_right h2 hS.le
              linarith [hd3_real.2, sub_div (d3Hi : ℝ) (qMid : ℝ) (certScaleNat : ℝ)]
          have hp_err :
              -((dp : ℝ) / (certScaleNat : ℝ)) ≤
                dirRealCoeff (deriv G) u 2 *
                  ((r ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) + q 2) - (pMid : ℝ) / (certScaleNat : ℝ)) := by
            have hprod : |dirRealCoeff (deriv G) u 2 *
                ((r ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) + q 2) - (pMid : ℝ) / (certScaleNat : ℝ))| ≤
                (dp : ℝ) / (certScaleNat : ℝ) := by
              rw [abs_mul]
              calc |dirRealCoeff (deriv G) u 2| *
                      |(r ^ (2 + 1) / ((2 : ℕ) + 1 : ℝ) + q 2) - (pMid : ℝ) / (certScaleNat : ℝ)|
                  ≤ 1 * ((dp : ℝ) / (certScaleNat : ℝ)) :=
                    mul_le_mul hb2_abs hp_diff (abs_nonneg _) zero_le_one
                _ = (dp : ℝ) / (certScaleNat : ℝ) := one_mul _
            exact (abs_le.mp hprod).1
          have hq_err :
              -((divCeil (fastMulInt 33 dq) 10 : ℝ) / (certScaleNat : ℝ)) ≤
                dirRealCoeff (deriv G) u 3 *
                  ((r ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ) + q 3) - (qMid : ℝ) / (certScaleNat : ℝ)) := by
            have hcl : ((33 : ℝ) / 10) * ((dq : ℝ) / (certScaleNat : ℝ)) ≤
                (divCeil (fastMulInt 33 dq) 10 : ℝ) / (certScaleNat : ℝ) := by
              rw [fastMulInt_eq]
              have hc10 := le_divCeil_mul (33 * dq) (by norm_num : (0 : ℤ) < 10)
              have hc10R : (33 : ℝ) * (dq : ℝ) ≤ (divCeil (33 * dq) 10 : ℝ) * 10 := by
                exact_mod_cast hc10
              have : (33 : ℝ) / 10 * (dq : ℝ) ≤ (divCeil (33 * dq) 10 : ℝ) := by linarith
              calc ((33 : ℝ) / 10) * ((dq : ℝ) / (certScaleNat : ℝ))
                  = ((33 : ℝ) / 10 * (dq : ℝ)) / (certScaleNat : ℝ) := by ring
                _ ≤ (divCeil (33 * dq) 10 : ℝ) / (certScaleNat : ℝ) :=
                    div_le_div_of_nonneg_right this hS.le
            have hprod : |dirRealCoeff (deriv G) u 3 *
                ((r ^ (3 + 1) / ((3 : ℕ) + 1 : ℝ) + q 3) - (qMid : ℝ) / (certScaleNat : ℝ))| ≤
                (divCeil (fastMulInt 33 dq) 10 : ℝ) / (certScaleNat : ℝ) := by
              rw [abs_mul]
              exact (mul_le_mul hb3_abs hq_diff (abs_nonneg _) (by positivity)).trans hcl
            exact (abs_le.mp hprod).1
          set pen : ℕ := tailPenaltyBiasedAux 0 bTable dList 0
          have he_cast : (eInt : ℝ) = ((biasToInt (dList.getD 0 (biasNat, biasNat)).1 : ℤ) : ℝ) -
              (costHi : ℝ) - (pen : ℝ) - (t0Hi : ℝ) - (dp : ℝ) -
              (divCeil (fastMulInt 33 dq) 10 : ℝ) := by
            have h : eInt = biasToInt (dList.getD 0 (biasNat, biasNat)).1 - (costHi : ℤ) -
                (pen : ℤ) - (t0Hi : ℤ) - dp - divCeil (fastMulInt 33 dq) 10 := he_eq.symm
            rw [h]; push_cast; rfl
          have hp_cast : (pInt : ℝ) = (pMid : ℝ) := by rw [← hp_eq]
          have hq_cast : (qInt : ℝ) = (qMid : ℝ) := by rw [← hq_eq]
          change ((eInt : ℝ) + (pInt : ℝ) * dirRealCoeff (deriv G) u 2 +
            (qInt : ℝ) * dirRealCoeff (deriv G) u 3) / (certScaleNat : ℝ) ≤
            ∫ t in (0 : ℝ)..r, (deriv G ((t : ℂ) * u)).re
          rw [he_cast, hp_cast, hq_cast]
          have hgoal_split :
              ((((biasToInt (dList.getD 0 (biasNat, biasNat)).1 : ℤ) : ℝ) -
                (costHi : ℝ) - (pen : ℝ) - (t0Hi : ℝ) - (dp : ℝ) -
                (divCeil (fastMulInt 33 dq) 10 : ℝ)) +
                (pMid : ℝ) * dirRealCoeff (deriv G) u 2 +
                (qMid : ℝ) * dirRealCoeff (deriv G) u 3) / (certScaleNat : ℝ) =
              ((biasToInt (dList.getD 0 (biasNat, biasNat)).1 : ℤ) : ℝ) / (certScaleNat : ℝ) -
                (costHi : ℝ) / (certScaleNat : ℝ) -
                (pen : ℝ) / (certScaleNat : ℝ) -
                (t0Hi : ℝ) / (certScaleNat : ℝ) -
                (dp : ℝ) / (certScaleNat : ℝ) -
                (divCeil (fastMulInt 33 dq) 10 : ℝ) / (certScaleNat : ℝ) +
                dirRealCoeff (deriv G) u 2 * ((pMid : ℝ) / (certScaleNat : ℝ)) +
                dirRealCoeff (deriv G) u 3 * ((qMid : ℝ) / (certScaleNat : ℝ)) := by ring
          rw [hgoal_split]
          linarith

lemma checkMinorantListCached_append {K sden r_num r_den : ℕ} {bTable : List ℕ} :
    ∀ {r₁ r₂ : List (List RowSpec)} {v₁ v₂ : List (ℤ × ℤ × ℤ)},
      checkMinorantListCached K sden bTable r_num r_den r₁ v₁ = true →
      checkMinorantListCached K sden bTable r_num r_den r₂ v₂ = true →
      checkMinorantListCached K sden bTable r_num r_den (r₁ ++ r₂) (v₁ ++ v₂) = true
  | [], _, [], _, _, h₂ => h₂
  | [], _, _ :: _, _, h₁, _ => by simp [checkMinorantListCached] at h₁
  | _ :: _, _, [], _, h₁, _ => by simp [checkMinorantListCached] at h₁
  | rs :: rss, r₂, v :: vs, v₂, h₁, h₂ => by
      simp only [List.cons_append, checkMinorantListCached, Bool.and_eq_true] at h₁ ⊢
      exact ⟨h₁.1, checkMinorantListCached_append h₁.2 h₂⟩

/-! ## Explicit Near-Branch Analytic Center and `checkAnalyticMinorant` -/

theorem shifted_affine_ge_of_explicit_center
    {f : ℂ → ℂ} {r₂ u₃ v₃ e₀ p q : ℝ}
    (ha2 : taylorCoeff f 2 = -(r₂ : ℂ))
    (ha3 : taylorCoeff f 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I)
    {u : ℂ} (hu : u ∈ sphere (0 : ℂ) 1) :
    let c : ℂ := ((q * u₃ : ℝ) : ℂ) + ((-3 * q * v₃ : ℝ) : ℂ) * Complex.I
    min (e₀ - p * r₂) (e₀ + p * r₂ - 4 * |q| * Real.sqrt (u₃ ^ 2 + v₃ ^ 2)) ≤
      e₀ + p * dirRealCoeff f u 2 + q * dirRealCoeff f u 3 - (c * star u).re := by
  intro c
  rw [mem_sphere_zero_iff_norm] at hu
  set x : ℝ := u.re
  set y : ℝ := u.im
  have hxy : x ^ 2 + y ^ 2 = 1 := by
    have h := complex_norm_sq_eq u
    rw [hu] at h; dsimp [x, y]; linarith
  have hb2 : dirRealCoeff f u 2 = -r₂ + 2 * r₂ * y ^ 2 := by
    unfold dirRealCoeff; rw [ha2, sq]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    dsimp only [x, y] at hxy ⊢
    have hid2 : -r₂ * (u.re * u.re - u.im * u.im) - (-r₂ + 2 * r₂ * u.im ^ 2) =
        -r₂ * (u.re ^ 2 + u.im ^ 2 - 1) := by ring
    rw [hxy, sub_self, mul_zero] at hid2; linarith
  have hb3 : dirRealCoeff f u 3 = (u₃ * x - 3 * v₃ * y) + 4 * y ^ 2 * (-u₃ * x + v₃ * y) := by
    unfold dirRealCoeff; rw [ha3]
    have hu3 : u ^ 3 = u * (u * u) := by ring
    rw [hu3]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    dsimp only [x, y] at hxy ⊢
    have hid3 :
        u₃ * (u.re * (u.re * u.re - u.im * u.im) - u.im * (u.re * u.im + u.im * u.re)) -
          v₃ * (u.re * (u.re * u.im + u.im * u.re) + u.im * (u.re * u.re - u.im * u.im)) -
          ((u₃ * u.re - 3 * v₃ * u.im) + 4 * u.im ^ 2 * (-u₃ * u.re + v₃ * u.im)) =
        (u₃ * u.re - 3 * v₃ * u.im) * (u.re ^ 2 + u.im ^ 2 - 1) := by ring
    rw [hxy, sub_self, mul_zero] at hid3; linarith
  have hc_re : (c * star u).re = q * (u₃ * x - 3 * v₃ * y) := by
    dsimp [c]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.conj_re,
      Complex.conj_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    dsimp [x, y]; ring
  rw [hb2, hb3, hc_re]
  have hid : e₀ + p * (-r₂ + 2 * r₂ * y ^ 2) +
      q * ((u₃ * x - 3 * v₃ * y) + 4 * y ^ 2 * (-u₃ * x + v₃ * y)) -
      q * (u₃ * x - 3 * v₃ * y) =
      (e₀ - p * r₂) + y ^ 2 * (2 * p * r₂ + 4 * q * (-u₃ * x + v₃ * y)) := by ring
  rw [hid]
  have hcs : (-u₃ * x + v₃ * y) ^ 2 ≤ (Real.sqrt (u₃ ^ 2 + v₃ ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt (by positivity)]
    have : (u₃ ^ 2 + v₃ ^ 2) * (x ^ 2 + y ^ 2) - (-u₃ * x + v₃ * y) ^ 2 =
        (u₃ * y + v₃ * x) ^ 2 := by ring
    nlinarith [sq_nonneg (u₃ * y + v₃ * x)]
  have habs_lin : |-u₃ * x + v₃ * y| ≤ Real.sqrt (u₃ ^ 2 + v₃ ^ 2) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs]; exact hcs
  have hq_lin : -(|q| * Real.sqrt (u₃ ^ 2 + v₃ ^ 2)) ≤ q * (-u₃ * x + v₃ * y) := by
    have : |q * (-u₃ * x + v₃ * y)| ≤ |q| * Real.sqrt (u₃ ^ 2 + v₃ ^ 2) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left habs_lin (abs_nonneg q)
    exact (abs_le.mp this).1
  have hy2_0 : 0 ≤ y ^ 2 := sq_nonneg y
  have hy2_1 : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  set S_lin : ℝ := 2 * p * r₂ + 4 * q * (-u₃ * x + v₃ * y)
  rcases le_total 0 S_lin with hS0 | hS0
  · have : min (e₀ - p * r₂) (e₀ + p * r₂ - 4 * |q| * Real.sqrt (u₃ ^ 2 + v₃ ^ 2)) ≤ e₀ - p * r₂ :=
      min_le_left _ _
    nlinarith
  · have : min (e₀ - p * r₂) (e₀ + p * r₂ - 4 * |q| * Real.sqrt (u₃ ^ 2 + v₃ ^ 2)) ≤
        e₀ + p * r₂ - 4 * |q| * Real.sqrt (u₃ ^ 2 + v₃ ^ 2) :=
      min_le_right _ _
    nlinarith

/-- **End-to-end Analytic Strip Theorem**: combines one `evalIntegralMinorantCached` certificate,
`checkAnalyticMinorant`, and radial positivity on `ball 0 (r_num / r_den)` to certify an open
schlicht disk of radius `rho_num / rho_den` inside `G '' ball 0 1` with zero 3D boxes. -/
theorem schlicht_disk_of_analytic_strip_cert
    {K sden : ℕ} {rc_fn : ℕ → ℕ} {bTable : List ℕ}
    (hsden : sigTailDenLo K = sden)
    (hb : buildCauchyTableAux K rc_fn (K + 1) = some bTable)
    {r_num r_den : ℕ}
    (hr_pos : 0 < (r_num : ℝ) / (r_den : ℝ))
    (hr_lt1 : (r_num : ℝ) / (r_den : ℝ) < 1)
    {rows : List RowSpec} {v : ℤ × ℤ × ℤ}
    (hmin : evalIntegralMinorantCached K sden bTable r_num r_den rows = some v)
    {b3_num b3_den rho_num rho_den : ℕ}
    (han : checkAnalyticMinorant v b3_num b3_den rho_num rho_den = true)
    {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G (ball 0 1)) (hG0 : G 0 = 0)
    (hf : IsNormalizedBlochDeriv (deriv G))
    (ha3_all : ‖taylorCoeff (deriv G) 3‖ ≤ (33 : ℝ) / 10)
    (hre_pos : ∀ z ∈ ball (0 : ℂ) ((r_num : ℝ) / (r_den : ℝ)), 0 < (deriv G z).re)
    {r₂ u₃ v₃ : ℝ}
    (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1)
    (hb3_strip : Real.sqrt (u₃ ^ 2 + v₃ ^ 2) ≤ (b3_num : ℝ) / (b3_den : ℝ))
    (ha2 : taylorCoeff (deriv G) 2 = -(r₂ : ℂ))
    (ha3 : taylorCoeff (deriv G) 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I) :
    ∃ S, IsOpen S ∧ S ⊆ ball 0 1 ∧
      ∃ x, G '' S = ball x ((rho_num : ℝ) / (rho_den : ℝ)) ∧ InjOn G S := by
  rcases v with ⟨eI, pI, qI⟩
  have hS : (0 : ℝ) < (certScale : ℝ) := certScale_real_pos
  unfold checkAnalyticMinorant at han
  dsimp only at han
  simp only [Bool.and_eq_true, Nat.blt_eq, intBle_eq_true_iff, intBlt_eq_true_iff,
    fastMulInt_eq] at han
  rcases han with ⟨⟨⟨⟨⟨⟨hb3d_pos, hrhn_pos⟩, hrhd_pos⟩, hpI_nn⟩, hbound1⟩, hbound2⟩, hcenter_lt⟩
  have hb3dR : (0 : ℝ) < (b3_den : ℝ) := Nat.cast_pos.mpr hb3d_pos
  have hrhdR : (0 : ℝ) < (rho_den : ℝ) := Nat.cast_pos.mpr hrhd_pos
  have hρ_pos : (0 : ℝ) < (rho_num : ℝ) / (rho_den : ℝ) :=
    div_pos (Nat.cast_pos.mpr hrhn_pos) hrhdR
  let e₀ : ℝ := (eI : ℝ) / (certScale : ℝ)
  let p : ℝ := (pI : ℝ) / (certScale : ℝ)
  let q : ℝ := (qI : ℝ) / (certScale : ℝ)
  have hp_nn : 0 ≤ p := div_nonneg (by exact_mod_cast hpI_nn) hS.le
  have hq_abs : |q| = (intAbsNat qI : ℝ) / (certScale : ℝ) := by
    dsimp [q]
    rw [abs_div, abs_of_pos hS]
    congr 1
    have := intAbsNat_eq qI
    exact_mod_cast this.symm
  let c : ℂ := ((q * u₃ : ℝ) : ℂ) + ((-3 * q * v₃ : ℝ) : ℂ) * Complex.I
  let B3 : ℝ := (b3_num : ℝ) / (b3_den : ℝ)
  let r_min : ℝ := e₀ - p - |q| * B3
  have hc_norm_lt : ‖c‖ < r_min := by
    have hc_sq : ‖c‖ ^ 2 ≤ (3 * |q| * B3) ^ 2 := by
      rw [complex_norm_sq_eq]
      have hcre : c.re = q * u₃ := by simp [c]
      have hcim : c.im = -3 * q * v₃ := by simp [c]
      rw [hcre, hcim]
      have h1 : (q * u₃) ^ 2 + (-3 * q * v₃) ^ 2 ≤ 9 * q ^ 2 * (u₃ ^ 2 + v₃ ^ 2) := by
        nlinarith [sq_nonneg (q * u₃)]
      have h2 : u₃ ^ 2 + v₃ ^ 2 ≤ B3 ^ 2 := by
        have hsqrt_nn : 0 ≤ Real.sqrt (u₃ ^ 2 + v₃ ^ 2) := Real.sqrt_nonneg _
        have := mul_self_le_mul_self hsqrt_nn hb3_strip
        rwa [Real.mul_self_sqrt (by positivity), ← sq] at this
      have h3 : q ^ 2 = |q| ^ 2 := (sq_abs q).symm
      nlinarith [sq_nonneg q]
    have h3q_nn : 0 ≤ 3 * |q| * B3 := by
      have : 0 ≤ B3 := (Real.sqrt_nonneg _).trans hb3_strip
      positivity
    have hc_le : ‖c‖ ≤ 3 * |q| * B3 := by
      rw [← sq_le_sq₀ (norm_nonneg c) h3q_nn]; exact hc_sq
    have hlt_strict : 4 * |q| * B3 < e₀ - p := by
      dsimp [B3, e₀, p]
      rw [hq_abs]
      have hR : 4 * (intAbsNat qI : ℝ) * (b3_num : ℝ) < ((eI : ℝ) - (pI : ℝ)) * (b3_den : ℝ) := by
        exact_mod_cast hcenter_lt
      have hlhs : 4 * ((intAbsNat qI : ℝ) / (certScale : ℝ)) * ((b3_num : ℝ) / (b3_den : ℝ)) =
          (4 * (intAbsNat qI : ℝ) * (b3_num : ℝ)) / ((certScale : ℝ) * (b3_den : ℝ)) := by ring
      have hrhs : (eI : ℝ) / (certScale : ℝ) - (pI : ℝ) / (certScale : ℝ) =
          (((eI : ℝ) - (pI : ℝ)) * (b3_den : ℝ)) / ((certScale : ℝ) * (b3_den : ℝ)) := by
        field_simp [hb3dR.ne', hS.ne']
      rw [hlhs, hrhs]
      exact div_lt_div_of_pos_right hR (mul_pos hS hb3dR)
    dsimp [r_min]; linarith
  have ha3_norm_eq : ‖taylorCoeff (deriv G) 3‖ = Real.sqrt (u₃ ^ 2 + v₃ ^ 2) := by
    have hsq : ‖taylorCoeff (deriv G) 3‖ ^ 2 = u₃ ^ 2 + v₃ ^ 2 := by
      rw [complex_norm_sq_eq, ha3]; simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  have hrmin_le : ∀ u ∈ sphere (0 : ℂ) 1,
      r_min ≤ ∫ t in (0 : ℝ)..((r_num : ℝ) / (r_den : ℝ)), (deriv G ((t : ℂ) * u)).re := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hrad := radial_integral_ge_affine_of_cert hsden hb hmin hG hG0 hf ha3_all hu1
    refine le_trans ?_ hrad
    have hb2_ge : -1 ≤ dirRealCoeff (deriv G) u 2 := by
      have : |dirRealCoeff (deriv G) u 2| ≤ 1 := by
        unfold dirRealCoeff
        calc |(taylorCoeff (deriv G) 2 * u ^ 2).re| ≤ ‖taylorCoeff (deriv G) 2 * u ^ 2‖ :=
              Complex.abs_re_le_norm _
          _ = ‖taylorCoeff (deriv G) 2‖ := by rw [norm_mul, norm_pow, hu1, one_pow, mul_one]
          _ ≤ 1 := norm_taylorCoeff_two_le_one hf
      exact (abs_le.mp this).1
    have hb3_abs : |dirRealCoeff (deriv G) u 3| ≤ B3 := by
      unfold dirRealCoeff
      calc |(taylorCoeff (deriv G) 3 * u ^ 3).re| ≤ ‖taylorCoeff (deriv G) 3 * u ^ 3‖ :=
            Complex.abs_re_le_norm _
        _ = ‖taylorCoeff (deriv G) 3‖ := by rw [norm_mul, norm_pow, hu1, one_pow, mul_one]
        _ ≤ B3 := by rw [ha3_norm_eq]; exact hb3_strip
    have hq_ge : -(|q| * B3) ≤ q * dirRealCoeff (deriv G) u 3 := by
      have : |q * dirRealCoeff (deriv G) u 3| ≤ |q| * B3 := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hb3_abs (abs_nonneg q)
      exact (abs_le.mp this).1
    have hsplit : ((eI : ℝ) + (pI : ℝ) * dirRealCoeff (deriv G) u 2 +
        (qI : ℝ) * dirRealCoeff (deriv G) u 3) / (certScale : ℝ) =
        e₀ + p * dirRealCoeff (deriv G) u 2 + q * dirRealCoeff (deriv G) u 3 := by
      dsimp [e₀, p, q]; ring
    rw [hsplit]; dsimp [r_min]
    nlinarith
  have hshift_le : ∀ u ∈ sphere (0 : ℂ) 1,
      (rho_num : ℝ) / (rho_den : ℝ) ≤
        (∫ t in (0 : ℝ)..((r_num : ℝ) / (r_den : ℝ)), (deriv G ((t : ℂ) * u)).re) -
          (c * star u).re := by
    intro u hu
    have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
    have hrad := radial_integral_ge_affine_of_cert hsden hb hmin hG hG0 hf ha3_all hu1
    have hsh := shifted_affine_ge_of_explicit_center (e₀ := e₀) (p := p) (q := q) ha2 ha3 hu
    have hsplit : ((eI : ℝ) + (pI : ℝ) * dirRealCoeff (deriv G) u 2 +
        (qI : ℝ) * dirRealCoeff (deriv G) u 3) / (certScale : ℝ) =
        e₀ + p * dirRealCoeff (deriv G) u 2 + q * dirRealCoeff (deriv G) u 3 := by
      dsimp [e₀, p, q]; ring
    rw [hsplit] at hrad
    have hmin1 : (rho_num : ℝ) / (rho_den : ℝ) ≤ e₀ - p * r₂ := by
      have h1 : (rho_num : ℝ) / (rho_den : ℝ) ≤ e₀ - p := by
        dsimp [e₀, p]
        have hR : (rho_num : ℝ) * (certScale : ℝ) ≤ ((eI : ℝ) - (pI : ℝ)) * (rho_den : ℝ) := by
          exact_mod_cast hbound1
        have : (eI : ℝ) / (certScale : ℝ) - (pI : ℝ) / (certScale : ℝ) =
            ((eI : ℝ) - (pI : ℝ)) / (certScale : ℝ) := by ring
        rw [this, div_le_div_iff₀ hrhdR hS]; linarith
      nlinarith
    have hmin2 : (rho_num : ℝ) / (rho_den : ℝ) ≤
        e₀ + p * r₂ - 4 * |q| * Real.sqrt (u₃ ^ 2 + v₃ ^ 2) := by
      have h2 : (rho_num : ℝ) / (rho_den : ℝ) ≤ e₀ - 4 * |q| * B3 := by
        dsimp [e₀, B3]; rw [hq_abs]
        have hR : (rho_num : ℝ) * (b3_den : ℝ) * (certScale : ℝ) ≤
            ((eI : ℝ) * (b3_den : ℝ) - 4 * (intAbsNat qI : ℝ) * (b3_num : ℝ)) * (rho_den : ℝ) := by
          exact_mod_cast hbound2
        have hrhs_eq : (eI : ℝ) / (certScale : ℝ) -
            4 * ((intAbsNat qI : ℝ) / (certScale : ℝ)) * ((b3_num : ℝ) / (b3_den : ℝ)) =
            ((eI : ℝ) * (b3_den : ℝ) - 4 * (intAbsNat qI : ℝ) * (b3_num : ℝ)) /
              ((certScale : ℝ) * (b3_den : ℝ)) := by
          field_simp [hS.ne', hb3dR.ne']
        rw [hrhs_eq, div_le_div_iff₀ hrhdR (mul_pos hS hb3dR)]; nlinarith
      have hq4 : 4 * |q| * Real.sqrt (u₃ ^ 2 + v₃ ^ 2) ≤ 4 * |q| * B3 :=
        mul_le_mul_of_nonneg_left hb3_strip (by positivity)
      nlinarith
    have hmin_both : (rho_num : ℝ) / (rho_den : ℝ) ≤
        min (e₀ - p * r₂) (e₀ + p * r₂ - 4 * |q| * Real.sqrt (u₃ ^ 2 + v₃ ^ 2)) :=
      le_min hmin1 hmin2
    dsimp only at hsh
    linarith
  rcases schlicht_disk_of_pos_re_deriv hG hG0 hf.map_zero hr_pos hr_lt1 hρ_pos hc_norm_lt
      hre_pos hrmin_le hshift_le with ⟨S, hSo, hSr, hGS, hGi⟩
  exact ⟨S, hSo, hSr, c, hGS, hGi⟩

/-! ## Subdisk Lipschitz Bounds and Radial Slice Positivity Certificates -/

theorem norm_deriv_le_on_subdisk {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {z : ℂ} (hz : ‖z‖ ≤ (3 : ℝ) / 5) :
    ‖deriv f z‖ ≤ (125 : ℝ) / 9 := by
  let R : ℝ := (1 : ℝ) / 5
  have hR0 : 0 < R := by dsimp [R]; norm_num
  have hcb_le : ∀ w ∈ closedBall z R, ‖w‖ ≤ (4 : ℝ) / 5 := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm] at hw
    have htri := norm_add_le (w - z) z
    simp only [sub_add_cancel] at htri
    dsimp [R] at hw; linarith
  have hdiff : DiffContOnCl ℂ f (ball z R) :=
    (hf.differentiableOn.mono (by
      rw [closure_ball z hR0.ne']
      intro w hw
      rw [mem_ball, dist_zero_right]
      linarith [hcb_le w hw])).diffContOnCl
  have hsph : ∀ w ∈ sphere z R, ‖f w‖ ≤ (25 : ℝ) / 9 := by
    intro w hw
    have hw_le : ‖w‖ ≤ (4 : ℝ) / 5 := hcb_le w (sphere_subset_closedBall hw)
    have hw_ball : w ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right]; linarith
    have hb := hf.hyperbolic_bound w hw_ball
    have h1mw2 : (9 : ℝ) / 25 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    nlinarith [norm_nonneg (f w)]
  have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR0 hdiff hsph
  calc ‖deriv f z‖ ≤ ((25 : ℝ) / 9) / R := hc
    _ = (125 : ℝ) / 9 := by dsimp [R]; norm_num

theorem abs_re_sub_le_on_subdisk {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {u : ℂ} (hu : ‖u‖ = 1) {x x₀ : ℝ}
    (hx : x ∈ Icc (0 : ℝ) ((3 : ℝ) / 5)) (hx₀ : x₀ ∈ Icc (0 : ℝ) ((3 : ℝ) / 5)) :
    |(f ((x : ℂ) * u)).re - (f ((x₀ : ℂ) * u)).re| ≤ ((125 : ℝ) / 9) * |x - x₀| := by
  let h_rad : ℝ → ℝ := fun t => (f ((t : ℂ) * u)).re
  let h_rad' : ℝ → ℝ := fun t => (u * deriv f ((t : ℂ) * u)).re
  have huIcc_sub : uIcc x₀ x ⊆ Icc (0 : ℝ) ((3 : ℝ) / 5) := fun t ht =>
    ⟨(le_min hx₀.1 hx.1).trans ht.1, ht.2.trans (max_le hx₀.2 hx.2)⟩
  have h_deriv : ∀ t ∈ uIcc x₀ x, HasDerivAt h_rad (h_rad' t) t := by
    intro t ht
    have ht0 := huIcc_sub ht
    have htu_ball : (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.1,
        hu, mul_one]
      linarith [ht0.2]
    have hf_at : HasDerivAt f (deriv f ((t : ℂ) * u)) ((t : ℂ) * u) :=
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds htu_ball)).hasDerivAt
    have hlin : HasDerivAt (fun s : ℝ => (s : ℂ) * u) u t := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const u
      have heq : Complex.ofRealCLM 1 * u = u := by simp
      rw [heq] at h1; exact h1
    have hc1 := (hf_at.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t hlin
    change HasDerivAt (f ∘ fun s : ℝ => (s : ℂ) * u)
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv f ((t : ℂ) * u))) u) t at hc1
    rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul] at hc1
    exact (Complex.reCLM.hasFDerivAt (x := f ((t : ℂ) * u))).comp_hasDerivAt t hc1
  have h_cont : ContinuousOn h_rad' (uIcc x₀ x) := by
    have hdf_cont : ContinuousOn (deriv f) (ball 0 1) :=
      (hf.differentiableOn.analyticOnNhd isOpen_ball).deriv.continuousOn
    have hmap_cont : ContinuousOn (fun t : ℝ => (t : ℂ) * u) (uIcc x₀ x) :=
      (Complex.continuous_ofReal.continuousOn).mul continuousOn_const
    have hmap_sub : MapsTo (fun t : ℝ => (t : ℂ) * u) (uIcc x₀ x) (ball 0 1) := by
      intro t ht
      have ht0 := huIcc_sub ht
      rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.1,
        hu, mul_one]
      linarith [ht0.2]
    exact Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul (hdf_cont.comp hmap_cont hmap_sub))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_cont.intervalIntegrable
  have hnorm_int : ‖∫ t in x₀..x, h_rad' t‖ ≤ ((125 : ℝ) / 9) * |x - x₀| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    have ht0 := huIcc_sub (uIoc_subset_uIcc ht)
    rw [Real.norm_eq_abs]
    calc |h_rad' t| ≤ ‖u * deriv f ((t : ℂ) * u)‖ := Complex.abs_re_le_norm _
      _ = ‖deriv f ((t : ℂ) * u)‖ := by rw [norm_mul, hu, one_mul]
      _ ≤ (125 : ℝ) / 9 := by
          refine norm_deriv_le_on_subdisk hf ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.1, hu, mul_one]
          exact ht0.2
  rw [hint, Real.norm_eq_abs] at hnorm_int
  exact hnorm_int

private lemma buildPointDList_sound {x_num x_den : ℕ} (hxd : 0 < x_den) :
    let x : ℝ := (x_num : ℝ) / (x_den : ℝ)
    ∀ (qs : List (ℕ × ℕ)) (k₀ xLo xHi : ℕ) (fQ : ℕ → ℝ)
      {ds : List (ℕ × ℕ)} {xEndHi : ℕ},
      (xLo : ℝ) / (certScaleNat : ℝ) ≤ x ^ k₀ →
      x ^ k₀ ≤ (xHi : ℝ) / (certScaleNat : ℝ) →
      (∀ m < qs.length,
        BiasedContains (qs.getD m (biasNat, biasNat)).1
          (qs.getD m (biasNat, biasNat)).2 (fQ m)) →
      buildPointDList x_num x_den xLo xHi qs = some (ds, xEndHi) →
      ds.length = qs.length ∧
        (∀ m < qs.length,
          BiasedContains (ds.getD m (biasNat, biasNat)).1
            (ds.getD m (biasNat, biasNat)).2 (x ^ (k₀ + m) + fQ m)) ∧
        x ^ (k₀ + qs.length) ≤ (xEndHi : ℝ) / (certScaleNat : ℝ) := by
  intro x qs
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  have hxdR : (0 : ℝ) < (x_den : ℝ) := Nat.cast_pos.mpr hxd
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  induction qs with
  | nil =>
      intro k₀ xLo xHi fQ ds xEndHi _ hxHi _ h
      simp only [buildPointDList, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero m), by simpa using hxHi⟩
  | cons qPair qs ih =>
      rcases qPair with ⟨qLo, qHi⟩
      intro k₀ xLo xHi fQ ds xEndHi hxLo hxHi hq h
      unfold buildPointDList at h
      dsimp only at h
      simp only [nat_add_eq, nat_mul_eq, nat_div_eq] at h
      split_ifs at h with hguard
      simp only [Bool.and_eq_true, Nat.ble_eq] at hguard
      let nxLo := (xLo * x_num) / x_den
      let nxHi := natDivCeil (xHi * x_num) x_den
      cases hrest : buildPointDList x_num x_den nxLo nxHi qs with
      | none => rw [hrest] at h; simp at h
      | some restPair =>
          rw [hrest] at h
          rcases restPair with ⟨rest, xEndHi'⟩
          injection h with hp
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          have hnxLo : (nxLo : ℝ) / (certScaleNat : ℝ) ≤ x ^ (k₀ + 1) := by
            have hdiv := Nat.div_mul_le_self (xLo * x_num) x_den
            have hdivR : (nxLo : ℝ) * (x_den : ℝ) ≤ (xLo : ℝ) * (x_num : ℝ) := by
              exact_mod_cast hdiv
            calc (nxLo : ℝ) / (certScaleNat : ℝ)
                ≤ ((xLo : ℝ) / (certScaleNat : ℝ)) * x := by
                  dsimp [x]; rw [div_mul_div_comm, div_le_div_iff₀ hS (mul_pos hS hxdR)]; nlinarith
              _ ≤ x ^ k₀ * x := mul_le_mul_of_nonneg_right hxLo hx0
              _ = x ^ (k₀ + 1) := (pow_succ x k₀).symm
          have hnxHi : x ^ (k₀ + 1) ≤ (nxHi : ℝ) / (certScaleNat : ℝ) := by
            have hcl := natDivCeil_mul_ge (xHi * x_num) hxd
            have hclR : (xHi : ℝ) * (x_num : ℝ) ≤ (nxHi : ℝ) * (x_den : ℝ) := by
              exact_mod_cast hcl
            calc x ^ (k₀ + 1) = x ^ k₀ * x := pow_succ x k₀
              _ ≤ ((xHi : ℝ) / (certScaleNat : ℝ)) * x := mul_le_mul_of_nonneg_right hxHi hx0
              _ ≤ (nxHi : ℝ) / (certScaleNat : ℝ) := by
                  dsimp [x]; rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hS hxdR) hS]; nlinarith
          rcases ih (k₀ + 1) nxLo nxHi (fun m => fQ (m + 1)) hnxLo hnxHi
              (fun m hm => hq (m + 1) (Nat.succ_lt_succ hm)) hrest with
            ⟨hlenR, hdR, hxEnd⟩
          refine ⟨by simp [hlenR], ?_, ?_⟩
          · intro m hm
            cases m with
            | zero =>
                have hq0 := hq 0 (by simp)
                refine ⟨hguard.1, ?_, ?_⟩
                · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
                  push_cast
                  have : ((qLo : ℝ) + (xLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) =
                      (xLo : ℝ) / (certScaleNat : ℝ) +
                        ((qLo : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) := by ring
                  rw [this]; exact add_le_add hxLo hq0.2.1
                · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
                  push_cast
                  have : ((qHi : ℝ) + (xHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) =
                      (xHi : ℝ) / (certScaleNat : ℝ) +
                        ((qHi : ℝ) - (biasNat : ℝ)) / (certScaleNat : ℝ) := by ring
                  rw [this]; exact add_le_add hxHi hq0.2.2
            | succ m' =>
                have hm' : m' < qs.length := Nat.lt_of_succ_lt_succ hm
                have hidx : k₀ + (m' + 1) = (k₀ + 1) + m' := by omega
                simpa [hidx] using hdR m' hm'
          · have hidx : k₀ + (qs.length + 1) = (k₀ + 1) + qs.length := by omega
            simpa [hidx] using hxEnd

theorem evalPointLowerCached_sound
    {K sden : ℕ} {rc_fn : ℕ → ℕ} {bTable : List ℕ}
    (hsden : sigTailDenLo K = sden)
    (hb : buildCauchyTableAux K rc_fn (K + 1) = some bTable)
    {b3_num b3_den x_num x_den : ℕ} {rows : List RowSpec} {ptLo : ℤ}
    (hcert : evalPointLowerCached K sden bTable b3_num b3_den x_num x_den rows = some ptLo)
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    (ha3_bound : ‖taylorCoeff f 3‖ ≤ (b3_num : ℝ) / (b3_den : ℝ))
    {u : ℂ} (hu : ‖u‖ = 1) :
    (ptLo : ℝ) / (certScaleNat : ℝ) ≤ (f ((((x_num : ℝ) / (x_den : ℝ)) : ℂ) * u)).re := by
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  unfold evalPointLowerCached at hcert
  dsimp only at hcert
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hcert
  split at hcert
  swap
  · simp at hcert
  rename_i hguard
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hguard
  rcases hguard with ⟨⟨⟨⟨⟨⟨hK3, hb3d_pos⟩, hxn_pos⟩, hx_lt1_nat⟩, hx_lt_sig_nat⟩, _⟩, _⟩
  have hxd_pos : 0 < x_den := lt_trans hxn_pos hx_lt1_nat
  cases hq : evalRowsBiasedCached K sden rows with
  | none => rw [hq] at hcert; simp at hcert
  | some qPair =>
      rw [hq] at hcert
      rcases qPair with ⟨qList, costHi⟩
      simp only at hcert
      cases hd : buildPointDList x_num x_den certScaleNat certScaleNat qList with
      | none => rw [hd] at hcert; simp at hcert
      | some dPair =>
          rw [hd] at hcert
          rcases dPair with ⟨dList, xK1Hi⟩
          simp only at hcert
          split_ifs at hcert with htpt_pos
          simp only [Nat.blt_eq] at htpt_pos
          injection hcert with hpt_eq
          let x : ℝ := (x_num : ℝ) / (x_den : ℝ)
          let σ : ℝ := (995 : ℝ) / 1000
          have hxdR : (0 : ℝ) < (x_den : ℝ) := Nat.cast_pos.mpr hxd_pos
          have hxnR : (0 : ℝ) < (x_num : ℝ) := Nat.cast_pos.mpr hxn_pos
          have hx0 : 0 < x := div_pos hxnR hxdR
          have hx1 : x < 1 := by dsimp [x]; rw [div_lt_one hxdR]; exact_mod_cast hx_lt1_nat
          have hσ0 : 0 < σ := by dsimp [σ]; norm_num
          have hσ1 : σ < 1 := by dsimp [σ]; norm_num
          have hx_lt_σ : x < σ := by
            dsimp [x, σ]; rw [div_lt_div_iff₀ hxdR (by norm_num)]
            have : (1000 : ℝ) * (x_num : ℝ) < 995 * (x_den : ℝ) := by exact_mod_cast hx_lt_sig_nat
            linarith
          rcases evalRowsBiasedCached_sound hsden hq hf hu with ⟨q, hlenQ, hq_cont, hq_sum⟩
          have hx0_lo : (certScaleNat : ℝ) / (certScaleNat : ℝ) ≤ x ^ 0 := by
            rw [div_self hS.ne', pow_zero]
          have hx0_hi : x ^ 0 ≤ (certScaleNat : ℝ) / (certScaleNat : ℝ) := by
            rw [div_self hS.ne', pow_zero]
          rcases buildPointDList_sound hxd_pos qList 0 certScaleNat certScaleNat q hx0_lo hx0_hi
              (fun m hm => hq_cont m (hlenQ ▸ hm)) hd with ⟨hlenD, hd_cont, hxK1⟩
          simp only [zero_add] at hd_cont hxK1
          rw [hlenQ] at hlenD hxK1
          have hxu_ball : (x : ℂ) * u ∈ ball (0 : ℂ) 1 := by
            rw [mem_ball, dist_zero_right, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hx0.le, hu, mul_one]
            exact hx1
          have hpt_sum_raw := Complex.hasSum_re (hasSum_taylorCoeff hf.differentiableOn hxu_ball)
          have hpt_term_eq : ∀ k : ℕ,
              (taylorCoeff f k * ((x : ℂ) * u) ^ k).re = dirRealCoeff f u k * x ^ k := by
            intro k
            unfold dirRealCoeff
            rw [mul_pow, ← mul_assoc, mul_comm (taylorCoeff f k) ((x : ℂ) ^ k), mul_assoc,
              ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, mul_comm]
          have hpt_sum := hpt_sum_raw.congr_fun fun k => (hpt_term_eq k).symm
          have hpt_shift := (hasSum_nat_add_iff'
            (f := fun k : ℕ => dirRealCoeff f u k * x ^ k) (K + 1)).mpr hpt_sum
          let q_xs : ℝ := x / σ
          have hqxs0 : 0 ≤ q_xs := div_nonneg hx0.le hσ0.le
          have hqxs1 : q_xs < 1 := (div_lt_one hσ0).mpr hx_lt_σ
          let C_pt : ℝ := x ^ (K + 1) / (σ ^ (K + 1) * (1 - σ ^ 2))
          have hgeom_pt := ((hasSum_geometric_of_lt_one hqxs0 hqxs1).mul_left C_pt).neg
          have hpt_tail : ∀ m : ℕ,
              -(C_pt * q_xs ^ m) ≤ dirRealCoeff f u (m + (K + 1)) * x ^ (m + (K + 1)) := by
            intro m
            have habs_b := abs_dirRealCoeff_le hf hu (m + (K + 1)) hσ0 hσ1
            have h1mσ2_pos : 0 < 1 - σ ^ 2 := by nlinarith
            have hx_nn : 0 ≤ x ^ (m + (K + 1)) := pow_nonneg hx0.le _
            have habs_prod : |dirRealCoeff f u (m + (K + 1)) * x ^ (m + (K + 1))| ≤
                C_pt * q_xs ^ m := by
              rw [abs_mul, abs_of_nonneg hx_nn]
              calc |dirRealCoeff f u (m + (K + 1))| * x ^ (m + (K + 1))
                  ≤ (1 / (σ ^ (m + (K + 1)) * (1 - σ ^ 2))) * x ^ (m + (K + 1)) :=
                    mul_le_mul_of_nonneg_right habs_b hx_nn
                _ = C_pt * q_xs ^ m := by
                    dsimp [C_pt, q_xs]
                    have hσm_ne : σ ^ m ≠ 0 := pow_ne_zero m hσ0.ne'
                    have hσK1_ne : σ ^ (K + 1) ≠ 0 := pow_ne_zero (K + 1) hσ0.ne'
                    rw [pow_add σ m (K + 1), pow_add x m (K + 1), div_pow x σ m]
                    field_simp [hσm_ne, hσK1_ne, h1mσ2_pos.ne']
            exact (abs_le.mp habs_prod).1
          have hpt_sum_ge := hasSum_le hpt_tail hgeom_pt hpt_shift
          let tptDen : ℕ := sden * (995 * x_den - 1000 * x_num)
          let tptHi : ℕ := natDivCeil (995 * x_den * xK1Hi * certScaleNat) tptDen
          have hTpt_le : C_pt * (1 - q_xs)⁻¹ ≤ (tptHi : ℝ) / (certScaleNat : ℝ) := by
            have h1mqxs_eq : 1 - q_xs =
                ((995 * x_den - 1000 * x_num : ℕ) : ℝ) / (995 * (x_den : ℝ)) := by
              rw [Nat.cast_sub hx_lt_sig_nat.le, Nat.cast_mul, Nat.cast_mul]
              dsimp [q_xs, x, σ]; field_simp [hxdR.ne']
            have hden_posR : (0 : ℝ) < (tptDen : ℝ) / (995 * (x_den : ℝ) * (certScaleNat : ℝ)) := by
              have : (0 : ℝ) < (tptDen : ℝ) := Nat.cast_pos.mpr htpt_pos
              positivity
            have hsden_le : (sden : ℝ) / (certScaleNat : ℝ) ≤ σ ^ (K + 1) * (1 - σ ^ 2) := by
              rw [← hsden]; exact sigTailDenLo_le K
            have hden_le : (tptDen : ℝ) / (995 * (x_den : ℝ) * (certScaleNat : ℝ)) ≤
                (σ ^ (K + 1) * (1 - σ ^ 2)) * (1 - q_xs) := by
              rw [h1mqxs_eq]
              have heq1 : (tptDen : ℝ) / (995 * (x_den : ℝ) * (certScaleNat : ℝ)) =
                  ((sden : ℝ) / (certScaleNat : ℝ)) *
                    (((995 * x_den - 1000 * x_num : ℕ) : ℝ) / (995 * (x_den : ℝ))) := by
                dsimp [tptDen]; push_cast; ring
              rw [heq1]
              exact mul_le_mul_of_nonneg_right hsden_le (by positivity)
            calc C_pt * (1 - q_xs)⁻¹
                = (x ^ (K + 1)) / ((σ ^ (K + 1) * (1 - σ ^ 2)) * (1 - q_xs)) := by
                    dsimp [C_pt]; rw [← div_eq_mul_inv, div_div]
              _ ≤ ((xK1Hi : ℝ) / (certScaleNat : ℝ)) /
                    ((tptDen : ℝ) / (995 * (x_den : ℝ) * (certScaleNat : ℝ))) :=
                  div_le_div₀ ((pow_nonneg hx0.le _).trans hxK1) hxK1 hden_posR hden_le
              _ = (995 * (x_den : ℝ) * (xK1Hi : ℝ)) / (tptDen : ℝ) := by
                  have htdR : (tptDen : ℝ) ≠ 0 := (Nat.cast_pos.mpr htpt_pos).ne'
                  field_simp [hS.ne', htdR]
              _ ≤ (tptHi : ℝ) / (certScaleNat : ℝ) := by
                  have htdR : (0 : ℝ) < (tptDen : ℝ) := Nat.cast_pos.mpr htpt_pos
                  rw [div_le_div_iff₀ htdR hS]
                  have hcl := natDivCeil_mul_ge (995 * x_den * xK1Hi * certScaleNat) htpt_pos
                  have hclR : ((995 * x_den * xK1Hi * certScaleNat : ℕ) : ℝ) ≤
                      (tptHi : ℝ) * (tptDen : ℝ) := by exact_mod_cast hcl
                  push_cast at hclR; linarith
          have hpen := tailPenalty_lower_bound hb hlenD (fun k hk => hd_cont k (hlenQ.symm ▸ hk))
            hf hu
          have hcomb_fin :
              ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * (x ^ k + q k) -
                (costHi : ℝ) / (certScaleNat : ℝ) - (tptHi : ℝ) / (certScaleNat : ℝ) ≤
              (f ((x : ℂ) * u)).re := by
            have hadd : ∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * (x ^ k + q k) =
                (∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * x ^ k) +
                (∑ k ∈ Finset.range (K + 1), dirRealCoeff f u k * q k) := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hadd]; linarith
          rw [split_range_four hK3, hf.dirRealCoeff_zero u, hf.dirRealCoeff_one u,
            one_mul, zero_mul, add_zero] at hcomb_fin
          have hd0 : ((biasToInt (dList.getD 0 (biasNat, biasNat)).1 : ℤ) : ℝ) /
              (certScaleNat : ℝ) ≤ x ^ 0 + q 0 := by
            rw [biasToInt_cast]; exact (hd_cont 0 (by omega)).2.1
          set d2 := dList.getD 2 (biasNat, biasNat)
          set d3 := dList.getD 3 (biasNat, biasNat)
          have hd2_abs : -((biasedAbsHiNat d2.1 d2.2 : ℝ) / (certScaleNat : ℝ)) ≤
              dirRealCoeff f u 2 * (x ^ 2 + q 2) := by
            have hb2 : |dirRealCoeff f u 2| ≤ 1 := by
              unfold dirRealCoeff
              calc |(taylorCoeff f 2 * u ^ 2).re| ≤ ‖taylorCoeff f 2 * u ^ 2‖ :=
                    Complex.abs_re_le_norm _
                _ = ‖taylorCoeff f 2‖ := by rw [norm_mul, norm_pow, hu, one_pow, mul_one]
                _ ≤ 1 := norm_taylorCoeff_two_le_one hf
            have hd2 := biasedAbsHiNat_sound (hd_cont 2 (by omega))
            have hp : |dirRealCoeff f u 2 * (x ^ 2 + q 2)| ≤
                (biasedAbsHiNat d2.1 d2.2 : ℝ) / (certScaleNat : ℝ) := by
              rw [abs_mul]
              calc |dirRealCoeff f u 2| * |x ^ 2 + q 2|
                  ≤ 1 * ((biasedAbsHiNat d2.1 d2.2 : ℝ) / (certScaleNat : ℝ)) :=
                    mul_le_mul hb2 hd2 (abs_nonneg _) zero_le_one
                _ = _ := one_mul _
            exact (abs_le.mp hp).1
          let b3Term : ℕ := natDivCeil (b3_num * biasedAbsHiNat d3.1 d3.2) b3_den
          have hd3_abs : -((b3Term : ℝ) / (certScaleNat : ℝ)) ≤
              dirRealCoeff f u 3 * (x ^ 3 + q 3) := by
            have hb3 : |dirRealCoeff f u 3| ≤ (b3_num : ℝ) / (b3_den : ℝ) := by
              unfold dirRealCoeff
              calc |(taylorCoeff f 3 * u ^ 3).re| ≤ ‖taylorCoeff f 3 * u ^ 3‖ :=
                    Complex.abs_re_le_norm _
                _ = ‖taylorCoeff f 3‖ := by rw [norm_mul, norm_pow, hu, one_pow, mul_one]
                _ ≤ (b3_num : ℝ) / (b3_den : ℝ) := ha3_bound
            have hd3 := biasedAbsHiNat_sound (hd_cont 3 (by omega))
            have hb3dR : (0 : ℝ) < (b3_den : ℝ) := Nat.cast_pos.mpr hb3d_pos
            have hcl : ((b3_num : ℝ) / (b3_den : ℝ)) *
                ((biasedAbsHiNat d3.1 d3.2 : ℝ) / (certScaleNat : ℝ)) ≤
                (b3Term : ℝ) / (certScaleNat : ℝ) := by
              rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hb3dR hS) hS]
              have hc := natDivCeil_mul_ge (b3_num * biasedAbsHiNat d3.1 d3.2) hb3d_pos
              have hcR : ((b3_num * biasedAbsHiNat d3.1 d3.2 : ℕ) : ℝ) ≤
                  (b3Term : ℝ) * (b3_den : ℝ) := by exact_mod_cast hc
              push_cast at hcR; nlinarith
            have hp : |dirRealCoeff f u 3 * (x ^ 3 + q 3)| ≤
                (b3Term : ℝ) / (certScaleNat : ℝ) := by
              rw [abs_mul]
              exact (mul_le_mul hb3 hd3 (abs_nonneg _) (by positivity)).trans hcl
            exact (abs_le.mp hp).1
          set pen : ℕ := tailPenaltyBiasedAux 0 bTable dList 0
          have hpt_cast : (ptLo : ℝ) / (certScaleNat : ℝ) =
              ((biasToInt (dList.getD 0 (biasNat, biasNat)).1 : ℤ) : ℝ) / (certScaleNat : ℝ) -
                (costHi : ℝ) / (certScaleNat : ℝ) -
                (pen : ℝ) / (certScaleNat : ℝ) -
                (tptHi : ℝ) / (certScaleNat : ℝ) -
                (biasedAbsHiNat d2.1 d2.2 : ℝ) / (certScaleNat : ℝ) -
                (b3Term : ℝ) / (certScaleNat : ℝ) := by
            rw [← hpt_eq]
            change (((biasToInt (dList.getD 0 (biasNat, biasNat)).1) -
              ((costHi + pen + tptHi + biasedAbsHiNat d2.1 d2.2 + b3Term : ℕ) : ℤ) : ℤ) : ℝ) /
              (certScaleNat : ℝ) = _
            push_cast; ring
          rw [hpt_cast]
          have hx_cast : (x : ℂ) = ((x_num : ℝ) : ℂ) / ((x_den : ℝ) : ℂ) := by
            dsimp [x]; push_cast; rfl
          rw [hx_cast] at hcomb_fin
          linarith

private lemma checkSinglePointSliceCached_sound
    {K sden : ℕ} {rc_fn : ℕ → ℕ} {bTable : List ℕ}
    (hsden : sigTailDenLo K = sden)
    (hb : buildCauchyTableAux K rc_fn (K + 1) = some bTable)
    {b3_num b3_den x_den : ℕ} {sl : PointSlice}
    (hsl : checkSinglePointSliceCached K sden bTable b3_num b3_den x_den sl = true)
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    (ha3_bound : ‖taylorCoeff f 3‖ ≤ (b3_num : ℝ) / (b3_den : ℝ))
    {u : ℂ} (hu : ‖u‖ = 1) {x : ℝ}
    (hxa : (sl.xa_num : ℝ) / (x_den : ℝ) ≤ x)
    (hxb : x ≤ (sl.xb_num : ℝ) / (x_den : ℝ)) :
    0 < (f ((x : ℂ) * u)).re := by
  have hS : (0 : ℝ) < (certScaleNat : ℝ) := Nat.cast_pos.mpr certScaleNat_pos
  unfold checkSinglePointSliceCached at hsl
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hsl
  split_ifs at hsl with hcond
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hcond
  rcases hcond with ⟨⟨hxd_pos, hxab⟩, hxb_35⟩
  cases hpt : evalPointLowerCached K sden bTable b3_num b3_den
      (sl.xa_num + sl.xb_num) (2 * x_den) sl.rows with
  | none => rw [hpt] at hsl; simp at hsl
  | some ptLo =>
      rw [hpt] at hsl
      simp only [intBlt_eq_true_iff, fastMulInt_eq] at hsl
      have hxdR : (0 : ℝ) < (x_den : ℝ) := Nat.cast_pos.mpr hxd_pos
      have hmid_lo := evalPointLowerCached_sound hsden hb hpt hf ha3_bound hu
      let xm : ℝ := ((sl.xa_num + sl.xb_num : ℕ) : ℝ) / ((2 * x_den : ℕ) : ℝ)
      have hxabR : (sl.xa_num : ℝ) ≤ (sl.xb_num : ℝ) := by exact_mod_cast hxab
      have hxb35R : 5 * (sl.xb_num : ℝ) ≤ 3 * (x_den : ℝ) := by exact_mod_cast hxb_35
      have hx_mem : x ∈ Icc (0 : ℝ) ((3 : ℝ) / 5) := by
        refine ⟨le_trans (by positivity) hxa, hxb.trans ?_⟩
        rw [div_le_div_iff₀ hxdR (by norm_num)]; linarith
      have hxm_mem : xm ∈ Icc (0 : ℝ) ((3 : ℝ) / 5) := by
        dsimp [xm]; push_cast
        refine ⟨by positivity, ?_⟩
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hlip := abs_re_sub_le_on_subdisk hf hu hx_mem hxm_mem
      have hdist : |x - xm| ≤ ((sl.xb_num : ℝ) - (sl.xa_num : ℝ)) / (2 * (x_den : ℝ)) := by
        dsimp [xm]; push_cast
        rw [abs_le]
        constructor <;>
        · have : ((sl.xa_num : ℝ) + (sl.xb_num : ℝ)) / (2 * (x_den : ℝ)) =
              ((sl.xa_num : ℝ) / (x_den : ℝ) + (sl.xb_num : ℝ) / (x_den : ℝ)) / 2 := by
            field_simp [hxdR.ne']
          have h2 : ((sl.xb_num : ℝ) - (sl.xa_num : ℝ)) / (2 * (x_den : ℝ)) =
              ((sl.xb_num : ℝ) / (x_den : ℝ) - (sl.xa_num : ℝ) / (x_den : ℝ)) / 2 := by
            field_simp [hxdR.ne']
          linarith
      have hslR : (125 : ℝ) * ((sl.xb_num : ℝ) - (sl.xa_num : ℝ)) * (certScaleNat : ℝ) <
          18 * (x_den : ℝ) * (ptLo : ℝ) := by
        have h1 : (((125 * (sl.xb_num - sl.xa_num) * certScaleNat : ℕ) : ℤ) : ℝ) <
            (((18 * x_den : ℕ) : ℤ) * ptLo : ℝ) := by exact_mod_cast hsl
        push_cast [Nat.cast_sub hxab] at h1
        linarith
      have hmargin : ((125 : ℝ) / 9) * (((sl.xb_num : ℝ) - (sl.xa_num : ℝ)) / (2 * (x_den : ℝ))) <
          (ptLo : ℝ) / (certScaleNat : ℝ) := by
        have h18 : (0 : ℝ) < 18 * (x_den : ℝ) := by positivity
        have hrew : ((125 : ℝ) / 9) * (((sl.xb_num : ℝ) - (sl.xa_num : ℝ)) / (2 * (x_den : ℝ))) =
            ((125 : ℝ) * ((sl.xb_num : ℝ) - (sl.xa_num : ℝ))) / (18 * (x_den : ℝ)) := by ring
        rw [hrew, div_lt_div_iff₀ h18 hS]; linarith
      have hlip_lo := (abs_le.mp hlip).1
      have hstep : ((125 : ℝ) / 9) * |x - xm| ≤
          ((125 : ℝ) / 9) * (((sl.xb_num : ℝ) - (sl.xa_num : ℝ)) / (2 * (x_den : ℝ))) :=
        mul_le_mul_of_nonneg_left hdist (by norm_num)
      have hxm_cast : (((sl.xa_num + sl.xb_num : ℕ) : ℝ) : ℂ) / (((2 * x_den : ℕ) : ℝ) : ℂ) =
          (xm : ℂ) := by dsimp [xm]; push_cast; rfl
      rw [hxm_cast] at hmid_lo
      linarith

theorem checkSliceChainCached_sound
    {K sden : ℕ} {rc_fn : ℕ → ℕ} {bTable : List ℕ}
    (hsden : sigTailDenLo K = sden)
    (hb : buildCauchyTableAux K rc_fn (K + 1) = some bTable)
    {b3_num b3_den x_den target_num : ℕ} (hxd_pos : 0 < x_den)
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    (ha3_bound : ‖taylorCoeff f 3‖ ≤ (b3_num : ℝ) / (b3_den : ℝ))
    {u : ℂ} (hu : ‖u‖ = 1) :
    ∀ (slices : List PointSlice) (cur_num : ℕ) {x : ℝ},
      checkSliceChainCached K sden bTable b3_num b3_den x_den cur_num target_num slices = true →
      (cur_num : ℝ) / (x_den : ℝ) ≤ x →
      x < (target_num : ℝ) / (x_den : ℝ) →
      0 < (f ((x : ℂ) * u)).re := by
  have hxdR : (0 : ℝ) < (x_den : ℝ) := Nat.cast_pos.mpr hxd_pos
  intro slices
  induction slices with
  | nil =>
      intro cur_num x hch hlo hhi
      simp only [checkSliceChainCached, Nat.ble_eq] at hch
      have hle : (target_num : ℝ) / (x_den : ℝ) ≤ (cur_num : ℝ) / (x_den : ℝ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hch) hxdR.le
      linarith
  | cons sl rest ih =>
      intro cur_num x hch hlo hhi
      simp only [checkSliceChainCached, Bool.and_eq_true, Nat.ble_eq] at hch
      rcases hch with ⟨⟨⟨hxa_cur, _⟩, hsl⟩, hrest⟩
      by_cases hx_le : x ≤ (sl.xb_num : ℝ) / (x_den : ℝ)
      · have hxa_le : (sl.xa_num : ℝ) / (x_den : ℝ) ≤ x :=
          (div_le_div_of_nonneg_right (by exact_mod_cast hxa_cur) hxdR.le).trans hlo
        exact checkSinglePointSliceCached_sound hsden hb hsl hf ha3_bound hu hxa_le hx_le
      · push Not at hx_le
        exact ih sl.xb_num hrest hx_le.le hhi

/-- Combines `bonk_re_pos` on `[0, start_num / x_den]` (`3 * start_num ^ 2 < x_den ^ 2`) with
sharded radial positivity on `[start_num / x_den, target_num / x_den)` (`r_num * x_den ≤ target_num * r_den`)
to certify `∀ z ∈ ball 0 (r_num / r_den), 0 < (f z).re`. -/
theorem re_pos_on_ball_of_slice_range
    {r_num r_den x_den start_num target_num : ℕ}
    (hrd_pos : 0 < r_den) (hxd_pos : 0 < x_den) (hst_pos : 0 < start_num)
    (hst_bonk : 3 * (start_num * start_num) < x_den * x_den)
    (htarget : r_num * x_den ≤ target_num * r_den)
    {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    (hchain : ∀ {u : ℂ}, ‖u‖ = 1 → ∀ {x : ℝ},
      (start_num : ℝ) / (x_den : ℝ) ≤ x →
      x < (target_num : ℝ) / (x_den : ℝ) →
      0 < (f ((x : ℂ) * u)).re) :
    ∀ z ∈ ball (0 : ℂ) ((r_num : ℝ) / (r_den : ℝ)), 0 < (f z).re := by
  intro z hz
  rw [mem_ball, dist_zero_right] at hz
  have hxdR : (0 : ℝ) < (x_den : ℝ) := Nat.cast_pos.mpr hxd_pos
  have hrdR : (0 : ℝ) < (r_den : ℝ) := Nat.cast_pos.mpr hrd_pos
  by_cases hbonk : ‖z‖ ≤ (start_num : ℝ) / (x_den : ℝ)
  · refine bonk_re_pos hf ?_
    rw [mem_ball, dist_zero_right]
    have hs3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hst_lt : (start_num : ℝ) / (x_den : ℝ) < 1 / Real.sqrt 3 := by
      rw [div_lt_div_iff₀ hxdR hs3_pos, one_mul]
      have hsq : ((start_num : ℝ) * Real.sqrt 3) ^ 2 < (x_den : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have : 3 * ((start_num : ℝ) * (start_num : ℝ)) < (x_den : ℝ) * (x_den : ℝ) := by
          exact_mod_cast hst_bonk
        nlinarith
      nlinarith [sq_nonneg ((x_den : ℝ) - (start_num : ℝ) * Real.sqrt 3),
        mul_nonneg (show (0 : ℝ) ≤ start_num by positivity) (Real.sqrt_nonneg 3)]
    exact lt_of_le_of_lt hbonk hst_lt
  · push Not at hbonk
    have hz_pos : 0 < ‖z‖ := lt_trans (div_pos (Nat.cast_pos.mpr hst_pos) hxdR) hbonk
    let u : ℂ := ((‖z‖⁻¹ : ℝ) : ℂ) * z
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le),
        inv_mul_cancel₀ hz_pos.ne']
    have hzu : ((‖z‖ : ℝ) : ℂ) * u = z := by
      dsimp [u]
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hz_pos.ne', Complex.ofReal_one,
        one_mul]
    have hlt_target : ‖z‖ < (target_num : ℝ) / (x_den : ℝ) := by
      refine lt_of_lt_of_le hz ?_
      rw [div_le_div_iff₀ hrdR hxdR]
      exact_mod_cast htarget
    have hpos := hchain hu_norm hbonk.le hlt_target
    rwa [hzu] at hpos

/-! ## Closed-Form Linear Bloch Coefficient-Body Cut -/

theorem bloch_linear_cut_bound {f : ℂ → ℂ} (hf : IsNormalizedBlochDeriv f)
    {r₂ u₃ v₃ : ℝ}
    (ha2 : taylorCoeff f 2 = -(r₂ : ℂ))
    (ha3 : taylorCoeff f 3 = (u₃ : ℂ) + (v₃ : ℂ) * Complex.I)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ_lt : ρ < (9 : ℝ) / 11)
    {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    -r₂ * (ζ ^ 2).re + ρ * (u₃ * (ζ ^ 3).re - v₃ * (ζ ^ 3).im) ≤
      1 / (1 - ρ ^ 2) + ((1771561 : ℝ) / 262440) * ρ ^ 2 * 9 / (9 - 11 * ρ) := by
  let z : ℂ := (ρ : ℂ) * ζ
  have hz_norm : ‖z‖ = ρ := by
    dsimp [z]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hζ, mul_one]
  have hz_ball : z ∈ ball (0 : ℂ) 1 := by rw [mem_ball, dist_zero_right, hz_norm]; linarith
  have hsum := Complex.hasSum_re (hasSum_taylorCoeff hf.differentiableOn hz_ball)
  have hshift := (hasSum_nat_add_iff'
    (f := fun k : ℕ => (taylorCoeff f k * z ^ k).re) 4).mpr hsum
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    taylorCoeff_zero_eq, hf.map_zero, hf.taylorCoeff_one, ha2, ha3] at hshift
  have hterm2 : (-(r₂ : ℂ) * z ^ 2).re = ρ ^ 2 * (-r₂ * (ζ ^ 2).re) := by
    dsimp [z]; rw [mul_pow, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, neg_zero, zero_mul, sub_zero]
    ring
  have hterm3 : (((u₃ : ℂ) + (v₃ : ℂ) * Complex.I) * z ^ 3).re =
      ρ ^ 3 * (u₃ * (ζ ^ 3).re - v₃ * (ζ ^ 3).im) := by
    dsimp [z]; rw [mul_pow, ← Complex.ofReal_pow]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  simp only [pow_zero, mul_one, Complex.one_re, pow_one, zero_mul, Complex.zero_re, add_zero,
    hterm2, hterm3] at hshift
  let q : ℝ := 11 * ρ / 9
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  have hq1 : q < 1 := by dsimp [q]; linarith
  let C4 : ℝ := ((1771561 : ℝ) / 262440) * ρ ^ 4
  have hgeom := ((hasSum_geometric_of_lt_one hq0 hq1).mul_left C4).neg
  have htail : ∀ m : ℕ, -(C4 * q ^ m) ≤ (taylorCoeff f (m + 4) * z ^ (m + 4)).re := by
    intro m
    have hc := norm_taylorCoeff_le hf (m + 4) (R := (9 : ℝ) / 11) (by norm_num) (by norm_num)
    have habs : |(taylorCoeff f (m + 4) * z ^ (m + 4)).re| ≤ C4 * q ^ m := by
      calc |(taylorCoeff f (m + 4) * z ^ (m + 4)).re|
          ≤ ‖taylorCoeff f (m + 4) * z ^ (m + 4)‖ := Complex.abs_re_le_norm _
        _ = ‖taylorCoeff f (m + 4)‖ * ρ ^ (m + 4) := by rw [norm_mul, norm_pow, hz_norm]
        _ ≤ (1 / (((9 : ℝ) / 11) ^ (m + 4) * (1 - ((9 : ℝ) / 11) ^ 2))) * ρ ^ (m + 4) :=
            mul_le_mul_of_nonneg_right hc (by positivity)
        _ = C4 * q ^ m := by
            dsimp [C4, q]
            rw [pow_add ((9 : ℝ) / 11) m 4, pow_add ρ m 4]
            have hpow_ne : ((9 : ℝ) / 11) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
            have hdiv : ρ ^ m / ((9 : ℝ) / 11) ^ m = (11 * ρ / 9) ^ m := by
              rw [← div_pow]; congr 1; ring
            have hconst : (1 : ℝ) / (((9 : ℝ) / 11) ^ 4 * (1 - ((9 : ℝ) / 11) ^ 2)) =
                (1771561 : ℝ) / 262440 := by norm_num
            calc (1 / (((9 : ℝ) / 11) ^ m * ((9 : ℝ) / 11) ^ 4 * (1 - ((9 : ℝ) / 11) ^ 2))) *
                    (ρ ^ m * ρ ^ 4)
                = (1 / (((9 : ℝ) / 11) ^ 4 * (1 - ((9 : ℝ) / 11) ^ 2))) * ρ ^ 4 *
                    (ρ ^ m / ((9 : ℝ) / 11) ^ m) := by
                  field_simp [hpow_ne]
              _ = ((1771561 : ℝ) / 262440) * ρ ^ 4 * (11 * ρ / 9) ^ m := by
                  rw [hconst, hdiv]
    exact (abs_le.mp habs).1
  have htail_ge := hasSum_le htail hgeom hshift
  have hre_le : (f z).re ≤ 1 / (1 - ρ ^ 2) := by
    have h1mρ2 : 0 < 1 - ρ ^ 2 := by nlinarith
    have hb := hf.hyperbolic_bound z hz_ball
    rw [hz_norm] at hb
    exact (Complex.re_le_norm (f z)).trans ((le_div_iff₀' h1mρ2).mpr hb)
  have h1mρ2_ne : 1 - ρ ^ 2 ≠ 0 := by nlinarith
  have h9m11_pos : 0 < 9 - 11 * ρ := by linarith
  have hsub1 : 1 / (1 - ρ ^ 2) - 1 = ρ ^ 2 / (1 - ρ ^ 2) := by field_simp [h1mρ2_ne]; ring
  have hinv_q : (1 - q)⁻¹ = 9 / (9 - 11 * ρ) := by dsimp [q]; field_simp [h9m11_pos.ne']
  have hmul_ρ2 :
      ρ ^ 2 * (-r₂ * (ζ ^ 2).re + ρ * (u₃ * (ζ ^ 3).re - v₃ * (ζ ^ 3).im)) ≤
        ρ ^ 2 * (1 / (1 - ρ ^ 2) + ((1771561 : ℝ) / 262440) * ρ ^ 2 * 9 / (9 - 11 * ρ)) := by
    have hlhs : ρ ^ 2 * (-r₂ * (ζ ^ 2).re) + ρ ^ 3 * (u₃ * (ζ ^ 3).re - v₃ * (ζ ^ 3).im) =
        ρ ^ 2 * (-r₂ * (ζ ^ 2).re + ρ * (u₃ * (ζ ^ 3).re - v₃ * (ζ ^ 3).im)) := by ring
    have hrhs : ρ ^ 2 / (1 - ρ ^ 2) + C4 * (9 / (9 - 11 * ρ)) =
        ρ ^ 2 * (1 / (1 - ρ ^ 2) + ((1771561 : ℝ) / 262440) * ρ ^ 2 * 9 / (9 - 11 * ρ)) := by
      dsimp [C4]; ring
    rw [hinv_q] at htail_ge
    linarith
  exact le_of_mul_le_mul_left hmul_ρ2 (pow_pos hρ0 2)

end TruthMines.Results.BlochAndLandauConstants
