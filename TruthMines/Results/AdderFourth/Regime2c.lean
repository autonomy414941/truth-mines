module

public import TruthMines.Results.AdderFourth.Regime2cBase
public import TruthMines.Results.AdderFourth.Regime2cCert0
public import TruthMines.Results.AdderFourth.Regime2cCert1
public import TruthMines.Results.AdderFourth.Regime2cCert2
public import TruthMines.Results.AdderFourth.Regime2cCert3

/-!
# Gu's Conjecture 5.4 for `h = 4`, all `n ≥ 0`, and `a ∈ [3/2, 17/10]`

Combines `Regime2cBase` and the four parallel certificate shards `Regime2cCert0`–`Regime2cCert3`
to prove `kernel3_bounded_regime2c`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderFourth.Regime2c

open Finset Function Real Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder TruthMines.Results.AdderFourth

/-- Kernel-checked certificate covering all 80 steps `k ∈ [200, 279]` (`b ∈ [1/2, 7/10]`). -/
private theorem regime2c_cert {k : ℕ} (hlo : 200 ≤ k) (hhi : k < 280) : checkStep k = true := by
  by_cases h1 : k < 240
  · by_cases h2 : k < 220
    · by_cases h3 : k < 210
      · by_cases h4 : k < 205
        · exact checkRange_sound regime2c_cert_200 hlo h4
        · exact checkRange_sound regime2c_cert_205 (by omega) h3
      · by_cases h4 : k < 215
        · exact checkRange_sound regime2c_cert_210 (by omega) h4
        · exact checkRange_sound regime2c_cert_215 (by omega) h2
    · by_cases h3 : k < 230
      · by_cases h4 : k < 225
        · exact checkRange_sound regime2c_cert_220 (by omega) h4
        · exact checkRange_sound regime2c_cert_225 (by omega) h3
      · by_cases h4 : k < 235
        · exact checkRange_sound regime2c_cert_230 (by omega) h4
        · exact checkRange_sound regime2c_cert_235 (by omega) h1
  · by_cases h2 : k < 260
    · by_cases h3 : k < 250
      · by_cases h4 : k < 245
        · exact checkRange_sound regime2c_cert_240 (by omega) h4
        · exact checkRange_sound regime2c_cert_245 (by omega) h3
      · by_cases h4 : k < 255
        · exact checkRange_sound regime2c_cert_250 (by omega) h4
        · exact checkRange_sound regime2c_cert_255 (by omega) h2
    · by_cases h3 : k < 270
      · by_cases h4 : k < 265
        · exact checkRange_sound regime2c_cert_260 (by omega) h4
        · exact checkRange_sound regime2c_cert_265 (by omega) h3
      · by_cases h4 : k < 275
        · exact checkRange_sound regime2c_cert_270 (by omega) h4
        · exact checkRange_sound regime2c_cert_275 (by omega) hhi

/-- For any `v : Param` with `v.b ∈ [1/2, 7/10]`, `v.kernel3.Bounded v.a v.C`. -/
theorem kernel3_bounded_regime2c (v : Param)
    (hb_lo : (1 / 2 : ℝ) ≤ v.b) (hb_hi : v.b ≤ 7 / 10) :
    v.kernel3.Bounded v.a v.C ∧ 0 < v.m4 ∧ 0 ≤ v.p0 := by
  by_cases htop : v.b = 7 / 10
  · exact bounded_of_checkStep v 279 1 hb_lo hb_hi (by norm_num) (by norm_num)
      (by unfold gridD; rw [htop]; norm_num) (regime2c_cert (by norm_num) (by norm_num))
  · have hlt : v.b < 7 / 10 := lt_of_le_of_ne hb_hi htop
    set x : ℝ := 400 * v.b
    have hx_lo : (200 : ℝ) ≤ x := by simp only [x]; linarith
    have hx_hi : x < 280 := by simp only [x]; linarith
    set k : ℕ := Nat.floor x
    have hk_lo : 200 ≤ k := Nat.le_floor hx_lo
    have hk_hi : k < 280 := (Nat.floor_lt (by linarith)).mpr hx_hi
    set t : ℝ := x - (k : ℝ)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (by linarith))
    have ht1 : t ≤ 1 := by
      have := Nat.lt_floor_add_one x
      simp only [t]; linarith
    have hb_eq : v.b = ((k : ℝ) + t) / (gridD : ℝ) := by
      unfold gridD; simp only [t, x]; ring
    exact bounded_of_checkStep v k t hb_lo hb_hi ht0 ht1 hb_eq (regime2c_cert hk_lo hk_hi)

end TruthMines.Results.AdderFourth.Regime2c
