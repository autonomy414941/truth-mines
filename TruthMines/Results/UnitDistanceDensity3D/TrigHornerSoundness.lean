module

public import TruthMines.Results.UnitDistanceDensity3D.GlobalCertSoundness

/-!
# Soundness of 3D Degree-10 Trigonometric Taylor Remainders and `T_GRID = 64` `(sin, cos)` Evaluation

Specializes the shared pure-kernel Taylor remainder and fixed-point trigonometric Horner soundness
in `TruthMines.Core.Verification.TrigHornerSoundness` to the 3D macro-block dual verifier:

1. Degree-10 Taylor remainder bounds for `t ↦ sin(r t)` (`abs_sin_taylor10_sub_le`) and
   `t ↦ t cos t` (`abs_tCos_taylor10_sub_le`) around block midpoints `t₀`.
2. Grid-`64` fixed-point `(sin, cos)` enclosure `evalSinCosNat_sound` for `t0Num ≤ T_TAIL_NUM`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

/-- Degree-10 Taylor remainder of `t ↦ Real.sin (r * t)` around `t₀`. -/
theorem abs_sin_taylor10_sub_le (r t₀ δ : ℝ) :
    |Real.sin (r * (t₀ + δ)) -
      ∑ m ∈ Finset.range 10, sinSeq m (r * t₀) * (r * δ) ^ m / (m.factorial : ℝ)| ≤
      |r * δ| ^ 10 / (Nat.factorial 10 : ℝ) := by
  have hmul : r * (t₀ + δ) = r * t₀ + r * δ := mul_add r t₀ δ
  rw [hmul]
  have h := abs_taylorRem_le 10 hasDerivAt_sinSeq (x₀ := r * t₀) (v := r * δ) (M := 1)
    zero_le_one (fun x _ => abs_sinSeq_le_one 10 x)
  simpa [taylorRem, sinSeq] using h

/-- `k`-th derivative sequence of `x ↦ x * Real.cos x`: `x * sinSeq (k + 1) x + k * sinSeq k x`. -/
def tCosSeq (k : Nat) (x : ℝ) : ℝ :=
  x * sinSeq (k + 1) x + (k : ℝ) * sinSeq k x

theorem hasDerivAt_tCosSeq (k : Nat) (x : ℝ) :
    HasDerivAt (tCosSeq k) (tCosSeq (k + 1) x) x := by
  have h1 : HasDerivAt (fun y : ℝ => y * sinSeq (k + 1) y)
      (1 * sinSeq (k + 1) x + x * sinSeq (k + 2) x) x :=
    (hasDerivAt_id x).mul (hasDerivAt_sinSeq (k + 1) x)
  have h2 : HasDerivAt (fun y : ℝ => (k : ℝ) * sinSeq k y)
      ((k : ℝ) * sinSeq (k + 1) x) x :=
    (hasDerivAt_sinSeq k x).const_mul (k : ℝ)
  have hsum := h1.add h2
  have hfn :
      ((fun y : ℝ => y * sinSeq (k + 1) y) + (fun y : ℝ => (k : ℝ) * sinSeq k y)) =
      tCosSeq k := rfl
  have hval : (1 * sinSeq (k + 1) x + x * sinSeq (k + 2) x) + (k : ℝ) * sinSeq (k + 1) x =
      tCosSeq (k + 1) x := by
    unfold tCosSeq
    push_cast
    ring
  rw [hfn, hval] at hsum
  exact hsum

/-- Degree-10 Taylor remainder of `t ↦ t * Real.cos t` on `[t₀ - h, t₀ + h]` (`0 ≤ h ≤ t₀`). -/
theorem abs_tCos_taylor10_sub_le {t₀ h s : ℝ} (hh : 0 ≤ h) (hht : h ≤ t₀) (hs : |s| ≤ 1) :
    |(t₀ + h * s) * Real.cos (t₀ + h * s) -
      ∑ m ∈ Finset.range 10,
        (t₀ * sinSeq (m + 1) t₀ + (m : ℝ) * sinSeq m t₀) * (h * s) ^ m / (m.factorial : ℝ)| ≤
      (t₀ + h + 10) * h ^ 10 / (Nat.factorial 10 : ℝ) := by
  have hhs := abs_le.mp (show |h * s| ≤ h by
    rw [abs_mul, abs_of_nonneg hh]
    exact mul_le_of_le_one_right hh hs)
  have hM_nn : 0 ≤ t₀ + h + 10 := by linarith only [hh, hht]
  have hrem := abs_taylorRem_le 10 hasDerivAt_tCosSeq (x₀ := t₀) (v := h * s) (M := t₀ + h + 10)
    hM_nn (fun x hx => by
      have hx0 : 0 ≤ x := by
        have hmin : 0 ≤ min t₀ (t₀ + h * s) :=
          le_min (by linarith only [hh, hht]) (by linarith only [hht, hhs.1])
        exact hmin.trans hx.1
      have hx1 : x ≤ t₀ + h :=
        hx.2.trans (max_le (by linarith only [hh]) (by linarith only [hhs.2]))
      unfold tCosSeq
      calc |x * sinSeq 11 x + (10 : Nat) * sinSeq 10 x|
        _ ≤ |x * sinSeq 11 x| + |(10 : ℝ) * sinSeq 10 x| := by
            simpa using abs_add_le (x * sinSeq 11 x) ((10 : ℝ) * sinSeq 10 x)
        _ = |x| * |sinSeq 11 x| + 10 * |sinSeq 10 x| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 10)]
        _ ≤ (t₀ + h) * 1 + 10 * 1 := by
            rw [abs_of_nonneg hx0]
            refine add_le_add (mul_le_mul hx1 (abs_sinSeq_le_one 11 x) (abs_nonneg _)
              (by linarith only [hh, hht])) ?_
            exact mul_le_mul_of_nonneg_left (abs_sinSeq_le_one 10 x) (by norm_num)
        _ = t₀ + h + 10 := by ring)
  have hpow : |h * s| ^ 10 ≤ h ^ 10 :=
    pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_le]; exact hhs) 10
  have hfac_pos : (0 : ℝ) < (Nat.factorial 10 : ℝ) := by positivity
  have hstep : (t₀ + h + 10) * |h * s| ^ 10 / (Nat.factorial 10 : ℝ) ≤
      (t₀ + h + 10) * h ^ 10 / (Nat.factorial 10 : ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hM_nn) hfac_pos.le
  have h0 : tCosSeq 0 (t₀ + h * s) = (t₀ + h * s) * Real.cos (t₀ + h * s) := by
    simp [tCosSeq, sinSeq]
  unfold taylorRem at hrem
  rw [h0] at hrem
  exact hrem.trans hstep

/-- Certified `2^31`-scale `(sin, cos)` enclosure at `T_GRID = 64` for `t0Num ≤ T_TAIL_NUM`. -/
theorem evalSinCosNat_sound {rHi t0Num : Nat} {r : ℝ}
    (hr_lo : (rHi : ℝ) ≤ (B_HI : ℝ) * r)
    (hr_hi : (B_HI : ℝ) * r ≤ (rHi : ℝ) + 1)
    (ht0 : t0Num ≤ T_TAIL_NUM)
    (hok : (evalSinCosNat rHi t0Num).ok = true) :
    let sc := evalSinCosNat rHi t0Num
    let θ : ℝ := r * ((t0Num : ℝ) / 64)
    sc.sinMag ≤ B_LO ∧
    sc.cosMag ≤ B_LO ∧
    |(sSigned (!sc.sinNeg) sc.sinMag).toReal - (B_LO : ℝ) * Real.sin θ| ≤ 5 ∧
    |(sSigned (!sc.cosNeg) sc.cosMag).toReal - (B_LO : ℝ) * Real.cos θ| ≤ 5 := by
  have ht0' : t0Num ≤ 26213 * T_GRID := ht0.trans (by unfold T_TAIL_NUM T_GRID; norm_num)
  have hcore := TruthMines.Core.Verification.KernelFixedPoint.evalSinCosNat_sound
    (tGrid := T_GRID) (by unfold T_GRID; norm_num) hr_lo hr_hi ht0' hok
  simpa [evalSinCosNat, T_GRID] using hcore

end

end TruthMines.Results.UnitDistanceDensity3D
