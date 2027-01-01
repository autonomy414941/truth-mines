/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.DyadicCascadeWeight
import all TruthMines.Results.YangMills4DMassGap.DyadicCascadeWeight
import Mathlib.Tactic

/-! # Fourth-root spectral envelope for the actual capped cascade

The floor in each degree and the first capped scale are kept exact.
The resulting positive envelope applies on the entire spectral
interval, including the small base interval and final capped shell.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Finset Polynomial MeasureTheory
namespace TruthMines.Results.YangMills4DMassGap

def cascadeDecayRate (c ε : ℝ) : ℝ :=
  (ε*Real.sqrt c/4)/(Real.sqrt 2*Real.sqrt (Real.sqrt c))

theorem cascadeDecayRate_pos {c ε:ℝ} (hc:0<c)(hε:0<ε):0<cascadeDecayRate c ε:=by
  unfold cascadeDecayRate
  positivity

def cascadeDecayPrefactor (c ε:ℝ):ℝ:=
  max 2 (Real.exp (cascadeDecayRate c ε*Real.sqrt (Real.sqrt c)))

theorem cascadeDecayPrefactor_nonneg (c ε:ℝ):0≤cascadeDecayPrefactor c ε:=
  (by norm_num : (0:ℝ)≤2).trans (le_max_left _ _)

private theorem sqrt_four_pow (k:ℕ):Real.sqrt ((4:ℝ)^k)=(2:ℝ)^k:=by
  rw [show (4:ℝ)^k=((2:ℝ)^k)^2 by rw [←pow_mul,mul_comm k 2,pow_mul];norm_num,
    Real.sqrt_sq (by positivity)]

private theorem fourth_root_shell {c L s:ℝ}(hc:0<c)(hL:0<L)
    (k:ℕ)(hs:s≤c*4^k/L^2):
    Real.sqrt (Real.sqrt (L^2*s)) ≤ Real.sqrt (Real.sqrt c)*(Real.sqrt 2)^k := by
  have hraw:L^2*s≤c*4^k:=by
    nlinarith [(le_div_iff₀ (sq_pos_of_pos hL)).mp hs]
  calc
    _ ≤ Real.sqrt (Real.sqrt (c*4^k)) := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hraw)
    _ = _ := by
      rw [Real.sqrt_mul hc.le,sqrt_four_pow,Real.sqrt_mul (Real.sqrt_nonneg _),
        ←sqrtTwo_pow_sq k,Real.sqrt_sq (by positivity)]

/-- The actual normalized cascade has a uniform fourth-root exponential
envelope. No low-spectral-mass hypothesis is used here. -/
theorem cascadePolynomial_square_fourthRoot_le {c ε L:ℝ}
    (hc:0<c)(hε:0<ε)(hL:0<L)(hscale:c/L^2≤1/2)
    {K:ℕ}(hK:cascadeFirstCap c L K){s:ℝ}(hs:s∈Icc (0:ℝ) 1):
    |(cascadePolynomial c ε L K).eval (1-s)|^2 ≤
      cascadeDecayPrefactor c ε *
        Real.exp (-(cascadeDecayRate c ε)*Real.sqrt (Real.sqrt (L^2*s))) := by
  let b:=cascadeDecayRate c ε
  let v:=Real.sqrt (Real.sqrt (L^2*s))
  let G:=|(cascadePolynomial c ε L K).eval (1-s)|
  have hb:0<b:=cascadeDecayRate_pos hc hε
  have hG: G≤1:=cascadePolynomial_abs_le_one hc hL ε K
    (q:=1-s) (by linarith [hs.2]) (by linarith [hs.1])
  have hG2:G^2≤G:=by dsimp [G] at *;nlinarith [abs_nonneg ((cascadePolynomial c ε L K).eval (1-s))]
  change G^2≤cascadeDecayPrefactor c ε*Real.exp (-b*v)
  by_cases hb0:s≤cascadeDelta c L 0
  · have hx:s≤c*4^0/L^2:=hb0.trans (min_le_right _ _)
    have hv: v≤Real.sqrt (Real.sqrt c):=by
      simpa only [pow_zero,mul_one] using fourth_root_shell hc hL 0 hx
    have hP:Real.exp (b*v)≤cascadeDecayPrefactor c ε:=
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv hb.le)).trans (le_max_right _ _)
    calc
      G^2 ≤ 1 := hG2.trans hG
      _ = Real.exp (b*v)*Real.exp (-b*v) := by rw [←Real.exp_add];simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hP (Real.exp_pos _).le
  · obtain ⟨k,hk,hks⟩:=cascadeShell_cover hc hL hK (lt_of_not_ge hb0) hs.2
    have hv : v≤Real.sqrt (Real.sqrt c)*(Real.sqrt 2)^(k+1):=
      fourth_root_shell hc hL (k+1) (hks.2.trans (min_le_right _ _))
    have hB : b*v≤(cascadeDegree ε L k:ℝ)*Real.sqrt (cascadeDelta c L k):=by
      calc
        _ ≤ b*(Real.sqrt (Real.sqrt c)*(Real.sqrt 2)^(k+1)):=
          mul_le_mul_of_nonneg_left hv hb.le
        _ = ε*Real.sqrt c/4*(Real.sqrt 2)^k:=by
          unfold b cascadeDecayRate
          rw [pow_succ]
          field_simp [(Real.sqrt_pos.2 hc).ne',(Real.sqrt_pos.2 (Real.sqrt_pos.2 hc)).ne',
            (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne']
        _ ≤ _ := cascade_shell_exponent hc hε hL hscale hK hk
    have hShell:=cascadePolynomial_abs_le_shell hc hL ε hk (q:=1-s)
      (by linarith [hs.2]) (by linarith [hks.1])
    calc
      G^2 ≤ G:=hG2
      _ ≤ 2*Real.exp (-(cascadeDegree ε L k:ℝ)*Real.sqrt (cascadeDelta c L k)):=hShell
      _ ≤ 2*Real.exp (-b*v):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
      _ ≤ _:=mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

end TruthMines.Results.YangMills4DMassGap
