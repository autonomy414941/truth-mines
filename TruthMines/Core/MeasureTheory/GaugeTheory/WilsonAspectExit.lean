module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonAspectTable
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonExitGeometry
import Mathlib.Tactic

/-!
# The full range of sides for a Wilson exit at time 3

The long path delivers the rate on sides at least 100 times the block size.
Earlier prefixes and short extensions bridge the remaining spatial sizes.
Only the original Wilson transfer is used to change the periods.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory

namespace WilsonShapeTwo.Aspect
open IntegerTest
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ThermalTransfer

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

variable {N k t L : ℕ} [NeZero k] [NeZero t] [NeZero L] {r x β : ℝ}

theorem band (hβ : 0 ≤ β) (ht : t ≤ 50) (hx : 0 ≤ x) (hx' : x ≤ 0.033)
    (h : test N β k t (2*t) (2*t) (2*t) (2*t) x) (hr : 0 ≤ r)
    (hrt : r*↑(2*(25*k)) ≤ 0.276) (hL : 2*(t*k) ≤ L) (hU : L*5 ≤ 2*(t*k)*9) :
    Anchor N hβ L (Real.exp (-r)) := by
  have h₀ := (close hx h).trans (show 2*x ≤ 0.066 by linarith only [hx'])
  have he : Real.exp 0.066 ≤ 1 + twoMode 0.035 := by
    apply (Real.exp_bound' (x := 0.066) (by norm_num) (by norm_num) (n := 5) (by decide)).trans
    norm_num [twoMode, Finset.sum_range_succ, Nat.factorial]
  have hd := select hβ (by norm_num : (0.035 : ℝ) < 1) (input_of_seam h₀ he)
  have hs := hd.mono (show (0.035:ℝ) ≤ 0.035*1 by norm_num)
  have h₁ : Slope 5 9 0.035 0.067 := by norm_num [Slope, twoMode]
  have h₂ : Slope 5 9 0.067 0.135 := by norm_num [Slope, twoMode]
  have h₃ : Slope 5 9 0.135 0.32 := by norm_num [Slope, twoMode]
  have h₄ := hs.side_scaled (by decide) (by decide) hL hU zero_le_one le_rfl h₁
  have h₅ := h₄.side_scaled (by decide) (by decide) hL hU zero_le_one le_rfl h₂
  have h₆ := h₅.side_scaled (by decide) (by decide) hL hU zero_le_one le_rfl h₃
  refine ⟨t*k, NeZero.pos _, hL, h₆.mono ?_⟩
  have htk : t*k ≤ 2*(25*k) := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right k ht
  have hp := (mul_le_mul_of_nonneg_left
    (show (↑(t*k) : ℝ) ≤ ↑(2*(25*k)) by exact_mod_cast htk) hr).trans hrt
  rw [← Real.exp_nat_mul]
  linarith only [hp, Real.add_one_le_exp ((↑(t*k) : ℝ)*(-r))]

theorem path3 : check 10000000000 3 6 319168775 3 5 160714041
    (route.take 1) = true := by
  decide +kernel

theorem path5 : check 10000000000 5 10 321088966 3 5 160714041
    (route.take 7) = true := by
  decide +kernel

theorem path9 : check 10000000000 9 18 312373118 3 5 160714041
    ((route.take 18) ++
    [.space 18 312373118 ⟨272684717,291769319,6501934,11095250,7435695,12607542,8512933,14341871⟩]) = true := by
  decide +kernel

theorem path16 : check 10000000000 16 32 286151964 3 5 160714041
    ((route.take 37) ++
    [.space 30 227985456 ⟨209940980,218753838,6616312,9094969,7143849,9798728,7716438,10561041⟩,
     .space 31 256163459 ⟨236973197,246358936,6583321,8965223,7095446,9642522,7650038,10374561⟩,
     .space 32 286151964 ⟨265751622,275741185,6561971,8859763,7062392,9516384,7603320,10224832⟩]) = true := by
  decide +kernel

theorem path28 : check 10000000000 28 56 233141790 3 5 160714041
    ((route.take 69) ++
    [.space 50 156793474 ⟨149194705,152941308,5244045,6368960,5480817,6651482,5729015,6947427⟩,
     .space 51 168437113 ⟨160571965,164452121,5163198,6249407,5392070,6521631,5631749,6806513⟩,
     .space 52 180494945 ⟨172354021,176372285,5084422,6134337,5306188,6397321,5538225,6672301⟩,
     .space 53 192980670 ⟨184554599,188715532,5008842,6024850,5224227,6279550,5449418,6545672⟩,
     .space 54 205907965 ⟨197187419,201495575,4937315,5921748,5146983,6169030,5366052,6427235⟩,
     .space 55 219290472 ⟨210266172,214726093,4870485,5825605,5075045,6066256,5288654,6317397⟩,
     .space 56 233141790 ⟨223804503,228420719,4808831,5736816,5008845,5971557,5217602,6216409⟩]) = true := by
  decide +kernel

theorem criterion_all (hβ : 0 ≤ β)
    (h : ratio N β (3*k) (4*k) (4*k) (4*k) ≤ 1.004975^2)
    (hr : 0 ≤ r) (hs : r*↑(2*(25*k)) ≤ 0.276)
    (hL : 2*(3*k) ≤ L) : Anchor N hβ L (Real.exp (-r)) := by
  have hd : 0 < 10000000000 := by decide
  have he : 1.004975 = 1 + unit 10000000000 49750000 := by norm_num [unit]
  have h' := h
  rw [he] at h'
  have h₀ := start (l := 5) (y := 160714041) hβ hd ⟨72889621,106945444,0,14132563,2740161,23562230,5191232,40557555⟩ (by decide +kernel) h'
  by_cases h3 : L*5 ≤ 2*(3*k)*9
  · have h := apply_moves hβ hd _ path3 h₀
    exact band hβ (by decide : 3 ≤ 50) (by norm_num [unit]) (by norm_num [unit])
      h hr hs (by omega) h3
  by_cases h5 : L*5 ≤ 2*(5*k)*9
  · have h := apply_moves hβ hd _ path5 h₀
    exact band hβ (by decide : 5 ≤ 50) (by norm_num [unit]) (by norm_num [unit])
      h hr hs (by omega) h5
  by_cases h9 : L*5 ≤ 2*(9*k)*9
  · have h := apply_moves hβ hd _ path9 h₀
    exact band hβ (by decide : 9 ≤ 50) (by norm_num [unit]) (by norm_num [unit])
      h hr hs (by omega) h9
  by_cases h16 : L*5 ≤ 2*(16*k)*9
  · have h := apply_moves hβ hd _ path16 h₀
    exact band hβ (by decide : 16 ≤ 50) (by norm_num [unit]) (by norm_num [unit])
      h hr hs (by omega) h16
  by_cases h28 : L*5 ≤ 2*(28*k)*9
  · have h := apply_moves hβ hd _ path28 h₀
    exact band hβ (by decide : 28 ≤ 50) (by norm_num [unit]) (by norm_num [unit])
      h hr hs (by omega) h28
  exact criterion hβ h hr hs (by omega)

end WilsonShapeTwo.Aspect

namespace WilsonBallBridge.Geometry

open WilsonShapeTwo

/-- Only a scalar log-excess estimate is needed by this geometry. -/
theorem valid_three_wide : (adjacent 3 0.004975).Valid := by
  intro N β s _ hβ h r hr hrs L _ hL
  change Real.log (ratio N β (3*s) (4*s) (4*s) (4*s)) ≤
    Real.log ((1+0.004975)^2) at h
  have hf := (Real.log_le_log_iff (ratio_pos _ _ _ _ _ _) (by norm_num)).mp h
  change r * ↑(3*s) ≤ 0.0158 at hrs
  refine Aspect.criterion_all hβ (hf.trans (by norm_num)) hr ?_ hL
  push_cast at hrs ⊢
  linarith only [hrs]

end WilsonBallBridge.Geometry
end TruthMines.Core.MeasureTheory.GaugeTheory

