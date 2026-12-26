module

public import TruthMines.Results.AdderFourth.Regime3Base
public import TruthMines.Results.AdderFourth.Regime3CertAux
public import TruthMines.Results.AdderFourth.Regime3Cert00
public import TruthMines.Results.AdderFourth.Regime3Cert01
public import TruthMines.Results.AdderFourth.Regime3Cert02
public import TruthMines.Results.AdderFourth.Regime3Cert03
public import TruthMines.Results.AdderFourth.Regime3Cert04
public import TruthMines.Results.AdderFourth.Regime3Cert05
public import TruthMines.Results.AdderFourth.Regime3Cert06
public import TruthMines.Results.AdderFourth.Regime3Cert07
public import TruthMines.Results.AdderFourth.Regime3Cert08
public import TruthMines.Results.AdderFourth.Regime3Cert09
public import TruthMines.Results.AdderFourth.Regime3Cert10
public import TruthMines.Results.AdderFourth.Regime3Cert11
public import TruthMines.Results.AdderFourth.Regime3Cert12
public import TruthMines.Results.AdderFourth.Regime3Cert13
public import TruthMines.Results.AdderFourth.Regime3Cert14
public import TruthMines.Results.AdderFourth.Regime3Cert15
public import TruthMines.Results.AdderFourth.Regime3Cert16
public import TruthMines.Results.AdderFourth.Regime3Cert17
public import TruthMines.Results.AdderFourth.Regime3Cert18
public import TruthMines.Results.AdderFourth.Regime3Cert19
public import TruthMines.Results.AdderFourth.Regime3Cert20
public import TruthMines.Results.AdderFourth.Regime3Cert21
public import TruthMines.Results.AdderFourth.Regime3Cert22
public import TruthMines.Results.AdderFourth.Regime3Cert23
public import TruthMines.Results.AdderFourth.Regime3Cert24
public import TruthMines.Results.AdderFourth.Regime3Cert25
public import TruthMines.Results.AdderFourth.Regime3Cert26
public import TruthMines.Results.AdderFourth.Regime3Cert27
public import TruthMines.Results.AdderFourth.Regime3Cert28
public import TruthMines.Results.AdderFourth.Regime3Cert29
public import TruthMines.Results.AdderFourth.Regime3Cert30
public import TruthMines.Results.AdderFourth.Regime3Cert31

/-!
# Gu's Conjecture 5.4 for `h = 4`, all `n ≥ 0`, and `a ∈ [17/10, 2]`

Combines the analytic `a = 2` (`b = 1`) 6-point dual kernel bound `κ6_at_two` with the 32
sharded `S³ × S¹` stereographic affine-arithmetic certificates `Regime3Cert00`–`Regime3Cert31`
covering `b ∈ [7/10, 1)`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderFourth.Regime3

open Finset Function Real
open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder
open TruthMines.Results.AdderFourth

/-- For every `v : Param` with `v.b ∈ [7/10, 1]`, the 6-point imaginary-multiplier kernel `κ6 v`
is `(v.a, v.C)`-bounded and attains equality on the fair binomial vector `bin (1 / 2)`. -/
theorem κ6_bounded_regime3 (v : Param) (hb7 : (7 / 10 : ℝ) ≤ v.b) :
    (κ6 v).Bounded v.a v.C ∧ (κ6 v).Attains v.a v.C := by
  have hb1_le : v.b ≤ 1 := v.hb1
  rcases eq_or_lt_of_le hb1_le with hb_eq | hb_lt
  · exact κ6_at_two v hb_eq
  · rcases le_total v.b (86 / 100 : ℝ) with h16 | h16
    · rcases le_total v.b (78 / 100 : ℝ) with h8 | h8
      · rcases le_total v.b (74 / 100 : ℝ) with h4 | h4
        · rcases le_total v.b (72 / 100 : ℝ) with h2 | h2
          · rcases le_total v.b (71 / 100 : ℝ) with h1 | h1
            · exact regime3_step_00 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_01 v hb7 hb_lt (by linarith) (by linarith)
          · rcases le_total v.b (73 / 100 : ℝ) with h1 | h1
            · exact regime3_step_02 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_03 v hb7 hb_lt (by linarith) (by linarith)
        · rcases le_total v.b (76 / 100 : ℝ) with h2 | h2
          · rcases le_total v.b (75 / 100 : ℝ) with h1 | h1
            · exact regime3_step_04 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_05 v hb7 hb_lt (by linarith) (by linarith)
          · rcases le_total v.b (77 / 100 : ℝ) with h1 | h1
            · exact regime3_step_06 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_07 v hb7 hb_lt (by linarith) (by linarith)
      · rcases le_total v.b (82 / 100 : ℝ) with h4 | h4
        · rcases le_total v.b (80 / 100 : ℝ) with h2 | h2
          · rcases le_total v.b (79 / 100 : ℝ) with h1 | h1
            · exact regime3_step_08 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_09 v hb7 hb_lt (by linarith) (by linarith)
          · rcases le_total v.b (81 / 100 : ℝ) with h1 | h1
            · exact regime3_step_10 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_11 v hb7 hb_lt (by linarith) (by linarith)
        · rcases le_total v.b (84 / 100 : ℝ) with h2 | h2
          · rcases le_total v.b (83 / 100 : ℝ) with h1 | h1
            · exact regime3_step_12 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_13 v hb7 hb_lt (by linarith) (by linarith)
          · rcases le_total v.b (85 / 100 : ℝ) with h1 | h1
            · exact regime3_step_14 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_15 v hb7 hb_lt (by linarith) (by linarith)
    · rcases le_total v.b (94 / 100 : ℝ) with h8 | h8
      · rcases le_total v.b (90 / 100 : ℝ) with h4 | h4
        · rcases le_total v.b (88 / 100 : ℝ) with h2 | h2
          · rcases le_total v.b (87 / 100 : ℝ) with h1 | h1
            · exact regime3_step_16 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_17 v hb7 hb_lt (by linarith) (by linarith)
          · rcases le_total v.b (89 / 100 : ℝ) with h1 | h1
            · exact regime3_step_18 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_19 v hb7 hb_lt (by linarith) (by linarith)
        · rcases le_total v.b (92 / 100 : ℝ) with h2 | h2
          · rcases le_total v.b (91 / 100 : ℝ) with h1 | h1
            · exact regime3_step_20 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_21 v hb7 hb_lt (by linarith) (by linarith)
          · rcases le_total v.b (93 / 100 : ℝ) with h1 | h1
            · exact regime3_step_22 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_23 v hb7 hb_lt (by linarith) (by linarith)
      · rcases le_total v.b (98 / 100 : ℝ) with h4 | h4
        · rcases le_total v.b (96 / 100 : ℝ) with h2 | h2
          · rcases le_total v.b (95 / 100 : ℝ) with h1 | h1
            · exact regime3_step_24 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_25 v hb7 hb_lt (by linarith) (by linarith)
          · rcases le_total v.b (97 / 100 : ℝ) with h1 | h1
            · exact regime3_step_26 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_27 v hb7 hb_lt (by linarith) (by linarith)
        · rcases le_total v.b (198 / 200 : ℝ) with h2 | h2
          · rcases le_total v.b (197 / 200 : ℝ) with h1 | h1
            · exact regime3_step_28 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_29 v hb7 hb_lt (by linarith) (by linarith)
          · rcases le_total v.b (199 / 200 : ℝ) with h1 | h1
            · exact regime3_step_30 v hb7 hb_lt (by linarith) (by linarith)
            · exact regime3_step_31 v hb7 hb_lt (by linarith) (by linarith)

/-- Sharp binomial power-sum lower bound for 4-fold integer convolution on `a ∈ [17/10, 2]`. -/
theorem power_sum_lower_regime3 {n : ℕ} {a : ℝ}
    (ha_lo : (17 / 10 : ℝ) ≤ a) (ha_hi : a ≤ 2) (p : Law (Word n)) :
    binPowers 4 a (1 / 2) ^ n ≤ ∑ s, mass (weights (fun _ : Fin 4 ↦ p)) s ^ a := by
  let v : Param := ⟨a - 1, by linarith, by linarith⟩
  have hva : v.a = a := by unfold Param.a; simp [v]
  obtain ⟨hbound, hatt⟩ := κ6_bounded_regime3 v (by simp [v]; linarith)
  rw [← hva]
  exact (κ6 v).power_sum_lower_of_kernel v.a_gt_one v.a_le_two v.C_pos hbound hatt p

end TruthMines.Results.AdderFourth.Regime3
