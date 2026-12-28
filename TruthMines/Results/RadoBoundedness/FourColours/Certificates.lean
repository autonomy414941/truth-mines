module

public import Mathlib.Tactic.NormNum.Prime
public import TruthMines.Results.RadoBoundedness.FourColours.PadicClass
public import TruthMines.Results.RadoBoundedness.FourColours.LogClass

/-!
# Four Colours for Each Equation with Coefficients up to 8

This file is written by `experiments/rado-three-variable-lower/gen_lean.py` from
`experiments/rado-three-variable-lower/certificates.jsonl`; change the generator, not this file.

For each equation `a x + b y = c z` with `1 ≤ a ≤ b ≤ 8`, `1 ≤ c ≤ 8`, `gcd(a, b, c) = 1`,
`a ≠ c`, `b ≠ c` and `a + b ≠ c` there is a theorem `fourGood_a_b_c : FourGood a b c`. The
arguments of `fourGood_of_padicCheck` are `p m k va a' vb b' vc c' binv cinv` and the colour table
(see `PadicClass`); Lean's kernel evaluates the test. `certTriples` lists the equations and
`certTriples_allFourGood` collects the theorems, including the four proved in `LogClass`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.RadoBoundedness

theorem fourGood_1_1_3 : FourGood 1 1 3 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 1 0 3 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_1_4 : FourGood 1 1 4 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 1 0 4 1 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_1_5 : FourGood 1 1 5 :=
  fourGood_of_padicCheck 5 2 1 0 1 0 1 1 1 1 1
    [0, 0, 3, 2, 3, 0, 1, 2, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_1_1_6 : FourGood 1 1 6 :=
  fourGood_of_padicCheck 3 2 1 0 1 0 1 1 2 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_1_7 : FourGood 1 1 7 :=
  fourGood_of_padicCheck 2 1 3 0 1 0 1 0 7 1 7
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_1_8 : FourGood 1 1 8 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 1 0 8 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_2_4 : FourGood 1 2 4 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 2 0 4 3 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_2_5 : FourGood 1 2 5 :=
  fourGood_of_padicCheck 5 2 1 0 1 0 2 1 1 3 1
    [0, 0, 3, 3, 2, 0, 2, 1, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_1_2_7 : FourGood 1 2 7 :=
  fourGood_of_padicCheck 2 1 3 0 1 1 1 0 7 1 7
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_2_8 : FourGood 1 2 8 :=
  fourGood_of_padicCheck 2 4 1 0 1 1 1 3 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_3_2 : FourGood 1 3 2 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 3 0 2 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_3_5 : FourGood 1 3 5 :=
  fourGood_of_padicCheck 3 2 1 0 1 1 1 0 5 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_3_6 : FourGood 1 3 6 :=
  fourGood_of_padicCheck 3 2 1 0 1 1 1 1 2 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_3_7 : FourGood 1 3 7 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 3 0 7 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_3_8 : FourGood 1 3 8 :=
  fourGood_of_padicCheck 3 2 1 0 1 1 1 0 8 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_4_2 : FourGood 1 4 2 :=
  fourGood_of_padicCheck 2 3 1 0 1 2 1 1 1 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_1_4_3 : FourGood 1 4 3 :=
  fourGood_of_padicCheck 2 2 2 0 1 2 1 0 3 1 3
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_4_6 : FourGood 1 4 6 :=
  fourGood_of_padicCheck 2 3 1 0 1 2 1 1 3 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_1_4_7 : FourGood 1 4 7 :=
  fourGood_of_padicCheck 2 1 3 0 1 2 1 0 7 1 7
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_4_8 : FourGood 1 4 8 :=
  fourGood_of_padicCheck 2 4 1 0 1 2 1 3 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_5_2 : FourGood 1 5 2 :=
  fourGood_of_padicCheck 5 2 1 0 1 1 1 0 2 1 3
    [0, 0, 3, 3, 0, 0, 1, 2, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_5_3 : FourGood 1 5 3 :=
  fourGood_of_padicCheck 5 1 1 0 1 1 1 0 3 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_5_4 : FourGood 1 5 4 :=
  fourGood_of_padicCheck 5 1 1 0 1 1 1 0 4 1 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_5_7 : FourGood 1 5 7 :=
  fourGood_of_padicCheck 2 2 2 0 1 0 5 0 7 1 3
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_5_8 : FourGood 1 5 8 :=
  fourGood_of_padicCheck 5 1 1 0 1 1 1 0 8 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_6_2 : FourGood 1 6 2 :=
  fourGood_of_padicCheck 3 2 1 0 1 1 2 0 2 2 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_6_3 : FourGood 1 6 3 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 6 0 3 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_6_4 : FourGood 1 6 4 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 6 0 4 1 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_6_5 : FourGood 1 6 5 :=
  fourGood_of_padicCheck 3 2 1 0 1 1 2 0 5 2 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_6_8 : FourGood 1 6 8 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 6 0 8 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_7_2 : FourGood 1 7 2 :=
  fourGood_of_padicCheck 13 1 1 0 1 0 7 0 2 2 7
    [0, 0, 1, 0, 2, 1, 1, 3, 3, 0, 2, 3, 2] (by norm_num) (by decide +kernel)

theorem fourGood_1_7_3 : FourGood 1 7 3 :=
  fourGood_of_padicCheck 3 2 1 0 1 0 7 1 1 1 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_7_4 : FourGood 1 7 4 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 7 0 4 3 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_7_5 : FourGood 1 7 5 :=
  fourGood_of_padicCheck 5 2 1 0 1 0 7 1 1 3 1
    [0, 0, 3, 3, 2, 0, 2, 1, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_1_7_6 : FourGood 1 7 6 :=
  fourGood_of_padicCheck 3 2 1 0 1 0 7 1 2 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_8_2 : FourGood 1 8 2 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 8 0 2 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_8_4 : FourGood 1 8 4 :=
  fourGood_of_padicCheck 2 4 1 0 1 3 1 2 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_8_5 : FourGood 1 8 5 :=
  fourGood_of_padicCheck 5 2 1 0 1 0 8 1 1 2 1
    [0, 0, 3, 3, 0, 0, 1, 2, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_8_6 : FourGood 1 8 6 :=
  fourGood_of_padicCheck 2 4 1 0 1 3 1 1 3 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_1_8_7 : FourGood 1 8 7 :=
  fourGood_of_padicCheck 5 1 1 0 1 0 8 0 7 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_2_1 : FourGood 2 2 1 :=
  fourGood_of_padicCheck 5 1 1 0 2 0 2 0 1 3 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_2_3 : FourGood 2 2 3 :=
  fourGood_of_padicCheck 5 1 1 0 2 0 2 0 3 3 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_2_5 : FourGood 2 2 5 :=
  fourGood_of_padicCheck 5 1 1 0 2 0 2 1 1 3 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_2_7 : FourGood 2 2 7 :=
  fourGood_of_padicCheck 2 1 3 1 1 1 1 0 7 1 7
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_3_1 : FourGood 2 3 1 :=
  fourGood_of_padicCheck 3 2 1 0 2 1 1 0 1 1 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_3_4 : FourGood 2 3 4 :=
  fourGood_of_padicCheck 2 3 1 1 1 0 3 2 1 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_2_3_6 : FourGood 2 3 6 :=
  fourGood_of_padicCheck 3 2 1 0 2 1 1 1 2 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_3_7 : FourGood 2 3 7 :=
  fourGood_of_padicCheck 3 2 1 0 2 1 1 0 7 1 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_3_8 : FourGood 2 3 8 :=
  fourGood_of_padicCheck 2 4 1 1 1 0 3 3 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_4_1 : FourGood 2 4 1 :=
  fourGood_of_padicCheck 2 3 1 1 1 2 1 0 1 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_2_4_3 : FourGood 2 4 3 :=
  fourGood_of_padicCheck 5 1 1 0 2 0 4 0 3 4 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_4_5 : FourGood 2 4 5 :=
  fourGood_of_padicCheck 2 3 1 1 1 2 1 0 5 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_2_4_7 : FourGood 2 4 7 :=
  fourGood_of_padicCheck 2 3 1 1 1 2 1 0 7 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_2_5_1 : FourGood 2 5 1 :=
  fourGood_of_padicCheck 5 2 1 0 2 1 1 0 1 1 1
    [0, 0, 3, 3, 0, 0, 1, 2, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_5_3 : FourGood 2 5 3 :=
  fourGood_of_padicCheck 3 2 1 0 2 0 5 1 1 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_5_4 : FourGood 2 5 4 :=
  fourGood_of_padicCheck 5 1 1 0 2 1 1 0 4 1 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_5_6 : FourGood 2 5 6 :=
  fourGood_of_padicCheck 3 2 1 0 2 0 5 1 2 2 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_5_8 : FourGood 2 5 8 :=
  fourGood_of_padicCheck 2 4 1 1 1 0 5 3 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_6_1 : FourGood 2 6 1 :=
  fourGood_of_padicCheck 3 2 1 0 2 1 2 0 1 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_6_3 : FourGood 2 6 3 :=
  fourGood_of_padicCheck 3 2 1 0 2 1 2 1 1 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_6_5 : FourGood 2 6 5 :=
  fourGood_of_padicCheck 5 2 1 0 2 0 6 1 1 1 1
    [0, 0, 3, 3, 2, 0, 2, 1, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_2_6_7 : FourGood 2 6 7 :=
  fourGood_of_padicCheck 3 2 1 0 2 1 2 0 7 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_7_1 : FourGood 2 7 1 :=
  fourGood_of_padicCheck 5 1 1 0 2 0 7 0 1 3 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_7_3 : FourGood 2 7 3 :=
  fourGood_of_padicCheck 5 1 1 0 2 0 7 0 3 3 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_7_4 : FourGood 2 7 4 :=
  fourGood_of_padicCheck 2 3 1 1 1 0 7 2 1 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_2_7_5 : FourGood 2 7 5 :=
  fourGood_of_padicCheck 5 1 1 0 2 0 7 1 1 3 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_7_6 : FourGood 2 7 6 :=
  fourGood_of_padicCheck 5 1 1 0 2 0 7 0 6 3 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_7_8 : FourGood 2 7 8 :=
  fourGood_of_padicCheck 5 1 1 0 2 0 7 0 8 3 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_8_1 : FourGood 2 8 1 :=
  fourGood_of_padicCheck 2 4 1 1 1 3 1 0 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_8_3 : FourGood 2 8 3 :=
  fourGood_of_padicCheck 2 4 1 1 1 3 1 0 3 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_8_5 : FourGood 2 8 5 :=
  fourGood_of_padicCheck 2 4 1 1 1 3 1 0 5 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_2_8_7 : FourGood 2 8 7 :=
  fourGood_of_padicCheck 2 1 3 1 1 3 1 0 7 1 7
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_3_1 : FourGood 3 3 1 :=
  fourGood_of_padicCheck 2 2 2 0 3 0 3 0 1 3 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_3_2 : FourGood 3 3 2 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 3 0 2 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_3_4 : FourGood 3 3 4 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 3 0 4 2 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_3_5 : FourGood 3 3 5 :=
  fourGood_of_padicCheck 2 1 3 0 3 0 3 0 5 3 5
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_3_7 : FourGood 3 3 7 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 3 0 7 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_3_8 : FourGood 3 3 8 :=
  fourGood_of_padicCheck 3 2 1 1 1 1 1 0 8 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_4_1 : FourGood 3 4 1 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 4 0 1 4 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_4_2 : FourGood 3 4 2 :=
  fourGood_of_padicCheck 2 3 1 0 3 2 1 1 1 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_3_4_5 : FourGood 3 4 5 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 4 1 1 4 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_4_6 : FourGood 3 4 6 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 4 0 6 4 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_4_8 : FourGood 3 4 8 :=
  fourGood_of_padicCheck 2 4 1 0 3 2 1 3 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_5_1 : FourGood 3 5 1 :=
  fourGood_of_padicCheck 3 2 1 1 1 0 5 0 1 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_5_2 : FourGood 3 5 2 :=
  fourGood_of_padicCheck 5 1 1 0 3 1 1 0 2 1 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_5_4 : FourGood 3 5 4 :=
  fourGood_of_padicCheck 3 2 1 1 1 0 5 0 4 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_5_6 : FourGood 3 5 6 :=
  fourGood_of_padicCheck 3 2 1 1 1 0 5 1 2 2 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_5_7 : FourGood 3 5 7 :=
  fourGood_of_padicCheck 5 1 1 0 3 1 1 0 7 1 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_6_2 : FourGood 3 6 2 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 6 0 2 1 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_6_4 : FourGood 3 6 4 :=
  fourGood_of_padicCheck 2 3 1 0 3 1 3 2 1 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_3_6_5 : FourGood 3 6 5 :=
  fourGood_of_padicCheck 2 1 3 0 3 1 3 0 5 3 5
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_6_7 : FourGood 3 6 7 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 6 0 7 1 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_6_8 : FourGood 3 6 8 :=
  fourGood_of_padicCheck 2 4 1 0 3 1 3 3 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_7_1 : FourGood 3 7 1 :=
  fourGood_of_padicCheck 2 2 2 0 3 0 7 0 1 3 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_7_2 : FourGood 3 7 2 :=
  fourGood_of_padicCheck 3 2 1 1 1 0 7 0 2 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_7_4 : FourGood 3 7 4 :=
  fourGood_of_padicCheck 2 2 2 0 3 0 7 2 1 3 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_7_5 : FourGood 3 7 5 :=
  fourGood_of_padicCheck 2 2 2 0 3 0 7 0 5 3 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_7_6 : FourGood 3 7 6 :=
  fourGood_of_padicCheck 3 2 1 1 1 0 7 1 2 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_7_8 : FourGood 3 7 8 :=
  fourGood_of_padicCheck 3 2 1 1 1 0 7 0 8 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_8_1 : FourGood 3 8 1 :=
  fourGood_of_padicCheck 3 2 1 1 1 0 8 0 1 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_8_2 : FourGood 3 8 2 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 8 0 2 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_8_4 : FourGood 3 8 4 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 8 0 4 2 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_8_5 : FourGood 3 8 5 :=
  fourGood_of_padicCheck 5 2 1 0 3 0 8 1 1 2 1
    [0, 0, 3, 2, 3, 0, 1, 2, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_3_8_6 : FourGood 3 8 6 :=
  fourGood_of_padicCheck 2 4 1 0 3 3 1 1 3 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_3_8_7 : FourGood 3 8 7 :=
  fourGood_of_padicCheck 5 1 1 0 3 0 8 0 7 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_4_1 : FourGood 4 4 1 :=
  fourGood_of_padicCheck 5 1 1 0 4 0 4 0 1 4 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_4_3 : FourGood 4 4 3 :=
  fourGood_of_padicCheck 2 2 2 2 1 2 1 0 3 1 3
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_4_5 : FourGood 4 4 5 :=
  fourGood_of_padicCheck 5 1 1 0 4 0 4 1 1 4 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_4_7 : FourGood 4 4 7 :=
  fourGood_of_padicCheck 5 1 1 0 4 0 4 0 7 4 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_5_1 : FourGood 4 5 1 :=
  fourGood_of_padicCheck 5 2 1 0 4 1 1 0 1 1 1
    [0, 0, 3, 2, 3, 0, 1, 2, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_4_5_2 : FourGood 4 5 2 :=
  fourGood_of_padicCheck 2 3 1 2 1 0 5 1 1 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_5_3 : FourGood 4 5 3 :=
  fourGood_of_padicCheck 2 2 2 2 1 0 5 0 3 1 3
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_5_6 : FourGood 4 5 6 :=
  fourGood_of_padicCheck 2 3 1 2 1 0 5 1 3 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_5_7 : FourGood 4 5 7 :=
  fourGood_of_padicCheck 2 2 2 2 1 0 5 0 7 1 3
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_5_8 : FourGood 4 5 8 :=
  fourGood_of_padicCheck 2 4 1 2 1 0 5 3 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_6_1 : FourGood 4 6 1 :=
  fourGood_of_padicCheck 2 3 1 2 1 1 3 0 1 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_6_3 : FourGood 4 6 3 :=
  fourGood_of_padicCheck 2 3 1 2 1 1 3 0 3 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_6_5 : FourGood 4 6 5 :=
  fourGood_of_padicCheck 2 3 1 2 1 1 3 0 5 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_6_7 : FourGood 4 6 7 :=
  fourGood_of_padicCheck 2 3 1 2 1 1 3 0 7 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_7_1 : FourGood 4 7 1 :=
  fourGood_of_padicCheck 2 4 2 2 1 0 7 0 1 3 1
    [0, 0, 0, 3, 0, 2, 0, 1, 0, 3, 0, 0, 0, 1, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_7_2 : FourGood 4 7 2 :=
  fourGood_of_padicCheck 2 3 1 2 1 0 7 1 1 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_7_3 : FourGood 4 7 3 :=
  fourGood_of_padicCheck 5 1 1 0 4 0 7 0 3 3 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_7_5 : FourGood 4 7 5 :=
  fourGood_of_padicCheck 2 4 2 2 1 0 7 0 5 3 1
    [0, 0, 0, 3, 0, 2, 0, 1, 0, 3, 0, 0, 0, 1, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_7_6 : FourGood 4 7 6 :=
  fourGood_of_padicCheck 2 3 1 2 1 0 7 1 3 1 1
    [0, 0, 0, 3, 0, 2] (by norm_num) (by decide +kernel)

theorem fourGood_4_7_8 : FourGood 4 7 8 :=
  fourGood_of_padicCheck 5 1 1 0 4 0 7 0 8 3 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_8_1 : FourGood 4 8 1 :=
  fourGood_of_padicCheck 5 1 1 0 4 0 8 0 1 2 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_8_3 : FourGood 4 8 3 :=
  fourGood_of_padicCheck 2 4 1 2 1 3 1 0 3 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_8_5 : FourGood 4 8 5 :=
  fourGood_of_padicCheck 5 1 1 0 4 0 8 1 1 2 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_4_8_7 : FourGood 4 8 7 :=
  fourGood_of_padicCheck 2 1 3 2 1 3 1 0 7 1 7
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_5_1 : FourGood 5 5 1 :=
  fourGood_of_padicCheck 5 2 1 1 1 1 1 0 1 1 1
    [0, 0, 3, 2, 3, 0, 1, 2, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_5_5_2 : FourGood 5 5 2 :=
  fourGood_of_padicCheck 7 1 1 0 5 0 5 0 2 3 4
    [0, 0, 3, 2, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_5_3 : FourGood 5 5 3 :=
  fourGood_of_padicCheck 5 1 1 1 1 1 1 0 3 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_5_4 : FourGood 5 5 4 :=
  fourGood_of_padicCheck 5 1 1 1 1 1 1 0 4 1 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_5_6 : FourGood 5 5 6 :=
  fourGood_of_padicCheck 2 1 3 0 5 0 5 1 3 5 3
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_5_7 : FourGood 5 5 7 :=
  fourGood_of_padicCheck 2 2 2 0 5 0 5 0 7 1 3
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_5_8 : FourGood 5 5 8 :=
  fourGood_of_padicCheck 5 1 1 1 1 1 1 0 8 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_6_1 : FourGood 5 6 1 :=
  fourGood_of_padicCheck 3 2 1 0 5 1 2 0 1 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_6_2 : FourGood 5 6 2 :=
  fourGood_of_padicCheck 5 2 1 1 1 0 6 0 2 1 3
    [0, 0, 3, 3, 0, 0, 1, 2, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_6_3 : FourGood 5 6 3 :=
  fourGood_of_padicCheck 5 1 1 1 1 0 6 0 3 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_6_4 : FourGood 5 6 4 :=
  fourGood_of_padicCheck 5 1 1 1 1 0 6 0 4 1 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_6_7 : FourGood 5 6 7 :=
  fourGood_of_padicCheck 3 2 1 0 5 1 2 0 7 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_6_8 : FourGood 5 6 8 :=
  fourGood_of_padicCheck 5 1 1 1 1 0 6 0 8 1 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_7_1 : FourGood 5 7 1 :=
  fourGood_of_padicCheck 5 2 1 1 1 0 7 0 1 3 1
    [0, 0, 3, 3, 0, 0, 1, 2, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_7_2 : FourGood 5 7 2 :=
  fourGood_of_padicCheck 7 2 1 0 5 1 1 0 2 1 4
    [0, 0, 3, 3, 2, 2, 3, 0, 1, 1, 0, 1, 2, 0] (by norm_num) (by decide +kernel)

theorem fourGood_5_7_3 : FourGood 5 7 3 :=
  fourGood_of_padicCheck 5 2 1 1 1 0 7 0 3 3 2
    [0, 0, 3, 2, 3, 0, 1, 2, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_5_7_4 : FourGood 5 7 4 :=
  fourGood_of_padicCheck 5 1 1 1 1 0 7 0 4 3 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_7_6 : FourGood 5 7 6 :=
  fourGood_of_padicCheck 5 2 1 1 1 0 7 0 6 3 1
    [0, 0, 3, 3, 0, 0, 1, 2, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_7_8 : FourGood 5 7 8 :=
  fourGood_of_padicCheck 5 2 1 1 1 0 7 0 8 3 2
    [0, 0, 3, 2, 3, 0, 1, 2, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_5_8_1 : FourGood 5 8 1 :=
  fourGood_of_padicCheck 5 2 1 1 1 0 8 0 1 2 1
    [0, 0, 3, 3, 2, 0, 2, 1, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_5_8_2 : FourGood 5 8 2 :=
  fourGood_of_padicCheck 5 1 1 1 1 0 8 0 2 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_8_3 : FourGood 5 8 3 :=
  fourGood_of_padicCheck 3 2 1 0 5 0 8 1 1 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_8_4 : FourGood 5 8 4 :=
  fourGood_of_padicCheck 2 4 1 0 5 3 1 2 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_8_6 : FourGood 5 8 6 :=
  fourGood_of_padicCheck 2 4 1 0 5 3 1 1 3 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_5_8_7 : FourGood 5 8 7 :=
  fourGood_of_padicCheck 5 1 1 1 1 0 8 0 7 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_6_1 : FourGood 6 6 1 :=
  fourGood_of_padicCheck 3 2 1 1 2 1 2 0 1 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_6_5 : FourGood 6 6 5 :=
  fourGood_of_padicCheck 2 1 3 1 3 1 3 0 5 3 5
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_6_7 : FourGood 6 6 7 :=
  fourGood_of_padicCheck 3 2 1 1 2 1 2 0 7 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_7_1 : FourGood 6 7 1 :=
  fourGood_of_padicCheck 2 2 3 1 3 0 7 0 1 7 1
    [0, 0, 0, 3, 0, 2, 0, 1, 0, 2, 0, 1, 0, 0, 0, 3] (by norm_num) (by decide +kernel)

theorem fourGood_6_7_2 : FourGood 6 7 2 :=
  fourGood_of_padicCheck 3 2 1 1 2 0 7 0 2 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_7_3 : FourGood 6 7 3 :=
  fourGood_of_padicCheck 3 2 1 1 2 0 7 1 1 1 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_7_4 : FourGood 6 7 4 :=
  fourGood_of_padicCheck 5 1 1 0 6 0 7 0 4 3 4
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_7_5 : FourGood 6 7 5 :=
  fourGood_of_padicCheck 3 2 1 1 2 0 7 0 5 1 2
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_7_8 : FourGood 6 7 8 :=
  fourGood_of_padicCheck 2 4 1 1 3 0 7 3 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_8_1 : FourGood 6 8 1 :=
  fourGood_of_padicCheck 2 4 1 1 3 3 1 0 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_8_3 : FourGood 6 8 3 :=
  fourGood_of_padicCheck 2 4 1 1 3 3 1 0 3 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_8_5 : FourGood 6 8 5 :=
  fourGood_of_padicCheck 2 4 1 1 3 3 1 0 5 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_6_8_7 : FourGood 6 8 7 :=
  fourGood_of_padicCheck 5 1 1 0 6 0 8 0 7 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_7_1 : FourGood 7 7 1 :=
  fourGood_of_padicCheck 5 1 1 0 7 0 7 0 1 3 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_7_2 : FourGood 7 7 2 :=
  fourGood_of_padicCheck 2 1 3 0 7 0 7 1 1 7 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_7_3 : FourGood 7 7 3 :=
  fourGood_of_padicCheck 5 1 1 0 7 0 7 0 3 3 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_7_4 : FourGood 7 7 4 :=
  fourGood_of_padicCheck 2 1 3 0 7 0 7 2 1 7 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_7_5 : FourGood 7 7 5 :=
  fourGood_of_padicCheck 5 1 1 0 7 0 7 1 1 3 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_7_6 : FourGood 7 7 6 :=
  fourGood_of_padicCheck 5 1 1 0 7 0 7 0 6 3 1
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_7_8 : FourGood 7 7 8 :=
  fourGood_of_padicCheck 5 1 1 0 7 0 7 0 8 3 2
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_8_2 : FourGood 7 8 2 :=
  fourGood_of_padicCheck 2 4 1 0 7 3 1 1 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_8_3 : FourGood 7 8 3 :=
  fourGood_of_padicCheck 7 2 1 1 1 0 8 0 3 1 5
    [0, 0, 0, 3, 0, 3, 3, 0, 2, 2, 1, 2, 1, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_8_4 : FourGood 7 8 4 :=
  fourGood_of_padicCheck 2 4 1 0 7 3 1 2 1 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_8_5 : FourGood 7 8 5 :=
  fourGood_of_padicCheck 7 2 1 1 1 0 8 0 5 1 3
    [0, 0, 0, 3, 0, 3, 3, 0, 2, 2, 1, 2, 1, 1] (by norm_num) (by decide +kernel)

theorem fourGood_7_8_6 : FourGood 7 8 6 :=
  fourGood_of_padicCheck 2 4 1 0 7 3 1 1 3 1 1
    [0, 0, 0, 3, 0, 2, 0, 1] (by norm_num) (by decide +kernel)

theorem fourGood_8_8_1 : FourGood 8 8 1 :=
  fourGood_of_padicCheck 3 2 2 0 8 0 8 0 1 8 1
    [0, 0, 0, 0, 1, 2, 0, 3, 3, 0, 0, 2, 0, 2, 1, 0, 1, 3] (by norm_num) (by decide +kernel)

theorem fourGood_8_8_3 : FourGood 8 8 3 :=
  fourGood_of_padicCheck 3 2 1 0 8 0 8 1 1 2 1
    [0, 0, 3, 0, 2, 1] (by norm_num) (by decide +kernel)

theorem fourGood_8_8_5 : FourGood 8 8 5 :=
  fourGood_of_padicCheck 5 2 1 0 8 0 8 1 1 2 1
    [0, 0, 3, 2, 3, 0, 1, 2, 1, 0] (by norm_num) (by decide +kernel)

theorem fourGood_8_8_7 : FourGood 8 8 7 :=
  fourGood_of_padicCheck 5 1 1 0 8 0 8 0 7 2 3
    [0, 0, 3, 2, 1] (by norm_num) (by decide +kernel)

/-- The equations with first coefficient 1. -/
def certTriplesWithFirst1 : List (ℕ × ℕ × ℕ) :=
  [(1, 1, 3), (1, 1, 4), (1, 1, 5), (1, 1, 6), (1, 1, 7), (1, 1, 8), (1, 2, 4), (1, 2, 5),
    (1, 2, 6), (1, 2, 7), (1, 2, 8), (1, 3, 2), (1, 3, 5), (1, 3, 6), (1, 3, 7), (1, 3, 8),
    (1, 4, 2), (1, 4, 3), (1, 4, 6), (1, 4, 7), (1, 4, 8), (1, 5, 2), (1, 5, 3), (1, 5, 4),
    (1, 5, 7), (1, 5, 8), (1, 6, 2), (1, 6, 3), (1, 6, 4), (1, 6, 5), (1, 6, 8), (1, 7, 2),
    (1, 7, 3), (1, 7, 4), (1, 7, 5), (1, 7, 6), (1, 8, 2), (1, 8, 3), (1, 8, 4), (1, 8, 5),
    (1, 8, 6), (1, 8, 7)]

theorem certTriplesWithFirst1_allFourGood : AllFourGood certTriplesWithFirst1 :=
  allFourGood_cons fourGood_1_1_3 <|
  allFourGood_cons fourGood_1_1_4 <|
  allFourGood_cons fourGood_1_1_5 <|
  allFourGood_cons fourGood_1_1_6 <|
  allFourGood_cons fourGood_1_1_7 <|
  allFourGood_cons fourGood_1_1_8 <|
  allFourGood_cons fourGood_1_2_4 <|
  allFourGood_cons fourGood_1_2_5 <|
  allFourGood_cons fourGood_1_2_6 <|
  allFourGood_cons fourGood_1_2_7 <|
  allFourGood_cons fourGood_1_2_8 <|
  allFourGood_cons fourGood_1_3_2 <|
  allFourGood_cons fourGood_1_3_5 <|
  allFourGood_cons fourGood_1_3_6 <|
  allFourGood_cons fourGood_1_3_7 <|
  allFourGood_cons fourGood_1_3_8 <|
  allFourGood_cons fourGood_1_4_2 <|
  allFourGood_cons fourGood_1_4_3 <|
  allFourGood_cons fourGood_1_4_6 <|
  allFourGood_cons fourGood_1_4_7 <|
  allFourGood_cons fourGood_1_4_8 <|
  allFourGood_cons fourGood_1_5_2 <|
  allFourGood_cons fourGood_1_5_3 <|
  allFourGood_cons fourGood_1_5_4 <|
  allFourGood_cons fourGood_1_5_7 <|
  allFourGood_cons fourGood_1_5_8 <|
  allFourGood_cons fourGood_1_6_2 <|
  allFourGood_cons fourGood_1_6_3 <|
  allFourGood_cons fourGood_1_6_4 <|
  allFourGood_cons fourGood_1_6_5 <|
  allFourGood_cons fourGood_1_6_8 <|
  allFourGood_cons fourGood_1_7_2 <|
  allFourGood_cons fourGood_1_7_3 <|
  allFourGood_cons fourGood_1_7_4 <|
  allFourGood_cons fourGood_1_7_5 <|
  allFourGood_cons fourGood_1_7_6 <|
  allFourGood_cons fourGood_1_8_2 <|
  allFourGood_cons fourGood_1_8_3 <|
  allFourGood_cons fourGood_1_8_4 <|
  allFourGood_cons fourGood_1_8_5 <|
  allFourGood_cons fourGood_1_8_6 <|
  allFourGood_cons fourGood_1_8_7 <|
  allFourGood_nil

/-- The equations with first coefficient 2. -/
def certTriplesWithFirst2 : List (ℕ × ℕ × ℕ) :=
  [(2, 2, 1), (2, 2, 3), (2, 2, 5), (2, 2, 7), (2, 3, 1), (2, 3, 4), (2, 3, 6), (2, 3, 7),
    (2, 3, 8), (2, 4, 1), (2, 4, 3), (2, 4, 5), (2, 4, 7), (2, 5, 1), (2, 5, 3), (2, 5, 4),
    (2, 5, 6), (2, 5, 8), (2, 6, 1), (2, 6, 3), (2, 6, 5), (2, 6, 7), (2, 7, 1), (2, 7, 3),
    (2, 7, 4), (2, 7, 5), (2, 7, 6), (2, 7, 8), (2, 8, 1), (2, 8, 3), (2, 8, 5), (2, 8, 7)]

theorem certTriplesWithFirst2_allFourGood : AllFourGood certTriplesWithFirst2 :=
  allFourGood_cons fourGood_2_2_1 <|
  allFourGood_cons fourGood_2_2_3 <|
  allFourGood_cons fourGood_2_2_5 <|
  allFourGood_cons fourGood_2_2_7 <|
  allFourGood_cons fourGood_2_3_1 <|
  allFourGood_cons fourGood_2_3_4 <|
  allFourGood_cons fourGood_2_3_6 <|
  allFourGood_cons fourGood_2_3_7 <|
  allFourGood_cons fourGood_2_3_8 <|
  allFourGood_cons fourGood_2_4_1 <|
  allFourGood_cons fourGood_2_4_3 <|
  allFourGood_cons fourGood_2_4_5 <|
  allFourGood_cons fourGood_2_4_7 <|
  allFourGood_cons fourGood_2_5_1 <|
  allFourGood_cons fourGood_2_5_3 <|
  allFourGood_cons fourGood_2_5_4 <|
  allFourGood_cons fourGood_2_5_6 <|
  allFourGood_cons fourGood_2_5_8 <|
  allFourGood_cons fourGood_2_6_1 <|
  allFourGood_cons fourGood_2_6_3 <|
  allFourGood_cons fourGood_2_6_5 <|
  allFourGood_cons fourGood_2_6_7 <|
  allFourGood_cons fourGood_2_7_1 <|
  allFourGood_cons fourGood_2_7_3 <|
  allFourGood_cons fourGood_2_7_4 <|
  allFourGood_cons fourGood_2_7_5 <|
  allFourGood_cons fourGood_2_7_6 <|
  allFourGood_cons fourGood_2_7_8 <|
  allFourGood_cons fourGood_2_8_1 <|
  allFourGood_cons fourGood_2_8_3 <|
  allFourGood_cons fourGood_2_8_5 <|
  allFourGood_cons fourGood_2_8_7 <|
  allFourGood_nil

/-- The equations with first coefficient 3. -/
def certTriplesWithFirst3 : List (ℕ × ℕ × ℕ) :=
  [(3, 3, 1), (3, 3, 2), (3, 3, 4), (3, 3, 5), (3, 3, 7), (3, 3, 8), (3, 4, 1), (3, 4, 2),
    (3, 4, 5), (3, 4, 6), (3, 4, 8), (3, 5, 1), (3, 5, 2), (3, 5, 4), (3, 5, 6), (3, 5, 7),
    (3, 6, 1), (3, 6, 2), (3, 6, 4), (3, 6, 5), (3, 6, 7), (3, 6, 8), (3, 7, 1), (3, 7, 2),
    (3, 7, 4), (3, 7, 5), (3, 7, 6), (3, 7, 8), (3, 8, 1), (3, 8, 2), (3, 8, 4), (3, 8, 5),
    (3, 8, 6), (3, 8, 7)]

theorem certTriplesWithFirst3_allFourGood : AllFourGood certTriplesWithFirst3 :=
  allFourGood_cons fourGood_3_3_1 <|
  allFourGood_cons fourGood_3_3_2 <|
  allFourGood_cons fourGood_3_3_4 <|
  allFourGood_cons fourGood_3_3_5 <|
  allFourGood_cons fourGood_3_3_7 <|
  allFourGood_cons fourGood_3_3_8 <|
  allFourGood_cons fourGood_3_4_1 <|
  allFourGood_cons fourGood_3_4_2 <|
  allFourGood_cons fourGood_3_4_5 <|
  allFourGood_cons fourGood_3_4_6 <|
  allFourGood_cons fourGood_3_4_8 <|
  allFourGood_cons fourGood_3_5_1 <|
  allFourGood_cons fourGood_3_5_2 <|
  allFourGood_cons fourGood_3_5_4 <|
  allFourGood_cons fourGood_3_5_6 <|
  allFourGood_cons fourGood_3_5_7 <|
  allFourGood_cons fourGood_3_6_1 <|
  allFourGood_cons fourGood_3_6_2 <|
  allFourGood_cons fourGood_3_6_4 <|
  allFourGood_cons fourGood_3_6_5 <|
  allFourGood_cons fourGood_3_6_7 <|
  allFourGood_cons fourGood_3_6_8 <|
  allFourGood_cons fourGood_3_7_1 <|
  allFourGood_cons fourGood_3_7_2 <|
  allFourGood_cons fourGood_3_7_4 <|
  allFourGood_cons fourGood_3_7_5 <|
  allFourGood_cons fourGood_3_7_6 <|
  allFourGood_cons fourGood_3_7_8 <|
  allFourGood_cons fourGood_3_8_1 <|
  allFourGood_cons fourGood_3_8_2 <|
  allFourGood_cons fourGood_3_8_4 <|
  allFourGood_cons fourGood_3_8_5 <|
  allFourGood_cons fourGood_3_8_6 <|
  allFourGood_cons fourGood_3_8_7 <|
  allFourGood_nil

/-- The equations with first coefficient 4. -/
def certTriplesWithFirst4 : List (ℕ × ℕ × ℕ) :=
  [(4, 4, 1), (4, 4, 3), (4, 4, 5), (4, 4, 7), (4, 5, 1), (4, 5, 2), (4, 5, 3), (4, 5, 6),
    (4, 5, 7), (4, 5, 8), (4, 6, 1), (4, 6, 3), (4, 6, 5), (4, 6, 7), (4, 7, 1), (4, 7, 2),
    (4, 7, 3), (4, 7, 5), (4, 7, 6), (4, 7, 8), (4, 8, 1), (4, 8, 3), (4, 8, 5), (4, 8, 7)]

theorem certTriplesWithFirst4_allFourGood : AllFourGood certTriplesWithFirst4 :=
  allFourGood_cons fourGood_4_4_1 <|
  allFourGood_cons fourGood_4_4_3 <|
  allFourGood_cons fourGood_4_4_5 <|
  allFourGood_cons fourGood_4_4_7 <|
  allFourGood_cons fourGood_4_5_1 <|
  allFourGood_cons fourGood_4_5_2 <|
  allFourGood_cons fourGood_4_5_3 <|
  allFourGood_cons fourGood_4_5_6 <|
  allFourGood_cons fourGood_4_5_7 <|
  allFourGood_cons fourGood_4_5_8 <|
  allFourGood_cons fourGood_4_6_1 <|
  allFourGood_cons fourGood_4_6_3 <|
  allFourGood_cons fourGood_4_6_5 <|
  allFourGood_cons fourGood_4_6_7 <|
  allFourGood_cons fourGood_4_7_1 <|
  allFourGood_cons fourGood_4_7_2 <|
  allFourGood_cons fourGood_4_7_3 <|
  allFourGood_cons fourGood_4_7_5 <|
  allFourGood_cons fourGood_4_7_6 <|
  allFourGood_cons fourGood_4_7_8 <|
  allFourGood_cons fourGood_4_8_1 <|
  allFourGood_cons fourGood_4_8_3 <|
  allFourGood_cons fourGood_4_8_5 <|
  allFourGood_cons fourGood_4_8_7 <|
  allFourGood_nil

/-- The equations with first coefficient 5. -/
def certTriplesWithFirst5 : List (ℕ × ℕ × ℕ) :=
  [(5, 5, 1), (5, 5, 2), (5, 5, 3), (5, 5, 4), (5, 5, 6), (5, 5, 7), (5, 5, 8), (5, 6, 1),
    (5, 6, 2), (5, 6, 3), (5, 6, 4), (5, 6, 7), (5, 6, 8), (5, 7, 1), (5, 7, 2), (5, 7, 3),
    (5, 7, 4), (5, 7, 6), (5, 7, 8), (5, 8, 1), (5, 8, 2), (5, 8, 3), (5, 8, 4), (5, 8, 6),
    (5, 8, 7)]

theorem certTriplesWithFirst5_allFourGood : AllFourGood certTriplesWithFirst5 :=
  allFourGood_cons fourGood_5_5_1 <|
  allFourGood_cons fourGood_5_5_2 <|
  allFourGood_cons fourGood_5_5_3 <|
  allFourGood_cons fourGood_5_5_4 <|
  allFourGood_cons fourGood_5_5_6 <|
  allFourGood_cons fourGood_5_5_7 <|
  allFourGood_cons fourGood_5_5_8 <|
  allFourGood_cons fourGood_5_6_1 <|
  allFourGood_cons fourGood_5_6_2 <|
  allFourGood_cons fourGood_5_6_3 <|
  allFourGood_cons fourGood_5_6_4 <|
  allFourGood_cons fourGood_5_6_7 <|
  allFourGood_cons fourGood_5_6_8 <|
  allFourGood_cons fourGood_5_7_1 <|
  allFourGood_cons fourGood_5_7_2 <|
  allFourGood_cons fourGood_5_7_3 <|
  allFourGood_cons fourGood_5_7_4 <|
  allFourGood_cons fourGood_5_7_6 <|
  allFourGood_cons fourGood_5_7_8 <|
  allFourGood_cons fourGood_5_8_1 <|
  allFourGood_cons fourGood_5_8_2 <|
  allFourGood_cons fourGood_5_8_3 <|
  allFourGood_cons fourGood_5_8_4 <|
  allFourGood_cons fourGood_5_8_6 <|
  allFourGood_cons fourGood_5_8_7 <|
  allFourGood_nil

/-- The equations with first coefficient 6. -/
def certTriplesWithFirst6 : List (ℕ × ℕ × ℕ) :=
  [(6, 6, 1), (6, 6, 5), (6, 6, 7), (6, 7, 1), (6, 7, 2), (6, 7, 3), (6, 7, 4), (6, 7, 5),
    (6, 7, 8), (6, 8, 1), (6, 8, 3), (6, 8, 5), (6, 8, 7)]

theorem certTriplesWithFirst6_allFourGood : AllFourGood certTriplesWithFirst6 :=
  allFourGood_cons fourGood_6_6_1 <|
  allFourGood_cons fourGood_6_6_5 <|
  allFourGood_cons fourGood_6_6_7 <|
  allFourGood_cons fourGood_6_7_1 <|
  allFourGood_cons fourGood_6_7_2 <|
  allFourGood_cons fourGood_6_7_3 <|
  allFourGood_cons fourGood_6_7_4 <|
  allFourGood_cons fourGood_6_7_5 <|
  allFourGood_cons fourGood_6_7_8 <|
  allFourGood_cons fourGood_6_8_1 <|
  allFourGood_cons fourGood_6_8_3 <|
  allFourGood_cons fourGood_6_8_5 <|
  allFourGood_cons fourGood_6_8_7 <|
  allFourGood_nil

/-- The equations with first coefficient 7. -/
def certTriplesWithFirst7 : List (ℕ × ℕ × ℕ) :=
  [(7, 7, 1), (7, 7, 2), (7, 7, 3), (7, 7, 4), (7, 7, 5), (7, 7, 6), (7, 7, 8), (7, 8, 1),
    (7, 8, 2), (7, 8, 3), (7, 8, 4), (7, 8, 5), (7, 8, 6)]

theorem certTriplesWithFirst7_allFourGood : AllFourGood certTriplesWithFirst7 :=
  allFourGood_cons fourGood_7_7_1 <|
  allFourGood_cons fourGood_7_7_2 <|
  allFourGood_cons fourGood_7_7_3 <|
  allFourGood_cons fourGood_7_7_4 <|
  allFourGood_cons fourGood_7_7_5 <|
  allFourGood_cons fourGood_7_7_6 <|
  allFourGood_cons fourGood_7_7_8 <|
  allFourGood_cons fourGood_7_8_1 <|
  allFourGood_cons fourGood_7_8_2 <|
  allFourGood_cons fourGood_7_8_3 <|
  allFourGood_cons fourGood_7_8_4 <|
  allFourGood_cons fourGood_7_8_5 <|
  allFourGood_cons fourGood_7_8_6 <|
  allFourGood_nil

/-- The equations with first coefficient 8. -/
def certTriplesWithFirst8 : List (ℕ × ℕ × ℕ) :=
  [(8, 8, 1), (8, 8, 3), (8, 8, 5), (8, 8, 7)]

theorem certTriplesWithFirst8_allFourGood : AllFourGood certTriplesWithFirst8 :=
  allFourGood_cons fourGood_8_8_1 <|
  allFourGood_cons fourGood_8_8_3 <|
  allFourGood_cons fourGood_8_8_5 <|
  allFourGood_cons fourGood_8_8_7 <|
  allFourGood_nil

/-- The 187 equations of this file. -/
def certTriples : List (ℕ × ℕ × ℕ) :=
  certTriplesWithFirst1 ++
    certTriplesWithFirst2 ++
    certTriplesWithFirst3 ++
    certTriplesWithFirst4 ++
    certTriplesWithFirst5 ++
    certTriplesWithFirst6 ++
    certTriplesWithFirst7 ++
    certTriplesWithFirst8

theorem certTriples_allFourGood : AllFourGood certTriples :=
  allFourGood_append (
  allFourGood_append (
  allFourGood_append (
  allFourGood_append (
  allFourGood_append (
  allFourGood_append (
  allFourGood_append (
  certTriplesWithFirst1_allFourGood)
  certTriplesWithFirst2_allFourGood)
  certTriplesWithFirst3_allFourGood)
  certTriplesWithFirst4_allFourGood)
  certTriplesWithFirst5_allFourGood)
  certTriplesWithFirst6_allFourGood)
  certTriplesWithFirst7_allFourGood)
  certTriplesWithFirst8_allFourGood

end TruthMines.RadoBoundedness
