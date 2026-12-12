# Higher-Order Dickson Ascent and Modulo-`6u` Quadratic-Form Reductions for Waring Cubes

This package advances the formal campaign on Waring's problem for positive cubes (`G(3) ≤ 6` and
Jacobi's 1851 six-cubes conjecture, companion to `TruthMines/WaringPositiveCubes/`) along two
directions: **variable-window and step-2 leapfrog higher-order Dickson ascent** and
**modulo-`6u` positive-definite quadratic-form reductions and obstructions** (following Linnik 1943,
Watson 1951, Ramaré 2007, and Siksek 2016).

## Contents

- `HigherOrderDicksonAscent.lean`:
  - `dickson_variable_modular_cube_ascent`: master variable-window modular Dickson cube-ascent
    theorem allowing both the shift trajectory `c i` and base window `[A, B i]` to vary with the
    step index `i`.
  - `dickson_two_cube_paired_staircase_ascent` and `cascaded_dickson_exponent_gt_paired`: direct
    `s → s + 2` ascent along `(u + v)^3 + (u - v)^3 = 2 u^3 + 6 u v^2` (`O(W^2)` reach) and the
    exact `(3/2)^2 - 2 = 1/4 > 0` exponent dominance of two-stage cascaded ascent (`4 → 5 → 6`).
  - `deshouillers_exact_nine_class_six_cubes` and
    `deshouillers_exact_nine_class_first_miss_obstruction`: determines to the exact integer the
    maximal 24-digit six-cube ascent ceiling `dhlExactSixCubeClassTop M` in **every residue class
    `M ∈ {0, …, 8}` modulo `9`** from Deshouillers–Hennecart–Landreau's published tables—including
    step-2 leapfrog breakthroughs on `M = 5` (`296872326959162779487174`) and `M = 7`
    (`296876786084781109297819`), and `{5, 6, 7}`-triad ascent to `839681745203017208417136` on
    `M = 6`—with matching universal `∀ k : ℕ` single-cube shift failure at
    `dhlExactSixCubeClassTop M + 9` in all nine classes relative to the `4 × 10^8`-rounded
    `dhlFiveCubeUpper` windows.
  - `deshouillers_table1_two_shift_class_one_bridge`,
    `deshouillers_table1_contiguous_six_cubes_to_227062667138028967536381`, and
    `deshouillers_table1_upgraded_contiguous_to_227067233930272948346918`: incorporates DHL Table 1's
    sharper `0 (mod 9)` four-cube threshold `396953541` (`396953532` last exception through
    `4.5 × 10^11`) so the two-shift bridge `61007314^3 + 223509^3` covers
    `[227062667137579367113369, 227062667138028967536373]` (`N ≡ 1 (mod 9)`), giving contiguous
    six-cube coverage through `227062667138028967536381` (and via the lifted `U₀' = 11166126640061229`
    five-cube window all the way through `227067233930272948346918`).
- `ModuloMQuadraticReduction.lean`:
  - `six_cubes_of_weighted_ternary_quadratic` and `six_cubes_of_mod_six_u_three_squares_band`:
    weighted ternary diagonal quadratic six-cube reduction and automatic-positivity `[6 u^3, 12 u^3]`
    three-squares six-cube reduction.
  - `exists_prime_mod_three_eq_two_gt`, `exists_cubeSurjectiveMod_six_mul_prime_gt`,
    `six_cubes_of_mod_six_u_two_squares_band`, and `exists_mod_six_u_cube_partner`: infinitude of
    arbitrarily large cube-surjective moduli `M = 6 p` (`p ≡ 2 (mod 3)`), `[4 u^3, 10 u^3]`
    sum-of-two-squares + two-cube shift reduction for `G(3) ≤ 6`, and universal modular solvability.
  - `seven_cubes_of_mod_six_u_three_squares_band`, `eight_cubes_of_mod_six_u_dyadic_band`, and
    `nine_cubes_of_mod_six_u_shift_band`: Watson–Legendre seven-cube reduction and unconditional
    eight-/nine-cube dyadic band theorems via Mathlib's Lagrange four-square theorem
    (`Nat.sum_four_squares`).
  - `equal_half_sum_three_pair_mod_eight_obstruction` and `single_cube_mod_six_u_scale_obstruction`:
    Legendre `Q ≡ 7 (mod 8)` obstruction and `(6 u - 1)^3 > 12 u^3` (`> 14 u^3` for `u ≥ 2`)
    least-residue scale-overflow obstruction.
- `Questions.lean`: `@[open_question]` frontier registrations (`1` open quadratic-target reduction
  question for `G(3) ≤ 6`, `5` settled higher-order ascent, quadratic reduction, and obstruction
  theorems).
