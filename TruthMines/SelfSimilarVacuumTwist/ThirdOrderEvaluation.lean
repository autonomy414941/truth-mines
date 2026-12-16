import TruthMines.SelfSimilarVacuumTwist.CubicRicciEvaluation

/-!
# Exact Third-Order Evaluations on `fgAxialQuadrupoleWave` (`16 / 33`)

Evaluates `axialLambdaIBP` and `polarAdjointMIBP` on the quadratic and cubic 4D Ricci curvature
tensors of the Fefferman–Graham axial quadrupole seed wave `g^(1)_FG`, establishing the exact
rational third-order invariant `16 / 33`.
-/

set_option autoImplicit false

open scoped Topology
open MeasureTheory Filter

namespace TruthMines.SelfSimilarVacuumTwist

noncomputable section

/-! ## Part 2: Exact Third-Order Evaluations on `fgAxialQuadrupoleWave` (`16 / 33`) -/

private lemma bilinearEval_eq_sum (R : MetricTensor4) (v w : Spacetime4) :
    bilinearEval R v w =
      v 0 * R 0 0 * w 0 + v 0 * R 0 1 * w 1 + v 0 * R 0 2 * w 2 + v 0 * R 0 3 * w 3 +
      v 1 * R 1 0 * w 0 + v 1 * R 1 1 * w 1 + v 1 * R 1 2 * w 2 + v 1 * R 1 3 * w 3 +
      v 2 * R 2 0 * w 0 + v 2 * R 2 1 * w 1 + v 2 * R 2 2 * w 2 + v 2 * R 2 3 * w 3 +
      v 3 * R 3 0 * w 0 + v 3 * R 3 1 * w 1 + v 3 * R 3 2 * w 2 + v 3 * R 3 3 * w 3 := by
  unfold bilinearEval
  simp only [Fin.sum_univ_four]
  ring

private lemma vec4_zero (a b c d : ℝ) : (![a, b, c, d] : Spacetime4) 0 = a := rfl
private lemma vec4_one (a b c d : ℝ) : (![a, b, c, d] : Spacetime4) 1 = b := rfl
private lemma vec4_two (a b c d : ℝ) : (![a, b, c, d] : Spacetime4) 2 = c := rfl
private lemma vec4_three (a b c d : ℝ) : (![a, b, c, d] : Spacetime4) 3 = d := rfl

private lemma azim_zero (x : Spacetime4) : azimuthalKillingVec x 0 = 0 := rfl
private lemma azim_one (x : Spacetime4) : azimuthalKillingVec x 1 = -x 2 := rfl
private lemma azim_two (x : Spacetime4) : azimuthalKillingVec x 2 = x 1 := rfl
private lemma azim_three (x : Spacetime4) : azimuthalKillingVec x 3 = 0 := rfl

private theorem azimuthalAvg_const (c : ℝ) : azimuthalAvg (fun _ => c) = c := by
  unfold azimuthalAvg
  rw [intervalIntegral.integral_const, smul_eq_mul]
  have hpi : (2 : ℝ) * Real.pi ≠ 0 := by positivity
  field_simp [hpi]
  ring

private theorem poly_intervalIntegral_eq {f F : ℝ → ℝ}
    (hderiv : ∀ x : ℝ, HasDerivAt F (f x) x) (hcont : Continuous f) (a b : ℝ) :
    ∫ x in a..b, f x = F b - F a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
    (hcont.intervalIntegrable a b)

theorem axialLambdaIBP_quadraticRicci_fg_eq_zero :
    axialLambdaIBP
      (quadraticRicciBilinWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave fgAxialQuadrupoleWave) = 0 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hr13 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ((5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (-3 * u) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval
            (quadraticRicciBilinWithin SelfSimilarDoubleCone
              fgAxialQuadrupoleWave fgAxialQuadrupoleWave x)
            ![0, x 1, x 2, x 3] (azimuthalKillingVec x))) = 0 := by
    intro s hs
    have hu_zero : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        (-3 * u) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval
            (quadraticRicciBilinWithin SelfSimilarDoubleCone
              fgAxialQuadrupoleWave fgAxialQuadrupoleWave x)
            ![0, x 1, x 2, x 3] (azimuthalKillingVec x)) = 0 := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hphi : ∀ φ : ℝ,
          bilinearEval
            (quadraticRicciBilinWithin SelfSimilarDoubleCone
              fgAxialQuadrupoleWave fgAxialQuadrupoleWave (unitRadiusEmbed s u φ))
            ![0, unitRadiusEmbed s u φ 1, unitRadiusEmbed s u φ 2, unitRadiusEmbed s u φ 3]
            (azimuthalKillingVec (unitRadiusEmbed s u φ)) = 0 := by
        intro φ
        repeat rw [bilinearEval_eq_sum]
        repeat (first | rw [vec4_zero] | rw [vec4_one] | rw [vec4_two] | rw [vec4_three] | rw [azim_zero] | rw [azim_one] | rw [azim_two] | rw [azim_three])
        simp only [quadraticRicci_fg_unitRadius hs hu φ]
        refine eq_of_sub_eq_mul_hsph
          (Q := (let y1 := unitRadiusEmbed s u φ 1; let y2 := unitRadiusEmbed s u φ 2; (855 / 8 : ℝ) * s ^ 6 * y1 * y2 * u ^ 4 - (45 : ℝ) * s ^ 6 * y1 * y2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 * y1 * y2 - (225 : ℝ) * s ^ 4 * y1 * y2 * u ^ 4 + (279 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 * y1 * y2 + (891 / 8 : ℝ) * s ^ 2 * y1 * y2 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 * y1 * y2 - (27 / 4 : ℝ) * y1 * y2 * u ^ 4 - (9 / 4 : ℝ) * y1 * y2 * u ^ 2))
          (sphere_rel_unitRadiusEmbed s hu φ) ?_
        have h3 : unitRadiusEmbed s u φ 3 = u := rfl
        dsimp only [azimuthalKillingVec, fgR2Fast, fgR2Fast_s0, fgR2Fast_s0_e0, fgR2Fast_s0_e1, fgR2Fast_s0_e2, fgR2Fast_s0_e3, fgR2Fast_s1, fgR2Fast_s1_e0, fgR2Fast_s1_e1, fgR2Fast_s1_e2, fgR2Fast_s1_e3, fgR2Fast_s2, fgR2Fast_s2_e0, fgR2Fast_s2_e1, fgR2Fast_s2_e2, fgR2Fast_s2_e3, fgR2Fast_s3, fgR2Fast_s3_e0, fgR2Fast_s3_e1, fgR2Fast_s3_e2, fgR2Fast_s3_e3, h3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
        try rw [h3]
        ring
      rw [funext hphi, azimuthalAvg_const, mul_zero]
    rw [intervalIntegral.integral_congr hu_zero, intervalIntegral.integral_zero, mul_zero]
  have hr23 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (3 : ℝ) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval
            (quadraticRicciBilinWithin SelfSimilarDoubleCone
              fgAxialQuadrupoleWave fgAxialQuadrupoleWave x)
            ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
            (azimuthalKillingVec x))) = 0 := by
    intro s hs
    have hu_zero : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        (3 : ℝ) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval
            (quadraticRicciBilinWithin SelfSimilarDoubleCone
              fgAxialQuadrupoleWave fgAxialQuadrupoleWave x)
            ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
            (azimuthalKillingVec x)) = 0 := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hphi : ∀ φ : ℝ,
          bilinearEval
            (quadraticRicciBilinWithin SelfSimilarDoubleCone
              fgAxialQuadrupoleWave fgAxialQuadrupoleWave (unitRadiusEmbed s u φ))
            ![0, -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 1,
              -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 2,
              1 - unitRadiusEmbed s u φ 3 ^ 2]
            (azimuthalKillingVec (unitRadiusEmbed s u φ)) = 0 := by
        intro φ
        repeat rw [bilinearEval_eq_sum]
        repeat (first | rw [vec4_zero] | rw [vec4_one] | rw [vec4_two] | rw [vec4_three] | rw [azim_zero] | rw [azim_one] | rw [azim_two] | rw [azim_three])
        simp only [quadraticRicci_fg_unitRadius hs hu φ]
        refine eq_of_sub_eq_mul_hsph
          (Q := (let y1 := unitRadiusEmbed s u φ 1; let y2 := unitRadiusEmbed s u φ 2; -((855 / 8 : ℝ) * s ^ 6 * y1 * y2 * u ^ 5) + (45 : ℝ) * s ^ 6 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 6 * y1 * y2 * u + (225 : ℝ) * s ^ 4 * y1 * y2 * u ^ 5 - (279 / 4 : ℝ) * s ^ 4 * y1 * y2 * u ^ 3 - (9 / 4 : ℝ) * s ^ 4 * y1 * y2 * u - (891 / 8 : ℝ) * s ^ 2 * y1 * y2 * u ^ 5 + (27 / 2 : ℝ) * s ^ 2 * y1 * y2 * u ^ 3 - (9 / 8 : ℝ) * s ^ 2 * y1 * y2 * u + (27 / 4 : ℝ) * y1 * y2 * u ^ 5 + (9 / 4 : ℝ) * y1 * y2 * u ^ 3))
          (sphere_rel_unitRadiusEmbed s hu φ) ?_
        have h3 : unitRadiusEmbed s u φ 3 = u := rfl
        dsimp only [azimuthalKillingVec, fgR2Fast, fgR2Fast_s0, fgR2Fast_s0_e0, fgR2Fast_s0_e1, fgR2Fast_s0_e2, fgR2Fast_s0_e3, fgR2Fast_s1, fgR2Fast_s1_e0, fgR2Fast_s1_e1, fgR2Fast_s1_e2, fgR2Fast_s1_e3, fgR2Fast_s2, fgR2Fast_s2_e0, fgR2Fast_s2_e1, fgR2Fast_s2_e2, fgR2Fast_s2_e3, fgR2Fast_s3, fgR2Fast_s3_e0, fgR2Fast_s3_e1, fgR2Fast_s3_e2, fgR2Fast_s3_e3, h3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
        try rw [h3]
        ring
      rw [funext hphi, azimuthalAvg_const, mul_zero]
    rw [intervalIntegral.integral_congr hu_zero, intervalIntegral.integral_zero, mul_zero]
  unfold axialLambdaIBP
  dsimp only []
  rw [hr23 1 ⟨by norm_num, le_rfl⟩, hr23 (-1) ⟨le_rfl, by norm_num⟩]
  have hint0 : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
      legendreP2 s *
        ((5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1,
          (-3 * u) * azimuthalAvg (fun φ =>
            let x := unitRadiusEmbed s u φ
            bilinearEval
              (quadraticRicciBilinWithin SelfSimilarDoubleCone
                fgAxialQuadrupoleWave fgAxialQuadrupoleWave x)
              ![0, x 1, x 2, x 3] (azimuthalKillingVec x))) +
      ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
        ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1,
          (3 : ℝ) * azimuthalAvg (fun φ =>
            let x := unitRadiusEmbed s u φ
            bilinearEval
              (quadraticRicciBilinWithin SelfSimilarDoubleCone
                fgAxialQuadrupoleWave fgAxialQuadrupoleWave x)
              ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] (azimuthalKillingVec x))) = 0 := by
    intro s hs
    rw [Set.uIcc_of_le hle] at hs
    rw [hr13 s hs, hr23 s hs]
    ring
  rw [intervalIntegral.integral_congr hint0, intervalIntegral.integral_zero]
  ring

private lemma fgR3_u_int_13 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, (-((729 / 16 : ℝ) * s ^ 8 * u ^ 8) + (243 / 2 : ℝ) * s ^ 8 * u ^ 6 - (1215 / 16 : ℝ) * s ^ 8 * u ^ 4 - (405 / 2 : ℝ) * s ^ 6 * u ^ 8 + (729 / 4 : ℝ) * s ^ 6 * u ^ 6 + (81 / 4 : ℝ) * s ^ 6 * u ^ 4 + (2511 / 8 : ℝ) * s ^ 4 * u ^ 8 - (1377 / 4 : ℝ) * s ^ 4 * u ^ 6 + (243 / 8 : ℝ) * s ^ 4 * u ^ 4 - (162 : ℝ) * s ^ 2 * u ^ 8 + (891 / 4 : ℝ) * s ^ 2 * u ^ 6 - (243 / 4 : ℝ) * s ^ 2 * u ^ 4 + (243 / 16 : ℝ) * u ^ 8 - (81 / 4 : ℝ) * u ^ 6 + (81 / 16 : ℝ) * u ^ 4)) = -((81 / 14 : ℝ) * s ^ 8) + (531 / 35 : ℝ) * s ^ 6 - (576 / 35 : ℝ) * s ^ 4 + (117 / 35 : ℝ) * s ^ 2 - (27 / 70 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((81 / 16 : ℝ) * s ^ 8 * x ^ 9) + (243 / 14 : ℝ) * s ^ 8 * x ^ 7 - (243 / 16 : ℝ) * s ^ 8 * x ^ 5 - (45 / 2 : ℝ) * s ^ 6 * x ^ 9 + (729 / 28 : ℝ) * s ^ 6 * x ^ 7 + (81 / 20 : ℝ) * s ^ 6 * x ^ 5 + (279 / 8 : ℝ) * s ^ 4 * x ^ 9 - (1377 / 28 : ℝ) * s ^ 4 * x ^ 7 + (243 / 40 : ℝ) * s ^ 4 * x ^ 5 - (18 : ℝ) * s ^ 2 * x ^ 9 + (891 / 28 : ℝ) * s ^ 2 * x ^ 7 - (243 / 20 : ℝ) * s ^ 2 * x ^ 5 + (27 / 16 : ℝ) * x ^ 9 - (81 / 28 : ℝ) * x ^ 7 + (81 / 80 : ℝ) * x ^ 5
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((729 / 16 : ℝ) * s ^ 8 * x ^ 8) + (243 / 2 : ℝ) * s ^ 8 * x ^ 6 - (1215 / 16 : ℝ) * s ^ 8 * x ^ 4 - (405 / 2 : ℝ) * s ^ 6 * x ^ 8 + (729 / 4 : ℝ) * s ^ 6 * x ^ 6 + (81 / 4 : ℝ) * s ^ 6 * x ^ 4 + (2511 / 8 : ℝ) * s ^ 4 * x ^ 8 - (1377 / 4 : ℝ) * s ^ 4 * x ^ 6 + (243 / 8 : ℝ) * s ^ 4 * x ^ 4 - (162 : ℝ) * s ^ 2 * x ^ 8 + (891 / 4 : ℝ) * s ^ 2 * x ^ 6 - (243 / 4 : ℝ) * s ^ 2 * x ^ 4 + (243 / 16 : ℝ) * x ^ 8 - (81 / 4 : ℝ) * x ^ 6 + (81 / 16 : ℝ) * x ^ 4) x := by
    intro x
    have hd := ((((hasDerivAt_pow 9 x).const_mul (-((81 / 16 : ℝ) * s ^ 8) - (45 / 2 : ℝ) * s ^ 6 + (279 / 8 : ℝ) * s ^ 4 - (18 : ℝ) * s ^ 2 + (27 / 16 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul ((243 / 14 : ℝ) * s ^ 8 + (729 / 28 : ℝ) * s ^ 6 - (1377 / 28 : ℝ) * s ^ 4 + (891 / 28 : ℝ) * s ^ 2 - (81 / 28 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul (-((243 / 16 : ℝ) * s ^ 8) + (81 / 20 : ℝ) * s ^ 6 + (243 / 40 : ℝ) * s ^ 4 - (243 / 20 : ℝ) * s ^ 2 + (81 / 80 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => (-((729 / 16 : ℝ) * s ^ 8 * u ^ 8) + (243 / 2 : ℝ) * s ^ 8 * u ^ 6 - (1215 / 16 : ℝ) * s ^ 8 * u ^ 4 - (405 / 2 : ℝ) * s ^ 6 * u ^ 8 + (729 / 4 : ℝ) * s ^ 6 * u ^ 6 + (81 / 4 : ℝ) * s ^ 6 * u ^ 4 + (2511 / 8 : ℝ) * s ^ 4 * u ^ 8 - (1377 / 4 : ℝ) * s ^ 4 * u ^ 6 + (243 / 8 : ℝ) * s ^ 4 * u ^ 4 - (162 : ℝ) * s ^ 2 * u ^ 8 + (891 / 4 : ℝ) * s ^ 2 * u ^ 6 - (243 / 4 : ℝ) * s ^ 2 * u ^ 4 + (243 / 16 : ℝ) * u ^ 8 - (81 / 4 : ℝ) * u ^ 6 + (81 / 16 : ℝ) * u ^ 4)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR3_u_int_23 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, ((243 / 8 : ℝ) * s ^ 8 * u ^ 8 - (729 / 8 : ℝ) * s ^ 8 * u ^ 6 + (729 / 8 : ℝ) * s ^ 8 * u ^ 4 - (243 / 8 : ℝ) * s ^ 8 * u ^ 2 - (1377 / 8 : ℝ) * s ^ 6 * u ^ 8 + (4131 / 8 : ℝ) * s ^ 6 * u ^ 6 - (4131 / 8 : ℝ) * s ^ 6 * u ^ 4 + (1377 / 8 : ℝ) * s ^ 6 * u ^ 2 + (1701 / 8 : ℝ) * s ^ 4 * u ^ 8 - (5103 / 8 : ℝ) * s ^ 4 * u ^ 6 + (5103 / 8 : ℝ) * s ^ 4 * u ^ 4 - (1701 / 8 : ℝ) * s ^ 4 * u ^ 2 - (567 / 8 : ℝ) * s ^ 2 * u ^ 8 + (1701 / 8 : ℝ) * s ^ 2 * u ^ 6 - (1701 / 8 : ℝ) * s ^ 2 * u ^ 4 + (567 / 8 : ℝ) * s ^ 2 * u ^ 2)) = -((108 / 35 : ℝ) * s ^ 8) + (612 / 35 : ℝ) * s ^ 6 - (108 / 5 : ℝ) * s ^ 4 + (36 / 5 : ℝ) * s ^ 2 := by
  let F : ℝ → ℝ := fun x => (27 / 8 : ℝ) * s ^ 8 * x ^ 9 - (729 / 56 : ℝ) * s ^ 8 * x ^ 7 + (729 / 40 : ℝ) * s ^ 8 * x ^ 5 - (81 / 8 : ℝ) * s ^ 8 * x ^ 3 - (153 / 8 : ℝ) * s ^ 6 * x ^ 9 + (4131 / 56 : ℝ) * s ^ 6 * x ^ 7 - (4131 / 40 : ℝ) * s ^ 6 * x ^ 5 + (459 / 8 : ℝ) * s ^ 6 * x ^ 3 + (189 / 8 : ℝ) * s ^ 4 * x ^ 9 - (729 / 8 : ℝ) * s ^ 4 * x ^ 7 + (5103 / 40 : ℝ) * s ^ 4 * x ^ 5 - (567 / 8 : ℝ) * s ^ 4 * x ^ 3 - (63 / 8 : ℝ) * s ^ 2 * x ^ 9 + (243 / 8 : ℝ) * s ^ 2 * x ^ 7 - (1701 / 40 : ℝ) * s ^ 2 * x ^ 5 + (189 / 8 : ℝ) * s ^ 2 * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F ((243 / 8 : ℝ) * s ^ 8 * x ^ 8 - (729 / 8 : ℝ) * s ^ 8 * x ^ 6 + (729 / 8 : ℝ) * s ^ 8 * x ^ 4 - (243 / 8 : ℝ) * s ^ 8 * x ^ 2 - (1377 / 8 : ℝ) * s ^ 6 * x ^ 8 + (4131 / 8 : ℝ) * s ^ 6 * x ^ 6 - (4131 / 8 : ℝ) * s ^ 6 * x ^ 4 + (1377 / 8 : ℝ) * s ^ 6 * x ^ 2 + (1701 / 8 : ℝ) * s ^ 4 * x ^ 8 - (5103 / 8 : ℝ) * s ^ 4 * x ^ 6 + (5103 / 8 : ℝ) * s ^ 4 * x ^ 4 - (1701 / 8 : ℝ) * s ^ 4 * x ^ 2 - (567 / 8 : ℝ) * s ^ 2 * x ^ 8 + (1701 / 8 : ℝ) * s ^ 2 * x ^ 6 - (1701 / 8 : ℝ) * s ^ 2 * x ^ 4 + (567 / 8 : ℝ) * s ^ 2 * x ^ 2) x := by
    intro x
    have hd := (((((hasDerivAt_pow 9 x).const_mul ((27 / 8 : ℝ) * s ^ 8 - (153 / 8 : ℝ) * s ^ 6 + (189 / 8 : ℝ) * s ^ 4 - (63 / 8 : ℝ) * s ^ 2)).add ((hasDerivAt_pow 7 x).const_mul (-((729 / 56 : ℝ) * s ^ 8) + (4131 / 56 : ℝ) * s ^ 6 - (729 / 8 : ℝ) * s ^ 4 + (243 / 8 : ℝ) * s ^ 2))).add ((hasDerivAt_pow 5 x).const_mul ((729 / 40 : ℝ) * s ^ 8 - (4131 / 40 : ℝ) * s ^ 6 + (5103 / 40 : ℝ) * s ^ 4 - (1701 / 40 : ℝ) * s ^ 2))).add ((hasDerivAt_pow 3 x).const_mul (-((81 / 8 : ℝ) * s ^ 8) + (459 / 8 : ℝ) * s ^ 6 - (567 / 8 : ℝ) * s ^ 4 + (189 / 8 : ℝ) * s ^ 2)))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => ((243 / 8 : ℝ) * s ^ 8 * u ^ 8 - (729 / 8 : ℝ) * s ^ 8 * u ^ 6 + (729 / 8 : ℝ) * s ^ 8 * u ^ 4 - (243 / 8 : ℝ) * s ^ 8 * u ^ 2 - (1377 / 8 : ℝ) * s ^ 6 * u ^ 8 + (4131 / 8 : ℝ) * s ^ 6 * u ^ 6 - (4131 / 8 : ℝ) * s ^ 6 * u ^ 4 + (1377 / 8 : ℝ) * s ^ 6 * u ^ 2 + (1701 / 8 : ℝ) * s ^ 4 * u ^ 8 - (5103 / 8 : ℝ) * s ^ 4 * u ^ 6 + (5103 / 8 : ℝ) * s ^ 4 * u ^ 4 - (1701 / 8 : ℝ) * s ^ 4 * u ^ 2 - (567 / 8 : ℝ) * s ^ 2 * u ^ 8 + (1701 / 8 : ℝ) * s ^ 2 * u ^ 6 - (1701 / 8 : ℝ) * s ^ 2 * u ^ 4 + (567 / 8 : ℝ) * s ^ 2 * u ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR3_s_int  :
    (∫ s in (-1 : ℝ)..1, (-((459 / 112 : ℝ) * s ^ 10) + (1485 / 112 : ℝ) * s ^ 8 - (891 / 56 : ℝ) * s ^ 6 + (309 / 56 : ℝ) * s ^ 4 - (9 / 16 : ℝ) * s ^ 2 + (9 / 112 : ℝ))) = (-948 / 2695 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((459 / 1232 : ℝ) * x ^ 11) + (165 / 112 : ℝ) * x ^ 9 - (891 / 392 : ℝ) * x ^ 7 + (309 / 280 : ℝ) * x ^ 5 - (3 / 16 : ℝ) * x ^ 3 + (9 / 112 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((459 / 112 : ℝ) * x ^ 10) + (1485 / 112 : ℝ) * x ^ 8 - (891 / 56 : ℝ) * x ^ 6 + (309 / 56 : ℝ) * x ^ 4 - (9 / 16 : ℝ) * x ^ 2 + (9 / 112 : ℝ)) x := by
    intro x
    have hd := (((((((hasDerivAt_pow 11 x).const_mul ((-459 / 1232 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((165 / 112 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((-891 / 392 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((309 / 280 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((-3 / 16 : ℝ)))).add ((hasDerivAt_id x).const_mul ((9 / 112 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => (-((459 / 112 : ℝ) * s ^ 10) + (1485 / 112 : ℝ) * s ^ 8 - (891 / 56 : ℝ) * s ^ 6 + (309 / 56 : ℝ) * s ^ 4 - (9 / 16 : ℝ) * s ^ 2 + (9 / 112 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

theorem axialLambdaIBP_cubicRicci_fg_eq :
    axialLambdaIBP
      (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave) = (-948 : ℝ) / 2695 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hr13 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ((5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (-3 * u) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval
            (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave x)
            ![0, x 1, x 2, x 3] (azimuthalKillingVec x))) =
      (5 / 12 : ℝ) * (-((81 / 14 : ℝ) * s ^ 8) + (531 / 35 : ℝ) * s ^ 6 - (576 / 35 : ℝ) * s ^ 4 + (117 / 35 : ℝ) * s ^ 2 - (27 / 70 : ℝ)) := by
    intro s hs
    congr 1
    have hu_eq : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        (-3 * u) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval
            (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave x)
            ![0, x 1, x 2, x 3] (azimuthalKillingVec x)) =
        (-((729 / 16 : ℝ) * s ^ 8 * u ^ 8) + (243 / 2 : ℝ) * s ^ 8 * u ^ 6 - (1215 / 16 : ℝ) * s ^ 8 * u ^ 4 - (405 / 2 : ℝ) * s ^ 6 * u ^ 8 + (729 / 4 : ℝ) * s ^ 6 * u ^ 6 + (81 / 4 : ℝ) * s ^ 6 * u ^ 4 + (2511 / 8 : ℝ) * s ^ 4 * u ^ 8 - (1377 / 4 : ℝ) * s ^ 4 * u ^ 6 + (243 / 8 : ℝ) * s ^ 4 * u ^ 4 - (162 : ℝ) * s ^ 2 * u ^ 8 + (891 / 4 : ℝ) * s ^ 2 * u ^ 6 - (243 / 4 : ℝ) * s ^ 2 * u ^ 4 + (243 / 16 : ℝ) * u ^ 8 - (81 / 4 : ℝ) * u ^ 6 + (81 / 16 : ℝ) * u ^ 4) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hphi : ∀ φ : ℝ,
          bilinearEval
            (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave (unitRadiusEmbed s u φ))
            ![0, unitRadiusEmbed s u φ 1, unitRadiusEmbed s u φ 2, unitRadiusEmbed s u φ 3]
            (azimuthalKillingVec (unitRadiusEmbed s u φ)) =
          ((243 / 16 : ℝ) * s ^ 8 * u ^ 7 - (81 / 2 : ℝ) * s ^ 8 * u ^ 5 + (405 / 16 : ℝ) * s ^ 8 * u ^ 3 + (135 / 2 : ℝ) * s ^ 6 * u ^ 7 - (243 / 4 : ℝ) * s ^ 6 * u ^ 5 - (27 / 4 : ℝ) * s ^ 6 * u ^ 3 - (837 / 8 : ℝ) * s ^ 4 * u ^ 7 + (459 / 4 : ℝ) * s ^ 4 * u ^ 5 - (81 / 8 : ℝ) * s ^ 4 * u ^ 3 + (54 : ℝ) * s ^ 2 * u ^ 7 - (297 / 4 : ℝ) * s ^ 2 * u ^ 5 + (81 / 4 : ℝ) * s ^ 2 * u ^ 3 - (81 / 16 : ℝ) * u ^ 7 + (27 / 4 : ℝ) * u ^ 5 - (27 / 16 : ℝ) * u ^ 3) := by
        intro φ
        repeat rw [bilinearEval_eq_sum]
        repeat (first | rw [vec4_zero] | rw [vec4_one] | rw [vec4_two] | rw [vec4_three] | rw [azim_zero] | rw [azim_one] | rw [azim_two] | rw [azim_three])
        simp only [cubicRicci_fg_unitRadius hs hu φ]
        refine eq_of_sub_eq_mul_hsph
          (Q := (let y1 := unitRadiusEmbed s u φ 1; let y2 := unitRadiusEmbed s u φ 2; -((405 / 8 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 5) + (567 / 8 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 3 - (243 / 16 : ℝ) * s ^ 8 * u ^ 5 + (405 / 16 : ℝ) * s ^ 8 * u ^ 3 - (81 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 5 - (513 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 3 - (135 / 2 : ℝ) * s ^ 6 * u ^ 5 - (27 / 4 : ℝ) * s ^ 6 * u ^ 3 + (135 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 5 + (243 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 3 + (837 / 8 : ℝ) * s ^ 4 * u ^ 5 - (81 / 8 : ℝ) * s ^ 4 * u ^ 3 - (243 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 5 - (27 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 3 - (54 : ℝ) * s ^ 2 * u ^ 5 + (81 / 4 : ℝ) * s ^ 2 * u ^ 3 + (81 / 8 : ℝ) * y2 ^ 2 * u ^ 5 - (27 / 8 : ℝ) * y2 ^ 2 * u ^ 3 + (81 / 16 : ℝ) * u ^ 5 - (27 / 16 : ℝ) * u ^ 3))
          (sphere_rel_unitRadiusEmbed s hu φ) ?_
        have h3 : unitRadiusEmbed s u φ 3 = u := rfl
        dsimp only [azimuthalKillingVec, fgR3Fast, fgR3Fast_s0, fgR3Fast_s0_e1, fgR3Fast_s0_e2, fgR3Fast_s1, fgR3Fast_s1_e0, fgR3Fast_s1_e1, fgR3Fast_s1_e2, fgR3Fast_s1_e3, fgR3Fast_s2, fgR3Fast_s2_e0, fgR3Fast_s2_e1, fgR3Fast_s2_e2, fgR3Fast_s2_e3, fgR3Fast_s3, fgR3Fast_s3_e1, fgR3Fast_s3_e2, h3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
        try rw [h3]
        ring
      rw [funext hphi, azimuthalAvg_const]
      ring
    rw [intervalIntegral.integral_congr hu_eq, fgR3_u_int_13 s]
  have hr23 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1,
        (3 : ℝ) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval
            (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave x)
            ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] (azimuthalKillingVec x))) =
      (5 / 48 : ℝ) * (-((108 / 35 : ℝ) * s ^ 8) + (612 / 35 : ℝ) * s ^ 6 - (108 / 5 : ℝ) * s ^ 4 + (36 / 5 : ℝ) * s ^ 2) := by
    intro s hs
    congr 1
    have hu_eq : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        (3 : ℝ) * azimuthalAvg (fun φ =>
          let x := unitRadiusEmbed s u φ
          bilinearEval
            (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave x)
            ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] (azimuthalKillingVec x)) =
        ((243 / 8 : ℝ) * s ^ 8 * u ^ 8 - (729 / 8 : ℝ) * s ^ 8 * u ^ 6 + (729 / 8 : ℝ) * s ^ 8 * u ^ 4 - (243 / 8 : ℝ) * s ^ 8 * u ^ 2 - (1377 / 8 : ℝ) * s ^ 6 * u ^ 8 + (4131 / 8 : ℝ) * s ^ 6 * u ^ 6 - (4131 / 8 : ℝ) * s ^ 6 * u ^ 4 + (1377 / 8 : ℝ) * s ^ 6 * u ^ 2 + (1701 / 8 : ℝ) * s ^ 4 * u ^ 8 - (5103 / 8 : ℝ) * s ^ 4 * u ^ 6 + (5103 / 8 : ℝ) * s ^ 4 * u ^ 4 - (1701 / 8 : ℝ) * s ^ 4 * u ^ 2 - (567 / 8 : ℝ) * s ^ 2 * u ^ 8 + (1701 / 8 : ℝ) * s ^ 2 * u ^ 6 - (1701 / 8 : ℝ) * s ^ 2 * u ^ 4 + (567 / 8 : ℝ) * s ^ 2 * u ^ 2) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hphi : ∀ φ : ℝ,
          bilinearEval
            (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave (unitRadiusEmbed s u φ))
            ![0, -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 1,
              -unitRadiusEmbed s u φ 3 * unitRadiusEmbed s u φ 2,
              1 - unitRadiusEmbed s u φ 3 ^ 2]
            (azimuthalKillingVec (unitRadiusEmbed s u φ)) =
          ((81 / 8 : ℝ) * s ^ 8 * u ^ 8 - (243 / 8 : ℝ) * s ^ 8 * u ^ 6 + (243 / 8 : ℝ) * s ^ 8 * u ^ 4 - (81 / 8 : ℝ) * s ^ 8 * u ^ 2 - (459 / 8 : ℝ) * s ^ 6 * u ^ 8 + (1377 / 8 : ℝ) * s ^ 6 * u ^ 6 - (1377 / 8 : ℝ) * s ^ 6 * u ^ 4 + (459 / 8 : ℝ) * s ^ 6 * u ^ 2 + (567 / 8 : ℝ) * s ^ 4 * u ^ 8 - (1701 / 8 : ℝ) * s ^ 4 * u ^ 6 + (1701 / 8 : ℝ) * s ^ 4 * u ^ 4 - (567 / 8 : ℝ) * s ^ 4 * u ^ 2 - (189 / 8 : ℝ) * s ^ 2 * u ^ 8 + (567 / 8 : ℝ) * s ^ 2 * u ^ 6 - (567 / 8 : ℝ) * s ^ 2 * u ^ 4 + (189 / 8 : ℝ) * s ^ 2 * u ^ 2) := by
        intro φ
        repeat rw [bilinearEval_eq_sum]
        repeat (first | rw [vec4_zero] | rw [vec4_one] | rw [vec4_two] | rw [vec4_three] | rw [azim_zero] | rw [azim_one] | rw [azim_two] | rw [azim_three])
        simp only [cubicRicci_fg_unitRadius hs hu φ]
        refine eq_of_sub_eq_mul_hsph
          (Q := (let y1 := unitRadiusEmbed s u φ 1; let y2 := unitRadiusEmbed s u φ 2; (405 / 8 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 6 - (567 / 8 : ℝ) * s ^ 8 * y2 ^ 2 * u ^ 4 - (81 / 8 : ℝ) * s ^ 8 * u ^ 6 + (81 / 4 : ℝ) * s ^ 8 * u ^ 4 - (81 / 8 : ℝ) * s ^ 8 * u ^ 2 + (81 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 6 + (513 / 4 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 4 + (459 / 8 : ℝ) * s ^ 6 * u ^ 6 - (459 / 4 : ℝ) * s ^ 6 * u ^ 4 + (459 / 8 : ℝ) * s ^ 6 * u ^ 2 - (135 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 6 - (243 / 2 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 - (567 / 8 : ℝ) * s ^ 4 * u ^ 6 + (567 / 4 : ℝ) * s ^ 4 * u ^ 4 - (567 / 8 : ℝ) * s ^ 4 * u ^ 2 + (243 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 6 + (27 / 4 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 + (189 / 8 : ℝ) * s ^ 2 * u ^ 6 - (189 / 4 : ℝ) * s ^ 2 * u ^ 4 + (189 / 8 : ℝ) * s ^ 2 * u ^ 2 - (81 / 8 : ℝ) * y2 ^ 2 * u ^ 6 + (27 / 8 : ℝ) * y2 ^ 2 * u ^ 4))
          (sphere_rel_unitRadiusEmbed s hu φ) ?_
        have h3 : unitRadiusEmbed s u φ 3 = u := rfl
        dsimp only [azimuthalKillingVec, fgR3Fast, fgR3Fast_s0, fgR3Fast_s0_e1, fgR3Fast_s0_e2, fgR3Fast_s1, fgR3Fast_s1_e0, fgR3Fast_s1_e1, fgR3Fast_s1_e2, fgR3Fast_s1_e3, fgR3Fast_s2, fgR3Fast_s2_e0, fgR3Fast_s2_e1, fgR3Fast_s2_e2, fgR3Fast_s2_e3, fgR3Fast_s3, fgR3Fast_s3_e1, fgR3Fast_s3_e2, h3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
        try rw [h3]
        ring
      rw [funext hphi, azimuthalAvg_const]
      ring
    rw [intervalIntegral.integral_congr hu_eq, fgR3_u_int_23 s]
  unfold axialLambdaIBP
  dsimp only []
  rw [hr23 1 ⟨by norm_num, le_rfl⟩, hr23 (-1) ⟨le_rfl, by norm_num⟩]
  have hs_eq : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
      legendreP2 s *
        ((5 / 12 : ℝ) * ∫ u in (-1 : ℝ)..1,
          (-3 * u) * azimuthalAvg (fun φ =>
            let x := unitRadiusEmbed s u φ
            bilinearEval
              (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave x)
              ![0, x 1, x 2, x 3] (azimuthalKillingVec x))) +
      ((9 * s ^ 2 - 1) / 2 - 2 * legendreP2 s) *
        ((5 / 48 : ℝ) * ∫ u in (-1 : ℝ)..1,
          (3 : ℝ) * azimuthalAvg (fun φ =>
            let x := unitRadiusEmbed s u φ
            bilinearEval
              (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave x)
              ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2] (azimuthalKillingVec x))) =
      (-((459 / 112 : ℝ) * s ^ 10) + (1485 / 112 : ℝ) * s ^ 8 - (891 / 56 : ℝ) * s ^ 6 + (309 / 56 : ℝ) * s ^ 4 - (9 / 16 : ℝ) * s ^ 2 + (9 / 112 : ℝ)) := by
    intro s hs
    rw [Set.uIcc_of_le hle] at hs
    rw [hr13 s hs, hr23 s hs]
    unfold legendreP2
    ring
  rw [intervalIntegral.integral_congr hs_eq, fgR3_s_int]
  norm_num

private lemma fgR2_u_0_00 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, ((45 / 8 : ℝ) * s ^ 6 * u ^ 4 - (9 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (81 : ℝ) * s ^ 4 * u ^ 4 - (297 / 4 : ℝ) * s ^ 4 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 - (567 / 8 : ℝ) * s ^ 2 * u ^ 4 + (297 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 + (63 / 4 : ℝ) * u ^ 4 - (63 / 4 : ℝ) * u ^ 2)) = (3 : ℝ) * s ^ 6 - (63 / 5 : ℝ) * s ^ 4 + (117 / 5 : ℝ) * s ^ 2 - (21 / 5 : ℝ) := by
  let F : ℝ → ℝ := fun x => (9 / 8 : ℝ) * s ^ 6 * x ^ 5 - (3 / 4 : ℝ) * s ^ 6 * x ^ 3 + (9 / 8 : ℝ) * s ^ 6 * x + (81 / 5 : ℝ) * s ^ 4 * x ^ 5 - (99 / 4 : ℝ) * s ^ 4 * x ^ 3 + (9 / 4 : ℝ) * s ^ 4 * x - (567 / 40 : ℝ) * s ^ 2 * x ^ 5 + (99 / 4 : ℝ) * s ^ 2 * x ^ 3 + (9 / 8 : ℝ) * s ^ 2 * x + (63 / 20 : ℝ) * x ^ 5 - (21 / 4 : ℝ) * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F ((45 / 8 : ℝ) * s ^ 6 * x ^ 4 - (9 / 4 : ℝ) * s ^ 6 * x ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (81 : ℝ) * s ^ 4 * x ^ 4 - (297 / 4 : ℝ) * s ^ 4 * x ^ 2 + (9 / 4 : ℝ) * s ^ 4 - (567 / 8 : ℝ) * s ^ 2 * x ^ 4 + (297 / 4 : ℝ) * s ^ 2 * x ^ 2 + (9 / 8 : ℝ) * s ^ 2 + (63 / 4 : ℝ) * x ^ 4 - (63 / 4 : ℝ) * x ^ 2) x := by
    intro x
    have hd := ((((hasDerivAt_pow 5 x).const_mul ((9 / 8 : ℝ) * s ^ 6 + (81 / 5 : ℝ) * s ^ 4 - (567 / 40 : ℝ) * s ^ 2 + (63 / 20 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-((3 / 4 : ℝ) * s ^ 6) - (99 / 4 : ℝ) * s ^ 4 + (99 / 4 : ℝ) * s ^ 2 - (21 / 4 : ℝ)))).add ((hasDerivAt_id x).const_mul ((9 / 8 : ℝ) * s ^ 6 + (9 / 4 : ℝ) * s ^ 4 + (9 / 8 : ℝ) * s ^ 2)))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => ((45 / 8 : ℝ) * s ^ 6 * u ^ 4 - (9 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (81 : ℝ) * s ^ 4 * u ^ 4 - (297 / 4 : ℝ) * s ^ 4 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 - (567 / 8 : ℝ) * s ^ 2 * u ^ 4 + (297 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 + (63 / 4 : ℝ) * u ^ 4 - (63 / 4 : ℝ) * u ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_0_00  :
    (∫ s in (-1 : ℝ)..1, (-((9 / 16 : ℝ) * s ^ 8) + (33 / 10 : ℝ) * s ^ 6 - (333 / 40 : ℝ) * s ^ 4 + (81 / 10 : ℝ) * s ^ 2 - (21 / 16 : ℝ))) = (46 / 175 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((1 / 16 : ℝ) * x ^ 9) + (33 / 70 : ℝ) * x ^ 7 - (333 / 200 : ℝ) * x ^ 5 + (27 / 10 : ℝ) * x ^ 3 - (21 / 16 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((9 / 16 : ℝ) * x ^ 8) + (33 / 10 : ℝ) * x ^ 6 - (333 / 40 : ℝ) * x ^ 4 + (81 / 10 : ℝ) * x ^ 2 - (21 / 16 : ℝ)) x := by
    intro x
    have hd := ((((((hasDerivAt_pow 9 x).const_mul ((-1 / 16 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul ((33 / 70 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((-333 / 200 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((27 / 10 : ℝ)))).add ((hasDerivAt_id x).const_mul ((-21 / 16 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => (-((9 / 16 : ℝ) * s ^ 8) + (33 / 10 : ℝ) * s ^ 6 - (333 / 40 : ℝ) * s ^ 4 + (81 / 10 : ℝ) * s ^ 2 - (21 / 16 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_0_01 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, (-((513 / 8 : ℝ) * s ^ 5 * u ^ 4) + (54 : ℝ) * s ^ 5 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 + (153 / 4 : ℝ) * s ^ 3 * u ^ 4 - (45 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 - (45 / 8 : ℝ) * s * u ^ 4 + (9 : ℝ) * s * u ^ 2 + (9 / 8 : ℝ) * s)) = (18 / 5 : ℝ) * s ^ 5 - (96 / 5 : ℝ) * s ^ 3 + (6 : ℝ) * s := by
  let F : ℝ → ℝ := fun x => -((513 / 40 : ℝ) * s ^ 5 * x ^ 5) + (18 : ℝ) * s ^ 5 * x ^ 3 - (27 / 8 : ℝ) * s ^ 5 * x + (153 / 20 : ℝ) * s ^ 3 * x ^ 5 - (15 : ℝ) * s ^ 3 * x ^ 3 - (9 / 4 : ℝ) * s ^ 3 * x - (9 / 8 : ℝ) * s * x ^ 5 + (3 : ℝ) * s * x ^ 3 + (9 / 8 : ℝ) * s * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((513 / 8 : ℝ) * s ^ 5 * x ^ 4) + (54 : ℝ) * s ^ 5 * x ^ 2 - (27 / 8 : ℝ) * s ^ 5 + (153 / 4 : ℝ) * s ^ 3 * x ^ 4 - (45 : ℝ) * s ^ 3 * x ^ 2 - (9 / 4 : ℝ) * s ^ 3 - (45 / 8 : ℝ) * s * x ^ 4 + (9 : ℝ) * s * x ^ 2 + (9 / 8 : ℝ) * s) x := by
    intro x
    have hd := ((((hasDerivAt_pow 5 x).const_mul (-((513 / 40 : ℝ) * s ^ 5) + (153 / 20 : ℝ) * s ^ 3 - (9 / 8 : ℝ) * s)).add ((hasDerivAt_pow 3 x).const_mul ((18 : ℝ) * s ^ 5 - (15 : ℝ) * s ^ 3 + (3 : ℝ) * s))).add ((hasDerivAt_id x).const_mul (-((27 / 8 : ℝ) * s ^ 5) - (9 / 4 : ℝ) * s ^ 3 + (9 / 8 : ℝ) * s)))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => (-((513 / 8 : ℝ) * s ^ 5 * u ^ 4) + (54 : ℝ) * s ^ 5 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 + (153 / 4 : ℝ) * s ^ 3 * u ^ 4 - (45 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 - (45 / 8 : ℝ) * s * u ^ 4 + (9 : ℝ) * s * u ^ 2 + (9 / 8 : ℝ) * s)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_0_01  :
    (∫ s in (-1 : ℝ)..1, ((27 / 20 : ℝ) * s ^ 10 - (54 / 5 : ℝ) * s ^ 8 + (132 / 5 : ℝ) * s ^ 6 - (162 / 5 : ℝ) * s ^ 4 + (33 / 4 : ℝ) * s ^ 2)) = (-3988 / 1925 : ℝ) := by
  let F : ℝ → ℝ := fun x => (27 / 220 : ℝ) * x ^ 11 - (6 / 5 : ℝ) * x ^ 9 + (132 / 35 : ℝ) * x ^ 7 - (162 / 25 : ℝ) * x ^ 5 + (11 / 4 : ℝ) * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F ((27 / 20 : ℝ) * x ^ 10 - (54 / 5 : ℝ) * x ^ 8 + (132 / 5 : ℝ) * x ^ 6 - (162 / 5 : ℝ) * x ^ 4 + (33 / 4 : ℝ) * x ^ 2) x := by
    intro x
    have hd := ((((((hasDerivAt_pow 11 x).const_mul ((27 / 220 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((-6 / 5 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((132 / 35 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((-162 / 25 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((11 / 4 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => ((27 / 20 : ℝ) * s ^ 10 - (54 / 5 : ℝ) * s ^ 8 + (132 / 5 : ℝ) * s ^ 6 - (162 / 5 : ℝ) * s ^ 4 + (33 / 4 : ℝ) * s ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_0_11 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, ((117 / 4 : ℝ) * s ^ 6 * u ^ 4 - (117 / 4 : ℝ) * s ^ 6 * u ^ 2 + (189 / 8 : ℝ) * s ^ 4 * u ^ 4 + (27 / 4 : ℝ) * s ^ 4 * u ^ 2 + (81 / 8 : ℝ) * s ^ 4 - (63 / 2 : ℝ) * s ^ 2 * u ^ 4 + (45 / 4 : ℝ) * s ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 2 + (81 / 8 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (9 / 8 : ℝ))) = -((39 / 5 : ℝ) * s ^ 6) + (171 / 5 : ℝ) * s ^ 4 - (93 / 5 : ℝ) * s ^ 2 + (9 / 5 : ℝ) := by
  let F : ℝ → ℝ := fun x => (117 / 20 : ℝ) * s ^ 6 * x ^ 5 - (39 / 4 : ℝ) * s ^ 6 * x ^ 3 + (189 / 40 : ℝ) * s ^ 4 * x ^ 5 + (9 / 4 : ℝ) * s ^ 4 * x ^ 3 + (81 / 8 : ℝ) * s ^ 4 * x - (63 / 10 : ℝ) * s ^ 2 * x ^ 5 + (15 / 4 : ℝ) * s ^ 2 * x ^ 3 - (27 / 4 : ℝ) * s ^ 2 * x + (81 / 40 : ℝ) * x ^ 5 - (9 / 4 : ℝ) * x ^ 3 + (9 / 8 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F ((117 / 4 : ℝ) * s ^ 6 * x ^ 4 - (117 / 4 : ℝ) * s ^ 6 * x ^ 2 + (189 / 8 : ℝ) * s ^ 4 * x ^ 4 + (27 / 4 : ℝ) * s ^ 4 * x ^ 2 + (81 / 8 : ℝ) * s ^ 4 - (63 / 2 : ℝ) * s ^ 2 * x ^ 4 + (45 / 4 : ℝ) * s ^ 2 * x ^ 2 - (27 / 4 : ℝ) * s ^ 2 + (81 / 8 : ℝ) * x ^ 4 - (27 / 4 : ℝ) * x ^ 2 + (9 / 8 : ℝ)) x := by
    intro x
    have hd := ((((hasDerivAt_pow 5 x).const_mul ((117 / 20 : ℝ) * s ^ 6 + (189 / 40 : ℝ) * s ^ 4 - (63 / 10 : ℝ) * s ^ 2 + (81 / 40 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul (-((39 / 4 : ℝ) * s ^ 6) + (9 / 4 : ℝ) * s ^ 4 + (15 / 4 : ℝ) * s ^ 2 - (9 / 4 : ℝ)))).add ((hasDerivAt_id x).const_mul ((81 / 8 : ℝ) * s ^ 4 - (27 / 4 : ℝ) * s ^ 2 + (9 / 8 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => ((117 / 4 : ℝ) * s ^ 6 * u ^ 4 - (117 / 4 : ℝ) * s ^ 6 * u ^ 2 + (189 / 8 : ℝ) * s ^ 4 * u ^ 4 + (27 / 4 : ℝ) * s ^ 4 * u ^ 2 + (81 / 8 : ℝ) * s ^ 4 - (63 / 2 : ℝ) * s ^ 2 * u ^ 4 + (45 / 4 : ℝ) * s ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 2 + (81 / 8 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (9 / 8 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_0_11  :
    (∫ s in (-1 : ℝ)..1, ((117 / 80 : ℝ) * s ^ 8 - (51 / 4 : ℝ) * s ^ 6 + (1251 / 40 : ℝ) * s ^ 4 - (309 / 20 : ℝ) * s ^ 2 + (117 / 80 : ℝ))) = (318 / 175 : ℝ) := by
  let F : ℝ → ℝ := fun x => (13 / 80 : ℝ) * x ^ 9 - (51 / 28 : ℝ) * x ^ 7 + (1251 / 200 : ℝ) * x ^ 5 - (103 / 20 : ℝ) * x ^ 3 + (117 / 80 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F ((117 / 80 : ℝ) * x ^ 8 - (51 / 4 : ℝ) * x ^ 6 + (1251 / 40 : ℝ) * x ^ 4 - (309 / 20 : ℝ) * x ^ 2 + (117 / 80 : ℝ)) x := by
    intro x
    have hd := ((((((hasDerivAt_pow 9 x).const_mul ((13 / 80 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul ((-51 / 28 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((1251 / 200 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((-103 / 20 : ℝ)))).add ((hasDerivAt_id x).const_mul ((117 / 80 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => ((117 / 80 : ℝ) * s ^ 8 - (51 / 4 : ℝ) * s ^ 6 + (1251 / 40 : ℝ) * s ^ 4 - (309 / 20 : ℝ) * s ^ 2 + (117 / 80 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_0_Tr (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, (-((18 : ℝ) * s ^ 6 * u ^ 4) + (63 / 4 : ℝ) * s ^ 6 * u ^ 2 - (9 / 4 : ℝ) * s ^ 6 + (261 / 2 : ℝ) * s ^ 4 * u ^ 4 - (459 / 4 : ℝ) * s ^ 4 * u ^ 2 + (63 / 4 : ℝ) * s ^ 4 - (117 : ℝ) * s ^ 2 * u ^ 4 + (405 / 4 : ℝ) * s ^ 2 * u ^ 2 - (63 / 4 : ℝ) * s ^ 2 + (45 / 2 : ℝ) * u ^ 4 - (81 / 4 : ℝ) * u ^ 2 + (9 / 4 : ℝ))) = -((6 / 5 : ℝ) * s ^ 6) + (36 / 5 : ℝ) * s ^ 4 - (54 / 5 : ℝ) * s ^ 2 := by
  let F : ℝ → ℝ := fun x => -((18 / 5 : ℝ) * s ^ 6 * x ^ 5) + (21 / 4 : ℝ) * s ^ 6 * x ^ 3 - (9 / 4 : ℝ) * s ^ 6 * x + (261 / 10 : ℝ) * s ^ 4 * x ^ 5 - (153 / 4 : ℝ) * s ^ 4 * x ^ 3 + (63 / 4 : ℝ) * s ^ 4 * x - (117 / 5 : ℝ) * s ^ 2 * x ^ 5 + (135 / 4 : ℝ) * s ^ 2 * x ^ 3 - (63 / 4 : ℝ) * s ^ 2 * x + (9 / 2 : ℝ) * x ^ 5 - (27 / 4 : ℝ) * x ^ 3 + (9 / 4 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((18 : ℝ) * s ^ 6 * x ^ 4) + (63 / 4 : ℝ) * s ^ 6 * x ^ 2 - (9 / 4 : ℝ) * s ^ 6 + (261 / 2 : ℝ) * s ^ 4 * x ^ 4 - (459 / 4 : ℝ) * s ^ 4 * x ^ 2 + (63 / 4 : ℝ) * s ^ 4 - (117 : ℝ) * s ^ 2 * x ^ 4 + (405 / 4 : ℝ) * s ^ 2 * x ^ 2 - (63 / 4 : ℝ) * s ^ 2 + (45 / 2 : ℝ) * x ^ 4 - (81 / 4 : ℝ) * x ^ 2 + (9 / 4 : ℝ)) x := by
    intro x
    have hd := ((((hasDerivAt_pow 5 x).const_mul (-((18 / 5 : ℝ) * s ^ 6) + (261 / 10 : ℝ) * s ^ 4 - (117 / 5 : ℝ) * s ^ 2 + (9 / 2 : ℝ))).add ((hasDerivAt_pow 3 x).const_mul ((21 / 4 : ℝ) * s ^ 6 - (153 / 4 : ℝ) * s ^ 4 + (135 / 4 : ℝ) * s ^ 2 - (27 / 4 : ℝ)))).add ((hasDerivAt_id x).const_mul (-((9 / 4 : ℝ) * s ^ 6) + (63 / 4 : ℝ) * s ^ 4 - (63 / 4 : ℝ) * s ^ 2 + (9 / 4 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => (-((18 : ℝ) * s ^ 6 * u ^ 4) + (63 / 4 : ℝ) * s ^ 6 * u ^ 2 - (9 / 4 : ℝ) * s ^ 6 + (261 / 2 : ℝ) * s ^ 4 * u ^ 4 - (459 / 4 : ℝ) * s ^ 4 * u ^ 2 + (63 / 4 : ℝ) * s ^ 4 - (117 : ℝ) * s ^ 2 * u ^ 4 + (405 / 4 : ℝ) * s ^ 2 * u ^ 2 - (63 / 4 : ℝ) * s ^ 2 + (45 / 2 : ℝ) * u ^ 4 - (81 / 4 : ℝ) * u ^ 2 + (9 / 4 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_0_Tr  :
    (∫ s in (-1 : ℝ)..1, (-((9 / 10 : ℝ) * s ^ 10) + (243 / 40 : ℝ) * s ^ 8 - (99 / 8 : ℝ) * s ^ 6 + (297 / 40 : ℝ) * s ^ 4 - (81 / 40 : ℝ) * s ^ 2)) = (-1404 / 1925 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((9 / 110 : ℝ) * x ^ 11) + (27 / 40 : ℝ) * x ^ 9 - (99 / 56 : ℝ) * x ^ 7 + (297 / 200 : ℝ) * x ^ 5 - (27 / 40 : ℝ) * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((9 / 10 : ℝ) * x ^ 10) + (243 / 40 : ℝ) * x ^ 8 - (99 / 8 : ℝ) * x ^ 6 + (297 / 40 : ℝ) * x ^ 4 - (81 / 40 : ℝ) * x ^ 2) x := by
    intro x
    have hd := ((((((hasDerivAt_pow 11 x).const_mul ((-9 / 110 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((27 / 40 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((-99 / 56 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((297 / 200 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((-27 / 40 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => (-((9 / 10 : ℝ) * s ^ 10) + (243 / 40 : ℝ) * s ^ 8 - (99 / 8 : ℝ) * s ^ 6 + (297 / 40 : ℝ) * s ^ 4 - (81 / 40 : ℝ) * s ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_2_00 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, ((135 / 16 : ℝ) * s ^ 6 * u ^ 6 - (99 / 16 : ℝ) * s ^ 6 * u ^ 4 + (45 / 16 : ℝ) * s ^ 6 * u ^ 2 - (9 / 16 : ℝ) * s ^ 6 + (243 / 2 : ℝ) * s ^ 4 * u ^ 6 - (1215 / 8 : ℝ) * s ^ 4 * u ^ 4 + (81 / 2 : ℝ) * s ^ 4 * u ^ 2 - (9 / 8 : ℝ) * s ^ 4 - (1701 / 16 : ℝ) * s ^ 2 * u ^ 6 + (2349 / 16 : ℝ) * s ^ 2 * u ^ 4 - (567 / 16 : ℝ) * s ^ 2 * u ^ 2 - (9 / 16 : ℝ) * s ^ 2 + (189 / 8 : ℝ) * u ^ 6 - (63 / 2 : ℝ) * u ^ 4 + (63 / 8 : ℝ) * u ^ 2)) = (24 / 35 : ℝ) * s ^ 6 - (9 / 7 : ℝ) * s ^ 4 + (18 / 5 : ℝ) * s ^ 2 - (3 / 5 : ℝ) := by
  let F : ℝ → ℝ := fun x => (135 / 112 : ℝ) * s ^ 6 * x ^ 7 - (99 / 80 : ℝ) * s ^ 6 * x ^ 5 + (15 / 16 : ℝ) * s ^ 6 * x ^ 3 - (9 / 16 : ℝ) * s ^ 6 * x + (243 / 14 : ℝ) * s ^ 4 * x ^ 7 - (243 / 8 : ℝ) * s ^ 4 * x ^ 5 + (27 / 2 : ℝ) * s ^ 4 * x ^ 3 - (9 / 8 : ℝ) * s ^ 4 * x - (243 / 16 : ℝ) * s ^ 2 * x ^ 7 + (2349 / 80 : ℝ) * s ^ 2 * x ^ 5 - (189 / 16 : ℝ) * s ^ 2 * x ^ 3 - (9 / 16 : ℝ) * s ^ 2 * x + (27 / 8 : ℝ) * x ^ 7 - (63 / 10 : ℝ) * x ^ 5 + (21 / 8 : ℝ) * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F ((135 / 16 : ℝ) * s ^ 6 * x ^ 6 - (99 / 16 : ℝ) * s ^ 6 * x ^ 4 + (45 / 16 : ℝ) * s ^ 6 * x ^ 2 - (9 / 16 : ℝ) * s ^ 6 + (243 / 2 : ℝ) * s ^ 4 * x ^ 6 - (1215 / 8 : ℝ) * s ^ 4 * x ^ 4 + (81 / 2 : ℝ) * s ^ 4 * x ^ 2 - (9 / 8 : ℝ) * s ^ 4 - (1701 / 16 : ℝ) * s ^ 2 * x ^ 6 + (2349 / 16 : ℝ) * s ^ 2 * x ^ 4 - (567 / 16 : ℝ) * s ^ 2 * x ^ 2 - (9 / 16 : ℝ) * s ^ 2 + (189 / 8 : ℝ) * x ^ 6 - (63 / 2 : ℝ) * x ^ 4 + (63 / 8 : ℝ) * x ^ 2) x := by
    intro x
    have hd := (((((hasDerivAt_pow 7 x).const_mul ((135 / 112 : ℝ) * s ^ 6 + (243 / 14 : ℝ) * s ^ 4 - (243 / 16 : ℝ) * s ^ 2 + (27 / 8 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-((99 / 80 : ℝ) * s ^ 6) - (243 / 8 : ℝ) * s ^ 4 + (2349 / 80 : ℝ) * s ^ 2 - (63 / 10 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((15 / 16 : ℝ) * s ^ 6 + (27 / 2 : ℝ) * s ^ 4 - (189 / 16 : ℝ) * s ^ 2 + (21 / 8 : ℝ)))).add ((hasDerivAt_id x).const_mul (-((9 / 16 : ℝ) * s ^ 6) - (9 / 8 : ℝ) * s ^ 4 - (9 / 16 : ℝ) * s ^ 2)))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => ((135 / 16 : ℝ) * s ^ 6 * u ^ 6 - (99 / 16 : ℝ) * s ^ 6 * u ^ 4 + (45 / 16 : ℝ) * s ^ 6 * u ^ 2 - (9 / 16 : ℝ) * s ^ 6 + (243 / 2 : ℝ) * s ^ 4 * u ^ 6 - (1215 / 8 : ℝ) * s ^ 4 * u ^ 4 + (81 / 2 : ℝ) * s ^ 4 * u ^ 2 - (9 / 8 : ℝ) * s ^ 4 - (1701 / 16 : ℝ) * s ^ 2 * u ^ 6 + (2349 / 16 : ℝ) * s ^ 2 * u ^ 4 - (567 / 16 : ℝ) * s ^ 2 * u ^ 2 - (9 / 16 : ℝ) * s ^ 2 + (189 / 8 : ℝ) * u ^ 6 - (63 / 2 : ℝ) * u ^ 4 + (63 / 8 : ℝ) * u ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_2_00  :
    (∫ s in (-1 : ℝ)..1, (-((30 / 49 : ℝ) * s ^ 10) + (169 / 196 : ℝ) * s ^ 8 - (493 / 196 : ℝ) * s ^ 6 - (249 / 196 : ℝ) * s ^ 4 + (31 / 28 : ℝ) * s ^ 2 - (1 / 7 : ℝ))) = (-117856 / 169785 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((30 / 539 : ℝ) * x ^ 11) + (169 / 1764 : ℝ) * x ^ 9 - (493 / 1372 : ℝ) * x ^ 7 - (249 / 980 : ℝ) * x ^ 5 + (31 / 84 : ℝ) * x ^ 3 - (1 / 7 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((30 / 49 : ℝ) * x ^ 10) + (169 / 196 : ℝ) * x ^ 8 - (493 / 196 : ℝ) * x ^ 6 - (249 / 196 : ℝ) * x ^ 4 + (31 / 28 : ℝ) * x ^ 2 - (1 / 7 : ℝ)) x := by
    intro x
    have hd := (((((((hasDerivAt_pow 11 x).const_mul ((-30 / 539 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((169 / 1764 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((-493 / 1372 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((-249 / 980 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((31 / 84 : ℝ)))).add ((hasDerivAt_id x).const_mul ((-1 / 7 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => (-((30 / 49 : ℝ) * s ^ 10) + (169 / 196 : ℝ) * s ^ 8 - (493 / 196 : ℝ) * s ^ 6 - (249 / 196 : ℝ) * s ^ 4 + (31 / 28 : ℝ) * s ^ 2 - (1 / 7 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_2_01 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, (-((1539 / 16 : ℝ) * s ^ 5 * u ^ 6) + (1809 / 16 : ℝ) * s ^ 5 * u ^ 4 - (513 / 16 : ℝ) * s ^ 5 * u ^ 2 + (27 / 16 : ℝ) * s ^ 5 + (459 / 8 : ℝ) * s ^ 3 * u ^ 6 - (693 / 8 : ℝ) * s ^ 3 * u ^ 4 + (153 / 8 : ℝ) * s ^ 3 * u ^ 2 + (9 / 8 : ℝ) * s ^ 3 - (135 / 16 : ℝ) * s * u ^ 6 + (261 / 16 : ℝ) * s * u ^ 4 - (45 / 16 : ℝ) * s * u ^ 2 - (9 / 16 : ℝ) * s)) = -((9 / 35 : ℝ) * s ^ 5) - (114 / 35 : ℝ) * s ^ 3 + (39 / 35 : ℝ) * s := by
  let F : ℝ → ℝ := fun x => -((1539 / 112 : ℝ) * s ^ 5 * x ^ 7) + (1809 / 80 : ℝ) * s ^ 5 * x ^ 5 - (171 / 16 : ℝ) * s ^ 5 * x ^ 3 + (27 / 16 : ℝ) * s ^ 5 * x + (459 / 56 : ℝ) * s ^ 3 * x ^ 7 - (693 / 40 : ℝ) * s ^ 3 * x ^ 5 + (51 / 8 : ℝ) * s ^ 3 * x ^ 3 + (9 / 8 : ℝ) * s ^ 3 * x - (135 / 112 : ℝ) * s * x ^ 7 + (261 / 80 : ℝ) * s * x ^ 5 - (15 / 16 : ℝ) * s * x ^ 3 - (9 / 16 : ℝ) * s * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((1539 / 16 : ℝ) * s ^ 5 * x ^ 6) + (1809 / 16 : ℝ) * s ^ 5 * x ^ 4 - (513 / 16 : ℝ) * s ^ 5 * x ^ 2 + (27 / 16 : ℝ) * s ^ 5 + (459 / 8 : ℝ) * s ^ 3 * x ^ 6 - (693 / 8 : ℝ) * s ^ 3 * x ^ 4 + (153 / 8 : ℝ) * s ^ 3 * x ^ 2 + (9 / 8 : ℝ) * s ^ 3 - (135 / 16 : ℝ) * s * x ^ 6 + (261 / 16 : ℝ) * s * x ^ 4 - (45 / 16 : ℝ) * s * x ^ 2 - (9 / 16 : ℝ) * s) x := by
    intro x
    have hd := (((((hasDerivAt_pow 7 x).const_mul (-((1539 / 112 : ℝ) * s ^ 5) + (459 / 56 : ℝ) * s ^ 3 - (135 / 112 : ℝ) * s)).add ((hasDerivAt_pow 5 x).const_mul ((1809 / 80 : ℝ) * s ^ 5 - (693 / 40 : ℝ) * s ^ 3 + (261 / 80 : ℝ) * s))).add ((hasDerivAt_pow 3 x).const_mul (-((171 / 16 : ℝ) * s ^ 5) + (51 / 8 : ℝ) * s ^ 3 - (15 / 16 : ℝ) * s))).add ((hasDerivAt_id x).const_mul ((27 / 16 : ℝ) * s ^ 5 + (9 / 8 : ℝ) * s ^ 3 - (9 / 16 : ℝ) * s)))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => (-((1539 / 16 : ℝ) * s ^ 5 * u ^ 6) + (1809 / 16 : ℝ) * s ^ 5 * u ^ 4 - (513 / 16 : ℝ) * s ^ 5 * u ^ 2 + (27 / 16 : ℝ) * s ^ 5 + (459 / 8 : ℝ) * s ^ 3 * u ^ 6 - (693 / 8 : ℝ) * s ^ 3 * u ^ 4 + (153 / 8 : ℝ) * s ^ 3 * u ^ 2 + (9 / 8 : ℝ) * s ^ 3 - (135 / 16 : ℝ) * s * u ^ 6 + (261 / 16 : ℝ) * s * u ^ 4 - (45 / 16 : ℝ) * s * u ^ 2 - (9 / 16 : ℝ) * s)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_2_01  :
    (∫ s in (-1 : ℝ)..1, ((45 / 49 : ℝ) * s ^ 8 + (561 / 49 : ℝ) * s ^ 6 - (309 / 49 : ℝ) * s ^ 4 + (39 / 49 : ℝ) * s ^ 2)) = (2544 / 1715 : ℝ) := by
  let F : ℝ → ℝ := fun x => (5 / 49 : ℝ) * x ^ 9 + (561 / 343 : ℝ) * x ^ 7 - (309 / 245 : ℝ) * x ^ 5 + (13 / 49 : ℝ) * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F ((45 / 49 : ℝ) * x ^ 8 + (561 / 49 : ℝ) * x ^ 6 - (309 / 49 : ℝ) * x ^ 4 + (39 / 49 : ℝ) * x ^ 2) x := by
    intro x
    have hd := (((((hasDerivAt_pow 9 x).const_mul ((5 / 49 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul ((561 / 343 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((-309 / 245 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((13 / 49 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => ((45 / 49 : ℝ) * s ^ 8 + (561 / 49 : ℝ) * s ^ 6 - (309 / 49 : ℝ) * s ^ 4 + (39 / 49 : ℝ) * s ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_2_11 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, ((351 / 8 : ℝ) * s ^ 6 * u ^ 6 - (117 / 2 : ℝ) * s ^ 6 * u ^ 4 + (117 / 8 : ℝ) * s ^ 6 * u ^ 2 + (567 / 16 : ℝ) * s ^ 4 * u ^ 6 - (27 / 16 : ℝ) * s ^ 4 * u ^ 4 + (189 / 16 : ℝ) * s ^ 4 * u ^ 2 - (81 / 16 : ℝ) * s ^ 4 - (189 / 4 : ℝ) * s ^ 2 * u ^ 6 + (261 / 8 : ℝ) * s ^ 2 * u ^ 4 - (63 / 4 : ℝ) * s ^ 2 * u ^ 2 + (27 / 8 : ℝ) * s ^ 2 + (243 / 16 : ℝ) * u ^ 6 - (243 / 16 : ℝ) * u ^ 4 + (81 / 16 : ℝ) * u ^ 2 - (9 / 16 : ℝ))) = -((39 / 35 : ℝ) * s ^ 6) + (36 / 5 : ℝ) * s ^ 4 - (21 / 5 : ℝ) * s ^ 2 + (18 / 35 : ℝ) := by
  let F : ℝ → ℝ := fun x => (351 / 56 : ℝ) * s ^ 6 * x ^ 7 - (117 / 10 : ℝ) * s ^ 6 * x ^ 5 + (39 / 8 : ℝ) * s ^ 6 * x ^ 3 + (81 / 16 : ℝ) * s ^ 4 * x ^ 7 - (27 / 80 : ℝ) * s ^ 4 * x ^ 5 + (63 / 16 : ℝ) * s ^ 4 * x ^ 3 - (81 / 16 : ℝ) * s ^ 4 * x - (27 / 4 : ℝ) * s ^ 2 * x ^ 7 + (261 / 40 : ℝ) * s ^ 2 * x ^ 5 - (21 / 4 : ℝ) * s ^ 2 * x ^ 3 + (27 / 8 : ℝ) * s ^ 2 * x + (243 / 112 : ℝ) * x ^ 7 - (243 / 80 : ℝ) * x ^ 5 + (27 / 16 : ℝ) * x ^ 3 - (9 / 16 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F ((351 / 8 : ℝ) * s ^ 6 * x ^ 6 - (117 / 2 : ℝ) * s ^ 6 * x ^ 4 + (117 / 8 : ℝ) * s ^ 6 * x ^ 2 + (567 / 16 : ℝ) * s ^ 4 * x ^ 6 - (27 / 16 : ℝ) * s ^ 4 * x ^ 4 + (189 / 16 : ℝ) * s ^ 4 * x ^ 2 - (81 / 16 : ℝ) * s ^ 4 - (189 / 4 : ℝ) * s ^ 2 * x ^ 6 + (261 / 8 : ℝ) * s ^ 2 * x ^ 4 - (63 / 4 : ℝ) * s ^ 2 * x ^ 2 + (27 / 8 : ℝ) * s ^ 2 + (243 / 16 : ℝ) * x ^ 6 - (243 / 16 : ℝ) * x ^ 4 + (81 / 16 : ℝ) * x ^ 2 - (9 / 16 : ℝ)) x := by
    intro x
    have hd := (((((hasDerivAt_pow 7 x).const_mul ((351 / 56 : ℝ) * s ^ 6 + (81 / 16 : ℝ) * s ^ 4 - (27 / 4 : ℝ) * s ^ 2 + (243 / 112 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul (-((117 / 10 : ℝ) * s ^ 6) - (27 / 80 : ℝ) * s ^ 4 + (261 / 40 : ℝ) * s ^ 2 - (243 / 80 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((39 / 8 : ℝ) * s ^ 6 + (63 / 16 : ℝ) * s ^ 4 - (21 / 4 : ℝ) * s ^ 2 + (27 / 16 : ℝ)))).add ((hasDerivAt_id x).const_mul (-((81 / 16 : ℝ) * s ^ 4) + (27 / 8 : ℝ) * s ^ 2 - (9 / 16 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => ((351 / 8 : ℝ) * s ^ 6 * u ^ 6 - (117 / 2 : ℝ) * s ^ 6 * u ^ 4 + (117 / 8 : ℝ) * s ^ 6 * u ^ 2 + (567 / 16 : ℝ) * s ^ 4 * u ^ 6 - (27 / 16 : ℝ) * s ^ 4 * u ^ 4 + (189 / 16 : ℝ) * s ^ 4 * u ^ 2 - (81 / 16 : ℝ) * s ^ 4 - (189 / 4 : ℝ) * s ^ 2 * u ^ 6 + (261 / 8 : ℝ) * s ^ 2 * u ^ 4 - (63 / 4 : ℝ) * s ^ 2 * u ^ 2 + (27 / 8 : ℝ) * s ^ 2 + (243 / 16 : ℝ) * u ^ 6 - (243 / 16 : ℝ) * u ^ 4 + (81 / 16 : ℝ) * u ^ 2 - (9 / 16 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_2_11  :
    (∫ s in (-1 : ℝ)..1, ((585 / 392 : ℝ) * s ^ 10 - (893 / 98 : ℝ) * s ^ 8 + (80 / 49 : ℝ) * s ^ 6 + (971 / 196 : ℝ) * s ^ 4 - (929 / 392 : ℝ) * s ^ 2 + (51 / 196 : ℝ))) = (-61976 / 169785 : ℝ) := by
  let F : ℝ → ℝ := fun x => (585 / 4312 : ℝ) * x ^ 11 - (893 / 882 : ℝ) * x ^ 9 + (80 / 343 : ℝ) * x ^ 7 + (971 / 980 : ℝ) * x ^ 5 - (929 / 1176 : ℝ) * x ^ 3 + (51 / 196 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F ((585 / 392 : ℝ) * x ^ 10 - (893 / 98 : ℝ) * x ^ 8 + (80 / 49 : ℝ) * x ^ 6 + (971 / 196 : ℝ) * x ^ 4 - (929 / 392 : ℝ) * x ^ 2 + (51 / 196 : ℝ)) x := by
    intro x
    have hd := (((((((hasDerivAt_pow 11 x).const_mul ((585 / 4312 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((-893 / 882 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((80 / 343 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((971 / 980 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((-929 / 1176 : ℝ)))).add ((hasDerivAt_id x).const_mul ((51 / 196 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => ((585 / 392 : ℝ) * s ^ 10 - (893 / 98 : ℝ) * s ^ 8 + (80 / 49 : ℝ) * s ^ 6 + (971 / 196 : ℝ) * s ^ 4 - (929 / 392 : ℝ) * s ^ 2 + (51 / 196 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_2_Tr (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, (-((27 : ℝ) * s ^ 6 * u ^ 6) + (261 / 8 : ℝ) * s ^ 6 * u ^ 4 - (45 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (783 / 4 : ℝ) * s ^ 4 * u ^ 6 - (1899 / 8 : ℝ) * s ^ 4 * u ^ 4 + (81 : ℝ) * s ^ 4 * u ^ 2 - (63 / 8 : ℝ) * s ^ 4 - (351 / 2 : ℝ) * s ^ 2 * u ^ 6 + (1683 / 8 : ℝ) * s ^ 2 * u ^ 4 - (297 / 4 : ℝ) * s ^ 2 * u ^ 2 + (63 / 8 : ℝ) * s ^ 2 + (135 / 4 : ℝ) * u ^ 6 - (333 / 8 : ℝ) * u ^ 4 + (27 / 2 : ℝ) * u ^ 2 - (9 / 8 : ℝ))) = (3 / 35 : ℝ) * s ^ 6 - (27 / 35 : ℝ) * s ^ 4 + (9 / 35 : ℝ) * s ^ 2 - (9 / 35 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((27 / 7 : ℝ) * s ^ 6 * x ^ 7) + (261 / 40 : ℝ) * s ^ 6 * x ^ 5 - (15 / 4 : ℝ) * s ^ 6 * x ^ 3 + (9 / 8 : ℝ) * s ^ 6 * x + (783 / 28 : ℝ) * s ^ 4 * x ^ 7 - (1899 / 40 : ℝ) * s ^ 4 * x ^ 5 + (27 : ℝ) * s ^ 4 * x ^ 3 - (63 / 8 : ℝ) * s ^ 4 * x - (351 / 14 : ℝ) * s ^ 2 * x ^ 7 + (1683 / 40 : ℝ) * s ^ 2 * x ^ 5 - (99 / 4 : ℝ) * s ^ 2 * x ^ 3 + (63 / 8 : ℝ) * s ^ 2 * x + (135 / 28 : ℝ) * x ^ 7 - (333 / 40 : ℝ) * x ^ 5 + (9 / 2 : ℝ) * x ^ 3 - (9 / 8 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((27 : ℝ) * s ^ 6 * x ^ 6) + (261 / 8 : ℝ) * s ^ 6 * x ^ 4 - (45 / 4 : ℝ) * s ^ 6 * x ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (783 / 4 : ℝ) * s ^ 4 * x ^ 6 - (1899 / 8 : ℝ) * s ^ 4 * x ^ 4 + (81 : ℝ) * s ^ 4 * x ^ 2 - (63 / 8 : ℝ) * s ^ 4 - (351 / 2 : ℝ) * s ^ 2 * x ^ 6 + (1683 / 8 : ℝ) * s ^ 2 * x ^ 4 - (297 / 4 : ℝ) * s ^ 2 * x ^ 2 + (63 / 8 : ℝ) * s ^ 2 + (135 / 4 : ℝ) * x ^ 6 - (333 / 8 : ℝ) * x ^ 4 + (27 / 2 : ℝ) * x ^ 2 - (9 / 8 : ℝ)) x := by
    intro x
    have hd := (((((hasDerivAt_pow 7 x).const_mul (-((27 / 7 : ℝ) * s ^ 6) + (783 / 28 : ℝ) * s ^ 4 - (351 / 14 : ℝ) * s ^ 2 + (135 / 28 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul ((261 / 40 : ℝ) * s ^ 6 - (1899 / 40 : ℝ) * s ^ 4 + (1683 / 40 : ℝ) * s ^ 2 - (333 / 40 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul (-((15 / 4 : ℝ) * s ^ 6) + (27 : ℝ) * s ^ 4 - (99 / 4 : ℝ) * s ^ 2 + (9 / 2 : ℝ)))).add ((hasDerivAt_id x).const_mul ((9 / 8 : ℝ) * s ^ 6 - (63 / 8 : ℝ) * s ^ 4 + (63 / 8 : ℝ) * s ^ 2 - (9 / 8 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => (-((27 : ℝ) * s ^ 6 * u ^ 6) + (261 / 8 : ℝ) * s ^ 6 * u ^ 4 - (45 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (783 / 4 : ℝ) * s ^ 4 * u ^ 6 - (1899 / 8 : ℝ) * s ^ 4 * u ^ 4 + (81 : ℝ) * s ^ 4 * u ^ 2 - (63 / 8 : ℝ) * s ^ 4 - (351 / 2 : ℝ) * s ^ 2 * u ^ 6 + (1683 / 8 : ℝ) * s ^ 2 * u ^ 4 - (297 / 4 : ℝ) * s ^ 2 * u ^ 2 + (63 / 8 : ℝ) * s ^ 2 + (135 / 4 : ℝ) * u ^ 6 - (333 / 8 : ℝ) * u ^ 4 + (27 / 2 : ℝ) * u ^ 2 - (9 / 8 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_2_Tr  :
    (∫ s in (-1 : ℝ)..1, ((99 / 784 : ℝ) * s ^ 10 - (969 / 784 : ℝ) * s ^ 8 + (491 / 392 : ℝ) * s ^ 6 - (27 / 56 : ℝ) * s ^ 4 + (183 / 784 : ℝ) * s ^ 2 + (51 / 784 : ℝ))) = (1024 / 5145 : ℝ) := by
  let F : ℝ → ℝ := fun x => (9 / 784 : ℝ) * x ^ 11 - (323 / 2352 : ℝ) * x ^ 9 + (491 / 2744 : ℝ) * x ^ 7 - (27 / 280 : ℝ) * x ^ 5 + (61 / 784 : ℝ) * x ^ 3 + (51 / 784 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F ((99 / 784 : ℝ) * x ^ 10 - (969 / 784 : ℝ) * x ^ 8 + (491 / 392 : ℝ) * x ^ 6 - (27 / 56 : ℝ) * x ^ 4 + (183 / 784 : ℝ) * x ^ 2 + (51 / 784 : ℝ)) x := by
    intro x
    have hd := (((((((hasDerivAt_pow 11 x).const_mul ((9 / 784 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((-323 / 2352 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((491 / 2744 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((-27 / 280 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((61 / 784 : ℝ)))).add ((hasDerivAt_id x).const_mul ((51 / 784 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => ((99 / 784 : ℝ) * s ^ 10 - (969 / 784 : ℝ) * s ^ 8 + (491 / 392 : ℝ) * s ^ 6 - (27 / 56 : ℝ) * s ^ 4 + (183 / 784 : ℝ) * s ^ 2 + (51 / 784 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_2_TF (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, (-((351 / 8 : ℝ) * s ^ 6 * u ^ 6) + (351 / 4 : ℝ) * s ^ 6 * u ^ 4 - (351 / 8 : ℝ) * s ^ 6 * u ^ 2 + (1377 / 8 : ℝ) * s ^ 4 * u ^ 6 - (1377 / 4 : ℝ) * s ^ 4 * u ^ 4 + (1377 / 8 : ℝ) * s ^ 4 * u ^ 2 - (1161 / 8 : ℝ) * s ^ 2 * u ^ 6 + (1161 / 4 : ℝ) * s ^ 2 * u ^ 4 - (1161 / 8 : ℝ) * s ^ 2 * u ^ 2 + (135 / 8 : ℝ) * u ^ 6 - (135 / 4 : ℝ) * u ^ 4 + (135 / 8 : ℝ) * u ^ 2)) = -((234 / 35 : ℝ) * s ^ 6) + (918 / 35 : ℝ) * s ^ 4 - (774 / 35 : ℝ) * s ^ 2 + (18 / 7 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((351 / 56 : ℝ) * s ^ 6 * x ^ 7) + (351 / 20 : ℝ) * s ^ 6 * x ^ 5 - (117 / 8 : ℝ) * s ^ 6 * x ^ 3 + (1377 / 56 : ℝ) * s ^ 4 * x ^ 7 - (1377 / 20 : ℝ) * s ^ 4 * x ^ 5 + (459 / 8 : ℝ) * s ^ 4 * x ^ 3 - (1161 / 56 : ℝ) * s ^ 2 * x ^ 7 + (1161 / 20 : ℝ) * s ^ 2 * x ^ 5 - (387 / 8 : ℝ) * s ^ 2 * x ^ 3 + (135 / 56 : ℝ) * x ^ 7 - (27 / 4 : ℝ) * x ^ 5 + (45 / 8 : ℝ) * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((351 / 8 : ℝ) * s ^ 6 * x ^ 6) + (351 / 4 : ℝ) * s ^ 6 * x ^ 4 - (351 / 8 : ℝ) * s ^ 6 * x ^ 2 + (1377 / 8 : ℝ) * s ^ 4 * x ^ 6 - (1377 / 4 : ℝ) * s ^ 4 * x ^ 4 + (1377 / 8 : ℝ) * s ^ 4 * x ^ 2 - (1161 / 8 : ℝ) * s ^ 2 * x ^ 6 + (1161 / 4 : ℝ) * s ^ 2 * x ^ 4 - (1161 / 8 : ℝ) * s ^ 2 * x ^ 2 + (135 / 8 : ℝ) * x ^ 6 - (135 / 4 : ℝ) * x ^ 4 + (135 / 8 : ℝ) * x ^ 2) x := by
    intro x
    have hd := ((((hasDerivAt_pow 7 x).const_mul (-((351 / 56 : ℝ) * s ^ 6) + (1377 / 56 : ℝ) * s ^ 4 - (1161 / 56 : ℝ) * s ^ 2 + (135 / 56 : ℝ))).add ((hasDerivAt_pow 5 x).const_mul ((351 / 20 : ℝ) * s ^ 6 - (1377 / 20 : ℝ) * s ^ 4 + (1161 / 20 : ℝ) * s ^ 2 - (27 / 4 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul (-((117 / 8 : ℝ) * s ^ 6) + (459 / 8 : ℝ) * s ^ 4 - (387 / 8 : ℝ) * s ^ 2 + (45 / 8 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => (-((351 / 8 : ℝ) * s ^ 6 * u ^ 6) + (351 / 4 : ℝ) * s ^ 6 * u ^ 4 - (351 / 8 : ℝ) * s ^ 6 * u ^ 2 + (1377 / 8 : ℝ) * s ^ 4 * u ^ 6 - (1377 / 4 : ℝ) * s ^ 4 * u ^ 4 + (1377 / 8 : ℝ) * s ^ 4 * u ^ 2 - (1161 / 8 : ℝ) * s ^ 2 * u ^ 6 + (1161 / 4 : ℝ) * s ^ 2 * u ^ 4 - (1161 / 8 : ℝ) * s ^ 2 * u ^ 2 + (135 / 8 : ℝ) * u ^ 6 - (135 / 4 : ℝ) * u ^ 4 + (135 / 8 : ℝ) * u ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_2_TF  :
    (∫ s in (-1 : ℝ)..1, (-((351 / 196 : ℝ) * s ^ 10) + (354 / 49 : ℝ) * s ^ 8 - (387 / 49 : ℝ) * s ^ 6 + (591 / 98 : ℝ) * s ^ 4 - (789 / 196 : ℝ) * s ^ 2 + (45 / 98 : ℝ))) = (-18664 / 56595 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((351 / 2156 : ℝ) * x ^ 11) + (118 / 147 : ℝ) * x ^ 9 - (387 / 343 : ℝ) * x ^ 7 + (591 / 490 : ℝ) * x ^ 5 - (263 / 196 : ℝ) * x ^ 3 + (45 / 98 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((351 / 196 : ℝ) * x ^ 10) + (354 / 49 : ℝ) * x ^ 8 - (387 / 49 : ℝ) * x ^ 6 + (591 / 98 : ℝ) * x ^ 4 - (789 / 196 : ℝ) * x ^ 2 + (45 / 98 : ℝ)) x := by
    intro x
    have hd := (((((((hasDerivAt_pow 11 x).const_mul ((-351 / 2156 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((118 / 147 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((-387 / 343 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((591 / 490 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((-263 / 196 : ℝ)))).add ((hasDerivAt_id x).const_mul ((45 / 98 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => (-((351 / 196 : ℝ) * s ^ 10) + (354 / 49 : ℝ) * s ^ 8 - (387 / 49 : ℝ) * s ^ 6 + (591 / 98 : ℝ) * s ^ 4 - (789 / 196 : ℝ) * s ^ 2 + (45 / 98 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_4_00 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, ((1575 / 64 : ℝ) * s ^ 6 * u ^ 8 - (495 / 16 : ℝ) * s ^ 6 * u ^ 6 + (495 / 32 : ℝ) * s ^ 6 * u ^ 4 - (81 / 16 : ℝ) * s ^ 6 * u ^ 2 + (27 / 64 : ℝ) * s ^ 6 + (2835 / 8 : ℝ) * s ^ 4 * u ^ 8 - (20115 / 32 : ℝ) * s ^ 4 * u ^ 6 + (10197 / 32 : ℝ) * s ^ 4 * u ^ 4 - (1161 / 32 : ℝ) * s ^ 4 * u ^ 2 + (27 / 32 : ℝ) * s ^ 4 - (19845 / 64 : ℝ) * s ^ 2 * u ^ 8 + (4725 / 8 : ℝ) * s ^ 2 * u ^ 6 - (9603 / 32 : ℝ) * s ^ 2 * u ^ 4 + (189 / 8 : ℝ) * s ^ 2 * u ^ 2 + (27 / 64 : ℝ) * s ^ 2 + (2205 / 32 : ℝ) * u ^ 8 - (4095 / 32 : ℝ) * u ^ 6 + (2079 / 32 : ℝ) * u ^ 4 - (189 / 32 : ℝ) * u ^ 2)) = (2 / 7 : ℝ) * s ^ 6 + (144 / 35 : ℝ) * s ^ 4 - (18 / 5 : ℝ) * s ^ 2 + (4 / 5 : ℝ) := by
  let F : ℝ → ℝ := fun x => (175 / 64 : ℝ) * s ^ 6 * x ^ 9 - (495 / 112 : ℝ) * s ^ 6 * x ^ 7 + (99 / 32 : ℝ) * s ^ 6 * x ^ 5 - (27 / 16 : ℝ) * s ^ 6 * x ^ 3 + (27 / 64 : ℝ) * s ^ 6 * x + (315 / 8 : ℝ) * s ^ 4 * x ^ 9 - (20115 / 224 : ℝ) * s ^ 4 * x ^ 7 + (10197 / 160 : ℝ) * s ^ 4 * x ^ 5 - (387 / 32 : ℝ) * s ^ 4 * x ^ 3 + (27 / 32 : ℝ) * s ^ 4 * x - (2205 / 64 : ℝ) * s ^ 2 * x ^ 9 + (675 / 8 : ℝ) * s ^ 2 * x ^ 7 - (9603 / 160 : ℝ) * s ^ 2 * x ^ 5 + (63 / 8 : ℝ) * s ^ 2 * x ^ 3 + (27 / 64 : ℝ) * s ^ 2 * x + (245 / 32 : ℝ) * x ^ 9 - (585 / 32 : ℝ) * x ^ 7 + (2079 / 160 : ℝ) * x ^ 5 - (63 / 32 : ℝ) * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F ((1575 / 64 : ℝ) * s ^ 6 * x ^ 8 - (495 / 16 : ℝ) * s ^ 6 * x ^ 6 + (495 / 32 : ℝ) * s ^ 6 * x ^ 4 - (81 / 16 : ℝ) * s ^ 6 * x ^ 2 + (27 / 64 : ℝ) * s ^ 6 + (2835 / 8 : ℝ) * s ^ 4 * x ^ 8 - (20115 / 32 : ℝ) * s ^ 4 * x ^ 6 + (10197 / 32 : ℝ) * s ^ 4 * x ^ 4 - (1161 / 32 : ℝ) * s ^ 4 * x ^ 2 + (27 / 32 : ℝ) * s ^ 4 - (19845 / 64 : ℝ) * s ^ 2 * x ^ 8 + (4725 / 8 : ℝ) * s ^ 2 * x ^ 6 - (9603 / 32 : ℝ) * s ^ 2 * x ^ 4 + (189 / 8 : ℝ) * s ^ 2 * x ^ 2 + (27 / 64 : ℝ) * s ^ 2 + (2205 / 32 : ℝ) * x ^ 8 - (4095 / 32 : ℝ) * x ^ 6 + (2079 / 32 : ℝ) * x ^ 4 - (189 / 32 : ℝ) * x ^ 2) x := by
    intro x
    have hd := ((((((hasDerivAt_pow 9 x).const_mul ((175 / 64 : ℝ) * s ^ 6 + (315 / 8 : ℝ) * s ^ 4 - (2205 / 64 : ℝ) * s ^ 2 + (245 / 32 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (-((495 / 112 : ℝ) * s ^ 6) - (20115 / 224 : ℝ) * s ^ 4 + (675 / 8 : ℝ) * s ^ 2 - (585 / 32 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((99 / 32 : ℝ) * s ^ 6 + (10197 / 160 : ℝ) * s ^ 4 - (9603 / 160 : ℝ) * s ^ 2 + (2079 / 160 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul (-((27 / 16 : ℝ) * s ^ 6) - (387 / 32 : ℝ) * s ^ 4 + (63 / 8 : ℝ) * s ^ 2 - (63 / 32 : ℝ)))).add ((hasDerivAt_id x).const_mul ((27 / 64 : ℝ) * s ^ 6 + (27 / 32 : ℝ) * s ^ 4 + (27 / 64 : ℝ) * s ^ 2)))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => ((1575 / 64 : ℝ) * s ^ 6 * u ^ 8 - (495 / 16 : ℝ) * s ^ 6 * u ^ 6 + (495 / 32 : ℝ) * s ^ 6 * u ^ 4 - (81 / 16 : ℝ) * s ^ 6 * u ^ 2 + (27 / 64 : ℝ) * s ^ 6 + (2835 / 8 : ℝ) * s ^ 4 * u ^ 8 - (20115 / 32 : ℝ) * s ^ 4 * u ^ 6 + (10197 / 32 : ℝ) * s ^ 4 * u ^ 4 - (1161 / 32 : ℝ) * s ^ 4 * u ^ 2 + (27 / 32 : ℝ) * s ^ 4 - (19845 / 64 : ℝ) * s ^ 2 * u ^ 8 + (4725 / 8 : ℝ) * s ^ 2 * u ^ 6 - (9603 / 32 : ℝ) * s ^ 2 * u ^ 4 + (189 / 8 : ℝ) * s ^ 2 * u ^ 2 + (27 / 64 : ℝ) * s ^ 2 + (2205 / 32 : ℝ) * u ^ 8 - (4095 / 32 : ℝ) * u ^ 6 + (2079 / 32 : ℝ) * u ^ 4 - (189 / 32 : ℝ) * u ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_4_00  :
    (∫ s in (-1 : ℝ)..1, ((1 / 196 : ℝ) * s ^ 10 + (207 / 1960 : ℝ) * s ^ 8 + (3461 / 9800 : ℝ) * s ^ 6 - (10237 / 9800 : ℝ) * s ^ 4 + (927 / 1400 : ℝ) * s ^ 2 - (89 / 700 : ℝ))) = (-49706 / 471625 : ℝ) := by
  let F : ℝ → ℝ := fun x => (1 / 2156 : ℝ) * x ^ 11 + (23 / 1960 : ℝ) * x ^ 9 + (3461 / 68600 : ℝ) * x ^ 7 - (10237 / 49000 : ℝ) * x ^ 5 + (309 / 1400 : ℝ) * x ^ 3 - (89 / 700 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F ((1 / 196 : ℝ) * x ^ 10 + (207 / 1960 : ℝ) * x ^ 8 + (3461 / 9800 : ℝ) * x ^ 6 - (10237 / 9800 : ℝ) * x ^ 4 + (927 / 1400 : ℝ) * x ^ 2 - (89 / 700 : ℝ)) x := by
    intro x
    have hd := (((((((hasDerivAt_pow 11 x).const_mul ((1 / 2156 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((23 / 1960 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((3461 / 68600 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((-10237 / 49000 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((309 / 1400 : ℝ)))).add ((hasDerivAt_id x).const_mul ((-89 / 700 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => ((1 / 196 : ℝ) * s ^ 10 + (207 / 1960 : ℝ) * s ^ 8 + (3461 / 9800 : ℝ) * s ^ 6 - (10237 / 9800 : ℝ) * s ^ 4 + (927 / 1400 : ℝ) * s ^ 2 - (89 / 700 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_4_01 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, (-((17955 / 64 : ℝ) * s ^ 5 * u ^ 8) + (15255 / 32 : ℝ) * s ^ 5 * u ^ 6 - (3861 / 16 : ℝ) * s ^ 5 * u ^ 4 + (1053 / 32 : ℝ) * s ^ 5 * u ^ 2 - (81 / 64 : ℝ) * s ^ 5 + (5355 / 32 : ℝ) * s ^ 3 * u ^ 8 - (5445 / 16 : ℝ) * s ^ 3 * u ^ 6 + (693 / 4 : ℝ) * s ^ 3 * u ^ 4 - (135 / 16 : ℝ) * s ^ 3 * u ^ 2 - (27 / 32 : ℝ) * s ^ 3 - (1575 / 64 : ℝ) * s * u ^ 8 + (1935 / 32 : ℝ) * s * u ^ 6 - (495 / 16 : ℝ) * s * u ^ 4 - (27 / 32 : ℝ) * s * u ^ 2 + (27 / 64 : ℝ) * s)) = -((114 / 35 : ℝ) * s ^ 5) + (68 / 35 : ℝ) * s ^ 3 - (2 / 7 : ℝ) * s := by
  let F : ℝ → ℝ := fun x => -((1995 / 64 : ℝ) * s ^ 5 * x ^ 9) + (15255 / 224 : ℝ) * s ^ 5 * x ^ 7 - (3861 / 80 : ℝ) * s ^ 5 * x ^ 5 + (351 / 32 : ℝ) * s ^ 5 * x ^ 3 - (81 / 64 : ℝ) * s ^ 5 * x + (595 / 32 : ℝ) * s ^ 3 * x ^ 9 - (5445 / 112 : ℝ) * s ^ 3 * x ^ 7 + (693 / 20 : ℝ) * s ^ 3 * x ^ 5 - (45 / 16 : ℝ) * s ^ 3 * x ^ 3 - (27 / 32 : ℝ) * s ^ 3 * x - (175 / 64 : ℝ) * s * x ^ 9 + (1935 / 224 : ℝ) * s * x ^ 7 - (99 / 16 : ℝ) * s * x ^ 5 - (9 / 32 : ℝ) * s * x ^ 3 + (27 / 64 : ℝ) * s * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((17955 / 64 : ℝ) * s ^ 5 * x ^ 8) + (15255 / 32 : ℝ) * s ^ 5 * x ^ 6 - (3861 / 16 : ℝ) * s ^ 5 * x ^ 4 + (1053 / 32 : ℝ) * s ^ 5 * x ^ 2 - (81 / 64 : ℝ) * s ^ 5 + (5355 / 32 : ℝ) * s ^ 3 * x ^ 8 - (5445 / 16 : ℝ) * s ^ 3 * x ^ 6 + (693 / 4 : ℝ) * s ^ 3 * x ^ 4 - (135 / 16 : ℝ) * s ^ 3 * x ^ 2 - (27 / 32 : ℝ) * s ^ 3 - (1575 / 64 : ℝ) * s * x ^ 8 + (1935 / 32 : ℝ) * s * x ^ 6 - (495 / 16 : ℝ) * s * x ^ 4 - (27 / 32 : ℝ) * s * x ^ 2 + (27 / 64 : ℝ) * s) x := by
    intro x
    have hd := ((((((hasDerivAt_pow 9 x).const_mul (-((1995 / 64 : ℝ) * s ^ 5) + (595 / 32 : ℝ) * s ^ 3 - (175 / 64 : ℝ) * s)).add ((hasDerivAt_pow 7 x).const_mul ((15255 / 224 : ℝ) * s ^ 5 - (5445 / 112 : ℝ) * s ^ 3 + (1935 / 224 : ℝ) * s))).add ((hasDerivAt_pow 5 x).const_mul (-((3861 / 80 : ℝ) * s ^ 5) + (693 / 20 : ℝ) * s ^ 3 - (99 / 16 : ℝ) * s))).add ((hasDerivAt_pow 3 x).const_mul ((351 / 32 : ℝ) * s ^ 5 - (45 / 16 : ℝ) * s ^ 3 - (9 / 32 : ℝ) * s))).add ((hasDerivAt_id x).const_mul (-((81 / 64 : ℝ) * s ^ 5) - (27 / 32 : ℝ) * s ^ 3 + (27 / 64 : ℝ) * s)))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => (-((17955 / 64 : ℝ) * s ^ 5 * u ^ 8) + (15255 / 32 : ℝ) * s ^ 5 * u ^ 6 - (3861 / 16 : ℝ) * s ^ 5 * u ^ 4 + (1053 / 32 : ℝ) * s ^ 5 * u ^ 2 - (81 / 64 : ℝ) * s ^ 5 + (5355 / 32 : ℝ) * s ^ 3 * u ^ 8 - (5445 / 16 : ℝ) * s ^ 3 * u ^ 6 + (693 / 4 : ℝ) * s ^ 3 * u ^ 4 - (135 / 16 : ℝ) * s ^ 3 * u ^ 2 - (27 / 32 : ℝ) * s ^ 3 - (1575 / 64 : ℝ) * s * u ^ 8 + (1935 / 32 : ℝ) * s * u ^ 6 - (495 / 16 : ℝ) * s * u ^ 4 - (27 / 32 : ℝ) * s * u ^ 2 + (27 / 64 : ℝ) * s)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_4_01  :
    (∫ s in (-1 : ℝ)..1, (-((57 / 245 : ℝ) * s ^ 8) - (172 / 1225 : ℝ) * s ^ 6 + (179 / 1225 : ℝ) * s ^ 4 - (6 / 245 : ℝ) * s ^ 2)) = (-6392 / 128625 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((19 / 735 : ℝ) * x ^ 9) - (172 / 8575 : ℝ) * x ^ 7 + (179 / 6125 : ℝ) * x ^ 5 - (2 / 245 : ℝ) * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((57 / 245 : ℝ) * x ^ 8) - (172 / 1225 : ℝ) * x ^ 6 + (179 / 1225 : ℝ) * x ^ 4 - (6 / 245 : ℝ) * x ^ 2) x := by
    intro x
    have hd := (((((hasDerivAt_pow 9 x).const_mul ((-19 / 735 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul ((-172 / 8575 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((179 / 6125 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((-2 / 245 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => (-((57 / 245 : ℝ) * s ^ 8) - (172 / 1225 : ℝ) * s ^ 6 + (179 / 1225 : ℝ) * s ^ 4 - (6 / 245 : ℝ) * s ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_4_11 (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, ((4095 / 32 : ℝ) * s ^ 6 * u ^ 8 - (7605 / 32 : ℝ) * s ^ 6 * u ^ 6 + (3861 / 32 : ℝ) * s ^ 6 * u ^ 4 - (351 / 32 : ℝ) * s ^ 6 * u ^ 2 + (6615 / 64 : ℝ) * s ^ 4 * u ^ 8 - (945 / 16 : ℝ) * s ^ 4 * u ^ 6 + (891 / 32 : ℝ) * s ^ 4 * u ^ 4 - (567 / 16 : ℝ) * s ^ 4 * u ^ 2 + (243 / 64 : ℝ) * s ^ 4 - (2205 / 16 : ℝ) * s ^ 2 * u ^ 8 + (5355 / 32 : ℝ) * s ^ 2 * u ^ 6 - (2673 / 32 : ℝ) * s ^ 2 * u ^ 4 + (945 / 32 : ℝ) * s ^ 2 * u ^ 2 - (81 / 32 : ℝ) * s ^ 2 + (2835 / 64 : ℝ) * u ^ 8 - (135 / 2 : ℝ) * u ^ 6 + (1089 / 32 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (27 / 64 : ℝ))) = (52 / 35 : ℝ) * s ^ 6 + (6 / 5 : ℝ) * s ^ 4 - (8 / 5 : ℝ) * s ^ 2 + (18 / 35 : ℝ) := by
  let F : ℝ → ℝ := fun x => (455 / 32 : ℝ) * s ^ 6 * x ^ 9 - (7605 / 224 : ℝ) * s ^ 6 * x ^ 7 + (3861 / 160 : ℝ) * s ^ 6 * x ^ 5 - (117 / 32 : ℝ) * s ^ 6 * x ^ 3 + (735 / 64 : ℝ) * s ^ 4 * x ^ 9 - (135 / 16 : ℝ) * s ^ 4 * x ^ 7 + (891 / 160 : ℝ) * s ^ 4 * x ^ 5 - (189 / 16 : ℝ) * s ^ 4 * x ^ 3 + (243 / 64 : ℝ) * s ^ 4 * x - (245 / 16 : ℝ) * s ^ 2 * x ^ 9 + (765 / 32 : ℝ) * s ^ 2 * x ^ 7 - (2673 / 160 : ℝ) * s ^ 2 * x ^ 5 + (315 / 32 : ℝ) * s ^ 2 * x ^ 3 - (81 / 32 : ℝ) * s ^ 2 * x + (315 / 64 : ℝ) * x ^ 9 - (135 / 14 : ℝ) * x ^ 7 + (1089 / 160 : ℝ) * x ^ 5 - (9 / 4 : ℝ) * x ^ 3 + (27 / 64 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F ((4095 / 32 : ℝ) * s ^ 6 * x ^ 8 - (7605 / 32 : ℝ) * s ^ 6 * x ^ 6 + (3861 / 32 : ℝ) * s ^ 6 * x ^ 4 - (351 / 32 : ℝ) * s ^ 6 * x ^ 2 + (6615 / 64 : ℝ) * s ^ 4 * x ^ 8 - (945 / 16 : ℝ) * s ^ 4 * x ^ 6 + (891 / 32 : ℝ) * s ^ 4 * x ^ 4 - (567 / 16 : ℝ) * s ^ 4 * x ^ 2 + (243 / 64 : ℝ) * s ^ 4 - (2205 / 16 : ℝ) * s ^ 2 * x ^ 8 + (5355 / 32 : ℝ) * s ^ 2 * x ^ 6 - (2673 / 32 : ℝ) * s ^ 2 * x ^ 4 + (945 / 32 : ℝ) * s ^ 2 * x ^ 2 - (81 / 32 : ℝ) * s ^ 2 + (2835 / 64 : ℝ) * x ^ 8 - (135 / 2 : ℝ) * x ^ 6 + (1089 / 32 : ℝ) * x ^ 4 - (27 / 4 : ℝ) * x ^ 2 + (27 / 64 : ℝ)) x := by
    intro x
    have hd := ((((((hasDerivAt_pow 9 x).const_mul ((455 / 32 : ℝ) * s ^ 6 + (735 / 64 : ℝ) * s ^ 4 - (245 / 16 : ℝ) * s ^ 2 + (315 / 64 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul (-((7605 / 224 : ℝ) * s ^ 6) - (135 / 16 : ℝ) * s ^ 4 + (765 / 32 : ℝ) * s ^ 2 - (135 / 14 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((3861 / 160 : ℝ) * s ^ 6 + (891 / 160 : ℝ) * s ^ 4 - (2673 / 160 : ℝ) * s ^ 2 + (1089 / 160 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul (-((117 / 32 : ℝ) * s ^ 6) - (189 / 16 : ℝ) * s ^ 4 + (315 / 32 : ℝ) * s ^ 2 - (9 / 4 : ℝ)))).add ((hasDerivAt_id x).const_mul ((243 / 64 : ℝ) * s ^ 4 - (81 / 32 : ℝ) * s ^ 2 + (27 / 64 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => ((4095 / 32 : ℝ) * s ^ 6 * u ^ 8 - (7605 / 32 : ℝ) * s ^ 6 * u ^ 6 + (3861 / 32 : ℝ) * s ^ 6 * u ^ 4 - (351 / 32 : ℝ) * s ^ 6 * u ^ 2 + (6615 / 64 : ℝ) * s ^ 4 * u ^ 8 - (945 / 16 : ℝ) * s ^ 4 * u ^ 6 + (891 / 32 : ℝ) * s ^ 4 * u ^ 4 - (567 / 16 : ℝ) * s ^ 4 * u ^ 2 + (243 / 64 : ℝ) * s ^ 4 - (2205 / 16 : ℝ) * s ^ 2 * u ^ 8 + (5355 / 32 : ℝ) * s ^ 2 * u ^ 6 - (2673 / 32 : ℝ) * s ^ 2 * u ^ 4 + (945 / 32 : ℝ) * s ^ 2 * u ^ 2 - (81 / 32 : ℝ) * s ^ 2 + (2835 / 64 : ℝ) * u ^ 8 - (135 / 2 : ℝ) * u ^ 6 + (1089 / 32 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (27 / 64 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_4_11  :
    (∫ s in (-1 : ℝ)..1, (-((104 / 245 : ℝ) * s ^ 10) + (27 / 490 : ℝ) * s ^ 8 + (4439 / 4900 : ℝ) * s ^ 6 - (579 / 1225 : ℝ) * s ^ 4 + (3 / 4900 : ℝ) * s ^ 2 + (54 / 1225 : ℝ))) = (44054 / 471625 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((104 / 2695 : ℝ) * x ^ 11) + (3 / 490 : ℝ) * x ^ 9 + (4439 / 34300 : ℝ) * x ^ 7 - (579 / 6125 : ℝ) * x ^ 5 + (1 / 4900 : ℝ) * x ^ 3 + (54 / 1225 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((104 / 245 : ℝ) * x ^ 10) + (27 / 490 : ℝ) * x ^ 8 + (4439 / 4900 : ℝ) * x ^ 6 - (579 / 1225 : ℝ) * x ^ 4 + (3 / 4900 : ℝ) * x ^ 2 + (54 / 1225 : ℝ)) x := by
    intro x
    have hd := (((((((hasDerivAt_pow 11 x).const_mul ((-104 / 2695 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((3 / 490 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((4439 / 34300 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((-579 / 6125 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((1 / 4900 : ℝ)))).add ((hasDerivAt_id x).const_mul ((54 / 1225 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => (-((104 / 245 : ℝ) * s ^ 10) + (27 / 490 : ℝ) * s ^ 8 + (4439 / 4900 : ℝ) * s ^ 6 - (579 / 1225 : ℝ) * s ^ 4 + (3 / 4900 : ℝ) * s ^ 2 + (54 / 1225 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_4_Tr (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, (-((315 / 4 : ℝ) * s ^ 6 * u ^ 8) + (4365 / 32 : ℝ) * s ^ 6 * u ^ 6 - (2421 / 32 : ℝ) * s ^ 6 * u ^ 4 + (459 / 32 : ℝ) * s ^ 6 * u ^ 2 - (27 / 32 : ℝ) * s ^ 6 + (9135 / 16 : ℝ) * s ^ 4 * u ^ 8 - (31725 / 32 : ℝ) * s ^ 4 * u ^ 6 + (17541 / 32 : ℝ) * s ^ 4 * u ^ 4 - (3267 / 32 : ℝ) * s ^ 4 * u ^ 2 + (189 / 32 : ℝ) * s ^ 4 - (4095 / 8 : ℝ) * s ^ 2 * u ^ 8 + (28215 / 32 : ℝ) * s ^ 2 * u ^ 6 - (15759 / 32 : ℝ) * s ^ 2 * u ^ 4 + (3105 / 32 : ℝ) * s ^ 2 * u ^ 2 - (189 / 32 : ℝ) * s ^ 2 + (1575 / 16 : ℝ) * u ^ 8 - (5535 / 32 : ℝ) * u ^ 6 + (3015 / 32 : ℝ) * u ^ 4 - (513 / 32 : ℝ) * u ^ 2 + (27 / 32 : ℝ))) = -((32 / 35 : ℝ) * s ^ 6) + (232 / 35 : ℝ) * s ^ 4 - (208 / 35 : ℝ) * s ^ 2 + (8 / 7 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((35 / 4 : ℝ) * s ^ 6 * x ^ 9) + (4365 / 224 : ℝ) * s ^ 6 * x ^ 7 - (2421 / 160 : ℝ) * s ^ 6 * x ^ 5 + (153 / 32 : ℝ) * s ^ 6 * x ^ 3 - (27 / 32 : ℝ) * s ^ 6 * x + (1015 / 16 : ℝ) * s ^ 4 * x ^ 9 - (31725 / 224 : ℝ) * s ^ 4 * x ^ 7 + (17541 / 160 : ℝ) * s ^ 4 * x ^ 5 - (1089 / 32 : ℝ) * s ^ 4 * x ^ 3 + (189 / 32 : ℝ) * s ^ 4 * x - (455 / 8 : ℝ) * s ^ 2 * x ^ 9 + (28215 / 224 : ℝ) * s ^ 2 * x ^ 7 - (15759 / 160 : ℝ) * s ^ 2 * x ^ 5 + (1035 / 32 : ℝ) * s ^ 2 * x ^ 3 - (189 / 32 : ℝ) * s ^ 2 * x + (175 / 16 : ℝ) * x ^ 9 - (5535 / 224 : ℝ) * x ^ 7 + (603 / 32 : ℝ) * x ^ 5 - (171 / 32 : ℝ) * x ^ 3 + (27 / 32 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((315 / 4 : ℝ) * s ^ 6 * x ^ 8) + (4365 / 32 : ℝ) * s ^ 6 * x ^ 6 - (2421 / 32 : ℝ) * s ^ 6 * x ^ 4 + (459 / 32 : ℝ) * s ^ 6 * x ^ 2 - (27 / 32 : ℝ) * s ^ 6 + (9135 / 16 : ℝ) * s ^ 4 * x ^ 8 - (31725 / 32 : ℝ) * s ^ 4 * x ^ 6 + (17541 / 32 : ℝ) * s ^ 4 * x ^ 4 - (3267 / 32 : ℝ) * s ^ 4 * x ^ 2 + (189 / 32 : ℝ) * s ^ 4 - (4095 / 8 : ℝ) * s ^ 2 * x ^ 8 + (28215 / 32 : ℝ) * s ^ 2 * x ^ 6 - (15759 / 32 : ℝ) * s ^ 2 * x ^ 4 + (3105 / 32 : ℝ) * s ^ 2 * x ^ 2 - (189 / 32 : ℝ) * s ^ 2 + (1575 / 16 : ℝ) * x ^ 8 - (5535 / 32 : ℝ) * x ^ 6 + (3015 / 32 : ℝ) * x ^ 4 - (513 / 32 : ℝ) * x ^ 2 + (27 / 32 : ℝ)) x := by
    intro x
    have hd := ((((((hasDerivAt_pow 9 x).const_mul (-((35 / 4 : ℝ) * s ^ 6) + (1015 / 16 : ℝ) * s ^ 4 - (455 / 8 : ℝ) * s ^ 2 + (175 / 16 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul ((4365 / 224 : ℝ) * s ^ 6 - (31725 / 224 : ℝ) * s ^ 4 + (28215 / 224 : ℝ) * s ^ 2 - (5535 / 224 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul (-((2421 / 160 : ℝ) * s ^ 6) + (17541 / 160 : ℝ) * s ^ 4 - (15759 / 160 : ℝ) * s ^ 2 + (603 / 32 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((153 / 32 : ℝ) * s ^ 6 - (1089 / 32 : ℝ) * s ^ 4 + (1035 / 32 : ℝ) * s ^ 2 - (171 / 32 : ℝ)))).add ((hasDerivAt_id x).const_mul (-((27 / 32 : ℝ) * s ^ 6) + (189 / 32 : ℝ) * s ^ 4 - (189 / 32 : ℝ) * s ^ 2 + (27 / 32 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => (-((315 / 4 : ℝ) * s ^ 6 * u ^ 8) + (4365 / 32 : ℝ) * s ^ 6 * u ^ 6 - (2421 / 32 : ℝ) * s ^ 6 * u ^ 4 + (459 / 32 : ℝ) * s ^ 6 * u ^ 2 - (27 / 32 : ℝ) * s ^ 6 + (9135 / 16 : ℝ) * s ^ 4 * u ^ 8 - (31725 / 32 : ℝ) * s ^ 4 * u ^ 6 + (17541 / 32 : ℝ) * s ^ 4 * u ^ 4 - (3267 / 32 : ℝ) * s ^ 4 * u ^ 2 + (189 / 32 : ℝ) * s ^ 4 - (4095 / 8 : ℝ) * s ^ 2 * u ^ 8 + (28215 / 32 : ℝ) * s ^ 2 * u ^ 6 - (15759 / 32 : ℝ) * s ^ 2 * u ^ 4 + (3105 / 32 : ℝ) * s ^ 2 * u ^ 2 - (189 / 32 : ℝ) * s ^ 2 + (1575 / 16 : ℝ) * u ^ 8 - (5535 / 32 : ℝ) * u ^ 6 + (3015 / 32 : ℝ) * u ^ 4 - (513 / 32 : ℝ) * u ^ 2 + (27 / 32 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_4_Tr  :
    (∫ s in (-1 : ℝ)..1, ((78 / 245 : ℝ) * s ^ 10 - (6519 / 2450 : ℝ) * s ^ 8 + (1143 / 245 : ℝ) * s ^ 6 - (1041 / 350 : ℝ) * s ^ 4 + (852 / 1225 : ℝ) * s ^ 2 - (12 / 245 : ℝ))) = (-34612 / 1414875 : ℝ) := by
  let F : ℝ → ℝ := fun x => (78 / 2695 : ℝ) * x ^ 11 - (2173 / 7350 : ℝ) * x ^ 9 + (1143 / 1715 : ℝ) * x ^ 7 - (1041 / 1750 : ℝ) * x ^ 5 + (284 / 1225 : ℝ) * x ^ 3 - (12 / 245 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F ((78 / 245 : ℝ) * x ^ 10 - (6519 / 2450 : ℝ) * x ^ 8 + (1143 / 245 : ℝ) * x ^ 6 - (1041 / 350 : ℝ) * x ^ 4 + (852 / 1225 : ℝ) * x ^ 2 - (12 / 245 : ℝ)) x := by
    intro x
    have hd := (((((((hasDerivAt_pow 11 x).const_mul ((78 / 2695 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((-2173 / 7350 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((1143 / 1715 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((-1041 / 1750 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((284 / 1225 : ℝ)))).add ((hasDerivAt_id x).const_mul ((-12 / 245 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => ((78 / 245 : ℝ) * s ^ 10 - (6519 / 2450 : ℝ) * s ^ 8 + (1143 / 245 : ℝ) * s ^ 6 - (1041 / 350 : ℝ) * s ^ 4 + (852 / 1225 : ℝ) * s ^ 2 - (12 / 245 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_u_4_TF (s : ℝ) :
    (∫ u in (-1 : ℝ)..1, (-((12285 / 16 : ℝ) * s ^ 6 * u ^ 8) + (26325 / 16 : ℝ) * s ^ 6 * u ^ 6 - (15795 / 16 : ℝ) * s ^ 6 * u ^ 4 + (1755 / 16 : ℝ) * s ^ 6 * u ^ 2 + (48195 / 16 : ℝ) * s ^ 4 * u ^ 8 - (103275 / 16 : ℝ) * s ^ 4 * u ^ 6 + (61965 / 16 : ℝ) * s ^ 4 * u ^ 4 - (6885 / 16 : ℝ) * s ^ 4 * u ^ 2 - (40635 / 16 : ℝ) * s ^ 2 * u ^ 8 + (87075 / 16 : ℝ) * s ^ 2 * u ^ 6 - (52245 / 16 : ℝ) * s ^ 2 * u ^ 4 + (5805 / 16 : ℝ) * s ^ 2 * u ^ 2 + (4725 / 16 : ℝ) * u ^ 8 - (10125 / 16 : ℝ) * u ^ 6 + (6075 / 16 : ℝ) * u ^ 4 - (675 / 16 : ℝ) * u ^ 2)) = -((156 / 7 : ℝ) * s ^ 6) + (612 / 7 : ℝ) * s ^ 4 - (516 / 7 : ℝ) * s ^ 2 + (60 / 7 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((1365 / 16 : ℝ) * s ^ 6 * x ^ 9) + (26325 / 112 : ℝ) * s ^ 6 * x ^ 7 - (3159 / 16 : ℝ) * s ^ 6 * x ^ 5 + (585 / 16 : ℝ) * s ^ 6 * x ^ 3 + (5355 / 16 : ℝ) * s ^ 4 * x ^ 9 - (103275 / 112 : ℝ) * s ^ 4 * x ^ 7 + (12393 / 16 : ℝ) * s ^ 4 * x ^ 5 - (2295 / 16 : ℝ) * s ^ 4 * x ^ 3 - (4515 / 16 : ℝ) * s ^ 2 * x ^ 9 + (87075 / 112 : ℝ) * s ^ 2 * x ^ 7 - (10449 / 16 : ℝ) * s ^ 2 * x ^ 5 + (1935 / 16 : ℝ) * s ^ 2 * x ^ 3 + (525 / 16 : ℝ) * x ^ 9 - (10125 / 112 : ℝ) * x ^ 7 + (1215 / 16 : ℝ) * x ^ 5 - (225 / 16 : ℝ) * x ^ 3
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((12285 / 16 : ℝ) * s ^ 6 * x ^ 8) + (26325 / 16 : ℝ) * s ^ 6 * x ^ 6 - (15795 / 16 : ℝ) * s ^ 6 * x ^ 4 + (1755 / 16 : ℝ) * s ^ 6 * x ^ 2 + (48195 / 16 : ℝ) * s ^ 4 * x ^ 8 - (103275 / 16 : ℝ) * s ^ 4 * x ^ 6 + (61965 / 16 : ℝ) * s ^ 4 * x ^ 4 - (6885 / 16 : ℝ) * s ^ 4 * x ^ 2 - (40635 / 16 : ℝ) * s ^ 2 * x ^ 8 + (87075 / 16 : ℝ) * s ^ 2 * x ^ 6 - (52245 / 16 : ℝ) * s ^ 2 * x ^ 4 + (5805 / 16 : ℝ) * s ^ 2 * x ^ 2 + (4725 / 16 : ℝ) * x ^ 8 - (10125 / 16 : ℝ) * x ^ 6 + (6075 / 16 : ℝ) * x ^ 4 - (675 / 16 : ℝ) * x ^ 2) x := by
    intro x
    have hd := (((((hasDerivAt_pow 9 x).const_mul (-((1365 / 16 : ℝ) * s ^ 6) + (5355 / 16 : ℝ) * s ^ 4 - (4515 / 16 : ℝ) * s ^ 2 + (525 / 16 : ℝ))).add ((hasDerivAt_pow 7 x).const_mul ((26325 / 112 : ℝ) * s ^ 6 - (103275 / 112 : ℝ) * s ^ 4 + (87075 / 112 : ℝ) * s ^ 2 - (10125 / 112 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul (-((3159 / 16 : ℝ) * s ^ 6) + (12393 / 16 : ℝ) * s ^ 4 - (10449 / 16 : ℝ) * s ^ 2 + (1215 / 16 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((585 / 16 : ℝ) * s ^ 6 - (2295 / 16 : ℝ) * s ^ 4 + (1935 / 16 : ℝ) * s ^ 2 - (225 / 16 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun u : ℝ => (-((12285 / 16 : ℝ) * s ^ 6 * u ^ 8) + (26325 / 16 : ℝ) * s ^ 6 * u ^ 6 - (15795 / 16 : ℝ) * s ^ 6 * u ^ 4 + (1755 / 16 : ℝ) * s ^ 6 * u ^ 2 + (48195 / 16 : ℝ) * s ^ 4 * u ^ 8 - (103275 / 16 : ℝ) * s ^ 4 * u ^ 6 + (61965 / 16 : ℝ) * s ^ 4 * u ^ 4 - (6885 / 16 : ℝ) * s ^ 4 * u ^ 2 - (40635 / 16 : ℝ) * s ^ 2 * u ^ 8 + (87075 / 16 : ℝ) * s ^ 2 * u ^ 6 - (52245 / 16 : ℝ) * s ^ 2 * u ^ 4 + (5805 / 16 : ℝ) * s ^ 2 * u ^ 2 + (4725 / 16 : ℝ) * u ^ 8 - (10125 / 16 : ℝ) * u ^ 6 + (6075 / 16 : ℝ) * u ^ 4 - (675 / 16 : ℝ) * u ^ 2)) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_s_4_TF  :
    (∫ s in (-1 : ℝ)..1, (-((117 / 49 : ℝ) * s ^ 10) + (11169 / 980 : ℝ) * s ^ 8 - (3093 / 196 : ℝ) * s ^ 6 + (7173 / 980 : ℝ) * s ^ 4 - (507 / 980 : ℝ) * s ^ 2 - (3 / 98 : ℝ))) = (10508 / 94325 : ℝ) := by
  let F : ℝ → ℝ := fun x => -((117 / 539 : ℝ) * x ^ 11) + (1241 / 980 : ℝ) * x ^ 9 - (3093 / 1372 : ℝ) * x ^ 7 + (7173 / 4900 : ℝ) * x ^ 5 - (169 / 980 : ℝ) * x ^ 3 - (3 / 98 : ℝ) * x
  have hderiv : ∀ x : ℝ, HasDerivAt F (-((117 / 49 : ℝ) * x ^ 10) + (11169 / 980 : ℝ) * x ^ 8 - (3093 / 196 : ℝ) * x ^ 6 + (7173 / 980 : ℝ) * x ^ 4 - (507 / 980 : ℝ) * x ^ 2 - (3 / 98 : ℝ)) x := by
    intro x
    have hd := (((((((hasDerivAt_pow 11 x).const_mul ((-117 / 539 : ℝ))).add ((hasDerivAt_pow 9 x).const_mul ((1241 / 980 : ℝ)))).add ((hasDerivAt_pow 7 x).const_mul ((-3093 / 1372 : ℝ)))).add ((hasDerivAt_pow 5 x).const_mul ((7173 / 4900 : ℝ)))).add ((hasDerivAt_pow 3 x).const_mul ((-169 / 980 : ℝ)))).add ((hasDerivAt_id x).const_mul ((-3 / 98 : ℝ))))
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Filter.Eventually.of_forall fun z => by dsimp [F]; ring
    · ring
  have hcont : Continuous (fun s : ℝ => (-((117 / 49 : ℝ) * s ^ 10) + (11169 / 980 : ℝ) * s ^ 8 - (3093 / 196 : ℝ) * s ^ 6 + (7173 / 980 : ℝ) * s ^ 4 - (507 / 980 : ℝ) * s ^ 2 - (3 / 98 : ℝ))) := by fun_prop
  rw [poly_intervalIntegral_eq hderiv hcont (-1) 1]
  dsimp [F]
  ring

private lemma fgR2_proj_r00 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    azimuthalAvg (fun φ =>
      bilinearEval
        (quadraticRicciBilinWithin SelfSimilarDoubleCone
          fgAxialQuadrupoleWave fgAxialQuadrupoleWave (unitRadiusEmbed s u φ))
        ![1, 0, 0, 0] ![1, 0, 0, 0]) =
      (45 / 8 : ℝ) * s ^ 6 * u ^ 4 - (9 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (81 : ℝ) * s ^ 4 * u ^ 4 - (297 / 4 : ℝ) * s ^ 4 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 - (567 / 8 : ℝ) * s ^ 2 * u ^ 4 + (297 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 + (63 / 4 : ℝ) * u ^ 4 - (63 / 4 : ℝ) * u ^ 2 := by
  have hphi : ∀ φ : ℝ,
      bilinearEval
        (quadraticRicciBilinWithin SelfSimilarDoubleCone
          fgAxialQuadrupoleWave fgAxialQuadrupoleWave (unitRadiusEmbed s u φ))
        ![1, 0, 0, 0] ![1, 0, 0, 0] =
      ((45 / 8 : ℝ) * s ^ 6 * u ^ 4 - (9 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (81 : ℝ) * s ^ 4 * u ^ 4 - (297 / 4 : ℝ) * s ^ 4 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 - (567 / 8 : ℝ) * s ^ 2 * u ^ 4 + (297 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 + (63 / 4 : ℝ) * u ^ 4 - (63 / 4 : ℝ) * u ^ 2) := by
    intro φ
    repeat rw [bilinearEval_eq_sum]
    repeat (first | rw [vec4_zero] | rw [vec4_one] | rw [vec4_two] | rw [vec4_three])
    simp only [quadraticRicci_fg_unitRadius hs hu φ]
    refine eq_of_sub_eq_mul_hsph (Q := 0) (sphere_rel_unitRadiusEmbed s hu φ) ?_
    dsimp only [fgR2Fast, fgR2Fast_s0, fgR2Fast_s0_e0, fgR2Fast_s0_e1, fgR2Fast_s0_e2, fgR2Fast_s0_e3, fgR2Fast_s1, fgR2Fast_s1_e0, fgR2Fast_s1_e1, fgR2Fast_s1_e2, fgR2Fast_s1_e3, fgR2Fast_s2, fgR2Fast_s2_e0, fgR2Fast_s2_e1, fgR2Fast_s2_e2, fgR2Fast_s2_e3, fgR2Fast_s3, fgR2Fast_s3_e0, fgR2Fast_s3_e1, fgR2Fast_s3_e2, fgR2Fast_s3_e3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    ring
  rw [funext hphi, azimuthalAvg_const]

private lemma fgR2_proj_r01 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    azimuthalAvg (fun φ =>
      let x := unitRadiusEmbed s u φ
      bilinearEval
        (quadraticRicciBilinWithin SelfSimilarDoubleCone
          fgAxialQuadrupoleWave fgAxialQuadrupoleWave x)
        ![1, 0, 0, 0] ![0, x 1, x 2, x 3]) =
      -((513 / 8 : ℝ) * s ^ 5 * u ^ 4) + (54 : ℝ) * s ^ 5 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 + (153 / 4 : ℝ) * s ^ 3 * u ^ 4 - (45 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 - (45 / 8 : ℝ) * s * u ^ 4 + (9 : ℝ) * s * u ^ 2 + (9 / 8 : ℝ) * s := by
  have hphi : ∀ φ : ℝ,
      bilinearEval
        (quadraticRicciBilinWithin SelfSimilarDoubleCone
          fgAxialQuadrupoleWave fgAxialQuadrupoleWave (unitRadiusEmbed s u φ))
        ![1, 0, 0, 0]
        ![0, unitRadiusEmbed s u φ 1, unitRadiusEmbed s u φ 2, unitRadiusEmbed s u φ 3] =
      (-((513 / 8 : ℝ) * s ^ 5 * u ^ 4) + (54 : ℝ) * s ^ 5 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 + (153 / 4 : ℝ) * s ^ 3 * u ^ 4 - (45 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 - (45 / 8 : ℝ) * s * u ^ 4 + (9 : ℝ) * s * u ^ 2 + (9 / 8 : ℝ) * s) := by
    intro φ
    repeat rw [bilinearEval_eq_sum]
    repeat (first | rw [vec4_zero] | rw [vec4_one] | rw [vec4_two] | rw [vec4_three])
    simp only [quadraticRicci_fg_unitRadius hs hu φ]
    refine eq_of_sub_eq_mul_hsph
      (Q := -((945 / 8 : ℝ) * s ^ 5 * u ^ 4) + (297 / 4 : ℝ) * s ^ 5 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 + (621 / 4 : ℝ) * s ^ 3 * u ^ 4 - (189 / 2 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 - (405 / 8 : ℝ) * s * u ^ 4 + (117 / 4 : ℝ) * s * u ^ 2 + (9 / 8 : ℝ) * s)
      (sphere_rel_unitRadiusEmbed s hu φ) ?_
    have h3 : unitRadiusEmbed s u φ 3 = u := rfl
    dsimp only [fgR2Fast, fgR2Fast_s0, fgR2Fast_s0_e0, fgR2Fast_s0_e1, fgR2Fast_s0_e2, fgR2Fast_s0_e3, fgR2Fast_s1, fgR2Fast_s1_e0, fgR2Fast_s1_e1, fgR2Fast_s1_e2, fgR2Fast_s1_e3, fgR2Fast_s2, fgR2Fast_s2_e0, fgR2Fast_s2_e1, fgR2Fast_s2_e2, fgR2Fast_s2_e3, fgR2Fast_s3, fgR2Fast_s3_e0, fgR2Fast_s3_e1, fgR2Fast_s3_e2, fgR2Fast_s3_e3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    try rw [h3]
    ring
  rw [funext hphi, azimuthalAvg_const]

private lemma fgR2_proj_r11 {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    azimuthalAvg (fun φ =>
      let x := unitRadiusEmbed s u φ
      let er : Spacetime4 := ![0, x 1, x 2, x 3]
      bilinearEval
        (quadraticRicciBilinWithin SelfSimilarDoubleCone
          fgAxialQuadrupoleWave fgAxialQuadrupoleWave x)
        er er) =
      (117 / 4 : ℝ) * s ^ 6 * u ^ 4 - (117 / 4 : ℝ) * s ^ 6 * u ^ 2 + (189 / 8 : ℝ) * s ^ 4 * u ^ 4 + (27 / 4 : ℝ) * s ^ 4 * u ^ 2 + (81 / 8 : ℝ) * s ^ 4 - (63 / 2 : ℝ) * s ^ 2 * u ^ 4 + (45 / 4 : ℝ) * s ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 2 + (81 / 8 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (9 / 8 : ℝ) := by
  have hphi : ∀ φ : ℝ,
      bilinearEval
        (quadraticRicciBilinWithin SelfSimilarDoubleCone
          fgAxialQuadrupoleWave fgAxialQuadrupoleWave (unitRadiusEmbed s u φ))
        ![0, unitRadiusEmbed s u φ 1, unitRadiusEmbed s u φ 2, unitRadiusEmbed s u φ 3]
        ![0, unitRadiusEmbed s u φ 1, unitRadiusEmbed s u φ 2, unitRadiusEmbed s u φ 3] =
      ((117 / 4 : ℝ) * s ^ 6 * u ^ 4 - (117 / 4 : ℝ) * s ^ 6 * u ^ 2 + (189 / 8 : ℝ) * s ^ 4 * u ^ 4 + (27 / 4 : ℝ) * s ^ 4 * u ^ 2 + (81 / 8 : ℝ) * s ^ 4 - (63 / 2 : ℝ) * s ^ 2 * u ^ 4 + (45 / 4 : ℝ) * s ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 2 + (81 / 8 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (9 / 8 : ℝ)) := by
    intro φ
    repeat rw [bilinearEval_eq_sum]
    repeat (first | rw [vec4_zero] | rw [vec4_one] | rw [vec4_two] | rw [vec4_three])
    simp only [quadraticRicci_fg_unitRadius hs hu φ]
    refine eq_of_sub_eq_mul_hsph
      (Q := (let y2 := unitRadiusEmbed s u φ 2; (855 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 4 - (45 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 * y2 ^ 2 + (855 / 8 : ℝ) * s ^ 6 * u ^ 6 - (45 : ℝ) * s ^ 6 * u ^ 4 - (225 / 8 : ℝ) * s ^ 6 * u ^ 2 - (225 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 + (279 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 * y2 ^ 2 - (225 : ℝ) * s ^ 4 * u ^ 6 + (1665 / 8 : ℝ) * s ^ 4 * u ^ 4 + (9 : ℝ) * s ^ 4 * u ^ 2 + (81 / 8 : ℝ) * s ^ 4 + (891 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 - (27 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 * y2 ^ 2 + (891 / 8 : ℝ) * s ^ 2 * u ^ 6 - (567 / 4 : ℝ) * s ^ 2 * u ^ 4 + (99 / 8 : ℝ) * s ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 2 - (27 / 4 : ℝ) * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * u ^ 6 + (153 / 8 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (9 / 8 : ℝ)))
      (sphere_rel_unitRadiusEmbed s hu φ) ?_
    have h3 : unitRadiusEmbed s u φ 3 = u := rfl
    dsimp only [fgR2Fast, fgR2Fast_s0, fgR2Fast_s0_e0, fgR2Fast_s0_e1, fgR2Fast_s0_e2, fgR2Fast_s0_e3, fgR2Fast_s1, fgR2Fast_s1_e0, fgR2Fast_s1_e1, fgR2Fast_s1_e2, fgR2Fast_s1_e3, fgR2Fast_s2, fgR2Fast_s2_e0, fgR2Fast_s2_e1, fgR2Fast_s2_e2, fgR2Fast_s2_e3, fgR2Fast_s3, fgR2Fast_s3_e0, fgR2Fast_s3_e1, fgR2Fast_s3_e2, fgR2Fast_s3_e3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    try rw [h3]
    ring
  rw [funext hphi, azimuthalAvg_const]

private lemma fgR2_proj_rSphTr {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    azimuthalAvg (fun φ =>
      let x := unitRadiusEmbed s u φ
      let R := quadraticRicciBilinWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave fgAxialQuadrupoleWave
      let er : Spacetime4 := ![0, x 1, x 2, x 3]
      (R x 1 1 + R x 2 2 + R x 3 3) - bilinearEval (R x) er er) =
      -((18 : ℝ) * s ^ 6 * u ^ 4) + (63 / 4 : ℝ) * s ^ 6 * u ^ 2 - (9 / 4 : ℝ) * s ^ 6 + (261 / 2 : ℝ) * s ^ 4 * u ^ 4 - (459 / 4 : ℝ) * s ^ 4 * u ^ 2 + (63 / 4 : ℝ) * s ^ 4 - (117 : ℝ) * s ^ 2 * u ^ 4 + (405 / 4 : ℝ) * s ^ 2 * u ^ 2 - (63 / 4 : ℝ) * s ^ 2 + (45 / 2 : ℝ) * u ^ 4 - (81 / 4 : ℝ) * u ^ 2 + (9 / 4 : ℝ) := by
  have hphi : ∀ φ : ℝ,
      (let x := unitRadiusEmbed s u φ
       let R := quadraticRicciBilinWithin SelfSimilarDoubleCone
         fgAxialQuadrupoleWave fgAxialQuadrupoleWave
       (R x 1 1 + R x 2 2 + R x 3 3) - bilinearEval (R x) ![0, x 1, x 2, x 3] ![0, x 1, x 2, x 3]) =
      (-((18 : ℝ) * s ^ 6 * u ^ 4) + (63 / 4 : ℝ) * s ^ 6 * u ^ 2 - (9 / 4 : ℝ) * s ^ 6 + (261 / 2 : ℝ) * s ^ 4 * u ^ 4 - (459 / 4 : ℝ) * s ^ 4 * u ^ 2 + (63 / 4 : ℝ) * s ^ 4 - (117 : ℝ) * s ^ 2 * u ^ 4 + (405 / 4 : ℝ) * s ^ 2 * u ^ 2 - (63 / 4 : ℝ) * s ^ 2 + (45 / 2 : ℝ) * u ^ 4 - (81 / 4 : ℝ) * u ^ 2 + (9 / 4 : ℝ)) := by
    intro φ
    dsimp only []
    repeat rw [bilinearEval_eq_sum]
    repeat (first | rw [vec4_zero] | rw [vec4_one] | rw [vec4_two] | rw [vec4_three])
    simp only [quadraticRicci_fg_unitRadius hs hu φ]
    refine eq_of_sub_eq_mul_hsph
      (Q := (let y2 := unitRadiusEmbed s u φ 2; -((855 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 4) + (45 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 2 - (9 / 8 : ℝ) * s ^ 6 * y2 ^ 2 - (855 / 8 : ℝ) * s ^ 6 * u ^ 6 + (45 : ℝ) * s ^ 6 * u ^ 4 + (225 / 8 : ℝ) * s ^ 6 * u ^ 2 + (225 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 - (279 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 - (9 / 4 : ℝ) * s ^ 4 * y2 ^ 2 + (225 : ℝ) * s ^ 4 * u ^ 6 - (1665 / 8 : ℝ) * s ^ 4 * u ^ 4 - (9 : ℝ) * s ^ 4 * u ^ 2 - (81 / 8 : ℝ) * s ^ 4 - (891 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 + (27 / 2 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 - (9 / 8 : ℝ) * s ^ 2 * y2 ^ 2 - (891 / 8 : ℝ) * s ^ 2 * u ^ 6 + (567 / 4 : ℝ) * s ^ 2 * u ^ 4 - (99 / 8 : ℝ) * s ^ 2 * u ^ 2 + (27 / 4 : ℝ) * s ^ 2 + (27 / 4 : ℝ) * y2 ^ 2 * u ^ 4 + (9 / 4 : ℝ) * y2 ^ 2 * u ^ 2 + (27 / 4 : ℝ) * u ^ 6 - (153 / 8 : ℝ) * u ^ 4 + (27 / 4 : ℝ) * u ^ 2 - (9 / 8 : ℝ)))
      (sphere_rel_unitRadiusEmbed s hu φ) ?_
    have h3 : unitRadiusEmbed s u φ 3 = u := rfl
    dsimp only [fgR2Fast, fgR2Fast_s0, fgR2Fast_s0_e0, fgR2Fast_s0_e1, fgR2Fast_s0_e2, fgR2Fast_s0_e3, fgR2Fast_s1, fgR2Fast_s1_e0, fgR2Fast_s1_e1, fgR2Fast_s1_e2, fgR2Fast_s1_e3, fgR2Fast_s2, fgR2Fast_s2_e0, fgR2Fast_s2_e1, fgR2Fast_s2_e2, fgR2Fast_s2_e3, fgR2Fast_s3, fgR2Fast_s3_e0, fgR2Fast_s3_e1, fgR2Fast_s3_e2, fgR2Fast_s3_e3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    try rw [h3]
    ring
  rw [funext hphi, azimuthalAvg_const]

private lemma fgR2_proj_rSphTF {s u : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    azimuthalAvg (fun φ =>
      let x := unitRadiusEmbed s u φ
      let R := quadraticRicciBilinWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave fgAxialQuadrupoleWave
      let duScaled : Spacetime4 := ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
      bilinearEval (R x) duScaled duScaled -
        bilinearEval (R x) (azimuthalKillingVec x) (azimuthalKillingVec x)) =
      (117 / 4 : ℝ) * s ^ 6 * u ^ 6 - (117 / 2 : ℝ) * s ^ 6 * u ^ 4 + (117 / 4 : ℝ) * s ^ 6 * u ^ 2 - (459 / 4 : ℝ) * s ^ 4 * u ^ 6 + (459 / 2 : ℝ) * s ^ 4 * u ^ 4 - (459 / 4 : ℝ) * s ^ 4 * u ^ 2 + (387 / 4 : ℝ) * s ^ 2 * u ^ 6 - (387 / 2 : ℝ) * s ^ 2 * u ^ 4 + (387 / 4 : ℝ) * s ^ 2 * u ^ 2 - (45 / 4 : ℝ) * u ^ 6 + (45 / 2 : ℝ) * u ^ 4 - (45 / 4 : ℝ) * u ^ 2 := by
  have hphi : ∀ φ : ℝ,
      (let x := unitRadiusEmbed s u φ
       let R := quadraticRicciBilinWithin SelfSimilarDoubleCone
         fgAxialQuadrupoleWave fgAxialQuadrupoleWave
       let duScaled : Spacetime4 := ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
       bilinearEval (R x) duScaled duScaled -
         bilinearEval (R x) (azimuthalKillingVec x) (azimuthalKillingVec x)) =
      ((117 / 4 : ℝ) * s ^ 6 * u ^ 6 - (117 / 2 : ℝ) * s ^ 6 * u ^ 4 + (117 / 4 : ℝ) * s ^ 6 * u ^ 2 - (459 / 4 : ℝ) * s ^ 4 * u ^ 6 + (459 / 2 : ℝ) * s ^ 4 * u ^ 4 - (459 / 4 : ℝ) * s ^ 4 * u ^ 2 + (387 / 4 : ℝ) * s ^ 2 * u ^ 6 - (387 / 2 : ℝ) * s ^ 2 * u ^ 4 + (387 / 4 : ℝ) * s ^ 2 * u ^ 2 - (45 / 4 : ℝ) * u ^ 6 + (45 / 2 : ℝ) * u ^ 4 - (45 / 4 : ℝ) * u ^ 2) := by
    intro φ
    dsimp only []
    repeat rw [bilinearEval_eq_sum]
    repeat (first | rw [vec4_zero] | rw [vec4_one] | rw [vec4_two] | rw [vec4_three] | rw [azim_zero] | rw [azim_one] | rw [azim_two] | rw [azim_three])
    simp only [quadraticRicci_fg_unitRadius hs hu φ]
    refine eq_of_sub_eq_mul_hsph
      (Q := (let y2 := unitRadiusEmbed s u φ 2; (855 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 6 + (495 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 4 - (351 / 8 : ℝ) * s ^ 6 * y2 ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 * y2 ^ 2 + (855 / 8 : ℝ) * s ^ 6 * u ^ 8 - (1035 / 4 : ℝ) * s ^ 6 * u ^ 6 + (675 / 4 : ℝ) * s ^ 6 * u ^ 4 - (18 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 - (225 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 6 - (621 / 4 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 4 + (72 : ℝ) * s ^ 4 * y2 ^ 2 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 * y2 ^ 2 - (225 : ℝ) * s ^ 4 * u ^ 8 + (5265 / 8 : ℝ) * s ^ 4 * u ^ 6 - (3951 / 8 : ℝ) * s ^ 4 * u ^ 4 + (549 / 8 : ℝ) * s ^ 4 * u ^ 2 - (63 / 8 : ℝ) * s ^ 4 + (891 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 6 + (783 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 4 - (99 / 8 : ℝ) * s ^ 2 * y2 ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 * y2 ^ 2 + (891 / 8 : ℝ) * s ^ 2 * u ^ 8 - (729 / 2 : ℝ) * s ^ 2 * u ^ 6 + (279 : ℝ) * s ^ 2 * u ^ 4 - (135 / 4 : ℝ) * s ^ 2 * u ^ 2 + (63 / 8 : ℝ) * s ^ 2 - (27 / 4 : ℝ) * y2 ^ 2 * u ^ 6 - (9 : ℝ) * y2 ^ 2 * u ^ 4 - (9 / 4 : ℝ) * y2 ^ 2 * u ^ 2 - (27 / 4 : ℝ) * u ^ 8 + (261 / 8 : ℝ) * u ^ 6 - (243 / 8 : ℝ) * u ^ 4 + (45 / 8 : ℝ) * u ^ 2 - (9 / 8 : ℝ)))
      (sphere_rel_unitRadiusEmbed s hu φ) ?_
    have h3 : unitRadiusEmbed s u φ 3 = u := rfl
    dsimp only [azimuthalKillingVec, fgR2Fast, fgR2Fast_s0, fgR2Fast_s0_e0, fgR2Fast_s0_e1, fgR2Fast_s0_e2, fgR2Fast_s0_e3, fgR2Fast_s1, fgR2Fast_s1_e0, fgR2Fast_s1_e1, fgR2Fast_s1_e2, fgR2Fast_s1_e3, fgR2Fast_s2, fgR2Fast_s2_e0, fgR2Fast_s2_e1, fgR2Fast_s2_e2, fgR2Fast_s2_e3, fgR2Fast_s3, fgR2Fast_s3_e0, fgR2Fast_s3_e1, fgR2Fast_s3_e2, fgR2Fast_s3_e3, fin4R, fin4R2, fin4R3, fin4R4, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three]
    try rw [h3]
    ring
  rw [funext hphi, azimuthalAvg_const]

theorem polarAdjointMIBP_quadraticRicci_fg_eq :
    polarAdjointMIBP
      (quadraticRicciBilinWithin SelfSimilarDoubleCone
        fgAxialQuadrupoleWave fgAxialQuadrupoleWave) = (-6764 : ℝ) / 8085 := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have hm1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  let R := quadraticRicciBilinWithin SelfSimilarDoubleCone
    fgAxialQuadrupoleWave fgAxialQuadrupoleWave
  let et : Spacetime4 := ![1, 0, 0, 0]
  let r00 (s u : ℝ) : ℝ := azimuthalAvg (fun φ => bilinearEval (R (unitRadiusEmbed s u φ)) et et)
  let r01 (s u : ℝ) : ℝ := azimuthalAvg (fun φ =>
    let x := unitRadiusEmbed s u φ
    bilinearEval (R x) et ![0, x 1, x 2, x 3])
  let r11 (s u : ℝ) : ℝ := azimuthalAvg (fun φ =>
    let x := unitRadiusEmbed s u φ
    let er : Spacetime4 := ![0, x 1, x 2, x 3]
    bilinearEval (R x) er er)
  let rSphTr (s u : ℝ) : ℝ := azimuthalAvg (fun φ =>
    let x := unitRadiusEmbed s u φ
    let er : Spacetime4 := ![0, x 1, x 2, x 3]
    (R x 1 1 + R x 2 2 + R x 3 3) - bilinearEval (R x) er er)
  let rSphTFBase (s u : ℝ) : ℝ := azimuthalAvg (fun φ =>
    let x := unitRadiusEmbed s u φ
    let duScaled : Spacetime4 := ![0, -x 3 * x 1, -x 3 * x 2, 1 - x 3 ^ 2]
    bilinearEval (R x) duScaled duScaled -
      bilinearEval (R x) (azimuthalKillingVec x) (azimuthalKillingVec x))
  have hu_0_00 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, r00 s u) = ((3 : ℝ) * s ^ 6 - (63 / 5 : ℝ) * s ^ 4 + (117 / 5 : ℝ) * s ^ 2 - (21 / 5 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        r00 s u = ((45 / 8 : ℝ) * s ^ 6 * u ^ 4 - (9 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (81 : ℝ) * s ^ 4 * u ^ 4 - (297 / 4 : ℝ) * s ^ 4 * u ^ 2 + (9 / 4 : ℝ) * s ^ 4 - (567 / 8 : ℝ) * s ^ 2 * u ^ 4 + (297 / 4 : ℝ) * s ^ 2 * u ^ 2 + (9 / 8 : ℝ) * s ^ 2 + (63 / 4 : ℝ) * u ^ 4 - (63 / 4 : ℝ) * u ^ 2) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      exact fgR2_proj_r00 hs hu
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_0_00 s]
  have hs_0_00 : (∫ s in (-1 : ℝ)..1, (-(3 * s ^ 2 - 5) / 16) * (∫ u in (-1 : ℝ)..1, r00 s u)) =
      (46 / 175 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (-(3 * s ^ 2 - 5) / 16) * (∫ u in (-1 : ℝ)..1, r00 s u) =
        (-((9 / 16 : ℝ) * s ^ 8) + (33 / 10 : ℝ) * s ^ 6 - (333 / 40 : ℝ) * s ^ 4 + (81 / 10 : ℝ) * s ^ 2 - (21 / 16 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_0_00 s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_0_00]
  have hu_0_01 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, r01 s u) = ((18 / 5 : ℝ) * s ^ 5 - (96 / 5 : ℝ) * s ^ 3 + (6 : ℝ) * s) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        r01 s u = (-((513 / 8 : ℝ) * s ^ 5 * u ^ 4) + (54 : ℝ) * s ^ 5 * u ^ 2 - (27 / 8 : ℝ) * s ^ 5 + (153 / 4 : ℝ) * s ^ 3 * u ^ 4 - (45 : ℝ) * s ^ 3 * u ^ 2 - (9 / 4 : ℝ) * s ^ 3 - (45 / 8 : ℝ) * s * u ^ 4 + (9 : ℝ) * s * u ^ 2 + (9 / 8 : ℝ) * s) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      exact fgR2_proj_r01 hs hu
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_0_01 s]
  have hs_0_01 : (∫ s in (-1 : ℝ)..1, (s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8) * (∫ u in (-1 : ℝ)..1, r01 s u)) =
      (-3988 / 1925 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (s * (3 * s ^ 4 - 8 * s ^ 2 + 11) / 8) * (∫ u in (-1 : ℝ)..1, r01 s u) =
        ((27 / 20 : ℝ) * s ^ 10 - (54 / 5 : ℝ) * s ^ 8 + (132 / 5 : ℝ) * s ^ 6 - (162 / 5 : ℝ) * s ^ 4 + (33 / 4 : ℝ) * s ^ 2) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_0_01 s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_0_01]
  have hu_0_11 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, r11 s u) = (-((39 / 5 : ℝ) * s ^ 6) + (171 / 5 : ℝ) * s ^ 4 - (93 / 5 : ℝ) * s ^ 2 + (9 / 5 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        r11 s u = ((117 / 4 : ℝ) * s ^ 6 * u ^ 4 - (117 / 4 : ℝ) * s ^ 6 * u ^ 2 + (189 / 8 : ℝ) * s ^ 4 * u ^ 4 + (27 / 4 : ℝ) * s ^ 4 * u ^ 2 + (81 / 8 : ℝ) * s ^ 4 - (63 / 2 : ℝ) * s ^ 2 * u ^ 4 + (45 / 4 : ℝ) * s ^ 2 * u ^ 2 - (27 / 4 : ℝ) * s ^ 2 + (81 / 8 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (9 / 8 : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      exact fgR2_proj_r11 hs hu
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_0_11 s]
  have hs_0_11 : (∫ s in (-1 : ℝ)..1, (-(3 * s ^ 2 - 13) / 16) * (∫ u in (-1 : ℝ)..1, r11 s u)) =
      (318 / 175 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (-(3 * s ^ 2 - 13) / 16) * (∫ u in (-1 : ℝ)..1, r11 s u) =
        ((117 / 80 : ℝ) * s ^ 8 - (51 / 4 : ℝ) * s ^ 6 + (1251 / 40 : ℝ) * s ^ 4 - (309 / 20 : ℝ) * s ^ 2 + (117 / 80 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_0_11 s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_0_11]
  have hu_0_Tr : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, rSphTr s u) = (-((6 / 5 : ℝ) * s ^ 6) + (36 / 5 : ℝ) * s ^ 4 - (54 / 5 : ℝ) * s ^ 2) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        rSphTr s u = (-((18 : ℝ) * s ^ 6 * u ^ 4) + (63 / 4 : ℝ) * s ^ 6 * u ^ 2 - (9 / 4 : ℝ) * s ^ 6 + (261 / 2 : ℝ) * s ^ 4 * u ^ 4 - (459 / 4 : ℝ) * s ^ 4 * u ^ 2 + (63 / 4 : ℝ) * s ^ 4 - (117 : ℝ) * s ^ 2 * u ^ 4 + (405 / 4 : ℝ) * s ^ 2 * u ^ 2 - (63 / 4 : ℝ) * s ^ 2 + (45 / 2 : ℝ) * u ^ 4 - (81 / 4 : ℝ) * u ^ 2 + (9 / 4 : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      exact fgR2_proj_rSphTr hs hu
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_0_Tr s]
  have hs_0_Tr : (∫ s in (-1 : ℝ)..1, (3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16) * (∫ u in (-1 : ℝ)..1, rSphTr s u)) =
      (-1404 / 1925 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (3 * (4 * s ^ 4 - 3 * s ^ 2 + 1) / 16) * (∫ u in (-1 : ℝ)..1, rSphTr s u) =
        (-((9 / 10 : ℝ) * s ^ 10) + (243 / 40 : ℝ) * s ^ 8 - (99 / 8 : ℝ) * s ^ 6 + (297 / 40 : ℝ) * s ^ 4 - (81 / 40 : ℝ) * s ^ 2) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_0_Tr s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_0_Tr]
  have hu_2_00 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, r00 s u * legendreP2 u) = ((24 / 35 : ℝ) * s ^ 6 - (9 / 7 : ℝ) * s ^ 4 + (18 / 5 : ℝ) * s ^ 2 - (3 / 5 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        r00 s u * legendreP2 u = ((135 / 16 : ℝ) * s ^ 6 * u ^ 6 - (99 / 16 : ℝ) * s ^ 6 * u ^ 4 + (45 / 16 : ℝ) * s ^ 6 * u ^ 2 - (9 / 16 : ℝ) * s ^ 6 + (243 / 2 : ℝ) * s ^ 4 * u ^ 6 - (1215 / 8 : ℝ) * s ^ 4 * u ^ 4 + (81 / 2 : ℝ) * s ^ 4 * u ^ 2 - (9 / 8 : ℝ) * s ^ 4 - (1701 / 16 : ℝ) * s ^ 2 * u ^ 6 + (2349 / 16 : ℝ) * s ^ 2 * u ^ 4 - (567 / 16 : ℝ) * s ^ 2 * u ^ 2 - (9 / 16 : ℝ) * s ^ 2 + (189 / 8 : ℝ) * u ^ 6 - (63 / 2 : ℝ) * u ^ 4 + (63 / 8 : ℝ) * u ^ 2) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : r00 s u = _ := fgR2_proj_r00 hs hu
      rw [hp]
      unfold legendreP2
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_2_00 s]
  have hs_2_00 : (∫ s in (-1 : ℝ)..1, (-5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) * (∫ u in (-1 : ℝ)..1, r00 s u * legendreP2 u)) =
      (-117856 / 169785 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (-5 * (3 * s ^ 2 - 1) * (5 * s ^ 2 + 4) / 84) * (∫ u in (-1 : ℝ)..1, r00 s u * legendreP2 u) =
        (-((30 / 49 : ℝ) * s ^ 10) + (169 / 196 : ℝ) * s ^ 8 - (493 / 196 : ℝ) * s ^ 6 - (249 / 196 : ℝ) * s ^ 4 + (31 / 28 : ℝ) * s ^ 2 - (1 / 7 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_2_00 s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_2_00]
  have hu_2_01 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, r01 s u * legendreP2 u) = (-((9 / 35 : ℝ) * s ^ 5) - (114 / 35 : ℝ) * s ^ 3 + (39 / 35 : ℝ) * s) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        r01 s u * legendreP2 u = (-((1539 / 16 : ℝ) * s ^ 5 * u ^ 6) + (1809 / 16 : ℝ) * s ^ 5 * u ^ 4 - (513 / 16 : ℝ) * s ^ 5 * u ^ 2 + (27 / 16 : ℝ) * s ^ 5 + (459 / 8 : ℝ) * s ^ 3 * u ^ 6 - (693 / 8 : ℝ) * s ^ 3 * u ^ 4 + (153 / 8 : ℝ) * s ^ 3 * u ^ 2 + (9 / 8 : ℝ) * s ^ 3 - (135 / 16 : ℝ) * s * u ^ 6 + (261 / 16 : ℝ) * s * u ^ 4 - (45 / 16 : ℝ) * s * u ^ 2 - (9 / 16 : ℝ) * s) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : r01 s u = _ := fgR2_proj_r01 hs hu
      rw [hp]
      unfold legendreP2
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_2_01 s]
  have hs_2_01 : (∫ s in (-1 : ℝ)..1, (-5 * s * (5 * s ^ 2 - 1) / 7) * (∫ u in (-1 : ℝ)..1, r01 s u * legendreP2 u)) =
      (2544 / 1715 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (-5 * s * (5 * s ^ 2 - 1) / 7) * (∫ u in (-1 : ℝ)..1, r01 s u * legendreP2 u) =
        ((45 / 49 : ℝ) * s ^ 8 + (561 / 49 : ℝ) * s ^ 6 - (309 / 49 : ℝ) * s ^ 4 + (39 / 49 : ℝ) * s ^ 2) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_2_01 s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_2_01]
  have hu_2_11 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, r11 s u * legendreP2 u) = (-((39 / 35 : ℝ) * s ^ 6) + (36 / 5 : ℝ) * s ^ 4 - (21 / 5 : ℝ) * s ^ 2 + (18 / 35 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        r11 s u * legendreP2 u = ((351 / 8 : ℝ) * s ^ 6 * u ^ 6 - (117 / 2 : ℝ) * s ^ 6 * u ^ 4 + (117 / 8 : ℝ) * s ^ 6 * u ^ 2 + (567 / 16 : ℝ) * s ^ 4 * u ^ 6 - (27 / 16 : ℝ) * s ^ 4 * u ^ 4 + (189 / 16 : ℝ) * s ^ 4 * u ^ 2 - (81 / 16 : ℝ) * s ^ 4 - (189 / 4 : ℝ) * s ^ 2 * u ^ 6 + (261 / 8 : ℝ) * s ^ 2 * u ^ 4 - (63 / 4 : ℝ) * s ^ 2 * u ^ 2 + (27 / 8 : ℝ) * s ^ 2 + (243 / 16 : ℝ) * u ^ 6 - (243 / 16 : ℝ) * u ^ 4 + (81 / 16 : ℝ) * u ^ 2 - (9 / 16 : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : r11 s u = _ := fgR2_proj_r11 hs hu
      rw [hp]
      unfold legendreP2
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_2_11 s]
  have hs_2_11 : (∫ s in (-1 : ℝ)..1, (-5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) * (∫ u in (-1 : ℝ)..1, r11 s u * legendreP2 u)) =
      (-61976 / 169785 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (-5 * (45 * s ^ 4 + 16 * s ^ 2 - 17) / 168) * (∫ u in (-1 : ℝ)..1, r11 s u * legendreP2 u) =
        ((585 / 392 : ℝ) * s ^ 10 - (893 / 98 : ℝ) * s ^ 8 + (80 / 49 : ℝ) * s ^ 6 + (971 / 196 : ℝ) * s ^ 4 - (929 / 392 : ℝ) * s ^ 2 + (51 / 196 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_2_11 s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_2_11]
  have hu_2_Tr : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, rSphTr s u * legendreP2 u) = ((3 / 35 : ℝ) * s ^ 6 - (27 / 35 : ℝ) * s ^ 4 + (9 / 35 : ℝ) * s ^ 2 - (9 / 35 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        rSphTr s u * legendreP2 u = (-((27 : ℝ) * s ^ 6 * u ^ 6) + (261 / 8 : ℝ) * s ^ 6 * u ^ 4 - (45 / 4 : ℝ) * s ^ 6 * u ^ 2 + (9 / 8 : ℝ) * s ^ 6 + (783 / 4 : ℝ) * s ^ 4 * u ^ 6 - (1899 / 8 : ℝ) * s ^ 4 * u ^ 4 + (81 : ℝ) * s ^ 4 * u ^ 2 - (63 / 8 : ℝ) * s ^ 4 - (351 / 2 : ℝ) * s ^ 2 * u ^ 6 + (1683 / 8 : ℝ) * s ^ 2 * u ^ 4 - (297 / 4 : ℝ) * s ^ 2 * u ^ 2 + (63 / 8 : ℝ) * s ^ 2 + (135 / 4 : ℝ) * u ^ 6 - (333 / 8 : ℝ) * u ^ 4 + (27 / 2 : ℝ) * u ^ 2 - (9 / 8 : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : rSphTr s u = _ := fgR2_proj_rSphTr hs hu
      rw [hp]
      unfold legendreP2
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_2_Tr s]
  have hs_2_Tr : (∫ s in (-1 : ℝ)..1, (5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) * (∫ u in (-1 : ℝ)..1, rSphTr s u * legendreP2 u)) =
      (1024 / 5145 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (5 * (99 * s ^ 4 - 78 * s ^ 2 - 17) / 336) * (∫ u in (-1 : ℝ)..1, rSphTr s u * legendreP2 u) =
        ((99 / 784 : ℝ) * s ^ 10 - (969 / 784 : ℝ) * s ^ 8 + (491 / 392 : ℝ) * s ^ 6 - (27 / 56 : ℝ) * s ^ 4 + (183 / 784 : ℝ) * s ^ 2 + (51 / 784 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_2_Tr s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_2_Tr]
  have hu_2_TF : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, (-3 / 2 : ℝ) * rSphTFBase s u) = (-((234 / 35 : ℝ) * s ^ 6) + (918 / 35 : ℝ) * s ^ 4 - (774 / 35 : ℝ) * s ^ 2 + (18 / 7 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        (-3 / 2 : ℝ) * rSphTFBase s u = (-((351 / 8 : ℝ) * s ^ 6 * u ^ 6) + (351 / 4 : ℝ) * s ^ 6 * u ^ 4 - (351 / 8 : ℝ) * s ^ 6 * u ^ 2 + (1377 / 8 : ℝ) * s ^ 4 * u ^ 6 - (1377 / 4 : ℝ) * s ^ 4 * u ^ 4 + (1377 / 8 : ℝ) * s ^ 4 * u ^ 2 - (1161 / 8 : ℝ) * s ^ 2 * u ^ 6 + (1161 / 4 : ℝ) * s ^ 2 * u ^ 4 - (1161 / 8 : ℝ) * s ^ 2 * u ^ 2 + (135 / 8 : ℝ) * u ^ 6 - (135 / 4 : ℝ) * u ^ 4 + (135 / 8 : ℝ) * u ^ 2) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : rSphTFBase s u = _ := fgR2_proj_rSphTF hs hu
      rw [hp]
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_2_TF s]
  have hs_2_TF : (∫ s in (-1 : ℝ)..1, (5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) * (∫ u in (-1 : ℝ)..1, (-3 / 2 : ℝ) * rSphTFBase s u)) =
      (-18664 / 56595 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (5 * (9 * s ^ 4 - s ^ 2 + 6) / 168) * (∫ u in (-1 : ℝ)..1, (-3 / 2 : ℝ) * rSphTFBase s u) =
        (-((351 / 196 : ℝ) * s ^ 10) + (354 / 49 : ℝ) * s ^ 8 - (387 / 49 : ℝ) * s ^ 6 + (591 / 98 : ℝ) * s ^ 4 - (789 / 196 : ℝ) * s ^ 2 + (45 / 98 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_2_TF s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_2_TF]
  have hu_4_00 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, r00 s u * legendreP4 u) = ((2 / 7 : ℝ) * s ^ 6 + (144 / 35 : ℝ) * s ^ 4 - (18 / 5 : ℝ) * s ^ 2 + (4 / 5 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        r00 s u * legendreP4 u = ((1575 / 64 : ℝ) * s ^ 6 * u ^ 8 - (495 / 16 : ℝ) * s ^ 6 * u ^ 6 + (495 / 32 : ℝ) * s ^ 6 * u ^ 4 - (81 / 16 : ℝ) * s ^ 6 * u ^ 2 + (27 / 64 : ℝ) * s ^ 6 + (2835 / 8 : ℝ) * s ^ 4 * u ^ 8 - (20115 / 32 : ℝ) * s ^ 4 * u ^ 6 + (10197 / 32 : ℝ) * s ^ 4 * u ^ 4 - (1161 / 32 : ℝ) * s ^ 4 * u ^ 2 + (27 / 32 : ℝ) * s ^ 4 - (19845 / 64 : ℝ) * s ^ 2 * u ^ 8 + (4725 / 8 : ℝ) * s ^ 2 * u ^ 6 - (9603 / 32 : ℝ) * s ^ 2 * u ^ 4 + (189 / 8 : ℝ) * s ^ 2 * u ^ 2 + (27 / 64 : ℝ) * s ^ 2 + (2205 / 32 : ℝ) * u ^ 8 - (4095 / 32 : ℝ) * u ^ 6 + (2079 / 32 : ℝ) * u ^ 4 - (189 / 32 : ℝ) * u ^ 2) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : r00 s u = _ := fgR2_proj_r00 hs hu
      rw [hp]
      unfold legendreP4
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_4_00 s]
  have hs_4_00 : (∫ s in (-1 : ℝ)..1, ((10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) * (∫ u in (-1 : ℝ)..1, r00 s u * legendreP4 u)) =
      (-49706 / 471625 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        ((10 * s ^ 4 + 63 * s ^ 2 - 89) / 560) * (∫ u in (-1 : ℝ)..1, r00 s u * legendreP4 u) =
        ((1 / 196 : ℝ) * s ^ 10 + (207 / 1960 : ℝ) * s ^ 8 + (3461 / 9800 : ℝ) * s ^ 6 - (10237 / 9800 : ℝ) * s ^ 4 + (927 / 1400 : ℝ) * s ^ 2 - (89 / 700 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_4_00 s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_4_00]
  have hu_4_01 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, r01 s u * legendreP4 u) = (-((114 / 35 : ℝ) * s ^ 5) + (68 / 35 : ℝ) * s ^ 3 - (2 / 7 : ℝ) * s) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        r01 s u * legendreP4 u = (-((17955 / 64 : ℝ) * s ^ 5 * u ^ 8) + (15255 / 32 : ℝ) * s ^ 5 * u ^ 6 - (3861 / 16 : ℝ) * s ^ 5 * u ^ 4 + (1053 / 32 : ℝ) * s ^ 5 * u ^ 2 - (81 / 64 : ℝ) * s ^ 5 + (5355 / 32 : ℝ) * s ^ 3 * u ^ 8 - (5445 / 16 : ℝ) * s ^ 3 * u ^ 6 + (693 / 4 : ℝ) * s ^ 3 * u ^ 4 - (135 / 16 : ℝ) * s ^ 3 * u ^ 2 - (27 / 32 : ℝ) * s ^ 3 - (1575 / 64 : ℝ) * s * u ^ 8 + (1935 / 32 : ℝ) * s * u ^ 6 - (495 / 16 : ℝ) * s * u ^ 4 - (27 / 32 : ℝ) * s * u ^ 2 + (27 / 64 : ℝ) * s) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : r01 s u = _ := fgR2_proj_r01 hs hu
      rw [hp]
      unfold legendreP4
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_4_01 s]
  have hs_4_01 : (∫ s in (-1 : ℝ)..1, (s * (5 * s ^ 2 + 6) / 70) * (∫ u in (-1 : ℝ)..1, r01 s u * legendreP4 u)) =
      (-6392 / 128625 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (s * (5 * s ^ 2 + 6) / 70) * (∫ u in (-1 : ℝ)..1, r01 s u * legendreP4 u) =
        (-((57 / 245 : ℝ) * s ^ 8) - (172 / 1225 : ℝ) * s ^ 6 + (179 / 1225 : ℝ) * s ^ 4 - (6 / 245 : ℝ) * s ^ 2) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_4_01 s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_4_01]
  have hu_4_11 : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, r11 s u * legendreP4 u) = ((52 / 35 : ℝ) * s ^ 6 + (6 / 5 : ℝ) * s ^ 4 - (8 / 5 : ℝ) * s ^ 2 + (18 / 35 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        r11 s u * legendreP4 u = ((4095 / 32 : ℝ) * s ^ 6 * u ^ 8 - (7605 / 32 : ℝ) * s ^ 6 * u ^ 6 + (3861 / 32 : ℝ) * s ^ 6 * u ^ 4 - (351 / 32 : ℝ) * s ^ 6 * u ^ 2 + (6615 / 64 : ℝ) * s ^ 4 * u ^ 8 - (945 / 16 : ℝ) * s ^ 4 * u ^ 6 + (891 / 32 : ℝ) * s ^ 4 * u ^ 4 - (567 / 16 : ℝ) * s ^ 4 * u ^ 2 + (243 / 64 : ℝ) * s ^ 4 - (2205 / 16 : ℝ) * s ^ 2 * u ^ 8 + (5355 / 32 : ℝ) * s ^ 2 * u ^ 6 - (2673 / 32 : ℝ) * s ^ 2 * u ^ 4 + (945 / 32 : ℝ) * s ^ 2 * u ^ 2 - (81 / 32 : ℝ) * s ^ 2 + (2835 / 64 : ℝ) * u ^ 8 - (135 / 2 : ℝ) * u ^ 6 + (1089 / 32 : ℝ) * u ^ 4 - (27 / 4 : ℝ) * u ^ 2 + (27 / 64 : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : r11 s u = _ := fgR2_proj_r11 hs hu
      rw [hp]
      unfold legendreP4
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_4_11 s]
  have hs_4_11 : (∫ s in (-1 : ℝ)..1, (-(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) * (∫ u in (-1 : ℝ)..1, r11 s u * legendreP4 u)) =
      (44054 / 471625 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (-(80 * s ^ 4 - 75 * s ^ 2 - 24) / 280) * (∫ u in (-1 : ℝ)..1, r11 s u * legendreP4 u) =
        (-((104 / 245 : ℝ) * s ^ 10) + (27 / 490 : ℝ) * s ^ 8 + (4439 / 4900 : ℝ) * s ^ 6 - (579 / 1225 : ℝ) * s ^ 4 + (3 / 4900 : ℝ) * s ^ 2 + (54 / 1225 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_4_11 s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_4_11]
  have hu_4_Tr : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, rSphTr s u * legendreP4 u) = (-((32 / 35 : ℝ) * s ^ 6) + (232 / 35 : ℝ) * s ^ 4 - (208 / 35 : ℝ) * s ^ 2 + (8 / 7 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        rSphTr s u * legendreP4 u = (-((315 / 4 : ℝ) * s ^ 6 * u ^ 8) + (4365 / 32 : ℝ) * s ^ 6 * u ^ 6 - (2421 / 32 : ℝ) * s ^ 6 * u ^ 4 + (459 / 32 : ℝ) * s ^ 6 * u ^ 2 - (27 / 32 : ℝ) * s ^ 6 + (9135 / 16 : ℝ) * s ^ 4 * u ^ 8 - (31725 / 32 : ℝ) * s ^ 4 * u ^ 6 + (17541 / 32 : ℝ) * s ^ 4 * u ^ 4 - (3267 / 32 : ℝ) * s ^ 4 * u ^ 2 + (189 / 32 : ℝ) * s ^ 4 - (4095 / 8 : ℝ) * s ^ 2 * u ^ 8 + (28215 / 32 : ℝ) * s ^ 2 * u ^ 6 - (15759 / 32 : ℝ) * s ^ 2 * u ^ 4 + (3105 / 32 : ℝ) * s ^ 2 * u ^ 2 - (189 / 32 : ℝ) * s ^ 2 + (1575 / 16 : ℝ) * u ^ 8 - (5535 / 32 : ℝ) * u ^ 6 + (3015 / 32 : ℝ) * u ^ 4 - (513 / 32 : ℝ) * u ^ 2 + (27 / 32 : ℝ)) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : rSphTr s u = _ := fgR2_proj_rSphTr hs hu
      rw [hp]
      unfold legendreP4
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_4_Tr s]
  have hs_4_Tr : (∫ s in (-1 : ℝ)..1, (-3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) * (∫ u in (-1 : ℝ)..1, rSphTr s u * legendreP4 u)) =
      (-34612 / 1414875 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        (-3 * (65 * s ^ 4 - 72 * s ^ 2 + 8) / 560) * (∫ u in (-1 : ℝ)..1, rSphTr s u * legendreP4 u) =
        ((78 / 245 : ℝ) * s ^ 10 - (6519 / 2450 : ℝ) * s ^ 8 + (1143 / 245 : ℝ) * s ^ 6 - (1041 / 350 : ℝ) * s ^ 4 + (852 / 1225 : ℝ) * s ^ 2 - (12 / 245 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_4_Tr s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_4_Tr]
  have hu_4_TF : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (∫ u in (-1 : ℝ)..1, (-15 / 4 : ℝ) * (7 * u ^ 2 - 1) * rSphTFBase s u) = (-((156 / 7 : ℝ) * s ^ 6) + (612 / 7 : ℝ) * s ^ 4 - (516 / 7 : ℝ) * s ^ 2 + (60 / 7 : ℝ)) := by
    intro s hs
    have hcongr : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
        (-15 / 4 : ℝ) * (7 * u ^ 2 - 1) * rSphTFBase s u = (-((12285 / 16 : ℝ) * s ^ 6 * u ^ 8) + (26325 / 16 : ℝ) * s ^ 6 * u ^ 6 - (15795 / 16 : ℝ) * s ^ 6 * u ^ 4 + (1755 / 16 : ℝ) * s ^ 6 * u ^ 2 + (48195 / 16 : ℝ) * s ^ 4 * u ^ 8 - (103275 / 16 : ℝ) * s ^ 4 * u ^ 6 + (61965 / 16 : ℝ) * s ^ 4 * u ^ 4 - (6885 / 16 : ℝ) * s ^ 4 * u ^ 2 - (40635 / 16 : ℝ) * s ^ 2 * u ^ 8 + (87075 / 16 : ℝ) * s ^ 2 * u ^ 6 - (52245 / 16 : ℝ) * s ^ 2 * u ^ 4 + (5805 / 16 : ℝ) * s ^ 2 * u ^ 2 + (4725 / 16 : ℝ) * u ^ 8 - (10125 / 16 : ℝ) * u ^ 6 + (6075 / 16 : ℝ) * u ^ 4 - (675 / 16 : ℝ) * u ^ 2) := by
      intro u hu
      rw [Set.uIcc_of_le hle] at hu
      have hp : rSphTFBase s u = _ := fgR2_proj_rSphTF hs hu
      rw [hp]
      ring
    rw [intervalIntegral.integral_congr hcongr, fgR2_u_4_TF s]
  have hs_4_TF : (∫ s in (-1 : ℝ)..1, ((60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) * (∫ u in (-1 : ℝ)..1, (-15 / 4 : ℝ) * (7 * u ^ 2 - 1) * rSphTFBase s u)) =
      (10508 / 94325 : ℝ) := by
    have hsc : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        ((60 * s ^ 4 - 51 * s ^ 2 - 2) / 560) * (∫ u in (-1 : ℝ)..1, (-15 / 4 : ℝ) * (7 * u ^ 2 - 1) * rSphTFBase s u) =
        (-((117 / 49 : ℝ) * s ^ 10) + (11169 / 980 : ℝ) * s ^ 8 - (3093 / 196 : ℝ) * s ^ 6 + (7173 / 980 : ℝ) * s ^ 4 - (507 / 980 : ℝ) * s ^ 2 - (3 / 98 : ℝ)) := by
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      rw [hu_4_TF s hs]
      ring
    rw [intervalIntegral.integral_congr hsc, fgR2_s_4_TF]
  change polarAdjointMIBP R = (-6764 : ℝ) / 8085
  unfold polarAdjointMIBP
  dsimp only []
  rw [hs_0_00, hs_0_01, hs_0_11, hs_0_Tr, hs_2_00, hs_2_01, hs_2_11, hs_2_Tr, hs_2_TF, hs_4_00, hs_4_01, hs_4_11, hs_4_Tr, hs_4_TF, hu_2_Tr 1 h1, hu_2_Tr (-1) hm1, hu_2_TF 1 h1, hu_2_TF (-1) hm1, hu_4_Tr 1 h1, hu_4_Tr (-1) hm1, hu_4_TF 1 h1, hu_4_TF (-1) hm1]
  norm_num

/-- **Exact 4D Third-Order Non-Perturbative Adjoint Evaluation (`16 / 33`)**. -/
theorem nonPerturbativeAdjointFunctional_thirdOrder_fg_eq :
    axialLambdaIBP (cubicRicciWithin SelfSimilarDoubleCone fgAxialQuadrupoleWave) -
      polarAdjointMIBP
        (quadraticRicciBilinWithin SelfSimilarDoubleCone
          fgAxialQuadrupoleWave fgAxialQuadrupoleWave) = (16 : ℝ) / 33 := by
  rw [axialLambdaIBP_cubicRicci_fg_eq, polarAdjointMIBP_quadraticRicci_fg_eq]
  norm_num


end

end TruthMines.SelfSimilarVacuumTwist
