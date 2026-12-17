import TruthMines.SelfSimilarVacuumTwist.DoubleNullPersistence
import TruthMines.SelfSimilarVacuumTwist.W1Interpolation
import TruthMines.SelfSimilarVacuumTwist.VDNSeedModel

/-!
# Non-Existence of `C⁷` Bi-Cone `v`-Shift Self-Similar Vacuum Continuations of Fefferman–Graham Quadrupole Data

This module proves the machine-checked `C⁷(W)` bi-cone non-existence / outgoing-cone
regularity-breakdown theorem `no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole` toward
Question 1 in Yakov Shlapentokh-Rothman, *Twisted Self-Similarity and the Einstein Vacuum Equations*,
*Commun. Math. Phys.* **401**(2) (2023), 2269–2325 (`arXiv:2205.11715v2`, §1.3, p. 9), together
with two finite-`ε` (`ε ≠ 0`) non-vacuity / minimal-unsatisfiable-core witness theorems
(`exists_finiteEps_vShiftGauge_quadrupole_approxVacuum_witness` and
`exists_finiteEps_vShiftVacuum_nonMinkowski_witness`).

## Proof Architecture

Given a `C⁷` `v`-shift self-similar double-null 4D Einstein vacuum metric `g` on
`SelfSimilarDoubleCone` (`IsVShiftDoubleNullVacuumMetric g`, `arXiv:2205.11715v2`, eq. (3) and
Definition 4.3) with incoming Fefferman–Graham quadrupole seed data
(`HasIncomingFGQuadrupoleData g ε`, Remark 5.2, Corollary 6.1, and Appendix A Theorem A.1(3)) and
`O(|ε|)` `C⁷(W₁)` smallness `BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) (C_0 * |ε|)`
— with **no** outgoing-cone boundary assumption at `{t = +r}`:

1. **Incoming-cone vanishing & `O(B²)` source bounds** (`IncomingConeVanishing.lean` + Section 2):
   The remainder `R = g - (η + ε • fgVDNLinearWave)` satisfies `DRic(R) = O(B²)` in `C⁵(W₁)`
   and `dnQvv R = O(B²)` in `C⁷(W₁)`, with `1`-jet vanishing on `IncomingNullCone`.
2. **3+1D `O(B⁴)` `L²(W₁)` persistence cascade** (Sections 2–4):
   - Axial curl (`dnPsiCurl R`, `∂_t dnPsiCurl R`, `Ω_m dnPsiCurl R`): via
     `dnCombinedShiftRic_curl_eq_unit` + `w1_axial_curl_wave_energy` (with no outgoing boundary condition).
   - Polar divergence (`dnPsiDiv R`, `∂_t dnPsiDiv R`, `Ω_m dnPsiDiv R`, `∂_t Ω_m dnPsiDiv R`):
     via `dnCombinedShiftRic_div_poly_ode_unit` + `w1_polar_transport_energy_unit` +
     `w1_damped_wave_energy` (`c = 1`, no outgoing boundary condition) + `w1_poincare_incoming`.
   - Shift vector (`dnShift R`, `∂_t dnShift R`): via `sphereAvg_spin1_bochner_le`.
   - Lapse & sphere trace (`dnAlpha R`, `Ω_m dnAlpha R`, `dnTrG R`, `∂_t dnTrG R`,
     `∂_t Ω_m dnTrG R`): algebraic elimination of `∂_t² trG` and `(1 + x₀²)` combination of
     `E_{--}` and `E_{++}`, followed by `w1_biweighted_hardy` and `w1_poincare_incoming`.
   - Spin-2 shear (`dnGamma R`): dividing `linearizedRicciWithin_spin2_div_unit` by `(1 + x₀)`
     on `[-1 + δ, 1]`, applying `w1_biweighted_hardy_quot_max` + `w1L2Sq_le_of_subinterval_delta`,
     then `(1 - s)² * sphereAvg_spin2_bochner_le` + `w1_biweighted_hardy`.
   - Matrix entries: `perturbation_eq_five_sectors` yields `w1L2Sq (fun x => R x μ ν) ≤ C_R * B⁴`.
3. **Interpolation, contradiction & finite-`ε ≠ 0` witnesses** (Section 5):
   `w1_c2_interpolation_of_l2_and_c7` with `h = |ε|^(1/8)` upgrades `L²(W₁) = O(|ε|²)` and
   `C⁷(W₁) = O(|ε|)` to `C²(W₁) = O(|ε|^(25/16)) = o(|ε|^(3/2))`, contradicting
   `biConeVDNLinearFiniteEpsObstruction`. Section 5 also constructs two explicit finite-`ε ≠ 0`
   witnesses showing that dropping `Ric(g) = 0` (even retaining `Ric(g) = O(ε²)` in `C⁵(W₁)`) or
   dropping `HasIncomingFGQuadrupoleData g ε` renders all remaining hypotheses simultaneously
   satisfiable for non-zero `ε`.
-/

namespace TruthMines.SelfSimilarVacuumTwist

open scoped BigOperators
open MeasureTheory

noncomputable section

/-! ## Section 1: Analytic & `W₁` Helper Lemmas -/

/-- `so3DerivWithin k` commutes with multiplying by any `C¹` function of `x 0` alone. -/
private lemma so3DerivWithin_x0_poly_mul (k : Fin 3) {P : ℝ → ℝ} {F : Spacetime4 → ℝ}
    (hP : ContDiff ℝ 4 P) (hF : ContDiffOn ℝ 1 F SelfSimilarDoubleCone)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    so3DerivWithin k (fun y => P (y 0) * F y) x = P (x 0) * so3DerivWithin k F x := by
  have hPc1 : ContDiffOn ℝ 1 (fun y : Spacetime4 => P (y 0)) SelfSimilarDoubleCone :=
    (hP.of_le (by norm_num)).comp_contDiffOn (contDiffOn_coord 1 0)
  rw [so3DerivWithin_mul k hPc1 hF hx]
  have hP0 : so3DerivWithin k (fun y : Spacetime4 => P (y 0)) x = 0 := by
    refine eqOn_selfSimilarDoubleCone_of_interior
      (contDiffOn_so3DerivWithin (n := 0) k hPc1).continuousOn continuousOn_const ?_ x hx
    intro y hy
    rw [so3DerivWithin_eq_so3Deriv_on_interior k _ hy]
    unfold so3Deriv
    rw [Fin.sum_univ_four]
    have h0 : so3Gen k y 0 = 0 := by fin_cases k <;> simp [so3Gen]
    have hpd : ∀ (α : Fin 4), α ≠ 0 → partialDeriv (fun z : Spacetime4 => P (z 0)) α y = 0 := by
      intro α hα
      have hd : HasFDerivAt (fun z : Spacetime4 => P (z 0))
          ((deriv P (y 0)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) y := by
        have h1 := (hP.differentiable (by norm_num) (y 0)).hasDerivAt
        exact h1.comp_hasFDerivAt y (hasFDerivAt_apply (0 : Fin 4) y)
      unfold partialDeriv
      rw [hd.fderiv]
      simp [hα.symm]
    rw [h0, zero_mul, zero_add, hpd 1 (by decide), hpd 2 (by decide), hpd 3 (by decide)]; ring
  rw [hP0, zero_mul, zero_add]

/-- Cancellation of a single `(1 + x 0)` factor on `UnitRadiusDoubleConeSlice` by continuity
at `x 0 = -1`. -/
theorem abs_le_of_one_add_mul_le_on_unitSlice {L : Spacetime4 → ℝ} {M : ℝ}
    (hL : ContinuousOn L SelfSimilarDoubleCone)
    (hB : ∀ y ∈ UnitRadiusDoubleConeSlice, |(1 + y 0) * L y| ≤ (1 + y 0) * M) :
    ∀ x ∈ UnitRadiusDoubleConeSlice, |L x| ≤ M := by
  refine abs_le_of_sq_one_add_mul_le_on_unitSlice hL ?_
  intro y hy
  have h1p : 0 ≤ 1 + y 0 := by linarith [(abs_le.mp hy.2).1]
  calc
    |(1 + y 0) ^ 2 * L y| = (1 + y 0) * |(1 + y 0) * L y| := by
      rw [show (1 + y 0) ^ 2 * L y = (1 + y 0) * ((1 + y 0) * L y) by ring,
        abs_mul, abs_of_nonneg h1p]
    _ ≤ (1 + y 0) * ((1 + y 0) * M) :=
      mul_le_mul_of_nonneg_left (hB y hy) h1p
    _ = (1 + y 0) ^ 2 * M := by ring

/-- `W₁` polar transport energy estimate requiring incoming-cone vanishing only on
`UnitRadiusDoubleConeSlice ∩ IncomingNullCone`. -/
theorem w1_polar_transport_energy_unit {W : Spacetime4 → ℝ}
    (hW : ContDiffOn ℝ 1 W SelfSimilarDoubleCone)
    (hIn : ∀ x ∈ UnitRadiusDoubleConeSlice, x ∈ IncomingNullCone → W x = 0) :
    w1L2Sq W ≤ w1L2Sq (fun x => (1 - x 0) * dtWithin W x + W x) := by
  let CW : ConeJet1 (fun _ => 0) := ConeJet1.ofScalar hW
  have hWc : ContOnCube (fun s u φ => W (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.embed hW.continuousOn).pow 2
  have hLc : ContOnCube (fun s u φ =>
      ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin W (unitRadiusEmbed s u φ) +
        W (unitRadiusEmbed s u φ)) ^ 2) :=
    (ContOnCube.embed
      (((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
        (contDiffOn_dtWithin (n := 0) hW).continuousOn).add hW.continuousOn)).pow 2
  exact hWc.integral_sphereAvg_le_of_fiber_le hLc fun u hu φ hφ => by
    have hw_cont : ContinuousOn (fun s => W (unitRadiusEmbed s u φ)) (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed hW.continuousOn).continuousOn_s hu hφ
    have hw'_cont : ContinuousOn (fun s => dtWithin W (unitRadiusEmbed s u φ)) (Set.Icc (-1 : ℝ) 1) :=
      (ContOnCube.embed (contDiffOn_dtWithin (n := 0) hW).continuousOn).continuousOn_s hu hφ
    have h0 : W (unitRadiusEmbed (-1) u φ) = 0 :=
      hIn _ (unitRadiusEmbed_mem_unitSlice (by constructor <;> norm_num) hu φ)
        (unitRadiusEmbed_neg_one_mem_incomingNullCone hu φ)
    have h1d := polar_transport_1d_sq_le hw_cont hw'_cont
      (fun s hs => CW.hasDerivAt_s hs hu φ) h0
    simpa [unitRadiusEmbed, fin4Select] using h1d

/-- Pointwise bound on `sphereProjDerivWithin i F` in terms of `so3DerivWithin` on
`UnitRadiusDoubleConeSlice`. -/
theorem sphereProjDerivWithin_sq_le_sum_so3_sq (i : Fin 3) {F : Spacetime4 → ℝ}
    {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice) :
    sphereProjDerivWithin i F x ^ 2 ≤ 2 * ∑ m : Fin 3, so3DerivWithin m F x ^ 2 := by
  have hsp : x ∈ SpatialNonzero := by
    change 0 < spatialRadiusSq x; linarith [hx.1]
  have hEq := sphereProjDerivWithin_eq_cross_so3DerivWithin i F hsp
  have hx1 : x 1 ^ 2 ≤ 1 := by
    have hsq := hx.1; unfold spatialRadiusSq at hsq; nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
  have hx2 : x 2 ^ 2 ≤ 1 := by
    have hsq := hx.1; unfold spatialRadiusSq at hsq; nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
  have hx3 : x 3 ^ 2 ≤ 1 := by
    have hsq := hx.1; unfold spatialRadiusSq at hsq; nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
  rw [hEq, hx.1, Fin.sum_univ_three]
  fin_cases i
  · dsimp only
    simp only [div_one]
    have h1 : (-x 2 * so3DerivWithin 2 F x + x 3 * so3DerivWithin 1 F x) ^ 2 ≤
        2 * (x 2 ^ 2 * so3DerivWithin 2 F x ^ 2 + x 3 ^ 2 * so3DerivWithin 1 F x ^ 2) := by
      nlinarith [sq_nonneg (x 2 * so3DerivWithin 2 F x + x 3 * so3DerivWithin 1 F x)]
    nlinarith [sq_nonneg (so3DerivWithin 0 F x), sq_nonneg (so3DerivWithin 1 F x),
      sq_nonneg (so3DerivWithin 2 F x)]
  · dsimp only
    simp only [div_one]
    have h1 : (-x 3 * so3DerivWithin 0 F x + x 1 * so3DerivWithin 2 F x) ^ 2 ≤
        2 * (x 3 ^ 2 * so3DerivWithin 0 F x ^ 2 + x 1 ^ 2 * so3DerivWithin 2 F x ^ 2) := by
      nlinarith [sq_nonneg (x 3 * so3DerivWithin 0 F x + x 1 * so3DerivWithin 2 F x)]
    nlinarith [sq_nonneg (so3DerivWithin 0 F x), sq_nonneg (so3DerivWithin 1 F x),
      sq_nonneg (so3DerivWithin 2 F x)]
  · dsimp only
    simp only [div_one]
    have h1 : (-x 1 * so3DerivWithin 1 F x + x 2 * so3DerivWithin 0 F x) ^ 2 ≤
        2 * (x 1 ^ 2 * so3DerivWithin 1 F x ^ 2 + x 2 ^ 2 * so3DerivWithin 0 F x ^ 2) := by
      nlinarith [sq_nonneg (x 1 * so3DerivWithin 1 F x + x 2 * so3DerivWithin 0 F x)]
    nlinarith [sq_nonneg (so3DerivWithin 0 F x), sq_nonneg (so3DerivWithin 1 F x),
      sq_nonneg (so3DerivWithin 2 F x)]

/-- `sphereAvg` of a `Fin 3` sum of continuous functions splits as the sum of `sphereAvg`s. -/
private lemma sphereAvg_fin3_sum {G : Fin 3 → Spacetime4 → ℝ}
    (hG : ∀ m : Fin 3, ContinuousOn (G m) SelfSimilarDoubleCone)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereAvg (fun t u φ => ∑ m : Fin 3, G m (unitRadiusEmbed t u φ)) s =
      ∑ m : Fin 3, sphereAvg (fun t u φ => G m (unitRadiusEmbed t u φ)) s := by
  have hc : ∀ m : Fin 3, ContOnCube (fun t u φ => G m (unitRadiusEmbed t u φ)) :=
    fun m => ContOnCube.embed (hG m)
  have h1 : (fun t u φ => ∑ m : Fin 3, G m (unitRadiusEmbed t u φ)) =
      fun t u φ => (G 0 (unitRadiusEmbed t u φ) + G 1 (unitRadiusEmbed t u φ)) +
        G 2 (unitRadiusEmbed t u φ) := by
    funext t u φ; rw [Fin.sum_univ_three]
  rw [h1, ((hc 0).add (hc 1)).sphereAvg_add (hc 2) hs, (hc 0).sphereAvg_add (hc 1) hs,
    Fin.sum_univ_three]

/-- `W₁` integral of a `Fin 3` sum of squares equals the sum of `w1L2Sq`. -/
private lemma integral_sphereAvg_fin3_sq {G : Fin 3 → Spacetime4 → ℝ}
    (hG : ∀ m : Fin 3, ContinuousOn (G m) SelfSimilarDoubleCone) :
    (∫ s in (-1 : ℝ)..1,
      sphereAvg (fun t u φ => ∑ m : Fin 3, G m (unitRadiusEmbed t u φ) ^ 2) s) =
      ∑ m : Fin 3, w1L2Sq (G m) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hcongr : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
      sphereAvg (fun t u φ => ∑ m : Fin 3, G m (unitRadiusEmbed t u φ) ^ 2) s =
        ∑ m : Fin 3, sphereAvg (fun t u φ => G m (unitRadiusEmbed t u φ) ^ 2) s := by
    intro s hs; rw [Set.uIcc_of_le hle] at hs
    exact sphereAvg_fin3_sum (fun m => (hG m).pow 2) hs
  rw [intervalIntegral.integral_congr hcongr,
    intervalIntegral.integral_finsetSum fun m _ =>
      intervalIntegrable_of_continuousOn_Icc hle ((ContOnCube.embed (hG m)).pow 2).continuousOn_sphereAvg]
  rfl

/-- Integrated Spin-1 Bochner inequality on `W₁`. -/
theorem w1L2Sq_spin1_bochner_sum {b : Fin 3 → Spacetime4 → ℝ}
    (hbC2 : ∀ i : Fin 3, ContDiffOn ℝ 2 (b i) SelfSimilarDoubleCone)
    (hbTan : ∀ x ∈ SelfSimilarDoubleCone,
      x 1 * b 0 x + x 2 * b 1 x + x 3 * b 2 x = 0) :
    (∑ i : Fin 3, w1L2Sq (b i)) ≤
      w1L2Sq (fun x => ∑ k : Fin 3, so3DerivWithin k (b k) x) +
      w1L2Sq (fun x => ∑ i : Fin 3, sphereProjDerivWithin i (b i) x) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hb_c0 : ∀ i, ContinuousOn (b i) SelfSimilarDoubleCone := fun i => (hbC2 i).continuousOn
  have hcurl_c0 : ContinuousOn (fun x => ∑ k : Fin 3, so3DerivWithin k (b k) x)
      SelfSimilarDoubleCone :=
    continuousOn_finsetSum _ fun k _ =>
      (contDiffOn_so3DerivWithin (n := 0) k ((hbC2 k).of_le (by norm_num))).continuousOn
  have hdiv_c0 : ContinuousOn (fun x => ∑ i : Fin 3, sphereProjDerivWithin i (b i) x)
      SelfSimilarDoubleCone :=
    continuousOn_finsetSum _ fun i _ =>
      (contDiffOn_sphereProjDerivWithin (n := 0) i ((hbC2 i).of_le (by norm_num))).continuousOn
  have hAc : ContOnCube (fun t u φ => ∑ i : Fin 3, b i (unitRadiusEmbed t u φ) ^ 2) :=
    ContOnCube.embed (continuousOn_finsetSum _ fun i _ => (hb_c0 i).pow 2)
  have hCc : ContOnCube (fun t u φ =>
      (∑ k : Fin 3, so3DerivWithin k (b k) (unitRadiusEmbed t u φ)) ^ 2) :=
    (ContOnCube.embed hcurl_c0).pow 2
  have hDc : ContOnCube (fun t u φ =>
      (∑ i : Fin 3, sphereProjDerivWithin i (b i) (unitRadiusEmbed t u φ)) ^ 2) :=
    (ContOnCube.embed hdiv_c0).pow 2
  have hRHS_eq : (∫ s in (-1 : ℝ)..1,
      sphereAvg (fun t u φ =>
        (∑ k : Fin 3, so3DerivWithin k (b k) (unitRadiusEmbed t u φ)) ^ 2 +
        (∑ i : Fin 3, sphereProjDerivWithin i (b i) (unitRadiusEmbed t u φ)) ^ 2) s) =
      w1L2Sq (fun x => ∑ k : Fin 3, so3DerivWithin k (b k) x) +
      w1L2Sq (fun x => ∑ i : Fin 3, sphereProjDerivWithin i (b i) x) := by
    have hcongr : ∀ s ∈ Set.uIcc (-1 : ℝ) 1,
        sphereAvg (fun t u φ =>
          (∑ k : Fin 3, so3DerivWithin k (b k) (unitRadiusEmbed t u φ)) ^ 2 +
          (∑ i : Fin 3, sphereProjDerivWithin i (b i) (unitRadiusEmbed t u φ)) ^ 2) s =
        sphereAvg (fun t u φ =>
          (∑ k : Fin 3, so3DerivWithin k (b k) (unitRadiusEmbed t u φ)) ^ 2) s +
        sphereAvg (fun t u φ =>
          (∑ i : Fin 3, sphereProjDerivWithin i (b i) (unitRadiusEmbed t u φ)) ^ 2) s := by
      intro s hs; rw [Set.uIcc_of_le hle] at hs
      exact hCc.sphereAvg_add hDc hs
    rw [intervalIntegral.integral_congr hcongr,
      intervalIntegral.integral_add
        (intervalIntegrable_of_continuousOn_Icc hle hCc.continuousOn_sphereAvg)
        (intervalIntegrable_of_continuousOn_Icc hle hDc.continuousOn_sphereAvg)]
    rfl
  rw [← integral_sphereAvg_fin3_sq hb_c0, ← hRHS_eq]
  exact intervalIntegral.integral_mono_on hle
    (intervalIntegrable_of_continuousOn_Icc hle hAc.continuousOn_sphereAvg)
    (intervalIntegrable_of_continuousOn_Icc hle (hCc.add hDc).continuousOn_sphereAvg)
    fun s hs => sphereAvg_spin1_bochner_le hbC2 hbTan hs

/-- Integrated `(1 - x₀)²`-weighted Spin-2 Bochner inequality on `W₁`. -/
theorem w1L2Sq_spin2_bochner_weighted_sum {G : Fin 3 → Fin 3 → Spacetime4 → ℝ}
    (hGC2 : ∀ i j : Fin 3, ContDiffOn ℝ 2 (G i j) SelfSimilarDoubleCone)
    (hGSymm : ∀ x ∈ SelfSimilarDoubleCone, ∀ i j : Fin 3, G i j x = G j i x)
    (hGTan : ∀ x ∈ SelfSimilarDoubleCone, ∀ j : Fin 3,
      x 1 * G 0 j x + x 2 * G 1 j x + x 3 * G 2 j x = 0)
    (hGTr : ∀ x ∈ SelfSimilarDoubleCone,
      G 0 0 x + G 1 1 x + G 2 2 x = 0) :
    (∑ k : Fin 3, ∑ i : Fin 3, w1L2Sq (fun x => (1 - x 0) * G k i x)) ≤
      2 * ∑ i : Fin 3,
        w1L2Sq (fun x => (1 - x 0) * ∑ k : Fin 3, sphereProjDerivWithin k (G k i) x) := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  have hG_c0 : ∀ k i, ContinuousOn (fun x => (1 - x 0) * G k i x) SelfSimilarDoubleCone :=
    fun k i => (continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul (hGC2 k i).continuousOn
  have hD_raw : ∀ i, ContinuousOn
      (fun x => ∑ k : Fin 3, sphereProjDerivWithin k (G k i) x) SelfSimilarDoubleCone :=
    fun i => continuousOn_finsetSum _ fun k _ =>
      (contDiffOn_sphereProjDerivWithin (n := 0) k ((hGC2 k i).of_le (by norm_num))).continuousOn
  have hD_c0 : ∀ i, ContinuousOn
      (fun x => (1 - x 0) * ∑ k : Fin 3, sphereProjDerivWithin k (G k i) x)
      SelfSimilarDoubleCone :=
    fun i => (continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul (hD_raw i)
  have hwt : ∀ (F : Spacetime4 → ℝ) (s : ℝ),
      sphereAvg (fun t u φ => ((1 - (unitRadiusEmbed t u φ) 0) * F (unitRadiusEmbed t u φ)) ^ 2) s =
        (1 - s) ^ 2 * sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s := by
    intro F s
    have h1 : (fun t u φ => ((1 - (unitRadiusEmbed t u φ) 0) * F (unitRadiusEmbed t u φ)) ^ 2) =
        fun t u φ => (1 - t) ^ 2 * F (unitRadiusEmbed t u φ) ^ 2 := by
      funext t u φ; simp [unitRadiusEmbed]; ring
    rw [h1, sphereAvg_s_mul (fun t => (1 - t) ^ 2)]
  have hLHS_eq :
      (∑ k : Fin 3, ∑ i : Fin 3, w1L2Sq (fun x => (1 - x 0) * G k i x)) =
      ∫ s in (-1 : ℝ)..1,
        (1 - s) ^ 2 * sphereAvg (fun t u φ =>
          ∑ k : Fin 3, ∑ i : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2) s := by
    have hinner : ∀ k : Fin 3,
        (∑ i : Fin 3, w1L2Sq (fun x => (1 - x 0) * G k i x)) =
        ∫ s in (-1 : ℝ)..1, (1 - s) ^ 2 *
          sphereAvg (fun t u φ => ∑ i : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2) s := by
      intro k
      rw [← integral_sphereAvg_fin3_sq (hG_c0 k)]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le hle] at hs
      rw [sphereAvg_fin3_sum (G := fun i x => ((1 - x 0) * G k i x) ^ 2)
            (fun i => (hG_c0 k i).pow 2) hs,
          sphereAvg_fin3_sum (G := fun i x => G k i x ^ 2)
            (fun i => ((hGC2 k i).continuousOn).pow 2) hs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => hwt (G k i) s
    simp_rw [hinner]
    have hint_k : ∀ k : Fin 3,
        IntervalIntegrable (fun s => (1 - s) ^ 2 *
          sphereAvg (fun t u φ => ∑ i : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2) s) volume (-1) 1 :=
      fun k => intervalIntegrable_of_continuousOn_Icc hle
        (((continuousOn_const.sub continuousOn_id).pow 2).mul
          (ContOnCube.embed (continuousOn_finsetSum _ fun i _ =>
            ((hGC2 k i).continuousOn).pow 2)).continuousOn_sphereAvg)
    rw [← intervalIntegral.integral_finsetSum (fun k _ => hint_k k)]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hle] at hs
    rw [sphereAvg_fin3_sum (G := fun k x => ∑ i : Fin 3, G k i x ^ 2)
      (fun k => continuousOn_finsetSum _ fun i _ => ((hGC2 k i).continuousOn).pow 2) hs,
      Finset.mul_sum]
  have hRHS_eq :
      (2 * ∑ i : Fin 3,
        w1L2Sq (fun x => (1 - x 0) * ∑ k : Fin 3, sphereProjDerivWithin k (G k i) x)) =
      ∫ s in (-1 : ℝ)..1,
        (1 - s) ^ 2 * (2 * sphereAvg (fun t u φ =>
          ∑ i : Fin 3, (∑ k : Fin 3, sphereProjDerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) s) := by
    rw [← integral_sphereAvg_fin3_sq hD_c0, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le hle] at hs
    rw [sphereAvg_fin3_sum (G := fun i x => ((1 - x 0) * ∑ k : Fin 3, sphereProjDerivWithin k (G k i) x) ^ 2)
          (fun i => (hD_c0 i).pow 2) hs,
        sphereAvg_fin3_sum (G := fun i x => (∑ k : Fin 3, sphereProjDerivWithin k (G k i) x) ^ 2)
          (fun i => (hD_raw i).pow 2) hs]
    have hsum_eq :
        (∑ i : Fin 3, sphereAvg (fun t u φ =>
          ((1 - (unitRadiusEmbed t u φ) 0) *
            ∑ k : Fin 3, sphereProjDerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) s) =
        (1 - s) ^ 2 * ∑ i : Fin 3, sphereAvg (fun t u φ =>
          (∑ k : Fin 3, sphereProjDerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hwt (fun x => ∑ k : Fin 3, sphereProjDerivWithin k (G k i) x) s
    rw [hsum_eq]; ring
  rw [hLHS_eq, hRHS_eq]
  have hG_sum_c : ContOnCube (fun t u φ =>
      ∑ k : Fin 3, ∑ i : Fin 3, G k i (unitRadiusEmbed t u φ) ^ 2) :=
    ContOnCube.embed (continuousOn_finsetSum _ fun k _ =>
      continuousOn_finsetSum _ fun i _ => ((hGC2 k i).continuousOn).pow 2)
  have hD_sum_c : ContOnCube (fun t u φ =>
      ∑ i : Fin 3, (∑ k : Fin 3, sphereProjDerivWithin k (G k i) (unitRadiusEmbed t u φ)) ^ 2) :=
    ContOnCube.embed (continuousOn_finsetSum _ fun i _ => (hD_raw i).pow 2)
  exact intervalIntegral.integral_mono_on hle
    (intervalIntegrable_of_continuousOn_Icc hle
      (((continuousOn_const.sub continuousOn_id).pow 2).mul hG_sum_c.continuousOn_sphereAvg))
    (intervalIntegrable_of_continuousOn_Icc hle
      (((continuousOn_const.sub continuousOn_id).pow 2).mul
        (continuousOn_const.mul hD_sum_c.continuousOn_sphereAvg)))
    fun s hs => mul_le_mul_of_nonneg_left (sphereAvg_spin2_bochner_le hGC2 hGSymm hGTan hGTr hs)
      (sq_nonneg _)

/-! ## Section 2: `O(B²)` Frame-Projected `DRic(R)` Bounds, Incoming Vanishing & Shift/Curl/Div Cascade -/

/-- Universal `BoundedCkWithinRec 5` bounds for the double-null frame projections of `DRic(R)`
and `dnCombinedShiftRic R`, plus `BoundedCkWithinRec 7` for `dnQvv R`, in terms of `B²`. -/
theorem exists_frame_proj_dric_bounds :
    ∃ (C_E M_pr : ℝ), 1 ≤ C_E ∧ 1 ≤ M_pr ∧
      (∀ i : Fin 3, ∀ α : Fin 4,
        BoundedCkWithinRec 5 (fun x => sphereProjVec i x α) M_pr) ∧
      ∀ (g : Spacetime4 → MetricTensor4) (ε B : ℝ),
        (∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => g y μ ν) SelfSimilarDoubleCone) →
        IsVShiftDoubleNullVacuumMetric g →
        BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) B →
        B ≤ (1 / 16 : ℝ) →
        let R := fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)
        let DR := linearizedRicciWithin SelfSimilarDoubleCone R
        BoundedCkWithinRec 7 (dnQvv R) (C_E * B ^ 2) ∧
        BoundedCkWithinRec 5
          (fun x => bilinearEval (DR x) (incomingNullGen x) (incomingNullGen x))
          (C_E * B ^ 2) ∧
        BoundedCkWithinRec 5
          (fun x => bilinearEval (DR x) (outgoingNullGen x) (outgoingNullGen x))
          (C_E * B ^ 2) ∧
        (∀ i : Fin 3, BoundedCkWithinRec 5
          (fun x => bilinearEval (DR x) (incomingNullGen x) (sphereProjVec i x))
          (C_E * B ^ 2)) ∧
        (∀ i : Fin 3, BoundedCkWithinRec 5
          (fun x => bilinearEval (DR x) (outgoingNullGen x) (sphereProjVec i x))
          (C_E * B ^ 2)) ∧
        (∀ i : Fin 3, BoundedCkWithinRec 5 (dnCombinedShiftRic R i) (C_E * B ^ 2)) := by
  obtain ⟨C_nl, hCnl1, hnl⟩ := exists_dnQvv_and_dric_quadratic_bounds
  have hL_in : ∀ α : Fin 4, ∃ M : ℝ, 1 ≤ M ∧
      BoundedCkWithinRec 5 (fun x => incomingNullGen x α) M :=
    fun α => exists_boundedCkWithinRec_of_contDiffOn 5 (contDiffOn_incomingNullGen 5 α)
  have hL_out : ∀ α : Fin 4, ∃ M : ℝ, 1 ≤ M ∧
      BoundedCkWithinRec 5 (fun x => outgoingNullGen x α) M :=
    fun α => exists_boundedCkWithinRec_of_contDiffOn 5 (contDiffOn_outgoingNullGen 5 α)
  have hP_vec : ∀ i : Fin 3, ∀ α : Fin 4, ∃ M : ℝ, 1 ≤ M ∧
      BoundedCkWithinRec 5 (fun x => sphereProjVec i x α) M :=
    fun i α => exists_boundedCkWithinRec_of_contDiffOn 5 (contDiffOn_sphereProjVec 5 i α)
  choose M_in hMin1 hMin_b using hL_in
  choose M_out hMout1 hMout_b using hL_out
  choose M_p hMp1 hMp_b using hP_vec
  let M_fr : ℝ := max (max (∑ α : Fin 4, M_in α) (∑ α : Fin 4, M_out α))
    (∑ i : Fin 3, ∑ α : Fin 4, M_p i α)
  have hMfr1 : 1 ≤ M_fr := by
    have h0 : 1 ≤ ∑ α : Fin 4, M_in α := by
      have hpos : ∀ α : Fin 4, 0 ≤ M_in α := fun α => by linarith [hMin1 α]
      rw [Fin.sum_univ_four]; linarith [hMin1 0, hpos 1, hpos 2, hpos 3]
    exact le_trans h0 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMin_le : ∀ α : Fin 4, M_in α ≤ M_fr := fun α => by
    have hpos : ∀ β : Fin 4, 0 ≤ M_in β := fun β => by linarith [hMin1 β]
    have h1 : M_in α ≤ ∑ β : Fin 4, M_in β :=
      Finset.single_le_sum (fun β _ => hpos β) (Finset.mem_univ α)
    exact le_trans h1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hMout_le : ∀ α : Fin 4, M_out α ≤ M_fr := fun α => by
    have hpos : ∀ β : Fin 4, 0 ≤ M_out β := fun β => by linarith [hMout1 β]
    have h1 : M_out α ≤ ∑ β : Fin 4, M_out β :=
      Finset.single_le_sum (fun β _ => hpos β) (Finset.mem_univ α)
    exact le_trans h1 (le_trans (le_max_right _ _) (le_max_left _ _))
  have hMp_le : ∀ i : Fin 3, ∀ α : Fin 4, M_p i α ≤ M_fr := fun i α => by
    have hpos : ∀ j : Fin 3, ∀ β : Fin 4, 0 ≤ M_p j β := fun j β => by linarith [hMp1 j β]
    have h1 : M_p i α ≤ ∑ β : Fin 4, M_p i β :=
      Finset.single_le_sum (fun β _ => hpos i β) (Finset.mem_univ α)
    have h2 : ∑ β : Fin 4, M_p i β ≤ ∑ j : Fin 3, ∑ β : Fin 4, M_p j β :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun β _ => hpos j β) (Finset.mem_univ i)
    exact le_trans (le_trans h1 h2) (le_max_right _ _)
  have hIn5 : ∀ α : Fin 4, BoundedCkWithinRec 5 (fun x => incomingNullGen x α) M_fr :=
    fun α => (hMin_b α).mono (hMin_le α)
  have hOut5 : ∀ α : Fin 4, BoundedCkWithinRec 5 (fun x => outgoingNullGen x α) M_fr :=
    fun α => (hMout_b α).mono (hMout_le α)
  have hPr5 : ∀ i : Fin 3, ∀ α : Fin 4, BoundedCkWithinRec 5 (fun x => sphereProjVec i x α) M_fr :=
    fun i α => (hMp_b i α).mono (hMp_le i α)
  let C_bil : ℝ := 16 * ((2 : ℝ) ^ 5 * ((2 : ℝ) ^ 5 * M_fr * C_nl) * M_fr)
  let C_E : ℝ := 2 * (2 * ((2 : ℝ) ^ 5 * 2 * C_bil))
  have hCbil_ge : C_nl ≤ C_bil := by
    dsimp [C_bil]
    have h1 : 1 ≤ M_fr * M_fr := by nlinarith [hMfr1]
    nlinarith [hCnl1]
  have hCE_ge_bil : C_bil ≤ C_E := by
    dsimp [C_E, C_bil]
    have hpos : 0 ≤ M_fr * C_nl * M_fr := by positivity
    nlinarith
  have hCE1 : 1 ≤ C_E := le_trans hCnl1 (le_trans hCbil_ge hCE_ge_bil)
  refine ⟨C_E, M_fr, hCE1, hMfr1, hPr5, ?_⟩
  intro g ε B hgC7 hg hB7 hB_le R DR
  obtain ⟨hQvv7, hDRic5⟩ := hnl g ε B hgC7 hg hB7 hB_le
  have hbil : ∀ (V W : Spacetime4 → Spacetime4),
      (∀ α : Fin 4, BoundedCkWithinRec 5 (fun x => V x α) M_fr) →
      (∀ β : Fin 4, BoundedCkWithinRec 5 (fun x => W x β) M_fr) →
      BoundedCkWithinRec 5 (fun x => bilinearEval (DR x) (V x) (W x)) (C_bil * B ^ 2) := by
    intro V W hV hW
    unfold bilinearEval
    refine (BoundedCkWithinRec.fin4_sum fun α =>
      BoundedCkWithinRec.fin4_sum fun β =>
        ((hV α).mul (hDRic5 α β)).mul (hW β)).mono ?_
    dsimp [C_bil]; ring_nf; exact le_rfl
  have hEin : BoundedCkWithinRec 5
      (fun x => bilinearEval (DR x) (incomingNullGen x) (incomingNullGen x)) (C_bil * B ^ 2) :=
    hbil _ _ hIn5 hIn5
  have hEout : BoundedCkWithinRec 5
      (fun x => bilinearEval (DR x) (outgoingNullGen x) (outgoingNullGen x)) (C_bil * B ^ 2) :=
    hbil _ _ hOut5 hOut5
  have hEinP : ∀ i : Fin 3, BoundedCkWithinRec 5
      (fun x => bilinearEval (DR x) (incomingNullGen x) (sphereProjVec i x)) (C_bil * B ^ 2) :=
    fun i => hbil _ _ hIn5 (hPr5 i)
  have hEoutP : ∀ i : Fin 3, BoundedCkWithinRec 5
      (fun x => bilinearEval (DR x) (outgoingNullGen x) (sphereProjVec i x)) (C_bil * B ^ 2) :=
    fun i => hbil _ _ hOut5 (hPr5 i)
  have h1m : BoundedCkWithinRec 5 (fun x => 1 - x 0) 2 :=
    ((BoundedCkWithinRec.const 5 1).sub (boundedCkWithinRec_coord 5 0)).mono (by norm_num)
  have h1p : BoundedCkWithinRec 5 (fun x => 1 + x 0) 2 :=
    ((BoundedCkWithinRec.const 5 1).add (boundedCkWithinRec_coord 5 0)).mono (by norm_num)
  have hCsh : ∀ i : Fin 3, BoundedCkWithinRec 5 (dnCombinedShiftRic R i) (C_E * B ^ 2) := by
    intro i
    have h1 := ((h1m.mul (hEinP i)).sub (h1p.mul (hEoutP i))).const_mul 2
    refine h1.mono ?_
    dsimp [C_E]; rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring_nf; exact le_rfl
  refine ⟨hQvv7.mono (mul_le_mul_of_nonneg_right (le_trans hCbil_ge hCE_ge_bil) (sq_nonneg B)),
    hEin.mono (mul_le_mul_of_nonneg_right hCE_ge_bil (sq_nonneg B)),
    hEout.mono (mul_le_mul_of_nonneg_right hCE_ge_bil (sq_nonneg B)),
    fun i => (hEinP i).mono (mul_le_mul_of_nonneg_right hCE_ge_bil (sq_nonneg B)),
    fun i => (hEoutP i).mono (mul_le_mul_of_nonneg_right hCE_ge_bil (sq_nonneg B)),
    hCsh⟩

/-- Helper: any `x ∈ UnitRadiusDoubleConeSlice ∩ IncomingNullCone` satisfies `x 0 = -1`. -/
private lemma x0_eq_neg_one_of_unitSlice_incoming {x : Spacetime4}
    (hxU : x ∈ UnitRadiusDoubleConeSlice) (hxI : x ∈ IncomingNullCone) :
    x 0 = -1 := by
  have hr1 : spatialRadius x = 1 := by
    unfold spatialRadius; rw [hxU.1, Real.sqrt_one]
  linarith [hxI.2, hr1]

/-- Incoming-cone vanishing on `UnitRadiusDoubleConeSlice ∩ IncomingNullCone` for `E_{--}`,
`E_{-i}`, `dnCombinedShiftRic R`, `dnPolarWaveOp R`, and their `dtWithin`/`so3DerivWithin`/`sphereLapWithin`
derivatives needed for the `O(B⁴)` persistence cascade. -/
theorem remainder_ricci_incoming_vanishing
    {g : Spacetime4 → MetricTensor4} (ε : ℝ)
    (hgC7 : ∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hg : IsVShiftDoubleNullVacuumMetric g)
    (hIn : HasIncomingFGQuadrupoleData g ε) :
    let R := fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)
    let DR := linearizedRicciWithin SelfSimilarDoubleCone R
    let E_in_in := fun x => bilinearEval (DR x) (incomingNullGen x) (incomingNullGen x)
    let E_in_proj := fun i x => bilinearEval (DR x) (incomingNullGen x) (sphereProjVec i x)
    ∀ x ∈ UnitRadiusDoubleConeSlice, x ∈ IncomingNullCone →
      E_in_in x = 0 ∧
      dtWithin E_in_in x = 0 ∧
      (∀ m : Fin 3, so3DerivWithin m E_in_in x = 0) ∧
      (∀ m : Fin 3, dtWithin (so3DerivWithin m E_in_in) x = 0) ∧
      sphereLapWithin E_in_in x = 0 ∧
      dtWithin (sphereLapWithin E_in_in) x = 0 ∧
      (∀ m : Fin 3, so3DerivWithin m (sphereLapWithin E_in_in) x = 0) ∧
      (∀ m : Fin 3, dtWithin (so3DerivWithin m (sphereLapWithin E_in_in)) x = 0) ∧
      (∀ i : Fin 3, E_in_proj i x = 0) ∧
      (∑ i : Fin 3, so3DerivWithin i (dnCombinedShiftRic R i) x) = 0 ∧
      dtWithin (fun y => ∑ i : Fin 3, so3DerivWithin i (dnCombinedShiftRic R i) y) x = 0 ∧
      dtWithin (fun y => ∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic R i) y) x = 0 ∧
      (∀ m : Fin 3,
        so3DerivWithin m
          (dtWithin (fun y => ∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic R i) y)) x = 0) ∧
      dnPolarWaveOp R x = 0 ∧
      (∀ m : Fin 3, so3DerivWithin m (dnPolarWaveOp R) x = 0) := by
  intro R DR E_in_in E_in_proj x hxU hxI
  have hx0 : x 0 = -1 := x0_eq_neg_one_of_unitSlice_incoming hxU hxI
  have hx_cone : x ∈ SelfSimilarDoubleCone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hxU
  have hR7 : IsVShiftDoubleNullLinearPerturbation 7 R :=
    isVShiftDoubleNullLinearPerturbation_remainder (by norm_num : 1 ≤ 7) ε hgC7 hg
  have hR2 : IsVShiftDoubleNullLinearPerturbation 2 R :=
    ⟨fun μ ν => (hR7.cn μ ν).of_le (by norm_num), hR7.symm, hR7.homog, hR7.null_in, hR7.orth_in⟩
  have hR3 : IsVShiftDoubleNullLinearPerturbation 3 R :=
    ⟨fun μ ν => (hR7.cn μ ν).of_le (by norm_num), hR7.symm, hR7.homog, hR7.null_in, hR7.orth_in⟩
  have h1f := remainder_frame_1jet_eq_zero_on_incomingNullCone ε
    (fun μ ν => (hgC7 μ ν).of_le (by norm_num)) hg hIn
  have h1psi := remainder_psi_1jet_eq_zero_on_incomingNullCone ε
    (fun μ ν => (hgC7 μ ν).of_le (by norm_num)) hg hIn
  have hDR_c5 : ∀ α β : Fin 4, ContDiffOn ℝ 5 (fun y => DR y α β) SelfSimilarDoubleCone :=
    fun α β => contDiffOn_linearizedRicciWithin_entry (n := 5) hR7.cn α β
  have hA_c7 : ContDiffOn ℝ 7 (dnAlpha R) SelfSimilarDoubleCone := contDiffOn_dnAlpha hR7.cn
  have hQ_c7 : ContDiffOn ℝ 7 (dnQvv R) SelfSimilarDoubleCone := contDiffOn_dnQvv hR7.cn
  have hT_c7 : ContDiffOn ℝ 7 (dnTrG R) SelfSimilarDoubleCone := contDiffOn_dnTrG hR7.cn
  have hS_c7 : ∀ i : Fin 3, ContDiffOn ℝ 7 (dnShift R i) SelfSimilarDoubleCone :=
    fun i => contDiffOn_dnShift hR7.cn i
  have hPsiC_c6 : ContDiffOn ℝ 6 (dnPsiCurl R) SelfSimilarDoubleCone :=
    ContDiffOn.sum fun k _ => contDiffOn_so3DerivWithin (n := 6) k (hS_c7 k)
  have hPsiD_c6 : ContDiffOn ℝ 6 (dnPsiDiv R) SelfSimilarDoubleCone :=
    ContDiffOn.sum fun i _ => contDiffOn_sphereProjDerivWithin (n := 6) i (hS_c7 i)
  have hEin_c5 : ContDiffOn ℝ 5 E_in_in SelfSimilarDoubleCone :=
    contDiffOn_bilinearEval hDR_c5 (contDiffOn_incomingNullGen 5) (contDiffOn_incomingNullGen 5)
  have hC_c5 : ∀ i : Fin 3, ContDiffOn ℝ 5 (dnCombinedShiftRic R i) SelfSimilarDoubleCone := by
    intro i; unfold dnCombinedShiftRic
    exact contDiffOn_const.mul
      (((contDiffOn_const.sub (contDiffOn_coord 5 0)).mul
        (contDiffOn_bilinearEval hDR_c5 (contDiffOn_incomingNullGen 5) (contDiffOn_sphereProjVec 5 i))).sub
       ((contDiffOn_const.add (contDiffOn_coord 5 0)).mul
        (contDiffOn_bilinearEval hDR_c5 (contDiffOn_outgoingNullGen 5) (contDiffOn_sphereProjVec 5 i))))
  -- Useful helper: if `F = 0` on `IncomingNullCone`, then any `so3DerivWithin` or `sphereLapWithin`
  -- of `F` also vanishes on `IncomingNullCone`.
  have hso3_inc : ∀ {F : Spacetime4 → ℝ} (m : Fin 3),
      ContDiffOn ℝ 1 F SelfSimilarDoubleCone →
      (∀ y ∈ IncomingNullCone, F y = 0) →
      ∀ y ∈ IncomingNullCone, so3DerivWithin m F y = 0 :=
    fun m hF h0 y hy => so3DerivWithin_eq_zero_on_incomingNullCone m hF h0 hy
  -- Helper: `(1 + y 0) * G y` and its `so3`/`sphereLap` vanish at `x` (where `x 0 = -1`).
  have hEin_rhs_eq : ∀ y ∈ UnitRadiusDoubleConeSlice,
      E_in_in y =
        -(1 / 2 : ℝ) * (1 + y 0) ^ 2 * dt2Within (dnTrG R) y -
          4 * (1 + y 0) * dtWithin (dnAlpha R) y :=
    linearizedRicciWithin_in_in_unit hR2
  have hEin_rhs_c5 : ContDiffOn ℝ 5
      (fun y => -(1 / 2 : ℝ) * (1 + y 0) ^ 2 * dt2Within (dnTrG R) y -
        4 * (1 + y 0) * dtWithin (dnAlpha R) y) SelfSimilarDoubleCone :=
    ((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 5 0)).pow 2)).mul
      (contDiffOn_dt2Within (n := 5) hT_c7)).sub
      ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 5 0))).mul
        (contDiffOn_dtWithin (n := 5) (hA_c7.of_le (by norm_num))))
  have hEin_x : E_in_in x = 0 := by
    rw [hEin_rhs_eq x hxU, hx0]; ring
  -- Derivative of `E_in_in` along `t` on `W₁`
  let F_ein_dt : Spacetime4 → ℝ := fun y =>
    -(1 + y 0) * dt2Within (dnTrG R) y -
    (1 / 2 : ℝ) * (1 + y 0) ^ 2 * dtWithin (dt2Within (dnTrG R)) y -
    4 * dtWithin (dnAlpha R) y -
    4 * (1 + y 0) * dt2Within (dnAlpha R) y
  have hdtEin_eq : ∀ y ∈ UnitRadiusDoubleConeSlice, dtWithin E_in_in y = F_ein_dt y := by
    intro y hy
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
    rw [dtWithin_congr_unitSlice (hEin_c5.of_le (by norm_num)) (hEin_rhs_c5.of_le (by norm_num))
      hEin_rhs_eq y hy]
    change partialDerivWithin SelfSimilarDoubleCone
      (fun z => -(1 / 2 : ℝ) * (1 + z 0) ^ 2 * dt2Within (dnTrG R) z -
        4 * (1 + z 0) * dtWithin (dnAlpha R) z) 0 y = F_ein_dt y
    have hT2_c1 : ContDiffOn ℝ 1 (dt2Within (dnTrG R)) SelfSimilarDoubleCone :=
      contDiffOn_dt2Within (n := 1) (hT_c7.of_le (by norm_num))
    have hA1_c1 : ContDiffOn ℝ 1 (dtWithin (dnAlpha R)) SelfSimilarDoubleCone :=
      contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num))
    have h1p_c1 : ContDiffOn ℝ 1 (fun z => 1 + z 0) SelfSimilarDoubleCone :=
      contDiffOn_const.add (contDiffOn_coord 1 0)
    rw [partialDerivWithin_cone_sub_fn
      ((contDiffOn_const.mul (h1p_c1.pow 2)).mul hT2_c1)
      ((contDiffOn_const.mul h1p_c1).mul hA1_c1) 0 y hy_cone,
      partialDerivWithin_cone_mul_fn (contDiffOn_const.mul (h1p_c1.pow 2)) hT2_c1 0 y hy_cone,
      partialDerivWithin_cone_const_mul_fn (-(1 / 2 : ℝ)) (h1p_c1.pow 2) 0 y hy_cone,
      partialDerivWithin_cone_mul_fn (contDiffOn_const.mul h1p_c1) hA1_c1 0 y hy_cone,
      partialDerivWithin_cone_const_mul_fn (4 : ℝ) h1p_c1 0 y hy_cone]
    have hpd_1p : partialDerivWithin SelfSimilarDoubleCone (fun z => 1 + z 0) 0 y = 1 := by
      rw [partialDerivWithin_cone_add_fn contDiffOn_const (contDiffOn_coord 1 0) 0 y hy_cone,
        partialDerivWithin_const SelfSimilarDoubleCone (1 : ℝ) 0 y, partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone y hy_cone) 0 0]
      simp
    have hpd_1p2 : partialDerivWithin SelfSimilarDoubleCone (fun z => (1 + z 0) ^ 2) 0 y =
        2 * (1 + y 0) := by
      have hsq : (fun z : Spacetime4 => (1 + z 0) ^ 2) = fun z => (1 + z 0) * (1 + z 0) := by
        funext z; ring
      rw [hsq, partialDerivWithin_cone_mul_fn h1p_c1 h1p_c1 0 y hy_cone, hpd_1p]; ring
    rw [hpd_1p, hpd_1p2]
    change _ = -(1 + y 0) * dt2Within (dnTrG R) y -
      (1 / 2 : ℝ) * (1 + y 0) ^ 2 * dtWithin (dt2Within (dnTrG R)) y -
      4 * dtWithin (dnAlpha R) y - 4 * (1 + y 0) * dt2Within (dnAlpha R) y
    unfold dt2Within dtWithin; ring
  have hdtEin_x : dtWithin E_in_in x = 0 := by
    rw [hdtEin_eq x hxU]
    have hdtA0 : dtWithin (dnAlpha R) x = 0 := (h1f x hxI).2.2.2.2.2.1 0
    dsimp [F_ein_dt]; rw [hx0, hdtA0]; ring
  -- Helper for `so3DerivWithin` on `E_in_in` and `F_ein_dt` (any order of `so3DerivWithin` vanishes at `x`):
  have hP1 : ContDiff ℝ 4 (fun s : ℝ => -(1 / 2 : ℝ) * (1 + s) ^ 2) := by fun_prop
  have hP2 : ContDiff ℝ 4 (fun s : ℝ => (4 : ℝ) * (1 + s)) := by fun_prop
  have hP3 : ContDiff ℝ 4 (fun s : ℝ => -(1 + s)) := by fun_prop
  have hP4 : ContDiff ℝ 4 (fun s : ℝ => (1 / 2 : ℝ) * (1 + s) ^ 2) := by fun_prop
  have hP5 : ContDiff ℝ 4 (fun s : ℝ => (4 : ℝ) * (1 + s)) := by fun_prop
  have hso3_Ein_eq : ∀ m : Fin 3, ∀ y ∈ UnitRadiusDoubleConeSlice,
      so3DerivWithin m E_in_in y =
        -(1 / 2 : ℝ) * (1 + y 0) ^ 2 * so3DerivWithin m (dt2Within (dnTrG R)) y -
          4 * (1 + y 0) * so3DerivWithin m (dtWithin (dnAlpha R)) y := by
    intro m y hy
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
    rw [so3DerivWithin_congr_unitSlice m (hEin_c5.of_le (by norm_num))
      (hEin_rhs_c5.of_le (by norm_num)) hEin_rhs_eq y hy,
      so3DerivWithin_sub m
        ((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 1 0)).pow 2)).mul
          (contDiffOn_dt2Within (n := 1) (hT_c7.of_le (by norm_num))))
        ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 1 0))).mul
          (contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num)))) hy_cone]
    have h1 := so3DerivWithin_x0_poly_mul m hP1
      (contDiffOn_dt2Within (n := 1) (hT_c7.of_le (by norm_num))) hy_cone
    have h2 := so3DerivWithin_x0_poly_mul m hP2
      (contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num))) hy_cone
    rw [h1, h2]
  have hso3_Ein_x : ∀ m : Fin 3, so3DerivWithin m E_in_in x = 0 := fun m => by
    rw [hso3_Ein_eq m x hxU, hx0]; ring
  have hFein_dt_c4 : ContDiffOn ℝ 4 F_ein_dt SelfSimilarDoubleCone := by
    dsimp [F_ein_dt]
    exact ((((contDiffOn_const.add (contDiffOn_coord 4 0)).neg.mul
        (contDiffOn_dt2Within (n := 4) (hT_c7.of_le (by norm_num)))).sub
      ((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 4 0)).pow 2)).mul
        (contDiffOn_dtWithin (n := 4) (contDiffOn_dt2Within (n := 5) hT_c7)))).sub
      (contDiffOn_const.mul (contDiffOn_dtWithin (n := 4) (hA_c7.of_le (by norm_num))))).sub
      ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 4 0))).mul
        (contDiffOn_dt2Within (n := 4) (hA_c7.of_le (by norm_num))))
  have hso3_dtEin_eq : ∀ m : Fin 3, ∀ y ∈ UnitRadiusDoubleConeSlice,
      so3DerivWithin m (dtWithin E_in_in) y =
        -(1 + y 0) * so3DerivWithin m (dt2Within (dnTrG R)) y -
        (1 / 2 : ℝ) * (1 + y 0) ^ 2 * so3DerivWithin m (dtWithin (dt2Within (dnTrG R))) y -
        4 * so3DerivWithin m (dtWithin (dnAlpha R)) y -
        4 * (1 + y 0) * so3DerivWithin m (dt2Within (dnAlpha R)) y := by
    intro m y hy
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
    rw [so3DerivWithin_congr_unitSlice m
      (contDiffOn_dtWithin (n := 1) (hEin_c5.of_le (by norm_num)))
      (hFein_dt_c4.of_le (by norm_num)) hdtEin_eq y hy]
    dsimp [F_ein_dt]
    have hT2 := contDiffOn_dt2Within (n := 1) (hT_c7.of_le (by norm_num))
    have hT3 := contDiffOn_dtWithin (n := 1) (contDiffOn_dt2Within (n := 2) (hT_c7.of_le (by norm_num)))
    have hA1 := contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num))
    have hA2 := contDiffOn_dt2Within (n := 1) (hA_c7.of_le (by norm_num))
    have h1p : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone := contDiffOn_const.add (contDiffOn_coord 1 0)
    rw [so3DerivWithin_sub m
          (((h1p.neg.mul hT2).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3)).sub
            (contDiffOn_const.mul hA1))
          ((contDiffOn_const.mul h1p).mul hA2) hy_cone,
        so3DerivWithin_sub m
          ((h1p.neg.mul hT2).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3))
          (contDiffOn_const.mul hA1) hy_cone,
        so3DerivWithin_sub m
          (h1p.neg.mul hT2) ((contDiffOn_const.mul (h1p.pow 2)).mul hT3) hy_cone]
    have h1 := so3DerivWithin_x0_poly_mul m hP3 hT2 hy_cone
    have h2 := so3DerivWithin_x0_poly_mul m hP4 hT3 hy_cone
    have h3 := so3DerivWithin_x0_poly_mul m (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ => (4 : ℝ))) hA1 hy_cone
    have h4 := so3DerivWithin_x0_poly_mul m hP5 hA2 hy_cone
    rw [h1, h2, h3, h4]
  have hdt_so3_Ein_x : ∀ m : Fin 3, dtWithin (so3DerivWithin m E_in_in) x = 0 := by
    intro m
    rw [← so3DerivWithin_comm_dtWithin m (hEin_c5.of_le (by norm_num)) x hx_cone,
      hso3_dtEin_eq m x hxU]
    have h0 : so3DerivWithin m (dtWithin (dnAlpha R)) x = 0 :=
      hso3_inc m (contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num)))
        (fun y hy => (h1f y hy).2.2.2.2.2.1 0) x hxI
    rw [hx0, h0]; ring
  -- `sphereLapWithin E_in_in` and `so3DerivWithin m (sphereLapWithin E_in_in)` + their `dtWithin`:
  have hso3_so3_Ein_eq : ∀ k m : Fin 3, ∀ y ∈ UnitRadiusDoubleConeSlice,
      so3DerivWithin k (so3DerivWithin m E_in_in) y =
        -(1 / 2 : ℝ) * (1 + y 0) ^ 2 *
          so3DerivWithin k (so3DerivWithin m (dt2Within (dnTrG R))) y -
        4 * (1 + y 0) * so3DerivWithin k (so3DerivWithin m (dtWithin (dnAlpha R))) y := by
    intro k m y hy
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
    have hRHS_c1 : ContDiffOn ℝ 1
        (fun z => -(1 / 2 : ℝ) * (1 + z 0) ^ 2 * so3DerivWithin m (dt2Within (dnTrG R)) z -
          4 * (1 + z 0) * so3DerivWithin m (dtWithin (dnAlpha R)) z) SelfSimilarDoubleCone :=
      ((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 1 0)).pow 2)).mul
        (contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dt2Within (n := 2) (hT_c7.of_le (by norm_num))))).sub
        ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 1 0))).mul
          (contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dtWithin (n := 2) (hA_c7.of_le (by norm_num)))))
    rw [so3DerivWithin_congr_unitSlice k
      (contDiffOn_so3DerivWithin (n := 1) m (hEin_c5.of_le (by norm_num)))
      hRHS_c1 (hso3_Ein_eq m) y hy,
      so3DerivWithin_sub k
        ((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 1 0)).pow 2)).mul
          (contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dt2Within (n := 2) (hT_c7.of_le (by norm_num)))))
        ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 1 0))).mul
          (contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dtWithin (n := 2) (hA_c7.of_le (by norm_num)))))
        hy_cone]
    have h1 := so3DerivWithin_x0_poly_mul k hP1
      (contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dt2Within (n := 2) (hT_c7.of_le (by norm_num)))) hy_cone
    have h2 := so3DerivWithin_x0_poly_mul k hP2
      (contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dtWithin (n := 2) (hA_c7.of_le (by norm_num)))) hy_cone
    rw [h1, h2]
  have hLap_Ein_eq : ∀ y ∈ UnitRadiusDoubleConeSlice,
      sphereLapWithin E_in_in y =
        -(1 / 2 : ℝ) * (1 + y 0) ^ 2 * sphereLapWithin (dt2Within (dnTrG R)) y -
          4 * (1 + y 0) * sphereLapWithin (dtWithin (dnAlpha R)) y := by
    intro y hy
    unfold sphereLapWithin
    simp_rw [hso3_so3_Ein_eq _ _ y hy, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hLap_Ein_x : sphereLapWithin E_in_in x = 0 := by
    rw [hLap_Ein_eq x hxU, hx0]; ring
  have hso3_Lap_Ein_eq : ∀ m : Fin 3, ∀ y ∈ UnitRadiusDoubleConeSlice,
      so3DerivWithin m (sphereLapWithin E_in_in) y =
        -(1 / 2 : ℝ) * (1 + y 0) ^ 2 * so3DerivWithin m (sphereLapWithin (dt2Within (dnTrG R))) y -
          4 * (1 + y 0) * so3DerivWithin m (sphereLapWithin (dtWithin (dnAlpha R))) y := by
    intro m y hy
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
    have hRHS_c1 : ContDiffOn ℝ 1
        (fun z => -(1 / 2 : ℝ) * (1 + z 0) ^ 2 * sphereLapWithin (dt2Within (dnTrG R)) z -
          4 * (1 + z 0) * sphereLapWithin (dtWithin (dnAlpha R)) z) SelfSimilarDoubleCone :=
      ((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 1 0)).pow 2)).mul
        (contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dt2Within (n := 3) (hT_c7.of_le (by norm_num))))).sub
        ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 1 0))).mul
          (contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dtWithin (n := 3) (hA_c7.of_le (by norm_num)))))
    rw [so3DerivWithin_congr_unitSlice m
      (contDiffOn_sphereLapWithin (n := 1) (hEin_c5.of_le (by norm_num)))
      hRHS_c1 hLap_Ein_eq y hy,
      so3DerivWithin_sub m
        ((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 1 0)).pow 2)).mul
          (contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dt2Within (n := 3) (hT_c7.of_le (by norm_num)))))
        ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 1 0))).mul
          (contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dtWithin (n := 3) (hA_c7.of_le (by norm_num)))))
        hy_cone]
    have h1 := so3DerivWithin_x0_poly_mul m hP1
      (contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dt2Within (n := 3) (hT_c7.of_le (by norm_num)))) hy_cone
    have h2 := so3DerivWithin_x0_poly_mul m hP2
      (contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dtWithin (n := 3) (hA_c7.of_le (by norm_num)))) hy_cone
    rw [h1, h2]
  have hso3_Lap_Ein_x : ∀ m : Fin 3, so3DerivWithin m (sphereLapWithin E_in_in) x = 0 := fun m => by
    rw [hso3_Lap_Ein_eq m x hxU, hx0]; ring
  have hdt_Lap_Ein_x : dtWithin (sphereLapWithin E_in_in) x = 0 := by
    rw [← sphereLapWithin_comm_dt (hEin_c5.of_le (by norm_num)) x hx_cone]
    have h2 : ∀ k m : Fin 3, ∀ y ∈ UnitRadiusDoubleConeSlice,
        so3DerivWithin k (so3DerivWithin m (dtWithin E_in_in)) y =
          -(1 + y 0) * so3DerivWithin k (so3DerivWithin m (dt2Within (dnTrG R))) y -
          (1 / 2 : ℝ) * (1 + y 0) ^ 2 *
            so3DerivWithin k (so3DerivWithin m (dtWithin (dt2Within (dnTrG R)))) y -
          4 * so3DerivWithin k (so3DerivWithin m (dtWithin (dnAlpha R))) y -
          4 * (1 + y 0) * so3DerivWithin k (so3DerivWithin m (dt2Within (dnAlpha R))) y := by
      intro k m y hy
      have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
      have hT2 := contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dt2Within (n := 2) (hT_c7.of_le (by norm_num)))
      have hT3 := contDiffOn_so3DerivWithin (n := 1) m
        (contDiffOn_dtWithin (n := 2) (contDiffOn_dt2Within (n := 3) (hT_c7.of_le (by norm_num))))
      have hA1 := contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dtWithin (n := 2) (hA_c7.of_le (by norm_num)))
      have hA2 := contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dt2Within (n := 2) (hA_c7.of_le (by norm_num)))
      have h1p : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone := contDiffOn_const.add (contDiffOn_coord 1 0)
      have hRHS_c1 : ContDiffOn ℝ 1
          (fun z => -(1 + z 0) * so3DerivWithin m (dt2Within (dnTrG R)) z -
            (1 / 2 : ℝ) * (1 + z 0) ^ 2 * so3DerivWithin m (dtWithin (dt2Within (dnTrG R))) z -
            4 * so3DerivWithin m (dtWithin (dnAlpha R)) z -
            4 * (1 + z 0) * so3DerivWithin m (dt2Within (dnAlpha R)) z) SelfSimilarDoubleCone :=
        (((h1p.neg.mul hT2).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3)).sub
          (contDiffOn_const.mul hA1)).sub ((contDiffOn_const.mul h1p).mul hA2)
      rw [so3DerivWithin_congr_unitSlice k
        (contDiffOn_so3DerivWithin (n := 1) m (contDiffOn_dtWithin (n := 2) (hEin_c5.of_le (by norm_num))))
        hRHS_c1 (hso3_dtEin_eq m) y hy,
        so3DerivWithin_sub k
          (((h1p.neg.mul hT2).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3)).sub
            (contDiffOn_const.mul hA1))
          ((contDiffOn_const.mul h1p).mul hA2) hy_cone,
        so3DerivWithin_sub k
          ((h1p.neg.mul hT2).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3))
          (contDiffOn_const.mul hA1) hy_cone,
        so3DerivWithin_sub k (h1p.neg.mul hT2) ((contDiffOn_const.mul (h1p.pow 2)).mul hT3) hy_cone]
      have ha := so3DerivWithin_x0_poly_mul k hP3 hT2 hy_cone
      have hb := so3DerivWithin_x0_poly_mul k hP4 hT3 hy_cone
      have hc := so3DerivWithin_x0_poly_mul k (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ => (4 : ℝ))) hA1 hy_cone
      have hd := so3DerivWithin_x0_poly_mul k hP5 hA2 hy_cone
      rw [ha, hb, hc, hd]
    unfold sphereLapWithin
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [h2 k k x hxU, hx0]
    have h0 : so3DerivWithin k (so3DerivWithin k (dtWithin (dnAlpha R))) x = 0 :=
      hso3_inc k (contDiffOn_so3DerivWithin (n := 1) k (contDiffOn_dtWithin (n := 2) (hA_c7.of_le (by norm_num))))
        (fun y hy => hso3_inc k (contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num)))
          (fun z hz => (h1f z hz).2.2.2.2.2.1 0) y hy) x hxI
    rw [h0]; ring
  have hdt_so3_Lap_Ein_x : ∀ m : Fin 3,
      dtWithin (so3DerivWithin m (sphereLapWithin E_in_in)) x = 0 := by
    intro m
    rw [← so3DerivWithin_comm_dtWithin m
          (contDiffOn_sphereLapWithin (n := 2) (hEin_c5.of_le (by norm_num))) x hx_cone,
        ← so3DerivWithin_congr_unitSlice m
          (contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dtWithin (n := 3) (hEin_c5.of_le (by norm_num))))
          (contDiffOn_dtWithin (n := 1) (contDiffOn_sphereLapWithin (n := 2) (hEin_c5.of_le (by norm_num))))
          (fun y hy => sphereLapWithin_comm_dt (hEin_c5.of_le (by norm_num)) y
            (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy)) x hxU]
    have hLap_dt_eq : ∀ y ∈ UnitRadiusDoubleConeSlice,
        sphereLapWithin (dtWithin E_in_in) y =
          -(1 + y 0) * sphereLapWithin (dt2Within (dnTrG R)) y -
          (1 / 2 : ℝ) * (1 + y 0) ^ 2 * sphereLapWithin (dtWithin (dt2Within (dnTrG R))) y -
          4 * sphereLapWithin (dtWithin (dnAlpha R)) y -
          4 * (1 + y 0) * sphereLapWithin (dt2Within (dnAlpha R)) y := by
      intro y hy
      have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
      rw [sphereLapWithin_congr_unitSlice
        (contDiffOn_dtWithin (n := 2) (hEin_c5.of_le (by norm_num)))
        (hFein_dt_c4.of_le (by norm_num)) hdtEin_eq y hy]
      unfold sphereLapWithin
      have hterm : ∀ k : Fin 3,
          so3DerivWithin k (so3DerivWithin k F_ein_dt) y =
            -(1 + y 0) * so3DerivWithin k (so3DerivWithin k (dt2Within (dnTrG R))) y -
            (1 / 2 : ℝ) * (1 + y 0) ^ 2 *
              so3DerivWithin k (so3DerivWithin k (dtWithin (dt2Within (dnTrG R)))) y -
            4 * so3DerivWithin k (so3DerivWithin k (dtWithin (dnAlpha R))) y -
            4 * (1 + y 0) * so3DerivWithin k (so3DerivWithin k (dt2Within (dnAlpha R))) y := by
        intro k
        have hstep1 : ∀ z ∈ UnitRadiusDoubleConeSlice,
            so3DerivWithin k F_ein_dt z =
              -(1 + z 0) * so3DerivWithin k (dt2Within (dnTrG R)) z -
              (1 / 2 : ℝ) * (1 + z 0) ^ 2 * so3DerivWithin k (dtWithin (dt2Within (dnTrG R))) z -
              4 * so3DerivWithin k (dtWithin (dnAlpha R)) z -
              4 * (1 + z 0) * so3DerivWithin k (dt2Within (dnAlpha R)) z := by
          intro z hz
          rw [← so3DerivWithin_congr_unitSlice k
            (contDiffOn_dtWithin (n := 1) (hEin_c5.of_le (by norm_num)))
            (hFein_dt_c4.of_le (by norm_num)) hdtEin_eq z hz]
          exact hso3_dtEin_eq k z hz
        have hT2 := contDiffOn_so3DerivWithin (n := 1) k (contDiffOn_dt2Within (n := 2) (hT_c7.of_le (by norm_num)))
        have hT3 := contDiffOn_so3DerivWithin (n := 1) k
          (contDiffOn_dtWithin (n := 2) (contDiffOn_dt2Within (n := 3) (hT_c7.of_le (by norm_num))))
        have hA1 := contDiffOn_so3DerivWithin (n := 1) k (contDiffOn_dtWithin (n := 2) (hA_c7.of_le (by norm_num)))
        have hA2 := contDiffOn_so3DerivWithin (n := 1) k (contDiffOn_dt2Within (n := 2) (hA_c7.of_le (by norm_num)))
        have h1p : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone := contDiffOn_const.add (contDiffOn_coord 1 0)
        have hRHS_c1 : ContDiffOn ℝ 1
            (fun z => -(1 + z 0) * so3DerivWithin k (dt2Within (dnTrG R)) z -
              (1 / 2 : ℝ) * (1 + z 0) ^ 2 * so3DerivWithin k (dtWithin (dt2Within (dnTrG R))) z -
              4 * so3DerivWithin k (dtWithin (dnAlpha R)) z -
              4 * (1 + z 0) * so3DerivWithin k (dt2Within (dnAlpha R)) z) SelfSimilarDoubleCone :=
          (((h1p.neg.mul hT2).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3)).sub
            (contDiffOn_const.mul hA1)).sub ((contDiffOn_const.mul h1p).mul hA2)
        rw [so3DerivWithin_congr_unitSlice k
          (contDiffOn_so3DerivWithin (n := 1) k (hFein_dt_c4.of_le (by norm_num)))
          hRHS_c1 hstep1 y hy,
          so3DerivWithin_sub k
            (((h1p.neg.mul hT2).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3)).sub
              (contDiffOn_const.mul hA1))
            ((contDiffOn_const.mul h1p).mul hA2) hy_cone,
          so3DerivWithin_sub k
            ((h1p.neg.mul hT2).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3))
            (contDiffOn_const.mul hA1) hy_cone,
          so3DerivWithin_sub k (h1p.neg.mul hT2) ((contDiffOn_const.mul (h1p.pow 2)).mul hT3) hy_cone]
        have ha := so3DerivWithin_x0_poly_mul k hP3 hT2 hy_cone
        have hb := so3DerivWithin_x0_poly_mul k hP4 hT3 hy_cone
        have hc := so3DerivWithin_x0_poly_mul k (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ => (4 : ℝ))) hA1 hy_cone
        have hd := so3DerivWithin_x0_poly_mul k hP5 hA2 hy_cone
        rw [ha, hb, hc, hd]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hT2L := contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dt2Within (n := 3) (hT_c7.of_le (by norm_num)))
    have hT3L := contDiffOn_sphereLapWithin (n := 1)
      (contDiffOn_dtWithin (n := 3) (contDiffOn_dt2Within (n := 4) (hT_c7.of_le (by norm_num))))
    have hA1L := contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dtWithin (n := 3) (hA_c7.of_le (by norm_num)))
    have hA2L := contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dt2Within (n := 3) (hA_c7.of_le (by norm_num)))
    have h1p : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone := contDiffOn_const.add (contDiffOn_coord 1 0)
    have hRHS_c1 : ContDiffOn ℝ 1
        (fun z => -(1 + z 0) * sphereLapWithin (dt2Within (dnTrG R)) z -
          (1 / 2 : ℝ) * (1 + z 0) ^ 2 * sphereLapWithin (dtWithin (dt2Within (dnTrG R))) z -
          4 * sphereLapWithin (dtWithin (dnAlpha R)) z -
          4 * (1 + z 0) * sphereLapWithin (dt2Within (dnAlpha R)) z) SelfSimilarDoubleCone :=
      (((h1p.neg.mul hT2L).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3L)).sub
        (contDiffOn_const.mul hA1L)).sub ((contDiffOn_const.mul h1p).mul hA2L)
    rw [so3DerivWithin_congr_unitSlice m
      (contDiffOn_sphereLapWithin (n := 1) (contDiffOn_dtWithin (n := 3) (hEin_c5.of_le (by norm_num))))
      hRHS_c1 hLap_dt_eq x hxU,
      so3DerivWithin_sub m
        (((h1p.neg.mul hT2L).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3L)).sub
          (contDiffOn_const.mul hA1L))
        ((contDiffOn_const.mul h1p).mul hA2L) hx_cone,
      so3DerivWithin_sub m
        ((h1p.neg.mul hT2L).sub ((contDiffOn_const.mul (h1p.pow 2)).mul hT3L))
        (contDiffOn_const.mul hA1L) hx_cone,
      so3DerivWithin_sub m (h1p.neg.mul hT2L) ((contDiffOn_const.mul (h1p.pow 2)).mul hT3L) hx_cone]
    have ha := so3DerivWithin_x0_poly_mul m hP3 hT2L hx_cone
    have hb := so3DerivWithin_x0_poly_mul m hP4 hT3L hx_cone
    have hc := so3DerivWithin_x0_poly_mul m (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ => (4 : ℝ))) hA1L hx_cone
    have hd := so3DerivWithin_x0_poly_mul m hP5 hA2L hx_cone
    rw [ha, hb, hc, hd, hx0]
    have h0 : so3DerivWithin m (sphereLapWithin (dtWithin (dnAlpha R))) x = 0 := by
      refine hso3_inc m hA1L (fun y hy => ?_) x hxI
      unfold sphereLapWithin
      refine Finset.sum_eq_zero fun k _ => ?_
      exact hso3_inc k (contDiffOn_so3DerivWithin (n := 1) k (contDiffOn_dtWithin (n := 2) (hA_c7.of_le (by norm_num))))
        (fun z hz => hso3_inc k (contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num)))
          (fun w hw => (h1f w hw).2.2.2.2.2.1 0) z hz) y hy
    rw [h0]; ring
  -- `E_in_proj i x = 0`
  have hEinP_x : ∀ i : Fin 3, E_in_proj i x = 0 := by
    intro i
    dsimp [E_in_proj, DR]
    rw [linearizedRicciWithin_in_proj_unit hR2 i x hxU, hx0]
    have hb0 : dnShift R i x = 0 := (h1f x hxI).2.2.2.1 i
    have hPa0 : sphereProjDerivWithin i (dnAlpha R) x = 0 := by
      unfold sphereProjDerivWithin
      refine Finset.sum_eq_zero fun α _ => ?_
      rw [(h1f x hxI).2.2.2.2.2.1 α, mul_zero]
    rw [hb0, hPa0]; ring
  -- `∑ i, so3DerivWithin i (dnCombinedShiftRic R i)` and its `dtWithin`:
  have hCurlC_eq : ∀ y ∈ UnitRadiusDoubleConeSlice,
      (∑ i : Fin 3, so3DerivWithin i (dnCombinedShiftRic R i) y) =
        (1 + y 0) * (1 - y 0 ^ 2) * dt2Within (dnPsiCurl R) y +
          2 * (1 + y 0) * dtWithin (dnPsiCurl R) y -
          2 * dnPsiCurl R y - (1 + y 0) * sphereLapWithin (dnPsiCurl R) y :=
    fun y hy => dnCombinedShiftRic_curl_eq_unit hR3 hy
  have hCurlC_x : (∑ i : Fin 3, so3DerivWithin i (dnCombinedShiftRic R i) x) = 0 := by
    rw [hCurlC_eq x hxU, hx0, (h1psi x hxI).1]; ring
  have hdt_CurlC_x :
      dtWithin (fun y => ∑ i : Fin 3, so3DerivWithin i (dnCombinedShiftRic R i) y) x = 0 := by
    have hL_c1 : ContDiffOn ℝ 1
        (fun y => ∑ i : Fin 3, so3DerivWithin i (dnCombinedShiftRic R i) y) SelfSimilarDoubleCone :=
      ContDiffOn.sum fun i _ => contDiffOn_so3DerivWithin (n := 1) i ((hC_c5 i).of_le (by norm_num))
    have h1p : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone := contDiffOn_const.add (contDiffOn_coord 1 0)
    have h1m2 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0 ^ 2) SelfSimilarDoubleCone := contDiffOn_const.sub ((contDiffOn_coord 1 0).pow 2)
    have hR_c1 : ContDiffOn ℝ 1
        (fun y => (1 + y 0) * (1 - y 0 ^ 2) * dt2Within (dnPsiCurl R) y +
          2 * (1 + y 0) * dtWithin (dnPsiCurl R) y -
          2 * dnPsiCurl R y - (1 + y 0) * sphereLapWithin (dnPsiCurl R) y) SelfSimilarDoubleCone :=
      ((((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) (hPsiC_c6.of_le (by norm_num)))).add
        ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) (hPsiC_c6.of_le (by norm_num))))).sub
        (contDiffOn_const.mul (hPsiC_c6.of_le (by norm_num)))).sub
        (h1p.mul (contDiffOn_sphereLapWithin (n := 1) (hPsiC_c6.of_le (by norm_num))))
    rw [dtWithin_congr_unitSlice hL_c1 hR_c1 hCurlC_eq x hxU]
    change partialDerivWithin SelfSimilarDoubleCone
      (fun y => (1 + y 0) * (1 - y 0 ^ 2) * dt2Within (dnPsiCurl R) y +
        2 * (1 + y 0) * dtWithin (dnPsiCurl R) y -
        2 * dnPsiCurl R y - (1 + y 0) * sphereLapWithin (dnPsiCurl R) y) 0 x = 0
    rw [partialDerivWithin_cone_sub_fn
          ((((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) (hPsiC_c6.of_le (by norm_num)))).add
            ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) (hPsiC_c6.of_le (by norm_num))))).sub
            (contDiffOn_const.mul (hPsiC_c6.of_le (by norm_num))))
          (h1p.mul (contDiffOn_sphereLapWithin (n := 1) (hPsiC_c6.of_le (by norm_num)))) 0 x hx_cone,
        partialDerivWithin_cone_sub_fn
          (((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) (hPsiC_c6.of_le (by norm_num)))).add
            ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) (hPsiC_c6.of_le (by norm_num)))))
          (contDiffOn_const.mul (hPsiC_c6.of_le (by norm_num))) 0 x hx_cone,
        partialDerivWithin_cone_add_fn
          ((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) (hPsiC_c6.of_le (by norm_num))))
          ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) (hPsiC_c6.of_le (by norm_num))))
          0 x hx_cone,
        partialDerivWithin_cone_mul_fn (h1p.mul h1m2)
          (contDiffOn_dt2Within (n := 1) (hPsiC_c6.of_le (by norm_num))) 0 x hx_cone,
        partialDerivWithin_cone_mul_fn h1p h1m2 0 x hx_cone,
        partialDerivWithin_cone_mul_fn (contDiffOn_const.mul h1p)
          (contDiffOn_dtWithin (n := 1) (hPsiC_c6.of_le (by norm_num))) 0 x hx_cone,
        partialDerivWithin_cone_const_mul_fn (2 : ℝ) h1p 0 x hx_cone,
        partialDerivWithin_cone_const_mul_fn (2 : ℝ) (hPsiC_c6.of_le (by norm_num)) 0 x hx_cone,
        partialDerivWithin_cone_mul_fn h1p
          (contDiffOn_sphereLapWithin (n := 1) (hPsiC_c6.of_le (by norm_num))) 0 x hx_cone]
    have hpd1p : partialDerivWithin SelfSimilarDoubleCone (fun z => 1 + z 0) 0 x = 1 := by
      rw [partialDerivWithin_cone_add_fn contDiffOn_const (contDiffOn_coord 1 0) 0 x hx_cone,
        partialDerivWithin_const SelfSimilarDoubleCone (1 : ℝ) 0 x, partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx_cone) 0 0]; simp
    have hdtPsiC0 : dtWithin (dnPsiCurl R) x = 0 := (h1psi x hxI).2.2.1 0
    have hpdPsiC0 : partialDerivWithin SelfSimilarDoubleCone (dnPsiCurl R) 0 x = 0 :=
      (h1psi x hxI).2.2.1 0
    have hLapPsiC0 : sphereLapWithin (dnPsiCurl R) x = 0 := by
      unfold sphereLapWithin
      refine Finset.sum_eq_zero fun k _ => ?_
      exact hso3_inc k (contDiffOn_so3DerivWithin (n := 1) k (hPsiC_c6.of_le (by norm_num)))
        (fun y hy => hso3_inc k (hPsiC_c6.of_le (by norm_num))
          (fun z hz => (h1psi z hz).1) y hy) x hxI
    rw [hpd1p, hdtPsiC0, hpdPsiC0, hLapPsiC0, hx0]; ring
  -- `dtWithin (dnCombinedShiftRic R i)` vanishes to all `so3`/`sphereProj` orders on `W₁ ∩ IncomingNullCone`:
  have hdtC_eq : ∀ i : Fin 3, ∀ y ∈ UnitRadiusDoubleConeSlice,
      dtWithin (dnCombinedShiftRic R i) y =
        ((1 - y 0 ^ 2) - 2 * y 0 * (1 + y 0)) * dt2Within (dnShift R i) y +
        (1 + y 0) * (1 - y 0 ^ 2) * dtWithin (dt2Within (dnShift R i)) y +
        2 * dtWithin (dnShift R i) y +
        2 * (1 + y 0) * dt2Within (dnShift R i) y -
        2 * dtWithin (dnShift R i) y -
        so3DerivWithin i (dnPsiCurl R) y -
        (1 + y 0) * dtWithin (so3DerivWithin i (dnPsiCurl R)) y -
        8 * sphereProjDerivWithin i (dtWithin (dnAlpha R)) y +
        (1 + y 0) * sphereProjDerivWithin i (dtWithin (dnQvv R)) y +
        (1 / 2 : ℝ) * (1 + y 0) ^ 2 * dtWithin (sphereProjDerivWithin i (dtWithin (dnQvv R))) y := by
    intro i y hy
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
    have h1p : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone := contDiffOn_const.add (contDiffOn_coord 1 0)
    have h1m2 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0 ^ 2) SelfSimilarDoubleCone := contDiffOn_const.sub ((contDiffOn_coord 1 0).pow 2)
    have hRHS_c1 : ContDiffOn ℝ 1
        (fun z => (1 + z 0) * (1 - z 0 ^ 2) * dt2Within (dnShift R i) z +
          2 * (1 + z 0) * dtWithin (dnShift R i) z - 2 * dnShift R i z -
          (1 + z 0) * so3DerivWithin i (dnPsiCurl R) z -
          8 * sphereProjDerivWithin i (dnAlpha R) z +
          (1 / 2 : ℝ) * (1 + z 0) ^ 2 * sphereProjDerivWithin i (dtWithin (dnQvv R)) z)
        SelfSimilarDoubleCone :=
      ((((((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num)))).add
        ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) ((hS_c7 i).of_le (by norm_num))))).sub
        (contDiffOn_const.mul ((hS_c7 i).of_le (by norm_num)))).sub
        (h1p.mul (contDiffOn_so3DerivWithin (n := 1) i (hPsiC_c6.of_le (by norm_num))))).sub
        (contDiffOn_const.mul (contDiffOn_sphereProjDerivWithin (n := 1) i (hA_c7.of_le (by norm_num))))).add
        ((contDiffOn_const.mul (h1p.pow 2)).mul
          (contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dtWithin (n := 2) (hQ_c7.of_le (by norm_num)))))
    rw [dtWithin_congr_unitSlice ((hC_c5 i).of_le (by norm_num)) hRHS_c1
      (fun z hz => dnCombinedShiftRic_eq_unit hR2 i hz) y hy]
    change partialDerivWithin SelfSimilarDoubleCone
      (fun z => (1 + z 0) * (1 - z 0 ^ 2) * dt2Within (dnShift R i) z +
        2 * (1 + z 0) * dtWithin (dnShift R i) z - 2 * dnShift R i z -
        (1 + z 0) * so3DerivWithin i (dnPsiCurl R) z -
        8 * sphereProjDerivWithin i (dnAlpha R) z +
        (1 / 2 : ℝ) * (1 + z 0) ^ 2 * sphereProjDerivWithin i (dtWithin (dnQvv R)) z) 0 y = _
    rw [partialDerivWithin_cone_add_fn
          ((((((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num)))).add
            ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) ((hS_c7 i).of_le (by norm_num))))).sub
            (contDiffOn_const.mul ((hS_c7 i).of_le (by norm_num)))).sub
            (h1p.mul (contDiffOn_so3DerivWithin (n := 1) i (hPsiC_c6.of_le (by norm_num))))).sub
            (contDiffOn_const.mul (contDiffOn_sphereProjDerivWithin (n := 1) i (hA_c7.of_le (by norm_num)))))
          ((contDiffOn_const.mul (h1p.pow 2)).mul
            (contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dtWithin (n := 2) (hQ_c7.of_le (by norm_num)))))
          0 y hy_cone,
        partialDerivWithin_cone_sub_fn
          (((((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num)))).add
            ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) ((hS_c7 i).of_le (by norm_num))))).sub
            (contDiffOn_const.mul ((hS_c7 i).of_le (by norm_num)))).sub
            (h1p.mul (contDiffOn_so3DerivWithin (n := 1) i (hPsiC_c6.of_le (by norm_num)))))
          (contDiffOn_const.mul (contDiffOn_sphereProjDerivWithin (n := 1) i (hA_c7.of_le (by norm_num))))
          0 y hy_cone,
        partialDerivWithin_cone_sub_fn
          ((((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num)))).add
            ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) ((hS_c7 i).of_le (by norm_num))))).sub
            (contDiffOn_const.mul ((hS_c7 i).of_le (by norm_num))))
          (h1p.mul (contDiffOn_so3DerivWithin (n := 1) i (hPsiC_c6.of_le (by norm_num))))
          0 y hy_cone,
        partialDerivWithin_cone_sub_fn
          (((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num)))).add
            ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) ((hS_c7 i).of_le (by norm_num)))))
          (contDiffOn_const.mul ((hS_c7 i).of_le (by norm_num))) 0 y hy_cone,
        partialDerivWithin_cone_add_fn
          ((h1p.mul h1m2).mul (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num))))
          ((contDiffOn_const.mul h1p).mul (contDiffOn_dtWithin (n := 1) ((hS_c7 i).of_le (by norm_num))))
          0 y hy_cone,
        partialDerivWithin_cone_mul_fn (h1p.mul h1m2)
          (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num))) 0 y hy_cone,
        partialDerivWithin_cone_mul_fn h1p h1m2 0 y hy_cone,
        partialDerivWithin_cone_mul_fn (contDiffOn_const.mul h1p)
          (contDiffOn_dtWithin (n := 1) ((hS_c7 i).of_le (by norm_num))) 0 y hy_cone,
        partialDerivWithin_cone_const_mul_fn (2 : ℝ) h1p 0 y hy_cone,
        partialDerivWithin_cone_const_mul_fn (2 : ℝ) ((hS_c7 i).of_le (by norm_num)) 0 y hy_cone,
        partialDerivWithin_cone_mul_fn h1p
          (contDiffOn_so3DerivWithin (n := 1) i (hPsiC_c6.of_le (by norm_num))) 0 y hy_cone,
        partialDerivWithin_cone_const_mul_fn (8 : ℝ)
          (contDiffOn_sphereProjDerivWithin (n := 1) i (hA_c7.of_le (by norm_num))) 0 y hy_cone,
        partialDerivWithin_cone_mul_fn (contDiffOn_const.mul (h1p.pow 2))
          (contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dtWithin (n := 2) (hQ_c7.of_le (by norm_num))))
          0 y hy_cone,
        partialDerivWithin_cone_const_mul_fn (1 / 2 : ℝ) (h1p.pow 2) 0 y hy_cone]
    have hpd1p : partialDerivWithin SelfSimilarDoubleCone (fun z => 1 + z 0) 0 y = 1 := by
      rw [partialDerivWithin_cone_add_fn contDiffOn_const (contDiffOn_coord 1 0) 0 y hy_cone,
        partialDerivWithin_const SelfSimilarDoubleCone (1 : ℝ) 0 y, partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone y hy_cone) 0 0]; simp
    have hpd1m2 : partialDerivWithin SelfSimilarDoubleCone (fun z => 1 - z 0 ^ 2) 0 y = -2 * y 0 := by
      have hsq : (fun z : Spacetime4 => 1 - z 0 ^ 2) = fun z => 1 - z 0 * z 0 := by funext z; ring
      rw [hsq, partialDerivWithin_cone_sub_fn contDiffOn_const
            ((contDiffOn_coord 1 0).mul (contDiffOn_coord 1 0)) 0 y hy_cone,
          partialDerivWithin_const SelfSimilarDoubleCone (1 : ℝ) 0 y,
          partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 0) (contDiffOn_coord 1 0) 0 y hy_cone,
          partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone y hy_cone) 0 0]; simp; ring
    have hpd1p2 : partialDerivWithin SelfSimilarDoubleCone (fun z => (1 + z 0) ^ 2) 0 y = 2 * (1 + y 0) := by
      have hsq : (fun z : Spacetime4 => (1 + z 0) ^ 2) = fun z => (1 + z 0) * (1 + z 0) := by funext z; ring
      rw [hsq, partialDerivWithin_cone_mul_fn h1p h1p 0 y hy_cone, hpd1p]; ring
    have hcommA : partialDerivWithin SelfSimilarDoubleCone (sphereProjDerivWithin i (dnAlpha R)) 0 y =
        sphereProjDerivWithin i (dtWithin (dnAlpha R)) y :=
      (sphereProjDerivWithin_comm_dt i (hA_c7.of_le (by norm_num)) y hy_cone).symm
    rw [hpd1p, hpd1m2, hpd1p2, hcommA]
    unfold dt2Within dtWithin; ring
  -- Note: on `W₁ ∩ IncomingNullCone`, `dtWithin (dnCombinedShiftRic R i)` and its `so3` derivatives vanish!
  have hdtC_zero_on_inc : ∀ i : Fin 3, ∀ y ∈ UnitRadiusDoubleConeSlice, y ∈ IncomingNullCone →
      dtWithin (dnCombinedShiftRic R i) y = 0 := by
    intro i y hyU hyI
    have hy0 := x0_eq_neg_one_of_unitSlice_incoming hyU hyI
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hyU
    rw [hdtC_eq i y hyU, hy0]
    have h1 : so3DerivWithin i (dnPsiCurl R) y = 0 :=
      hso3_inc i (hPsiC_c6.of_le (by norm_num)) (fun z hz => (h1psi z hz).1) y hyI
    have h2 : sphereProjDerivWithin i (dtWithin (dnAlpha R)) y = 0 := by
      rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i _ hy_cone.1]
      have ha : ∀ k : Fin 3, so3DerivWithin k (dtWithin (dnAlpha R)) y = 0 :=
        fun k => hso3_inc k (contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num)))
          (fun z hz => (h1f z hz).2.2.2.2.2.1 0) y hyI
      fin_cases i <;> simp [ha]
    rw [h1, h2]; ring
  -- Wait: for `so3DerivWithin k (dtWithin (dnCombinedShiftRic R i)) y = 0` on `W₁ ∩ IncomingNullCone`,
  -- notice `so3DerivWithin` only differentiates in the angular directions on `W₁ ∩ IncomingNullCone`!
  -- Using `hdtC_eq` directly, every term in `hdtC_eq` is either `(1 + y 0) * (...)` or `-so3DerivWithin i (dnPsiCurl R)`
  -- or `-8 * sphereProjDerivWithin i (dtWithin (dnAlpha R))` — all of which vanish on ALL of `IncomingNullCone`!
  have hdtC_so3_zero : ∀ k i : Fin 3, ∀ y ∈ UnitRadiusDoubleConeSlice, y ∈ IncomingNullCone →
      so3DerivWithin k (dtWithin (dnCombinedShiftRic R i)) y = 0 := by
    intro k i y hyU hyI
    have hy0 := x0_eq_neg_one_of_unitSlice_incoming hyU hyI
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hyU
    let F_rem : Spacetime4 → ℝ := fun z =>
      (1 + z 0) * (((1 - z 0) - 2 * z 0) * dt2Within (dnShift R i) z +
        (1 - z 0 ^ 2) * dtWithin (dt2Within (dnShift R i)) z +
        2 * dt2Within (dnShift R i) z -
        dtWithin (so3DerivWithin i (dnPsiCurl R)) z +
        sphereProjDerivWithin i (dtWithin (dnQvv R)) z +
        (1 / 2 : ℝ) * (1 + z 0) * dtWithin (sphereProjDerivWithin i (dtWithin (dnQvv R))) z) -
      so3DerivWithin i (dnPsiCurl R) z -
      8 * sphereProjDerivWithin i (dtWithin (dnAlpha R)) z
    have hEqF : ∀ z ∈ UnitRadiusDoubleConeSlice, dtWithin (dnCombinedShiftRic R i) z = F_rem z := by
      intro z hz; rw [hdtC_eq i z hz]; dsimp [F_rem]; ring
    have hF_c1 : ContDiffOn ℝ 1 F_rem SelfSimilarDoubleCone := by
      dsimp [F_rem]
      have h1p : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone := contDiffOn_const.add (contDiffOn_coord 1 0)
      have h1m : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0) SelfSimilarDoubleCone := contDiffOn_const.sub (contDiffOn_coord 1 0)
      have h1m2 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0 ^ 2) SelfSimilarDoubleCone := contDiffOn_const.sub ((contDiffOn_coord 1 0).pow 2)
      exact ((h1p.mul (((((h1m.sub (contDiffOn_const.mul (contDiffOn_coord 1 0))).mul
          (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num)))).add
          (h1m2.mul (contDiffOn_dtWithin (n := 1) (contDiffOn_dt2Within (n := 2) ((hS_c7 i).of_le (by norm_num)))))).add
          (contDiffOn_const.mul (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num))))).sub
          (contDiffOn_dtWithin (n := 1) (contDiffOn_so3DerivWithin (n := 2) i (hPsiC_c6.of_le (by norm_num)))) |>.add
          (contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dtWithin (n := 2) (hQ_c7.of_le (by norm_num)))) |>.add
          ((contDiffOn_const.mul h1p).mul
            (contDiffOn_dtWithin (n := 1) (contDiffOn_sphereProjDerivWithin (n := 2) i
              (contDiffOn_dtWithin (n := 3) (hQ_c7.of_le (by norm_num)))))))).sub
        (contDiffOn_so3DerivWithin (n := 1) i (hPsiC_c6.of_le (by norm_num)))).sub
        (contDiffOn_const.mul (contDiffOn_sphereProjDerivWithin (n := 1) i
          (contDiffOn_dtWithin (n := 2) (hA_c7.of_le (by norm_num)))))
    rw [so3DerivWithin_congr_unitSlice k
      (contDiffOn_dtWithin (n := 1) ((hC_c5 i).of_le (by norm_num))) hF_c1 hEqF y hyU]
    -- Split `F_rem = (1 + z 0) * G - so3 i Ψ_curl - 8 * P_i (dt α)`:
    have hP1p : ContDiff ℝ 4 (fun s : ℝ => 1 + s) := by fun_prop
    dsimp [F_rem]
    have h1p : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone := contDiffOn_const.add (contDiffOn_coord 1 0)
    have h1m : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0) SelfSimilarDoubleCone := contDiffOn_const.sub (contDiffOn_coord 1 0)
    have h1m2 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0 ^ 2) SelfSimilarDoubleCone := contDiffOn_const.sub ((contDiffOn_coord 1 0).pow 2)
    have hG_c1 : ContDiffOn ℝ 1 (fun z =>
        ((1 - z 0) - 2 * z 0) * dt2Within (dnShift R i) z +
        (1 - z 0 ^ 2) * dtWithin (dt2Within (dnShift R i)) z +
        2 * dt2Within (dnShift R i) z -
        dtWithin (so3DerivWithin i (dnPsiCurl R)) z +
        sphereProjDerivWithin i (dtWithin (dnQvv R)) z +
        (1 / 2 : ℝ) * (1 + z 0) * dtWithin (sphereProjDerivWithin i (dtWithin (dnQvv R))) z)
        SelfSimilarDoubleCone :=
      (((((h1m.sub (contDiffOn_const.mul (contDiffOn_coord 1 0))).mul
        (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num)))).add
        (h1m2.mul (contDiffOn_dtWithin (n := 1) (contDiffOn_dt2Within (n := 2) ((hS_c7 i).of_le (by norm_num)))))).add
        (contDiffOn_const.mul (contDiffOn_dt2Within (n := 1) ((hS_c7 i).of_le (by norm_num))))).sub
        (contDiffOn_dtWithin (n := 1) (contDiffOn_so3DerivWithin (n := 2) i (hPsiC_c6.of_le (by norm_num))))).add
        (contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dtWithin (n := 2) (hQ_c7.of_le (by norm_num)))) |>.add
        ((contDiffOn_const.mul h1p).mul
          (contDiffOn_dtWithin (n := 1) (contDiffOn_sphereProjDerivWithin (n := 2) i
            (contDiffOn_dtWithin (n := 3) (hQ_c7.of_le (by norm_num))))))
    have hT2 := contDiffOn_so3DerivWithin (n := 1) i (hPsiC_c6.of_le (by norm_num))
    have hT3 := contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dtWithin (n := 2) (hA_c7.of_le (by norm_num)))
    rw [so3DerivWithin_sub k ((h1p.mul hG_c1).sub hT2) (contDiffOn_const.mul hT3) hy_cone,
      so3DerivWithin_sub k (h1p.mul hG_c1) hT2 hy_cone,
      so3DerivWithin_x0_poly_mul k hP1p hG_c1 hy_cone,
      so3DerivWithin_x0_poly_mul k (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ => (8 : ℝ))) hT3 hy_cone]
    have hz2 : so3DerivWithin k (so3DerivWithin i (dnPsiCurl R)) y = 0 :=
      hso3_inc k hT2 (fun z hz => hso3_inc i (hPsiC_c6.of_le (by norm_num))
        (fun w hw => (h1psi w hw).1) z hz) y hyI
    have hz3 : so3DerivWithin k (sphereProjDerivWithin i (dtWithin (dnAlpha R))) y = 0 :=
      hso3_inc k hT3 (fun z hz => by
        rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i _ hz.1]
        have ha : ∀ j : Fin 3, so3DerivWithin j (dtWithin (dnAlpha R)) z = 0 :=
          fun j => hso3_inc j (contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num)))
            (fun w hw => (h1f w hw).2.2.2.2.2.1 0) z hz
        fin_cases i <;> simp [ha]) y hyI
    rw [hy0, hz2, hz3]; ring
  have hdtC_so3_so3_zero : ∀ m k i : Fin 3,
      so3DerivWithin m (so3DerivWithin k (dtWithin (dnCombinedShiftRic R i))) x = 0 := by
    intro m k i
    let F_rem : Spacetime4 → ℝ := fun z =>
      (1 + z 0) * (((1 - z 0) - 2 * z 0) * dt2Within (dnShift R i) z +
        (1 - z 0 ^ 2) * dtWithin (dt2Within (dnShift R i)) z +
        2 * dt2Within (dnShift R i) z -
        dtWithin (so3DerivWithin i (dnPsiCurl R)) z +
        sphereProjDerivWithin i (dtWithin (dnQvv R)) z +
        (1 / 2 : ℝ) * (1 + z 0) * dtWithin (sphereProjDerivWithin i (dtWithin (dnQvv R))) z) -
      so3DerivWithin i (dnPsiCurl R) z -
      8 * sphereProjDerivWithin i (dtWithin (dnAlpha R)) z
    have hEqF : ∀ z ∈ UnitRadiusDoubleConeSlice, dtWithin (dnCombinedShiftRic R i) z = F_rem z := by
      intro z hz; rw [hdtC_eq i z hz]; dsimp [F_rem]; ring
    have h1p : ContDiffOn ℝ 2 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone := contDiffOn_const.add (contDiffOn_coord 2 0)
    have h1m : ContDiffOn ℝ 2 (fun z : Spacetime4 => 1 - z 0) SelfSimilarDoubleCone := contDiffOn_const.sub (contDiffOn_coord 2 0)
    have h1m2 : ContDiffOn ℝ 2 (fun z : Spacetime4 => 1 - z 0 ^ 2) SelfSimilarDoubleCone := contDiffOn_const.sub ((contDiffOn_coord 2 0).pow 2)
    have hG_c2 : ContDiffOn ℝ 2 (fun z =>
        ((1 - z 0) - 2 * z 0) * dt2Within (dnShift R i) z +
        (1 - z 0 ^ 2) * dtWithin (dt2Within (dnShift R i)) z +
        2 * dt2Within (dnShift R i) z -
        dtWithin (so3DerivWithin i (dnPsiCurl R)) z +
        sphereProjDerivWithin i (dtWithin (dnQvv R)) z +
        (1 / 2 : ℝ) * (1 + z 0) * dtWithin (sphereProjDerivWithin i (dtWithin (dnQvv R))) z)
        SelfSimilarDoubleCone :=
      (((((h1m.sub (contDiffOn_const.mul (contDiffOn_coord 2 0))).mul
        (contDiffOn_dt2Within (n := 2) ((hS_c7 i).of_le (by norm_num)))).add
        (h1m2.mul (contDiffOn_dtWithin (n := 2) (contDiffOn_dt2Within (n := 3) ((hS_c7 i).of_le (by norm_num)))))).add
        (contDiffOn_const.mul (contDiffOn_dt2Within (n := 2) ((hS_c7 i).of_le (by norm_num))))).sub
        (contDiffOn_dtWithin (n := 2) (contDiffOn_so3DerivWithin (n := 3) i (hPsiC_c6.of_le (by norm_num))))).add
        (contDiffOn_sphereProjDerivWithin (n := 2) i (contDiffOn_dtWithin (n := 3) (hQ_c7.of_le (by norm_num)))) |>.add
        ((contDiffOn_const.mul h1p).mul
          (contDiffOn_dtWithin (n := 2) (contDiffOn_sphereProjDerivWithin (n := 3) i
            (contDiffOn_dtWithin (n := 4) (hQ_c7.of_le (by norm_num))))))
    have hT2 := contDiffOn_so3DerivWithin (n := 2) i (hPsiC_c6.of_le (by norm_num))
    have hT3 := contDiffOn_sphereProjDerivWithin (n := 2) i (contDiffOn_dtWithin (n := 3) (hA_c7.of_le (by norm_num)))
    have hF_c2 : ContDiffOn ℝ 2 F_rem SelfSimilarDoubleCone :=
      ((h1p.mul hG_c2).sub hT2).sub (contDiffOn_const.mul hT3)
    have hP1p : ContDiff ℝ 4 (fun s : ℝ => 1 + s) := by fun_prop
    have hstep1 : ∀ z ∈ UnitRadiusDoubleConeSlice,
        so3DerivWithin k (dtWithin (dnCombinedShiftRic R i)) z =
          (1 + z 0) * so3DerivWithin k (fun w =>
            ((1 - w 0) - 2 * w 0) * dt2Within (dnShift R i) w +
            (1 - w 0 ^ 2) * dtWithin (dt2Within (dnShift R i)) w +
            2 * dt2Within (dnShift R i) w -
            dtWithin (so3DerivWithin i (dnPsiCurl R)) w +
            sphereProjDerivWithin i (dtWithin (dnQvv R)) w +
            (1 / 2 : ℝ) * (1 + w 0) * dtWithin (sphereProjDerivWithin i (dtWithin (dnQvv R))) w) z -
          so3DerivWithin k (so3DerivWithin i (dnPsiCurl R)) z -
          8 * so3DerivWithin k (sphereProjDerivWithin i (dtWithin (dnAlpha R))) z := by
      intro z hz
      have hz_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hz
      rw [so3DerivWithin_congr_unitSlice k
        (contDiffOn_dtWithin (n := 1) ((hC_c5 i).of_le (by norm_num)))
        (hF_c2.of_le (by norm_num)) hEqF z hz]
      dsimp [F_rem]
      rw [so3DerivWithin_sub k (((h1p.of_le (by norm_num)).mul (hG_c2.of_le (by norm_num))).sub
            (hT2.of_le (by norm_num))) (contDiffOn_const.mul (hT3.of_le (by norm_num))) hz_cone,
        so3DerivWithin_sub k ((h1p.of_le (by norm_num)).mul (hG_c2.of_le (by norm_num)))
          (hT2.of_le (by norm_num)) hz_cone,
        so3DerivWithin_x0_poly_mul k hP1p (hG_c2.of_le (by norm_num)) hz_cone,
        so3DerivWithin_x0_poly_mul k (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ => (8 : ℝ)))
          (hT3.of_le (by norm_num)) hz_cone]
    have hGk := contDiffOn_so3DerivWithin (n := 1) k hG_c2
    have hT2k := contDiffOn_so3DerivWithin (n := 1) k hT2
    have hT3k := contDiffOn_so3DerivWithin (n := 1) k hT3
    have hRHS_c1 : ContDiffOn ℝ 1 (fun z =>
        (1 + z 0) * so3DerivWithin k (fun w =>
          ((1 - w 0) - 2 * w 0) * dt2Within (dnShift R i) w +
          (1 - w 0 ^ 2) * dtWithin (dt2Within (dnShift R i)) w +
          2 * dt2Within (dnShift R i) w -
          dtWithin (so3DerivWithin i (dnPsiCurl R)) w +
          sphereProjDerivWithin i (dtWithin (dnQvv R)) w +
          (1 / 2 : ℝ) * (1 + w 0) * dtWithin (sphereProjDerivWithin i (dtWithin (dnQvv R))) w) z -
        so3DerivWithin k (so3DerivWithin i (dnPsiCurl R)) z -
        8 * so3DerivWithin k (sphereProjDerivWithin i (dtWithin (dnAlpha R))) z) SelfSimilarDoubleCone :=
      (((h1p.of_le (by norm_num)).mul hGk).sub hT2k).sub (contDiffOn_const.mul hT3k)
    rw [so3DerivWithin_congr_unitSlice m
      (contDiffOn_so3DerivWithin (n := 1) k (contDiffOn_dtWithin (n := 2) ((hC_c5 i).of_le (by norm_num))))
      hRHS_c1 hstep1 x hxU,
      so3DerivWithin_sub m (((h1p.of_le (by norm_num)).mul hGk).sub hT2k) (contDiffOn_const.mul hT3k) hx_cone,
      so3DerivWithin_sub m ((h1p.of_le (by norm_num)).mul hGk) hT2k hx_cone,
      so3DerivWithin_x0_poly_mul m hP1p hGk hx_cone,
      so3DerivWithin_x0_poly_mul m (contDiff_const : ContDiff ℝ 4 (fun _ : ℝ => (8 : ℝ))) hT3k hx_cone]
    have hz2 : so3DerivWithin m (so3DerivWithin k (so3DerivWithin i (dnPsiCurl R))) x = 0 :=
      hso3_inc m hT2k (fun y hy => hso3_inc k (hT2.of_le (by norm_num))
        (fun z hz => hso3_inc i (hPsiC_c6.of_le (by norm_num))
          (fun w hw => (h1psi w hw).1) z hz) y hy) x hxI
    have hz3 : so3DerivWithin m (so3DerivWithin k (sphereProjDerivWithin i (dtWithin (dnAlpha R)))) x = 0 :=
      hso3_inc m hT3k (fun y hy => hso3_inc k (hT3.of_le (by norm_num))
        (fun z hz => by
          rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i _ hz.1]
          have ha : ∀ j : Fin 3, so3DerivWithin j (dtWithin (dnAlpha R)) z = 0 :=
            fun j => hso3_inc j (contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num)))
              (fun w hw => (h1f w hw).2.2.2.2.2.1 0) z hz
          fin_cases i <;> simp [ha]) y hy) x hxI
    rw [hx0, hz2, hz3]; ring
  -- Now `dtWithin (∑ i, sphereProjDerivWithin i (dnCombinedShiftRic R i)) x = 0` and its `so3DerivWithin m`:
  have hdt_divC_eq : ∀ y ∈ UnitRadiusDoubleConeSlice,
      dtWithin (fun z => ∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic R i) z) y =
        ∑ i : Fin 3, sphereProjDerivWithin i (dtWithin (dnCombinedShiftRic R i)) y := by
    intro y hy
    have hy_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hy
    unfold dtWithin
    rw [partialDerivWithin_cone_fin3_sum_fn
      (fun i => contDiffOn_sphereProjDerivWithin (n := 1) i ((hC_c5 i).of_le (by norm_num))) 0 y hy_cone]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (sphereProjDerivWithin_comm_dt i ((hC_c5 i).of_le (by norm_num)) y hy_cone).symm
  have hdt_divC_x :
      dtWithin (fun y => ∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic R i) y) x = 0 := by
    rw [hdt_divC_eq x hxU]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sphereProjDerivWithin_eq_cross_so3DerivWithin i _ hx_cone.1]
    fin_cases i <;> simp [hdtC_so3_zero _ _ x hxU hxI]
  have hso3_dt_divC_x : ∀ m : Fin 3,
      so3DerivWithin m
        (dtWithin (fun y => ∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic R i) y)) x = 0 := by
    intro m
    rw [so3DerivWithin_congr_unitSlice m
      (contDiffOn_dtWithin (n := 1) (ContDiffOn.sum fun i _ =>
        contDiffOn_sphereProjDerivWithin (n := 2) i ((hC_c5 i).of_le (by norm_num))))
      (ContDiffOn.sum fun i _ =>
        contDiffOn_sphereProjDerivWithin (n := 1) i (contDiffOn_dtWithin (n := 2) ((hC_c5 i).of_le (by norm_num))))
      hdt_divC_eq x hxU,
      so3DerivWithin_fin3_sum m
        (fun i => contDiffOn_sphereProjDerivWithin (n := 1) i
          (contDiffOn_dtWithin (n := 2) ((hC_c5 i).of_le (by norm_num)))) hx_cone]
    refine Finset.sum_eq_zero fun i _ => ?_
    -- Express `sphereProjDerivWithin i F` on `W₁` as cross product of `x` and `so3DerivWithin · F`:
    have hP_c1 := contDiffOn_sphereProjDerivWithin (n := 1) i
      (contDiffOn_dtWithin (n := 2) ((hC_c5 i).of_le (by norm_num)))
    have hO_c1 : ∀ k : Fin 3, ContDiffOn ℝ 1
        (so3DerivWithin k (dtWithin (dnCombinedShiftRic R i))) SelfSimilarDoubleCone :=
      fun k => contDiffOn_so3DerivWithin (n := 1) k (contDiffOn_dtWithin (n := 2) ((hC_c5 i).of_le (by norm_num)))
    fin_cases i
    · have heq : ∀ z ∈ UnitRadiusDoubleConeSlice,
          sphereProjDerivWithin 0 (dtWithin (dnCombinedShiftRic R 0)) z =
            (-z 2) * so3DerivWithin 2 (dtWithin (dnCombinedShiftRic R 0)) z +
            z 3 * so3DerivWithin 1 (dtWithin (dnCombinedShiftRic R 0)) z := by
        intro z hz; rw [sphereProjDerivWithin_eq_cross_so3DerivWithin 0 _
          (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hz).1, hz.1]; simp
      rw [so3DerivWithin_congr_unitSlice m hP_c1
        (((contDiffOn_coord 1 2).neg.mul (hO_c1 2)).add ((contDiffOn_coord 1 3).mul (hO_c1 1))) heq x hxU,
        so3DerivWithin_add m ((contDiffOn_coord 1 2).neg.mul (hO_c1 2))
          ((contDiffOn_coord 1 3).mul (hO_c1 1)) hx_cone,
        so3DerivWithin_mul m (contDiffOn_coord 1 2).neg (hO_c1 2) hx_cone,
        so3DerivWithin_mul m (contDiffOn_coord 1 3) (hO_c1 1) hx_cone,
        fin3_mk_zero, hdtC_so3_zero 2 0 x hxU hxI, hdtC_so3_zero 1 0 x hxU hxI,
        hdtC_so3_so3_zero m 2 0, hdtC_so3_so3_zero m 1 0]; ring
    · have heq : ∀ z ∈ UnitRadiusDoubleConeSlice,
          sphereProjDerivWithin 1 (dtWithin (dnCombinedShiftRic R 1)) z =
            (-z 3) * so3DerivWithin 0 (dtWithin (dnCombinedShiftRic R 1)) z +
            z 1 * so3DerivWithin 2 (dtWithin (dnCombinedShiftRic R 1)) z := by
        intro z hz; rw [sphereProjDerivWithin_eq_cross_so3DerivWithin 1 _
          (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hz).1, hz.1]; simp
      rw [so3DerivWithin_congr_unitSlice m hP_c1
        (((contDiffOn_coord 1 3).neg.mul (hO_c1 0)).add ((contDiffOn_coord 1 1).mul (hO_c1 2))) heq x hxU,
        so3DerivWithin_add m ((contDiffOn_coord 1 3).neg.mul (hO_c1 0))
          ((contDiffOn_coord 1 1).mul (hO_c1 2)) hx_cone,
        so3DerivWithin_mul m (contDiffOn_coord 1 3).neg (hO_c1 0) hx_cone,
        so3DerivWithin_mul m (contDiffOn_coord 1 1) (hO_c1 2) hx_cone,
        fin3_mk_one, hdtC_so3_zero 0 1 x hxU hxI, hdtC_so3_zero 2 1 x hxU hxI,
        hdtC_so3_so3_zero m 0 1, hdtC_so3_so3_zero m 2 1]; ring
    · have heq : ∀ z ∈ UnitRadiusDoubleConeSlice,
          sphereProjDerivWithin 2 (dtWithin (dnCombinedShiftRic R 2)) z =
            (-z 1) * so3DerivWithin 1 (dtWithin (dnCombinedShiftRic R 2)) z +
            z 2 * so3DerivWithin 0 (dtWithin (dnCombinedShiftRic R 2)) z := by
        intro z hz; rw [sphereProjDerivWithin_eq_cross_so3DerivWithin 2 _
          (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hz).1, hz.1]; simp
      rw [so3DerivWithin_congr_unitSlice m hP_c1
        (((contDiffOn_coord 1 1).neg.mul (hO_c1 1)).add ((contDiffOn_coord 1 2).mul (hO_c1 0))) heq x hxU,
        so3DerivWithin_add m ((contDiffOn_coord 1 1).neg.mul (hO_c1 1))
          ((contDiffOn_coord 1 2).mul (hO_c1 0)) hx_cone,
        so3DerivWithin_mul m (contDiffOn_coord 1 1).neg (hO_c1 1) hx_cone,
        so3DerivWithin_mul m (contDiffOn_coord 1 2) (hO_c1 0) hx_cone,
        fin3_mk_two, hdtC_so3_zero 1 2 x hxU hxI, hdtC_so3_zero 0 2 x hxU hxI,
        hdtC_so3_so3_zero m 1 2, hdtC_so3_so3_zero m 0 2]; ring
  -- `dnPolarWaveOp R x = 0` and `so3DerivWithin m (dnPolarWaveOp R) x = 0`:
  have hPolar_x : dnPolarWaveOp R x = 0 := by
    unfold dnPolarWaveOp
    have hdt0 : dtWithin (dnPsiDiv R) x = 0 := (h1psi x hxI).2.2.2 0
    have hLap0 : sphereLapWithin (dnPsiDiv R) x = 0 := by
      unfold sphereLapWithin
      refine Finset.sum_eq_zero fun k _ => ?_
      exact hso3_inc k (contDiffOn_so3DerivWithin (n := 1) k (hPsiD_c6.of_le (by norm_num)))
        (fun y hy => hso3_inc k (hPsiD_c6.of_le (by norm_num))
          (fun z hz => (h1psi z hz).2.1) y hy) x hxI
    rw [hx0, hdt0, hLap0]; ring
  have hso3_Polar_x : ∀ m : Fin 3, so3DerivWithin m (dnPolarWaveOp R) x = 0 := by
    intro m
    unfold dnPolarWaveOp
    have h1m2 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0 ^ 2) SelfSimilarDoubleCone := contDiffOn_const.sub ((contDiffOn_coord 1 0).pow 2)
    have h1m : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0) SelfSimilarDoubleCone := contDiffOn_const.sub (contDiffOn_coord 1 0)
    rw [so3DerivWithin_sub m
          ((h1m2.mul (contDiffOn_dt2Within (n := 1) (hPsiD_c6.of_le (by norm_num)))).add
            ((contDiffOn_const.mul h1m).mul (contDiffOn_dtWithin (n := 1) (hPsiD_c6.of_le (by norm_num)))))
          (contDiffOn_sphereLapWithin (n := 1) (hPsiD_c6.of_le (by norm_num))) hx_cone,
        so3DerivWithin_add m
          (h1m2.mul (contDiffOn_dt2Within (n := 1) (hPsiD_c6.of_le (by norm_num))))
          ((contDiffOn_const.mul h1m).mul (contDiffOn_dtWithin (n := 1) (hPsiD_c6.of_le (by norm_num))))
          hx_cone,
        so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => 1 - s ^ 2))
          (contDiffOn_dt2Within (n := 1) (hPsiD_c6.of_le (by norm_num))) hx_cone,
        so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => 2 * (1 - s)))
          (contDiffOn_dtWithin (n := 1) (hPsiD_c6.of_le (by norm_num))) hx_cone]
    have hdt0 : so3DerivWithin m (dtWithin (dnPsiDiv R)) x = 0 :=
      hso3_inc m (contDiffOn_dtWithin (n := 1) (hPsiD_c6.of_le (by norm_num)))
        (fun y hy => (h1psi y hy).2.2.2 0) x hxI
    have hLap0 : so3DerivWithin m (sphereLapWithin (dnPsiDiv R)) x = 0 :=
      hso3_inc m (contDiffOn_sphereLapWithin (n := 1) (hPsiD_c6.of_le (by norm_num)))
        (fun y hy => by
          unfold sphereLapWithin
          refine Finset.sum_eq_zero fun k _ => ?_
          exact hso3_inc k (contDiffOn_so3DerivWithin (n := 1) k (hPsiD_c6.of_le (by norm_num)))
            (fun z hz => hso3_inc k (hPsiD_c6.of_le (by norm_num))
              (fun w hw => (h1psi w hw).2.1) z hz) y hy) x hxI
    rw [hx0, hdt0, hLap0]; ring
  exact ⟨hEin_x, hdtEin_x, hso3_Ein_x, hdt_so3_Ein_x, hLap_Ein_x, hdt_Lap_Ein_x,
    hso3_Lap_Ein_x, hdt_so3_Lap_Ein_x, hEinP_x, hCurlC_x, hdt_CurlC_x,
    hdt_divC_x, hso3_dt_divC_x, hPolar_x, hso3_Polar_x⟩

/-! ## Section 3: Quartic `L²(W₁)` Persistence Bounds for Curl, Div, Shift, Lapse & Trace -/

/-- Pointwise `|F| ≤ M` on `W₁` implies `w1L2Sq F ≤ 2 * M ^ 2`. -/
private lemma w1L2Sq_le_two_mul_sq_of_abs_le {F : Spacetime4 → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hF : ContinuousOn F SelfSimilarDoubleCone)
    (hB : ∀ x ∈ UnitRadiusDoubleConeSlice, |F x| ≤ M) :
    w1L2Sq F ≤ 4 * M ^ 2 := by
  have h1 : w1L2Sq F ≤ 1 * w1L2Sq (fun _ => M) :=
    w1L2Sq_pointwise_sq_le hF continuousOn_const fun x hx => by
      have hsq : F x ^ 2 ≤ M ^ 2 := by nlinarith [abs_le.mp (hB x hx)]
      linarith
  have hconst : w1L2Sq (fun _ => M) = 4 * M ^ 2 := by
    unfold w1L2Sq sphereAvg azimuthalAvg
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  linarith

/-- Pure arithmetic helper for bounding the polar ODE RHS by `(1 + t)² * K` on `[-1, 1]`. -/
private lemma abs_polar_rhs_le {t a b c q1 q2 q3 A B_ C Q K : ℝ}
    (ht : |t| ≤ 1) (_hA : 0 ≤ A) (_hB : 0 ≤ B_) (_hC : 0 ≤ C) (hQ : 0 ≤ Q)
    (ha : |a| ≤ (1 + t) * A)
    (hb : |b| ≤ (1 + t) ^ 2 * B_)
    (hc : |c| ≤ C)
    (hq1 : |q1| ≤ Q) (hq2 : |q2| ≤ Q) (hq3 : |q3| ≤ Q)
    (hK : 2 * A + 4 * B_ + C + 5 * Q ≤ K) :
    |(1 - t ^ 2) * a - (1 - t) ^ 2 * b + (1 + t) ^ 2 * c +
      (1 / 2 : ℝ) * (1 + t) ^ 2 * (q1 - 2 * (2 - t) * q2 - (1 - t ^ 2) * q3)| ≤
      (1 + t) ^ 2 * K := by
  have ht' := abs_le.mp ht
  have h1p0 : 0 ≤ 1 + t := by linarith
  have h1m0 : 0 ≤ 1 - t := by linarith
  have h1m2 : 1 - t ≤ 2 := by linarith
  have hsq1p : 0 ≤ (1 + t) ^ 2 := sq_nonneg _
  have h1 : |(1 - t ^ 2) * a| ≤ (1 + t) ^ 2 * (2 * A) := by
    have hfac : 1 - t ^ 2 = (1 + t) * (1 - t) := by ring
    rw [hfac, abs_mul, abs_mul, abs_of_nonneg h1p0, abs_of_nonneg h1m0]
    calc (1 + t) * (1 - t) * |a|
        ≤ (1 + t) * 2 * ((1 + t) * A) := by
          apply mul_le_mul _ ha (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left h1m2 h1p0
      _ = (1 + t) ^ 2 * (2 * A) := by ring
  have h2 : |(1 - t) ^ 2 * b| ≤ (1 + t) ^ 2 * (4 * B_) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc (1 - t) ^ 2 * |b|
        ≤ 4 * ((1 + t) ^ 2 * B_) := by
          apply mul_le_mul (by nlinarith) hb (abs_nonneg _) (by norm_num)
      _ = (1 + t) ^ 2 * (4 * B_) := by ring
  have h3 : |(1 + t) ^ 2 * c| ≤ (1 + t) ^ 2 * C := by
    rw [abs_mul, abs_of_nonneg hsq1p]
    exact mul_le_mul_of_nonneg_left hc hsq1p
  have h4 : |(1 / 2 : ℝ) * (1 + t) ^ 2 * (q1 - 2 * (2 - t) * q2 - (1 - t ^ 2) * q3)| ≤
      (1 + t) ^ 2 * (5 * Q) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * (1 + t) ^ 2)]
    have h2mt : |2 - t| ≤ 3 := by rw [abs_le]; constructor <;> linarith
    have h1mt2 : |1 - t ^ 2| ≤ 2 := by
      have : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
      rw [this, abs_mul, abs_of_nonneg h1m0, abs_of_nonneg h1p0]; nlinarith
    have hq2' : |2 * (2 - t) * q2| ≤ 6 * Q := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      calc 2 * |2 - t| * |q2| ≤ 2 * 3 * Q :=
            mul_le_mul (by linarith) hq2 (abs_nonneg _) (by norm_num)
        _ = 6 * Q := by ring
    have hq3' : |(1 - t ^ 2) * q3| ≤ 2 * Q := by
      rw [abs_mul]
      exact mul_le_mul h1mt2 hq3 (abs_nonneg _) (by norm_num)
    have hbr : |q1 - 2 * (2 - t) * q2 - (1 - t ^ 2) * q3| ≤ 9 * Q := by
      have ht1 := abs_sub (q1 - 2 * (2 - t) * q2) ((1 - t ^ 2) * q3)
      have ht2 := abs_sub q1 (2 * (2 - t) * q2)
      linarith
    calc (1 / 2 : ℝ) * (1 + t) ^ 2 * |q1 - 2 * (2 - t) * q2 - (1 - t ^ 2) * q3|
        ≤ (1 / 2 : ℝ) * (1 + t) ^ 2 * (9 * Q) :=
          mul_le_mul_of_nonneg_left hbr (by positivity)
      _ ≤ (1 + t) ^ 2 * (5 * Q) := by nlinarith
  have ht1 := abs_add_le
    ((1 - t ^ 2) * a - (1 - t) ^ 2 * b + (1 + t) ^ 2 * c)
    ((1 / 2 : ℝ) * (1 + t) ^ 2 * (q1 - 2 * (2 - t) * q2 - (1 - t ^ 2) * q3))
  have ht2 := abs_add_le ((1 - t ^ 2) * a - (1 - t) ^ 2 * b) ((1 + t) ^ 2 * c)
  have ht3 := abs_sub ((1 - t ^ 2) * a) ((1 - t) ^ 2 * b)
  calc |(1 - t ^ 2) * a - (1 - t) ^ 2 * b + (1 + t) ^ 2 * c +
        (1 / 2 : ℝ) * (1 + t) ^ 2 * (q1 - 2 * (2 - t) * q2 - (1 - t ^ 2) * q3)|
      ≤ (1 + t) ^ 2 * (2 * A) + (1 + t) ^ 2 * (4 * B_) + (1 + t) ^ 2 * C +
        (1 + t) ^ 2 * (5 * Q) := by linarith
    _ = (1 + t) ^ 2 * (2 * A + 4 * B_ + C + 5 * Q) := by ring
    _ ≤ (1 + t) ^ 2 * K := mul_le_mul_of_nonneg_left hK hsq1p

/-- Helper: `so3DerivWithin m (dnPolarWaveOp R)` equals the polar damped-wave operator applied
to `so3DerivWithin m (dnPsiDiv R)` on `SelfSimilarDoubleCone`. -/
private lemma so3DerivWithin_dnPolarWaveOp_eq {H : Spacetime4 → MetricTensor4}
    (hH : IsVShiftDoubleNullLinearPerturbation 5 H) (m : Fin 3)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    so3DerivWithin m (dnPolarWaveOp H) x =
      (1 - x 0 ^ 2) * dt2Within (so3DerivWithin m (dnPsiDiv H)) x +
        2 * (1 - x 0) * dtWithin (so3DerivWithin m (dnPsiDiv H)) x -
        sphereLapWithin (so3DerivWithin m (dnPsiDiv H)) x := by
  have hPsiD : ContDiffOn ℝ 4 (dnPsiDiv H) SelfSimilarDoubleCone :=
    ContDiffOn.sum fun i _ => contDiffOn_sphereProjDerivWithin (n := 4) i (contDiffOn_dnShift hH.cn i)
  have h1m2 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0 ^ 2) SelfSimilarDoubleCone :=
    contDiffOn_const.sub ((contDiffOn_coord 1 0).pow 2)
  have h1m : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0) SelfSimilarDoubleCone :=
    contDiffOn_const.sub (contDiffOn_coord 1 0)
  unfold dnPolarWaveOp
  rw [so3DerivWithin_sub m
        ((h1m2.mul (contDiffOn_dt2Within (n := 1) (hPsiD.of_le (by norm_num)))).add
          ((contDiffOn_const.mul h1m).mul (contDiffOn_dtWithin (n := 1) (hPsiD.of_le (by norm_num)))))
        (contDiffOn_sphereLapWithin (n := 1) (hPsiD.of_le (by norm_num))) hx,
      so3DerivWithin_add m
        (h1m2.mul (contDiffOn_dt2Within (n := 1) (hPsiD.of_le (by norm_num))))
        ((contDiffOn_const.mul h1m).mul (contDiffOn_dtWithin (n := 1) (hPsiD.of_le (by norm_num))))
        hx,
      so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => 1 - s ^ 2))
        (contDiffOn_dt2Within (n := 1) (hPsiD.of_le (by norm_num))) hx,
      so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => 2 * (1 - s)))
        (contDiffOn_dtWithin (n := 1) (hPsiD.of_le (by norm_num))) hx,
      so3DerivWithin_comm_dtWithin m (hPsiD.of_le (by norm_num)) x hx,
      so3DerivWithin_comm_sphereLapWithin m (hPsiD.of_le (by norm_num)) x hx]
  have hdt2_comm : so3DerivWithin m (dt2Within (dnPsiDiv H)) x =
      dt2Within (so3DerivWithin m (dnPsiDiv H)) x := by
    change so3DerivWithin m (dtWithin (dtWithin (dnPsiDiv H))) x =
      dtWithin (dtWithin (so3DerivWithin m (dnPsiDiv H))) x
    rw [so3DerivWithin_comm_dtWithin m (contDiffOn_dtWithin (n := 2) (hPsiD.of_le (by norm_num))) x hx]
    have hcongr : ∀ y ∈ SelfSimilarDoubleCone,
        so3DerivWithin m (dtWithin (dnPsiDiv H)) y = dtWithin (so3DerivWithin m (dnPsiDiv H)) y :=
      fun y hy => so3DerivWithin_comm_dtWithin m (hPsiD.of_le (by norm_num)) y hy
    change (fderivWithin ℝ (so3DerivWithin m (dtWithin (dnPsiDiv H))) SelfSimilarDoubleCone x)
        (Pi.single 0 1) =
      (fderivWithin ℝ (dtWithin (so3DerivWithin m (dnPsiDiv H))) SelfSimilarDoubleCone x)
        (Pi.single 0 1)
    rw [fderivWithin_congr hcongr (hcongr x hx)]
  rw [hdt2_comm]

/-- Quartic `L²(W₁)` bounds for the axial curl `dnPsiCurl R`, polar divergence `dnPsiDiv R`,
their first `t`/`SO(3)` derivatives, and the shift vector `dnShift R`, `dtWithin (dnShift R)`. -/
theorem exists_psi_shift_quartic_bounds :
    ∃ (C_sh : ℝ), 1 ≤ C_sh ∧
      ∀ {g : Spacetime4 → MetricTensor4} {ε B : ℝ},
        0 ≤ B → B ≤ (1 / 16 : ℝ) →
        (∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => g y μ ν) SelfSimilarDoubleCone) →
        IsVShiftDoubleNullVacuumMetric g →
        HasIncomingFGQuadrupoleData g ε →
        BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) B →
        let R := fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)
        w1L2Sq (dnPsiCurl R) ≤ C_sh * B ^ 4 ∧
        w1L2Sq (dtWithin (dnPsiCurl R)) ≤ C_sh * B ^ 4 ∧
        (∀ m : Fin 3, w1L2Sq (so3DerivWithin m (dnPsiCurl R)) ≤ C_sh * B ^ 4) ∧
        w1L2Sq (dnPsiDiv R) ≤ C_sh * B ^ 4 ∧
        w1L2Sq (dtWithin (dnPsiDiv R)) ≤ C_sh * B ^ 4 ∧
        (∀ m : Fin 3, w1L2Sq (so3DerivWithin m (dnPsiDiv R)) ≤ C_sh * B ^ 4) ∧
        (∀ m : Fin 3, w1L2Sq (dtWithin (so3DerivWithin m (dnPsiDiv R))) ≤ C_sh * B ^ 4) ∧
        (∀ i : Fin 3, w1L2Sq (dnShift R i) ≤ C_sh * B ^ 4) ∧
        (∀ i : Fin 3, w1L2Sq (dtWithin (dnShift R i)) ≤ C_sh * B ^ 4) := by
  obtain ⟨C_E, M_pr, hCE1, hMpr1, hPr_b, hE_all⟩ := exists_frame_proj_dric_bounds
  -- Conservative universal constant in terms of `C_E` and `M_pr`:
  let K_pol : ℝ := 10 ^ 11 * M_pr * C_E
  let C_sh : ℝ := 1000 * K_pol ^ 2
  have hKpol1 : 1 ≤ K_pol := by
    have : 1 ≤ M_pr * C_E := one_le_mul_of_one_le_of_one_le hMpr1 hCE1
    dsimp [K_pol]; nlinarith
  have hCsh1 : 1 ≤ C_sh := by dsimp [C_sh]; nlinarith [sq_nonneg K_pol]
  refine ⟨C_sh, hCsh1, ?_⟩
  intro g ε B hB0 hB16 hgC7 hg hIn hB7 R
  let DR := linearizedRicciWithin SelfSimilarDoubleCone R
  let E_in_in : Spacetime4 → ℝ := fun x => bilinearEval (DR x) (incomingNullGen x) (incomingNullGen x)
  let E_out_out : Spacetime4 → ℝ := fun x => bilinearEval (DR x) (outgoingNullGen x) (outgoingNullGen x)
  let M : ℝ := C_E * B ^ 2
  have hM0 : 0 ≤ M := by positivity
  obtain ⟨hQ_b, hEin_b, hEout_b, _, _, hC_b⟩ := hE_all g ε B hgC7 hg hB7 hB16
  have hR7 : IsVShiftDoubleNullLinearPerturbation 7 R :=
    isVShiftDoubleNullLinearPerturbation_remainder (by norm_num : 1 ≤ 7) ε hgC7 hg
  have hR3 : IsVShiftDoubleNullLinearPerturbation 3 R :=
    ⟨fun μ ν => (hR7.cn μ ν).of_le (by norm_num), hR7.symm, hR7.homog, hR7.null_in, hR7.orth_in⟩
  have hR4 : IsVShiftDoubleNullLinearPerturbation 4 R :=
    ⟨fun μ ν => (hR7.cn μ ν).of_le (by norm_num), hR7.symm, hR7.homog, hR7.null_in, hR7.orth_in⟩
  have hR5 : IsVShiftDoubleNullLinearPerturbation 5 R :=
    ⟨fun μ ν => (hR7.cn μ ν).of_le (by norm_num), hR7.symm, hR7.homog, hR7.null_in, hR7.orth_in⟩
  have h1f := remainder_frame_1jet_eq_zero_on_incomingNullCone ε
    (fun μ ν => (hgC7 μ ν).of_le (by norm_num)) hg hIn
  have h1psi := remainder_psi_1jet_eq_zero_on_incomingNullCone ε
    (fun μ ν => (hgC7 μ ν).of_le (by norm_num)) hg hIn
  have hIncRic := remainder_ricci_incoming_vanishing ε hgC7 hg hIn
  have hS_c7 : ∀ i : Fin 3, ContDiffOn ℝ 7 (dnShift R i) SelfSimilarDoubleCone :=
    fun i => contDiffOn_dnShift hR7.cn i
  have hPsiC_c6 : ContDiffOn ℝ 6 (dnPsiCurl R) SelfSimilarDoubleCone :=
    ContDiffOn.sum fun k _ => contDiffOn_so3DerivWithin (n := 6) k (hS_c7 k)
  have hPsiD_c6 : ContDiffOn ℝ 6 (dnPsiDiv R) SelfSimilarDoubleCone :=
    ContDiffOn.sum fun i _ => contDiffOn_sphereProjDerivWithin (n := 6) i (hS_c7 i)
  -- Step 1: Axial curl `dnPsiCurl R` via `w1_axial_curl_wave_energy`
  let CurlC : Spacetime4 → ℝ := fun x => ∑ i : Fin 3, so3DerivWithin i (dnCombinedShiftRic R i) x
  have hCurlC_b : BoundedCkWithinRec 4 CurlC (192 * M) := by
    have h0 := BoundedCkWithinRec.fin3_sum fun i => (hC_b i).so3 i
    exact h0.mono (by norm_num; linarith)
  have hCurlC_sq : ∀ x ∈ UnitRadiusDoubleConeSlice, |CurlC x| ≤ (1 + x 0) ^ 2 * (192 * M) :=
    abs_le_sq_one_add_mul_on_unitSlice (by positivity)
      ((hCurlC_b.of_le (by norm_num : 2 ≤ 4)).contDiffOn)
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.2.2.2.2.2.1)
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.2.2.2.2.2.2.1)
      (fun y hyU => (hCurlC_b.dt2).abs_le hyU)
  have hCurl_en := w1_axial_curl_wave_energy (M_c := 192 * M) (by positivity)
    (hPsiC_c6.of_le (by norm_num))
    (fun x hx => (h1psi x hx).1)
    (fun x hx => (h1psi x hx).2.2.1 0)
    (fun x hx => by rw [← dnCombinedShiftRic_curl_eq_unit hR3 hx]; exact hCurlC_sq x hx)
  -- Step 2: Polar divergence `dnPsiDiv R` & `so3DerivWithin m (dnPsiDiv R)`
  let DivC : Spacetime4 → ℝ := fun x =>
    ∑ i : Fin 3, sphereProjDerivWithin i (dnCombinedShiftRic R i) x
  have hDivC_b : BoundedCkWithinRec 4 DivC (192 * M_pr * M) := by
    have h0 := BoundedCkWithinRec.fin3_sum fun i =>
      (hC_b i).sphereProj i (fun α => (hPr_b i α).of_le (by norm_num : 4 ≤ 5))
    exact h0.mono (by norm_num; nlinarith)
  have hdtDivC_b : BoundedCkWithinRec 3 (dtWithin DivC) (192 * M_pr * M) := hDivC_b.dt
  have hdtDivC_lin : ∀ x ∈ UnitRadiusDoubleConeSlice,
      |dtWithin DivC x| ≤ (1 + x 0) * (192 * M_pr * M) :=
    abs_le_one_add_mul_on_unitSlice (by positivity)
      ((hdtDivC_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn)
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.2.2.2.2.2.2.2.1)
      (fun y hyU => (hdtDivC_b.dt).abs_le hyU)
  have hso3_dtDivC_b : ∀ m : Fin 3,
      BoundedCkWithinRec 2 (so3DerivWithin m (dtWithin DivC)) (3072 * M_pr * M) := by
    intro m
    exact (hdtDivC_b.so3 m).mono (by norm_num; nlinarith)
  have hso3_dtDivC_lin : ∀ m : Fin 3, ∀ x ∈ UnitRadiusDoubleConeSlice,
      |so3DerivWithin m (dtWithin DivC) x| ≤ (1 + x 0) * (3072 * M_pr * M) :=
    fun m => abs_le_one_add_mul_on_unitSlice (by positivity)
      (((hso3_dtDivC_b m).of_le (by norm_num : 1 ≤ 2)).contDiffOn)
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.2.2.2.2.2.2.2.2.1 m)
      (fun y hyU => ((hso3_dtDivC_b m).dt).abs_le hyU)
  have hLapEin_b : BoundedCkWithinRec 3 (sphereLapWithin E_in_in) (6144 * M) :=
    hEin_b.sphereLap.mono (by norm_num; linarith)
  have hLapEin_sq : ∀ x ∈ UnitRadiusDoubleConeSlice,
      |sphereLapWithin E_in_in x| ≤ (1 + x 0) ^ 2 * (6144 * M) :=
    abs_le_sq_one_add_mul_on_unitSlice (by positivity)
      ((hLapEin_b.of_le (by norm_num : 2 ≤ 3)).contDiffOn)
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.1)
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.2.1)
      (fun y hyU => (hLapEin_b.dt2).abs_le hyU)
  have hso3LapEin_b : ∀ m : Fin 3,
      BoundedCkWithinRec 2 (so3DerivWithin m (sphereLapWithin E_in_in)) (98304 * M) :=
    fun m => (hLapEin_b.so3 m).mono (by norm_num; linarith)
  have hso3LapEin_sq : ∀ m : Fin 3, ∀ x ∈ UnitRadiusDoubleConeSlice,
      |so3DerivWithin m (sphereLapWithin E_in_in) x| ≤ (1 + x 0) ^ 2 * (98304 * M) :=
    fun m => abs_le_sq_one_add_mul_on_unitSlice (by positivity)
      ((hso3LapEin_b m).contDiffOn)
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.2.2.1 m)
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.2.2.2.1 m)
      (fun y hyU => ((hso3LapEin_b m).dt2).abs_le hyU)
  have hLapEout_b : BoundedCkWithinRec 3 (sphereLapWithin E_out_out) (6144 * M) :=
    hEout_b.sphereLap.mono (by norm_num; linarith)
  have hso3LapEout_b : ∀ m : Fin 3,
      BoundedCkWithinRec 2 (so3DerivWithin m (sphereLapWithin E_out_out)) (98304 * M) :=
    fun m => (hLapEout_b.so3 m).mono (by norm_num; linarith)
  have hLapQ_b : BoundedCkWithinRec 5 (sphereLapWithin (dnQvv R)) (98304 * M) :=
    hQ_b.sphereLap.mono (by norm_num; linarith)
  have hLapLapQ_b : BoundedCkWithinRec 3 (sphereLapWithin (sphereLapWithin (dnQvv R)))
      (6144 * 98304 * M) :=
    hLapQ_b.sphereLap.mono (by norm_num; linarith)
  have hso3LapLapQ_b : ∀ m : Fin 3,
      BoundedCkWithinRec 2 (so3DerivWithin m (sphereLapWithin (sphereLapWithin (dnQvv R))))
        (16 * 6144 * 98304 * M) :=
    fun m => (hLapLapQ_b.so3 m).mono (by norm_num; linarith)
  have hso3LapQ_b : ∀ m : Fin 3,
      BoundedCkWithinRec 4 (so3DerivWithin m (sphereLapWithin (dnQvv R))) (64 * 98304 * M) :=
    fun m => (hLapQ_b.so3 m).mono (by norm_num; linarith)
  -- Pointwise bound for `(1 - x₀) * dt(dnPolarWaveOp R) + dnPolarWaveOp R` on `W₁`:
  have hPol_c3 : ContDiffOn ℝ 3 (dnPolarWaveOp R) SelfSimilarDoubleCone := by
    unfold dnPolarWaveOp
    have h1m2 : ContDiffOn ℝ 3 (fun z : Spacetime4 => 1 - z 0 ^ 2) SelfSimilarDoubleCone :=
      contDiffOn_const.sub ((contDiffOn_coord 3 0).pow 2)
    have h1m : ContDiffOn ℝ 3 (fun z : Spacetime4 => 1 - z 0) SelfSimilarDoubleCone :=
      contDiffOn_const.sub (contDiffOn_coord 3 0)
    exact ((h1m2.mul (contDiffOn_dt2Within (n := 3) (hPsiD_c6.of_le (by norm_num)))).add
      ((contDiffOn_const.mul h1m).mul (contDiffOn_dtWithin (n := 3) (hPsiD_c6.of_le (by norm_num))))).sub
      (contDiffOn_sphereLapWithin (n := 3) (hPsiD_c6.of_le (by norm_num)))
  have hPol_ode_c2 : ContDiffOn ℝ 2
      (fun x => (1 - x 0) * dtWithin (dnPolarWaveOp R) x + dnPolarWaveOp R x)
      SelfSimilarDoubleCone :=
    ((contDiffOn_const.sub (contDiffOn_coord 2 0)).mul
      (contDiffOn_dtWithin (n := 2) hPol_c3)).add (hPol_c3.of_le (by norm_num))
  have hPol_ode_abs : ∀ x ∈ UnitRadiusDoubleConeSlice,
      |(1 - x 0) * dtWithin (dnPolarWaveOp R) x + dnPolarWaveOp R x| ≤ K_pol * B ^ 2 := by
    refine abs_le_of_sq_one_add_mul_le_on_unitSlice hPol_ode_c2.continuousOn fun x hx => ?_
    have hode := dnCombinedShiftRic_div_poly_ode_unit hR4 hx
    change (1 + x 0) ^ 2 * ((1 - x 0) * dtWithin (dnPolarWaveOp R) x + dnPolarWaveOp R x) =
      (1 - x 0 ^ 2) * dtWithin DivC x - (1 - x 0) ^ 2 * sphereLapWithin E_in_in x +
        (1 + x 0) ^ 2 * sphereLapWithin E_out_out x +
        (1 / 2 : ℝ) * (1 + x 0) ^ 2 *
          (sphereLapWithin (sphereLapWithin (dnQvv R)) x -
            2 * (2 - x 0) * dtWithin (sphereLapWithin (dnQvv R)) x -
            (1 - x 0 ^ 2) * dt2Within (sphereLapWithin (dnQvv R)) x) at hode
    rw [hode]
    refine abs_polar_rhs_le hx.2 (by positivity) (by positivity) (by positivity)
      (by positivity : 0 ≤ 6144 * 98304 * M)
      (hdtDivC_lin x hx) (hLapEin_sq x hx) (hLapEout_b.abs_le hx)
      (hLapLapQ_b.abs_le hx)
      (le_trans ((hLapQ_b.dt).abs_le hx) (by linarith))
      (le_trans ((hLapQ_b.dt2).abs_le hx) (by linarith)) ?_
    have h1 : 1 ≤ M_pr := hMpr1
    calc 2 * (192 * M_pr * M) + 4 * (6144 * M) + 6144 * M + 5 * (6144 * 98304 * M)
        ≤ 2 * (192 * M_pr * M) + (4 * 6144 + 6144 + 5 * 6144 * 98304) * (M_pr * M) := by
          have : M ≤ M_pr * M := le_mul_of_one_le_left hM0 h1
          linarith
      _ ≤ (10 ^ 11 : ℝ) * (M_pr * M) := by
          have : 0 ≤ M_pr * M := by positivity
          linarith
      _ = K_pol * B ^ 2 := by dsimp [K_pol, M]; ring
  -- Same bound after `so3DerivWithin m`!
  have hso3_Pol_ode_abs : ∀ m : Fin 3, ∀ x ∈ UnitRadiusDoubleConeSlice,
      |(1 - x 0) * dtWithin (so3DerivWithin m (dnPolarWaveOp R)) x +
        so3DerivWithin m (dnPolarWaveOp R) x| ≤ K_pol * B ^ 2 := by
    intro m
    have hL_c0 : ContinuousOn
        (fun x => (1 - x 0) * dtWithin (so3DerivWithin m (dnPolarWaveOp R)) x +
          so3DerivWithin m (dnPolarWaveOp R) x) SelfSimilarDoubleCone :=
      ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
        (contDiffOn_dtWithin (n := 0) (contDiffOn_so3DerivWithin (n := 1) m
          (hPol_c3.of_le (by norm_num)))).continuousOn).add
        (contDiffOn_so3DerivWithin (n := 0) m (hPol_c3.of_le (by norm_num))).continuousOn
    refine abs_le_of_sq_one_add_mul_le_on_unitSlice hL_c0 fun x hx => ?_
    have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
    -- Apply `so3DerivWithin m` to `dnCombinedShiftRic_div_poly_ode_unit hR4`:
    let F_lhs : Spacetime4 → ℝ := fun y =>
      (1 + y 0) ^ 2 * ((1 - y 0) * dtWithin (dnPolarWaveOp R) y + dnPolarWaveOp R y)
    let F_rhs : Spacetime4 → ℝ := fun y =>
      (1 - y 0 ^ 2) * dtWithin DivC y - (1 - y 0) ^ 2 * sphereLapWithin E_in_in y +
        (1 + y 0) ^ 2 * sphereLapWithin E_out_out y +
        (1 / 2 : ℝ) * (1 + y 0) ^ 2 *
          (sphereLapWithin (sphereLapWithin (dnQvv R)) y -
            2 * (2 - y 0) * dtWithin (sphereLapWithin (dnQvv R)) y -
            (1 - y 0 ^ 2) * dt2Within (sphereLapWithin (dnQvv R)) y)
    have hEq_lr : ∀ y ∈ UnitRadiusDoubleConeSlice, F_lhs y = F_rhs y :=
      fun y hy => dnCombinedShiftRic_div_poly_ode_unit hR4 hy
    have h1p1 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 + z 0) SelfSimilarDoubleCone :=
      contDiffOn_const.add (contDiffOn_coord 1 0)
    have h1m1 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0) SelfSimilarDoubleCone :=
      contDiffOn_const.sub (contDiffOn_coord 1 0)
    have h1m2_1 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 1 - z 0 ^ 2) SelfSimilarDoubleCone :=
      contDiffOn_const.sub ((contDiffOn_coord 1 0).pow 2)
    have h2m1 : ContDiffOn ℝ 1 (fun z : Spacetime4 => 2 - z 0) SelfSimilarDoubleCone :=
      contDiffOn_const.sub (contDiffOn_coord 1 0)
    have hFlhs_c1 : ContDiffOn ℝ 1 F_lhs SelfSimilarDoubleCone :=
      (h1p1.pow 2).mul (hPol_ode_c2.of_le (by norm_num))
    have hQbr_c1 : ContDiffOn ℝ 1 (fun y =>
        sphereLapWithin (sphereLapWithin (dnQvv R)) y -
          2 * (2 - y 0) * dtWithin (sphereLapWithin (dnQvv R)) y -
          (1 - y 0 ^ 2) * dt2Within (sphereLapWithin (dnQvv R)) y) SelfSimilarDoubleCone :=
      (((hLapLapQ_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn).sub
        ((contDiffOn_const.mul h2m1).mul
          ((hLapQ_b.dt.of_le (by norm_num : 1 ≤ 4)).contDiffOn))).sub
        (h1m2_1.mul ((hLapQ_b.dt2.of_le (by norm_num : 1 ≤ 3)).contDiffOn))
    have hFrhs_c1 : ContDiffOn ℝ 1 F_rhs SelfSimilarDoubleCone :=
      (((h1m2_1.mul ((hdtDivC_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn)).sub
        ((h1m1.pow 2).mul ((hLapEin_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn))).add
        ((h1p1.pow 2).mul ((hLapEout_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn))).add
        ((contDiffOn_const.mul (h1p1.pow 2)).mul hQbr_c1)
    have hso3_eq := so3DerivWithin_congr_unitSlice m hFlhs_c1 hFrhs_c1 hEq_lr x hx
    -- Simplify LHS of `hso3_eq`:
    have hso3_lhs : so3DerivWithin m F_lhs x =
        (1 + x 0) ^ 2 * ((1 - x 0) * dtWithin (so3DerivWithin m (dnPolarWaveOp R)) x +
          so3DerivWithin m (dnPolarWaveOp R) x) := by
      dsimp [F_lhs]
      rw [so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => (1 + s) ^ 2))
            (hPol_ode_c2.of_le (by norm_num)) hx_cone,
          so3DerivWithin_add m (h1m1.mul (contDiffOn_dtWithin (n := 1) (hPol_c3.of_le (by norm_num))))
            (hPol_c3.of_le (by norm_num)) hx_cone,
          so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => 1 - s))
            (contDiffOn_dtWithin (n := 1) (hPol_c3.of_le (by norm_num))) hx_cone,
          so3DerivWithin_comm_dtWithin m (hPol_c3.of_le (by norm_num)) x hx_cone]
    -- Simplify RHS of `hso3_eq`:
    have hso3_rhs : so3DerivWithin m F_rhs x =
        (1 - x 0 ^ 2) * so3DerivWithin m (dtWithin DivC) x -
        (1 - x 0) ^ 2 * so3DerivWithin m (sphereLapWithin E_in_in) x +
        (1 + x 0) ^ 2 * so3DerivWithin m (sphereLapWithin E_out_out) x +
        (1 / 2 : ℝ) * (1 + x 0) ^ 2 *
          (so3DerivWithin m (sphereLapWithin (sphereLapWithin (dnQvv R))) x -
            2 * (2 - x 0) * dtWithin (so3DerivWithin m (sphereLapWithin (dnQvv R))) x -
            (1 - x 0 ^ 2) * dt2Within (so3DerivWithin m (sphereLapWithin (dnQvv R))) x) := by
      dsimp [F_rhs]
      rw [so3DerivWithin_add m
            (((h1m2_1.mul ((hdtDivC_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn)).sub
              ((h1m1.pow 2).mul ((hLapEin_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn))).add
              ((h1p1.pow 2).mul ((hLapEout_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn)))
            ((contDiffOn_const.mul (h1p1.pow 2)).mul hQbr_c1) hx_cone,
          so3DerivWithin_add m
            ((h1m2_1.mul ((hdtDivC_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn)).sub
              ((h1m1.pow 2).mul ((hLapEin_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn)))
            ((h1p1.pow 2).mul ((hLapEout_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn)) hx_cone,
          so3DerivWithin_sub m
            (h1m2_1.mul ((hdtDivC_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn))
            ((h1m1.pow 2).mul ((hLapEin_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn)) hx_cone,
          so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => 1 - s ^ 2))
            ((hdtDivC_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn) hx_cone,
          so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => (1 - s) ^ 2))
            ((hLapEin_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn) hx_cone,
          so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => (1 + s) ^ 2))
            ((hLapEout_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn) hx_cone,
          so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => (1 / 2 : ℝ) * (1 + s) ^ 2))
            hQbr_c1 hx_cone,
          so3DerivWithin_sub m
            (((hLapLapQ_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn).sub
              ((contDiffOn_const.mul h2m1).mul
                ((hLapQ_b.dt.of_le (by norm_num : 1 ≤ 4)).contDiffOn)))
            (h1m2_1.mul ((hLapQ_b.dt2.of_le (by norm_num : 1 ≤ 3)).contDiffOn)) hx_cone,
          so3DerivWithin_sub m
            ((hLapLapQ_b.of_le (by norm_num : 1 ≤ 3)).contDiffOn)
            ((contDiffOn_const.mul h2m1).mul
              ((hLapQ_b.dt.of_le (by norm_num : 1 ≤ 4)).contDiffOn)) hx_cone,
          so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => 2 * (2 - s)))
            ((hLapQ_b.dt.of_le (by norm_num : 1 ≤ 4)).contDiffOn) hx_cone,
          so3DerivWithin_x0_poly_mul m (by fun_prop : ContDiff ℝ 4 (fun s : ℝ => 1 - s ^ 2))
            ((hLapQ_b.dt2.of_le (by norm_num : 1 ≤ 3)).contDiffOn) hx_cone,
          so3DerivWithin_comm_dtWithin m ((hLapQ_b.of_le (by norm_num : 2 ≤ 5)).contDiffOn) x hx_cone]
      have hdt2_c : so3DerivWithin m (dt2Within (sphereLapWithin (dnQvv R))) x =
          dt2Within (so3DerivWithin m (sphereLapWithin (dnQvv R))) x := by
        change so3DerivWithin m (dtWithin (dtWithin (sphereLapWithin (dnQvv R)))) x =
          dtWithin (dtWithin (so3DerivWithin m (sphereLapWithin (dnQvv R)))) x
        rw [so3DerivWithin_comm_dtWithin m
          ((hLapQ_b.dt.of_le (by norm_num : 2 ≤ 4)).contDiffOn) x hx_cone]
        have hcongr : ∀ y ∈ SelfSimilarDoubleCone,
            so3DerivWithin m (dtWithin (sphereLapWithin (dnQvv R))) y =
              dtWithin (so3DerivWithin m (sphereLapWithin (dnQvv R))) y :=
          fun y hy => so3DerivWithin_comm_dtWithin m
            ((hLapQ_b.of_le (by norm_num : 2 ≤ 5)).contDiffOn) y hy
        change (fderivWithin ℝ (so3DerivWithin m (dtWithin (sphereLapWithin (dnQvv R))))
            SelfSimilarDoubleCone x) (Pi.single 0 1) =
          (fderivWithin ℝ (dtWithin (so3DerivWithin m (sphereLapWithin (dnQvv R))))
            SelfSimilarDoubleCone x) (Pi.single 0 1)
        rw [fderivWithin_congr hcongr (hcongr x hx_cone)]
      rw [hdt2_c]
    rw [← hso3_lhs, hso3_eq, hso3_rhs]
    refine abs_polar_rhs_le hx.2 (by positivity) (by positivity) (by positivity)
      (by positivity : 0 ≤ 16 * 6144 * 98304 * M)
      (hso3_dtDivC_lin m x hx) (hso3LapEin_sq m x hx) ((hso3LapEout_b m).abs_le hx)
      ((hso3LapLapQ_b m).abs_le hx)
      (le_trans (((hso3LapQ_b m).dt).abs_le hx) (by linarith))
      (le_trans (((hso3LapQ_b m).dt2).abs_le hx) (by linarith)) ?_
    have h1 : 1 ≤ M_pr := hMpr1
    calc 2 * (3072 * M_pr * M) + 4 * (98304 * M) + 98304 * M + 5 * (16 * 6144 * 98304 * M)
        ≤ 2 * (3072 * M_pr * M) + (4 * 98304 + 98304 + 5 * 16 * 6144 * 98304) * (M_pr * M) := by
          have : M ≤ M_pr * M := le_mul_of_one_le_left hM0 h1
          linarith
      _ ≤ (10 ^ 11 : ℝ) * (M_pr * M) := by
          have : 0 ≤ M_pr * M := by positivity
          linarith
      _ = K_pol * B ^ 2 := by dsimp [K_pol, M]; ring
  -- Polar transport energy + damped wave energy (`c = 1`) + Poincaré for `dnPsiDiv R`:
  have hPol_l2 : w1L2Sq (dnPolarWaveOp R) ≤ 4 * (K_pol * B ^ 2) ^ 2 := by
    have htr := w1_polar_transport_energy_unit (hPol_c3.of_le (by norm_num))
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    have hpt := w1L2Sq_le_two_mul_sq_of_abs_le (by positivity : 0 ≤ K_pol * B ^ 2)
      hPol_ode_c2.continuousOn hPol_ode_abs
    linarith
  have hdtPsiD_l2 : w1L2Sq (dtWithin (dnPsiDiv R)) ≤ 4 * (K_pol * B ^ 2) ^ 2 := by
    have hdw := w1_damped_wave_energy (c := 1) le_rfl (hPsiD_c6.of_le (by norm_num))
      (fun x hx => (h1psi x hx).2.1)
    dsimp only at hdw
    have h1 : (1 / (2 * (1 : ℝ) - 1) ^ 2) = 1 := by norm_num
    rw [h1, one_mul] at hdw
    have hcongr : w1L2Sq (fun x => (1 - x 0 ^ 2) *
        partialDerivWithin SelfSimilarDoubleCone
          (fun y => partialDerivWithin SelfSimilarDoubleCone (dnPsiDiv R) 0 y) 0 x +
        2 * (1 - x 0) * partialDerivWithin SelfSimilarDoubleCone (dnPsiDiv R) 0 x -
        sphereLapWithin (dnPsiDiv R) x) = w1L2Sq (dnPolarWaveOp R) := rfl
    rw [hcongr] at hdw
    exact le_trans hdw hPol_l2
  have hPsiD_l2 : w1L2Sq (dnPsiDiv R) ≤ 16 * (K_pol * B ^ 2) ^ 2 := by
    have hp := w1_poincare_incoming (hPsiD_c6.of_le (by norm_num)) (fun x hx => (h1psi x hx).2.1)
    change w1L2Sq (dnPsiDiv R) ≤ 4 * w1L2Sq (dtWithin (dnPsiDiv R)) at hp
    linarith
  have hso3_dtPsiD_l2 : ∀ m : Fin 3,
      w1L2Sq (dtWithin (so3DerivWithin m (dnPsiDiv R))) ≤ 4 * (K_pol * B ^ 2) ^ 2 := by
    intro m
    have hPol_m_c1 : ContDiffOn ℝ 1 (so3DerivWithin m (dnPolarWaveOp R)) SelfSimilarDoubleCone :=
      contDiffOn_so3DerivWithin (n := 1) m (hPol_c3.of_le (by norm_num))
    have hL_c0 : ContinuousOn
        (fun x => (1 - x 0) * dtWithin (so3DerivWithin m (dnPolarWaveOp R)) x +
          so3DerivWithin m (dnPolarWaveOp R) x) SelfSimilarDoubleCone :=
      ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
        (contDiffOn_dtWithin (n := 0) hPol_m_c1).continuousOn).add hPol_m_c1.continuousOn
    have htr := w1_polar_transport_energy_unit hPol_m_c1
      (fun y hyU hyI => (hIncRic y hyU hyI).2.2.2.2.2.2.2.2.2.2.2.2.2.2 m)
    have hpt := w1L2Sq_le_two_mul_sq_of_abs_le (by positivity : 0 ≤ K_pol * B ^ 2)
      hL_c0 (hso3_Pol_ode_abs m)
    have hdw := w1_damped_wave_energy (c := 1) le_rfl
      (contDiffOn_so3DerivWithin (n := 2) m (hPsiD_c6.of_le (by norm_num)))
      (fun x hx => so3DerivWithin_eq_zero_on_incomingNullCone m (hPsiD_c6.of_le (by norm_num))
        (fun y hy => (h1psi y hy).2.1) hx)
    dsimp only at hdw
    have h1 : (1 / (2 * (1 : ℝ) - 1) ^ 2) = 1 := by norm_num
    rw [h1, one_mul] at hdw
    have hcongr : w1L2Sq (fun x => (1 - x 0 ^ 2) *
        partialDerivWithin SelfSimilarDoubleCone
          (fun y => partialDerivWithin SelfSimilarDoubleCone
            (so3DerivWithin m (dnPsiDiv R)) 0 y) 0 x +
        2 * (1 - x 0) * partialDerivWithin SelfSimilarDoubleCone
          (so3DerivWithin m (dnPsiDiv R)) 0 x -
        sphereLapWithin (so3DerivWithin m (dnPsiDiv R)) x) =
      w1L2Sq (so3DerivWithin m (dnPolarWaveOp R)) :=
      w1L2Sq_congr_unitSlice fun x hx =>
        (so3DerivWithin_dnPolarWaveOp_eq hR5 m
          (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx)).symm
    rw [hcongr] at hdw
    exact le_trans hdw (le_trans htr hpt)
  have hso3_PsiD_l2 : ∀ m : Fin 3,
      w1L2Sq (so3DerivWithin m (dnPsiDiv R)) ≤ 16 * (K_pol * B ^ 2) ^ 2 := by
    intro m
    have hp := w1_poincare_incoming
      (contDiffOn_so3DerivWithin (n := 1) m (hPsiD_c6.of_le (by norm_num)))
      (fun x hx => so3DerivWithin_eq_zero_on_incomingNullCone m (hPsiD_c6.of_le (by norm_num))
        (fun y hy => (h1psi y hy).2.1) hx)
    change w1L2Sq (so3DerivWithin m (dnPsiDiv R)) ≤
      4 * w1L2Sq (dtWithin (so3DerivWithin m (dnPsiDiv R))) at hp
    linarith [hso3_dtPsiD_l2 m]
  -- Step 3: Shift `dnShift R i` and `dtWithin (dnShift R i)` via `w1L2Sq_spin1_bochner_sum`
  have hS_tan : ∀ x ∈ SelfSimilarDoubleCone,
      x 1 * dnShift R 0 x + x 2 * dnShift R 1 x + x 3 * dnShift R 2 x = 0 :=
    fun x hx => dnShift_tangent R hx.1
  have hdtS_tan : ∀ x ∈ SelfSimilarDoubleCone,
      x 1 * dtWithin (dnShift R 0) x + x 2 * dtWithin (dnShift R 1) x +
        x 3 * dtWithin (dnShift R 2) x = 0 := by
    intro x hx
    have h0 : partialDerivWithin SelfSimilarDoubleCone
        (fun y => y 1 * dnShift R 0 y + y 2 * dnShift R 1 y + y 3 * dnShift R 2 y) 0 x = 0 := by
      have hcongr : ∀ y ∈ SelfSimilarDoubleCone,
          y 1 * dnShift R 0 y + y 2 * dnShift R 1 y + y 3 * dnShift R 2 y = 0 :=
        fun y hy => hS_tan y hy
      change (fderivWithin ℝ (fun y => y 1 * dnShift R 0 y + y 2 * dnShift R 1 y + y 3 * dnShift R 2 y)
        SelfSimilarDoubleCone x) (Pi.single 0 1) = 0
      rw [fderivWithin_congr hcongr (hcongr x hx)]
      exact partialDerivWithin_const SelfSimilarDoubleCone 0 0 x
    have hc0 : ContDiffOn ℝ 1 (fun y : Spacetime4 => y 1 * dnShift R 0 y) SelfSimilarDoubleCone :=
      (contDiffOn_coord 1 1).mul ((hS_c7 0).of_le (by norm_num))
    have hc1 : ContDiffOn ℝ 1 (fun y : Spacetime4 => y 2 * dnShift R 1 y) SelfSimilarDoubleCone :=
      (contDiffOn_coord 1 2).mul ((hS_c7 1).of_le (by norm_num))
    have hc2 : ContDiffOn ℝ 1 (fun y : Spacetime4 => y 3 * dnShift R 2 y) SelfSimilarDoubleCone :=
      (contDiffOn_coord 1 3).mul ((hS_c7 2).of_le (by norm_num))
    rw [partialDerivWithin_cone_add_fn (hc0.add hc1) hc2 0 x hx,
      partialDerivWithin_cone_add_fn hc0 hc1 0 x hx,
      partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 1) ((hS_c7 0).of_le (by norm_num)) 0 x hx,
      partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 2) ((hS_c7 1).of_le (by norm_num)) 0 x hx,
      partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 3) ((hS_c7 2).of_le (by norm_num)) 0 x hx,
      partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx) 1 0,
      partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx) 2 0,
      partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx) 3 0] at h0
    simpa [dtWithin] using h0
  have hS_boch := w1L2Sq_spin1_bochner_sum (fun i => (hS_c7 i).of_le (by norm_num)) hS_tan
  have hdtS_boch := w1L2Sq_spin1_bochner_sum
    (fun i => contDiffOn_dtWithin (n := 2) ((hS_c7 i).of_le (by norm_num))) hdtS_tan
  have hdtS_curl_eq : w1L2Sq (fun x => ∑ k : Fin 3, so3DerivWithin k (dtWithin (dnShift R k)) x) =
      w1L2Sq (dtWithin (dnPsiCurl R)) := by
    refine w1L2Sq_congr_unitSlice fun x hx => ?_
    have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
    unfold dnPsiCurl dtWithin
    rw [partialDerivWithin_cone_fin3_sum_fn
      (fun k => contDiffOn_so3DerivWithin (n := 1) k ((hS_c7 k).of_le (by norm_num))) 0 x hx_cone]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact so3DerivWithin_comm_dtWithin k ((hS_c7 k).of_le (by norm_num)) x hx_cone
  have hdtS_div_eq : w1L2Sq (fun x => ∑ i : Fin 3, sphereProjDerivWithin i (dtWithin (dnShift R i)) x) =
      w1L2Sq (dtWithin (dnPsiDiv R)) := by
    refine w1L2Sq_congr_unitSlice fun x hx => ?_
    have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
    unfold dnPsiDiv dtWithin
    rw [partialDerivWithin_cone_fin3_sum_fn
      (fun i => contDiffOn_sphereProjDerivWithin (n := 1) i ((hS_c7 i).of_le (by norm_num))) 0 x hx_cone]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact sphereProjDerivWithin_comm_dt i ((hS_c7 i).of_le (by norm_num)) x hx_cone
  rw [hdtS_curl_eq, hdtS_div_eq] at hdtS_boch
  have hS_l2 : ∀ i : Fin 3, w1L2Sq (dnShift R i) ≤ w1L2Sq (dnPsiCurl R) + w1L2Sq (dnPsiDiv R) := by
    intro i
    have hnn : ∀ j : Fin 3, 0 ≤ w1L2Sq (dnShift R j) := fun j =>
      w1L2Sq_nonneg ((hS_c7 j).continuousOn)
    have hle_sum : w1L2Sq (dnShift R i) ≤ ∑ j : Fin 3, w1L2Sq (dnShift R j) :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    exact le_trans hle_sum hS_boch
  have hdtS_l2 : ∀ i : Fin 3,
      w1L2Sq (dtWithin (dnShift R i)) ≤
        w1L2Sq (dtWithin (dnPsiCurl R)) + w1L2Sq (dtWithin (dnPsiDiv R)) := by
    intro i
    have hnn : ∀ j : Fin 3, 0 ≤ w1L2Sq (dtWithin (dnShift R j)) := fun j =>
      w1L2Sq_nonneg (contDiffOn_dtWithin (n := 0) ((hS_c7 j).of_le (by norm_num))).continuousOn
    have hle_sum : w1L2Sq (dtWithin (dnShift R i)) ≤ ∑ j : Fin 3, w1L2Sq (dtWithin (dnShift R j)) :=
      Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ i)
    exact le_trans hle_sum hdtS_boch
  have hMc_le : (192 * M) ^ 2 ≤ (K_pol * B ^ 2) ^ 2 := by
    have h1 : 192 * M ≤ K_pol * B ^ 2 := by
      have : M ≤ M_pr * M := le_mul_of_one_le_left hM0 hMpr1
      have : 0 ≤ M_pr * M := by positivity
      calc 192 * M ≤ 192 * (M_pr * M) := by linarith
        _ ≤ 10 ^ 11 * (M_pr * M) := by linarith
        _ = K_pol * B ^ 2 := by dsimp [K_pol, M]; ring
    exact sq_le_sq' (by linarith) h1
  have hKsq : (K_pol * B ^ 2) ^ 2 = K_pol ^ 2 * B ^ 4 := by ring
  have hKsq_nn : 0 ≤ K_pol ^ 2 * B ^ 4 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [C_sh]; linarith [hCurl_en.1, hMc_le, hKsq, hKsq_nn]
  · dsimp [C_sh]; linarith [hCurl_en.2.1, hMc_le, hKsq, hKsq_nn]
  · intro m; dsimp [C_sh]; linarith [hCurl_en.2.2 m, hMc_le, hKsq, hKsq_nn]
  · dsimp [C_sh]; linarith [hPsiD_l2, hKsq, hKsq_nn]
  · dsimp [C_sh]; linarith [hdtPsiD_l2, hKsq, hKsq_nn]
  · intro m; dsimp [C_sh]; linarith [hso3_PsiD_l2 m, hKsq, hKsq_nn]
  · intro m; dsimp [C_sh]; linarith [hso3_dtPsiD_l2 m, hKsq, hKsq_nn]
  · intro i; dsimp [C_sh]; linarith [hS_l2 i, hCurl_en.1, hPsiD_l2, hMc_le, hKsq, hKsq_nn]
  · intro i; dsimp [C_sh]; linarith [hdtS_l2 i, hCurl_en.2.1, hdtPsiD_l2, hMc_le, hKsq, hKsq_nn]

/-! ### Section 3b: Quartic `W₁` `L²` bounds for `dnAlpha`, `dnTrG`, and their `SO(3)` derivatives -/

private lemma ContOnCube.cmul {F : ℝ → ℝ → ℝ → ℝ} (c : ℝ) (hF : ContOnCube F) :
    ContOnCube (fun s u φ => c * F s u φ) :=
  (ContOnCube.const c).mul hF

private lemma ContOnCube.sphereAvg_cmul {F : ℝ → ℝ → ℝ → ℝ} (c : ℝ)
    (_hF : ContOnCube F) {s : ℝ} (_hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    sphereAvg (fun t u φ => c * F t u φ) s = c * sphereAvg F s := by
  unfold sphereAvg azimuthalAvg
  have h1 : ∀ u : ℝ, (1 / (2 * Real.pi)) * (∫ φ in (0 : ℝ)..(2 * Real.pi), c * F s u φ) =
      c * ((1 / (2 * Real.pi)) * ∫ φ in (0 : ℝ)..(2 * Real.pi), F s u φ) := fun u => by
    rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [h1]
  exact intervalIntegral.integral_const_mul c _

private lemma sphereAvg_const (c s : ℝ) :
    sphereAvg (fun _ _ _ => c) s = 2 * c := by
  unfold sphereAvg azimuthalAvg
  simp only [intervalIntegral.integral_const, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private theorem abs_alpha_trg_elim_sq_le {a r m : ℝ} (_hm : 0 ≤ m)
    (h : |8 * a - r| ≤ 4 * m) (hr_scale : ℝ) (hr_le : |r| ≤ 2 * |hr_scale|) :
    a ^ 2 ≤ (1 / 2 : ℝ) * m ^ 2 + (1 / 8 : ℝ) * hr_scale ^ 2 := by
  have h1 : |8 * a| ≤ 4 * m + |r| := by
    have := abs_sub_abs_le_abs_sub (8 * a) r
    linarith
  have h2 : 8 * |a| ≤ 4 * m + 2 * |hr_scale| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)] at h1
    linarith
  have h3 : |a| ≤ (1 / 2 : ℝ) * m + (1 / 4 : ℝ) * |hr_scale| := by linarith
  have h4 : a ^ 2 ≤ ((1 / 2 : ℝ) * m + (1 / 4 : ℝ) * |hr_scale|) ^ 2 := by
    rw [← sq_abs a]
    exact sq_le_sq' (by nlinarith [abs_nonneg a, abs_nonneg hr_scale]) h3
  have h5 : ((1 / 2 : ℝ) * m + (1 / 4 : ℝ) * |hr_scale|) ^ 2 ≤
      2 * ((1 / 2 : ℝ) * m) ^ 2 + 2 * ((1 / 4 : ℝ) * |hr_scale|) ^ 2 := by
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * m - (1 / 4 : ℝ) * |hr_scale|)]
  have h6 : 2 * ((1 / 2 : ℝ) * m) ^ 2 + 2 * ((1 / 4 : ℝ) * |hr_scale|) ^ 2 =
      (1 / 2 : ℝ) * m ^ 2 + (1 / 8 : ℝ) * hr_scale ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]; ring
  linarith

private theorem abs_trg_dt2_sq_le {t_term e_in r_out a_term s m : ℝ}
    (hs1 : -1 ≤ s) (hs2 : s ≤ 1) (_hm : 0 ≤ m)
    (heq : (1 + s ^ 2) * t_term = -(1 - s) * e_in - (1 - s) * r_out - 8 * s * a_term)
    (hein : |e_in| ≤ 2 * m) :
    t_term ^ 2 ≤ 48 * m ^ 2 + 12 * r_out ^ 2 + 192 * a_term ^ 2 := by
  have h1s : 1 ≤ 1 + s ^ 2 := by nlinarith [sq_nonneg s]
  have h1ms : |1 - s| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have hs_abs : |s| ≤ 1 := by rw [abs_le]; exact ⟨hs1, hs2⟩
  have htabs : |t_term| ≤ |(1 + s ^ 2) * t_term| := by
    rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < 1 + s ^ 2)]
    nlinarith [abs_nonneg t_term]
  have hrhs : |(1 + s ^ 2) * t_term| ≤ 4 * m + 2 * |r_out| + 8 * |a_term| := by
    rw [heq]
    have htri1 := abs_sub (-(1 - s) * e_in - (1 - s) * r_out) (8 * s * a_term)
    have htri2 := abs_sub (-(1 - s) * e_in) ((1 - s) * r_out)
    have ht1 : |-(1 - s) * e_in| ≤ 4 * m := by
      rw [abs_mul, abs_neg]
      calc |1 - s| * |e_in| ≤ 2 * (2 * m) :=
            mul_le_mul h1ms hein (abs_nonneg _) (by norm_num)
        _ = 4 * m := by ring
    have ht2 : |(1 - s) * r_out| ≤ 2 * |r_out| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right h1ms (abs_nonneg _)
    have ht3 : |8 * s * a_term| ≤ 8 * |a_term| := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      nlinarith [abs_nonneg a_term]
    linarith
  have hsq1 : t_term ^ 2 ≤ (4 * m + 2 * |r_out| + 8 * |a_term|) ^ 2 := by
    rw [← sq_abs t_term]
    exact sq_le_sq' (by nlinarith [abs_nonneg t_term, abs_nonneg r_out, abs_nonneg a_term])
      (le_trans htabs hrhs)
  have hsq2 : (4 * m + 2 * |r_out| + 8 * |a_term|) ^ 2 ≤
      3 * ((4 * m) ^ 2 + (2 * |r_out|) ^ 2 + (8 * |a_term|) ^ 2) := by
    nlinarith [sq_nonneg (4 * m - 2 * |r_out|), sq_nonneg (4 * m - 8 * |a_term|),
      sq_nonneg (2 * |r_out| - 8 * |a_term|)]
  have hsq3 : 3 * ((4 * m) ^ 2 + (2 * |r_out|) ^ 2 + (8 * |a_term|) ^ 2) =
      48 * m ^ 2 + 12 * r_out ^ 2 + 192 * a_term ^ 2 := by
    rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs]; ring
  linarith

private theorem w1L2Sq_alpha_trg_from_in_out
    {A T P Q E_in E_out : Spacetime4 → ℝ} {M_in M_out M_Q K_P : ℝ}
    (hMin : 0 ≤ M_in) (hMout : 0 ≤ M_out) (hMQ : 0 ≤ M_Q) (hKP : 0 ≤ K_P)
    (hA_c1 : ContDiffOn ℝ 1 A SelfSimilarDoubleCone)
    (hT_c2 : ContDiffOn ℝ 2 T SelfSimilarDoubleCone)
    (hP_c1 : ContDiffOn ℝ 1 P SelfSimilarDoubleCone)
    (hQ_c2 : ContDiffOn ℝ 2 Q SelfSimilarDoubleCone)
    (_hEin_c0 : ContinuousOn E_in SelfSimilarDoubleCone)
    (hEout_c0 : ContinuousOn E_out SelfSimilarDoubleCone)
    (hA_in : ∀ x ∈ IncomingNullCone, A x = 0)
    (hT_in : ∀ x ∈ IncomingNullCone, T x = 0)
    (hdtT_in : ∀ x ∈ IncomingNullCone, dtWithin T x = 0)
    (hEin_eq : ∀ x ∈ UnitRadiusDoubleConeSlice,
      E_in x = -(1 / 2 : ℝ) * (1 + x 0) ^ 2 * dt2Within T x - 4 * (1 + x 0) * dtWithin A x)
    (hEout_eq : ∀ x ∈ UnitRadiusDoubleConeSlice,
      E_out x = -(1 / 2 : ℝ) * (1 - x 0) ^ 2 * dt2Within T x + 4 * (1 - x 0) * dtWithin A x -
        (1 - x 0) * dtWithin P x - P x + dtWithin Q x - (1 / 2 : ℝ) * sphereLapWithin Q x)
    (hEin_lin : ∀ x ∈ UnitRadiusDoubleConeSlice, |E_in x| ≤ (1 + x 0) * M_in)
    (hEout_sup : ∀ x ∈ UnitRadiusDoubleConeSlice, |E_out x| ≤ M_out)
    (hdtQ_sup : ∀ x ∈ UnitRadiusDoubleConeSlice, |dtWithin Q x| ≤ M_Q)
    (hLapQ_sup : ∀ x ∈ UnitRadiusDoubleConeSlice, |sphereLapWithin Q x| ≤ M_Q)
    (hP_l2 : w1L2Sq P ≤ K_P)
    (hdtP_l2 : w1L2Sq (dtWithin P) ≤ K_P) :
    let E_tot := M_in ^ 2 + M_out ^ 2 + M_Q ^ 2 + K_P
    w1L2Sq (fun x => (1 - x 0) * dtWithin A x) ≤ 15 * E_tot ∧
    w1L2Sq A ≤ 60 * E_tot ∧
    w1L2Sq (dtWithin T) ≤ 20000 * E_tot ∧
    w1L2Sq T ≤ 80000 * E_tot := by
  intro E_tot
  have hEtot_nn : 0 ≤ E_tot := by dsimp [E_tot]; positivity
  have hdtA_c0 : ContinuousOn (dtWithin A) SelfSimilarDoubleCone :=
    (contDiffOn_dtWithin (n := 0) hA_c1).continuousOn
  have hdtT_c1 : ContDiffOn ℝ 1 (dtWithin T) SelfSimilarDoubleCone :=
    contDiffOn_dtWithin (n := 1) hT_c2
  have hdt2T_c0 : ContinuousOn (dt2Within T) SelfSimilarDoubleCone :=
    (contDiffOn_dt2Within (n := 0) hT_c2).continuousOn
  have hdtP_c0 : ContinuousOn (dtWithin P) SelfSimilarDoubleCone :=
    (contDiffOn_dtWithin (n := 0) hP_c1).continuousOn
  have hdtQ_c0 : ContinuousOn (dtWithin Q) SelfSimilarDoubleCone :=
    (contDiffOn_dtWithin (n := 0) (hQ_c2.of_le (by norm_num))).continuousOn
  have hLapQ_c0 : ContinuousOn (sphereLapWithin Q) SelfSimilarDoubleCone :=
    (contDiffOn_sphereLapWithin (n := 0) hQ_c2).continuousOn
  let R_out : Spacetime4 → ℝ := fun x =>
    E_out x + (1 - x 0) * dtWithin P x + P x - dtWithin Q x + (1 / 2 : ℝ) * sphereLapWithin Q x
  have hRout_c0 : ContinuousOn R_out SelfSimilarDoubleCone :=
    (((hEout_c0.add ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul hdtP_c0)).add
      hP_c1.continuousOn).sub hdtQ_c0).add (continuousOn_const.mul hLapQ_c0)
  let G_A : Spacetime4 → ℝ := fun x => (1 - x 0) * dtWithin A x
  have hGA_c0 : ContinuousOn G_A SelfSimilarDoubleCone :=
    (continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul hdtA_c0
  have hRout_l2 : w1L2Sq R_out ≤ 80 * (M_out ^ 2 + M_Q ^ 2 + K_P) := by
    have hpt : ∀ x ∈ UnitRadiusDoubleConeSlice,
        R_out x ^ 2 ≤ 5 * (E_out x ^ 2 + 4 * dtWithin P x ^ 2 + P x ^ 2 +
          dtWithin Q x ^ 2 + sphereLapWithin Q x ^ 2) := by
      intro x hx
      have hs1 : -1 ≤ x 0 := (abs_le.mp hx.2).1
      have hs2 : x 0 ≤ 1 := (abs_le.mp hx.2).2
      have h1ms : (1 - x 0) ^ 2 ≤ 4 := by nlinarith
      have hcs : R_out x ^ 2 ≤
          5 * (E_out x ^ 2 + ((1 - x 0) * dtWithin P x) ^ 2 + P x ^ 2 +
            (-dtWithin Q x) ^ 2 + ((1 / 2 : ℝ) * sphereLapWithin Q x) ^ 2) := by
        dsimp [R_out]
        nlinarith [sq_nonneg (E_out x - (1 - x 0) * dtWithin P x),
          sq_nonneg (E_out x - P x), sq_nonneg (E_out x + dtWithin Q x),
          sq_nonneg (E_out x - (1 / 2 : ℝ) * sphereLapWithin Q x),
          sq_nonneg ((1 - x 0) * dtWithin P x - P x),
          sq_nonneg ((1 - x 0) * dtWithin P x + dtWithin Q x),
          sq_nonneg ((1 - x 0) * dtWithin P x - (1 / 2 : ℝ) * sphereLapWithin Q x),
          sq_nonneg (P x + dtWithin Q x),
          sq_nonneg (P x - (1 / 2 : ℝ) * sphereLapWithin Q x),
          sq_nonneg (-dtWithin Q x - (1 / 2 : ℝ) * sphereLapWithin Q x)]
      have hterm1 : ((1 - x 0) * dtWithin P x) ^ 2 ≤ 4 * dtWithin P x ^ 2 := by
        rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1ms (sq_nonneg _)
      have hterm2 : (-dtWithin Q x) ^ 2 = dtWithin Q x ^ 2 := by ring
      have hterm3 : ((1 / 2 : ℝ) * sphereLapWithin Q x) ^ 2 ≤ sphereLapWithin Q x ^ 2 := by
        nlinarith [sq_nonneg (sphereLapWithin Q x)]
      linarith
    have hEout_l2 : w1L2Sq E_out ≤ 4 * M_out ^ 2 :=
      w1L2Sq_le_two_mul_sq_of_abs_le hMout hEout_c0 hEout_sup
    have hdtQ_l2 : w1L2Sq (dtWithin Q) ≤ 4 * M_Q ^ 2 :=
      w1L2Sq_le_two_mul_sq_of_abs_le hMQ hdtQ_c0 hdtQ_sup
    have hLapQ_l2 : w1L2Sq (sphereLapWithin Q) ≤ 4 * M_Q ^ 2 :=
      w1L2Sq_le_two_mul_sq_of_abs_le hMQ hLapQ_c0 hLapQ_sup
    have h_int : w1L2Sq R_out ≤
        5 * (w1L2Sq E_out + 4 * w1L2Sq (dtWithin P) + w1L2Sq P +
          w1L2Sq (dtWithin Q) + w1L2Sq (sphereLapWithin Q)) := by
      unfold w1L2Sq
      have hcube_l : ContOnCube (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) :=
        (ContOnCube.embed hRout_c0).pow 2
      have hcube_1 : ContOnCube (fun s u φ => E_out (unitRadiusEmbed s u φ) ^ 2) :=
        (ContOnCube.embed hEout_c0).pow 2
      have hcube_2 : ContOnCube (fun s u φ => dtWithin P (unitRadiusEmbed s u φ) ^ 2) :=
        (ContOnCube.embed hdtP_c0).pow 2
      have hcube_3 : ContOnCube (fun s u φ => P (unitRadiusEmbed s u φ) ^ 2) :=
        (ContOnCube.embed hP_c1.continuousOn).pow 2
      have hcube_4 : ContOnCube (fun s u φ => dtWithin Q (unitRadiusEmbed s u φ) ^ 2) :=
        (ContOnCube.embed hdtQ_c0).pow 2
      have hcube_5 : ContOnCube (fun s u φ => sphereLapWithin Q (unitRadiusEmbed s u φ) ^ 2) :=
        (ContOnCube.embed hLapQ_c0).pow 2
      have hi_l : IntervalIntegrable (sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2))
          MeasureTheory.volume (-1) 1 :=
        hcube_l.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      have hi_1 : IntervalIntegrable (sphereAvg (fun s u φ => E_out (unitRadiusEmbed s u φ) ^ 2))
          MeasureTheory.volume (-1) 1 :=
        hcube_1.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      have hi_2 : IntervalIntegrable (sphereAvg (fun s u φ => dtWithin P (unitRadiusEmbed s u φ) ^ 2))
          MeasureTheory.volume (-1) 1 :=
        hcube_2.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      have hi_3 : IntervalIntegrable (sphereAvg (fun s u φ => P (unitRadiusEmbed s u φ) ^ 2))
          MeasureTheory.volume (-1) 1 :=
        hcube_3.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      have hi_4 : IntervalIntegrable (sphereAvg (fun s u φ => dtWithin Q (unitRadiusEmbed s u φ) ^ 2))
          MeasureTheory.volume (-1) 1 :=
        hcube_4.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      have hi_5 : IntervalIntegrable (sphereAvg (fun s u φ => sphereLapWithin Q (unitRadiusEmbed s u φ) ^ 2))
          MeasureTheory.volume (-1) 1 :=
        hcube_5.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
      have h_rhs_eq :
          5 * ((∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => E_out (unitRadiusEmbed s u φ) ^ 2) s) +
            4 * (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => dtWithin P (unitRadiusEmbed s u φ) ^ 2) s) +
            (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => P (unitRadiusEmbed s u φ) ^ 2) s) +
            (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => dtWithin Q (unitRadiusEmbed s u φ) ^ 2) s) +
            (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => sphereLapWithin Q (unitRadiusEmbed s u φ) ^ 2) s)) =
          ∫ s in (-1 : ℝ)..1,
            5 * (sphereAvg (fun s u φ => E_out (unitRadiusEmbed s u φ) ^ 2) s +
              4 * sphereAvg (fun s u φ => dtWithin P (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => P (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => dtWithin Q (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => sphereLapWithin Q (unitRadiusEmbed s u φ) ^ 2) s) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add ((((hi_1.add (hi_2.const_mul 4)).add hi_3).add hi_4)) hi_5,
          intervalIntegral.integral_add (((hi_1.add (hi_2.const_mul 4)).add hi_3)) hi_4,
          intervalIntegral.integral_add ((hi_1.add (hi_2.const_mul 4))) hi_3,
          intervalIntegral.integral_add hi_1 (hi_2.const_mul 4),
          intervalIntegral.integral_const_mul]
      rw [h_rhs_eq]
      refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hi_l
        ((((hi_1.add (hi_2.const_mul 4)).add hi_3).add hi_4).add hi_5 |>.const_mul 5) fun s hs => ?_
      have hs_avg :
          5 * (sphereAvg (fun s u φ => E_out (unitRadiusEmbed s u φ) ^ 2) s +
            4 * sphereAvg (fun s u φ => dtWithin P (unitRadiusEmbed s u φ) ^ 2) s +
            sphereAvg (fun s u φ => P (unitRadiusEmbed s u φ) ^ 2) s +
            sphereAvg (fun s u φ => dtWithin Q (unitRadiusEmbed s u φ) ^ 2) s +
            sphereAvg (fun s u φ => sphereLapWithin Q (unitRadiusEmbed s u φ) ^ 2) s) =
          sphereAvg (fun s u φ =>
            5 * (E_out (unitRadiusEmbed s u φ) ^ 2 + 4 * dtWithin P (unitRadiusEmbed s u φ) ^ 2 +
              P (unitRadiusEmbed s u φ) ^ 2 + dtWithin Q (unitRadiusEmbed s u φ) ^ 2 +
              sphereLapWithin Q (unitRadiusEmbed s u φ) ^ 2)) s := by
        rw [← ContOnCube.sphereAvg_cmul 4 hcube_2 hs,
          ← ContOnCube.sphereAvg_add hcube_1 (hcube_2.cmul 4) hs,
          ← ContOnCube.sphereAvg_add (hcube_1.add (hcube_2.cmul 4)) hcube_3 hs,
          ← ContOnCube.sphereAvg_add ((hcube_1.add (hcube_2.cmul 4)).add hcube_3) hcube_4 hs,
          ← ContOnCube.sphereAvg_add (((hcube_1.add (hcube_2.cmul 4)).add hcube_3).add hcube_4) hcube_5 hs,
          ← ContOnCube.sphereAvg_cmul 5
            ((((hcube_1.add (hcube_2.cmul 4)).add hcube_3).add hcube_4).add hcube_5) hs]
      rw [hs_avg]
      exact ContOnCube.sphereAvg_mono hcube_l
        (((((hcube_1.add (hcube_2.cmul 4)).add hcube_3).add hcube_4).add hcube_5).cmul 5)
        hs fun u hu φ _hφ => hpt _ (unitRadiusEmbed_mem_unitSlice hs hu φ)
    linarith [hEout_l2, hdtQ_l2, hLapQ_l2, hP_l2, hdtP_l2,
      sq_nonneg M_out, sq_nonneg M_Q, hKP]
  have hGA_elim : ∀ x ∈ UnitRadiusDoubleConeSlice,
      |8 * G_A x - (1 + x 0) * R_out x| ≤ 4 * M_in := by
    refine abs_le_of_one_add_mul_le_on_unitSlice
      (((continuousOn_const.mul hGA_c0).sub
        ((continuousOn_const.add (contDiffOn_coord 0 0).continuousOn).mul hRout_c0))) ?_
    intro x hx
    have hmul : (1 + x 0) * (8 * G_A x - (1 + x 0) * R_out x) = -(1 - x 0) ^ 2 * E_in x := by
      dsimp [G_A, R_out]
      rw [hEin_eq x hx, hEout_eq x hx]
      ring
    rw [hmul, abs_mul, abs_neg, abs_pow]
    have h1ms : |1 - x 0| ≤ 2 := by
      rw [abs_le]; constructor <;> linarith [(abs_le.mp hx.2).1, (abs_le.mp hx.2).2]
    have h1ms_sq : |1 - x 0| ^ 2 ≤ 4 := by nlinarith [abs_nonneg (1 - x 0)]
    calc |1 - x 0| ^ 2 * |E_in x|
        ≤ 4 * ((1 + x 0) * M_in) :=
          mul_le_mul h1ms_sq (hEin_lin x hx) (abs_nonneg _) (by norm_num)
      _ = (1 + x 0) * (4 * M_in) := by ring
  have hGA_l2 : w1L2Sq G_A ≤ 2 * M_in ^ 2 + (1 / 8 : ℝ) * w1L2Sq R_out := by
    have hpt : ∀ x ∈ UnitRadiusDoubleConeSlice,
        G_A x ^ 2 ≤ (1 / 2 : ℝ) * M_in ^ 2 + (1 / 8 : ℝ) * R_out x ^ 2 := by
      intro x hx
      have h1ps : |1 + x 0| ≤ 2 := by
        rw [abs_le]; constructor <;> linarith [(abs_le.mp hx.2).1, (abs_le.mp hx.2).2]
      exact abs_alpha_trg_elim_sq_le hMin (hGA_elim x hx) (R_out x)
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right h1ps (abs_nonneg _))
    unfold w1L2Sq
    have hcube_l : ContOnCube (fun s u φ => G_A (unitRadiusEmbed s u φ) ^ 2) :=
      (ContOnCube.embed hGA_c0).pow 2
    have hcube_r : ContOnCube (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) :=
      (ContOnCube.embed hRout_c0).pow 2
    have hcube_c : ContOnCube (fun _ _ _ => (1 / 2 : ℝ) * M_in ^ 2) := ContOnCube.const _
    have hi_l : IntervalIntegrable (sphereAvg (fun s u φ => G_A (unitRadiusEmbed s u φ) ^ 2))
        MeasureTheory.volume (-1) 1 :=
      hcube_l.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    have hi_r : IntervalIntegrable (sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2))
        MeasureTheory.volume (-1) 1 :=
      hcube_r.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    have hi_c := intervalIntegrable_const (μ := MeasureTheory.volume) (a := (-1 : ℝ)) (b := 1)
      (c := M_in ^ 2)
    have h_rhs :
        2 * M_in ^ 2 + (1 / 8 : ℝ) * (∫ s in (-1 : ℝ)..1,
          sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) s) =
        ∫ s in (-1 : ℝ)..1,
          (M_in ^ 2 +
            (1 / 8 : ℝ) * sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) s) := by
      rw [intervalIntegral.integral_add hi_c (hi_r.const_mul (1 / 8)),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]; ring
    rw [h_rhs]
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hi_l
      (hi_c.add (hi_r.const_mul (1 / 8))) fun s hs => ?_
    have hs_avg :
        M_in ^ 2 +
          (1 / 8 : ℝ) * sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) s =
        sphereAvg (fun s u φ => (1 / 2 : ℝ) * M_in ^ 2 +
          (1 / 8 : ℝ) * R_out (unitRadiusEmbed s u φ) ^ 2) s := by
      have hc2 : M_in ^ 2 = sphereAvg (fun _ _ _ => (1 / 2 : ℝ) * M_in ^ 2) s := by
        rw [sphereAvg_const]; ring
      calc M_in ^ 2 + (1 / 8 : ℝ) * sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) s
          = sphereAvg (fun _ _ _ => (1 / 2 : ℝ) * M_in ^ 2) s +
              sphereAvg (fun s u φ => (1 / 8 : ℝ) * R_out (unitRadiusEmbed s u φ) ^ 2) s := by
            rw [← ContOnCube.sphereAvg_cmul (1 / 8) hcube_r hs, ← hc2]
        _ = sphereAvg (fun s u φ => (1 / 2 : ℝ) * M_in ^ 2 +
              (1 / 8 : ℝ) * R_out (unitRadiusEmbed s u φ) ^ 2) s :=
            (ContOnCube.sphereAvg_add hcube_c (hcube_r.cmul (1 / 8)) hs).symm
    rw [hs_avg]
    exact ContOnCube.sphereAvg_mono hcube_l (hcube_c.add (hcube_r.cmul (1 / 8))) hs
      fun u hu φ _hφ => hpt _ (unitRadiusEmbed_mem_unitSlice hs hu φ)
  have hGA_bound : w1L2Sq G_A ≤ 15 * E_tot := by
    dsimp [E_tot]; linarith [hGA_l2, hRout_l2, sq_nonneg M_in]
  have hA_l2 : w1L2Sq A ≤ 60 * E_tot := by
    have hH := w1_biweighted_hardy hA_c1 hA_in
    linarith [hH, hGA_bound]
  let G_T : Spacetime4 → ℝ := fun x => (1 - x 0) * dt2Within T x
  have hGT_c0 : ContinuousOn G_T SelfSimilarDoubleCone :=
    (continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul hdt2T_c0
  have hGT_l2 : w1L2Sq G_T ≤ 192 * M_in ^ 2 + 12 * w1L2Sq R_out + 192 * w1L2Sq G_A := by
    have hpt : ∀ x ∈ UnitRadiusDoubleConeSlice,
        G_T x ^ 2 ≤ 48 * M_in ^ 2 + 12 * R_out x ^ 2 + 192 * G_A x ^ 2 := by
      intro x hx
      have hs1 : -1 ≤ x 0 := (abs_le.mp hx.2).1
      have hs2 : x 0 ≤ 1 := (abs_le.mp hx.2).2
      have heq : (1 + x 0 ^ 2) * G_T x =
          -(1 - x 0) * E_in x - (1 - x 0) * R_out x - 8 * x 0 * G_A x := by
        dsimp [G_T, R_out, G_A]
        rw [hEin_eq x hx, hEout_eq x hx]
        ring
      have hein : |E_in x| ≤ 2 * M_in := by
        calc |E_in x| ≤ (1 + x 0) * M_in := hEin_lin x hx
          _ ≤ 2 * M_in := by nlinarith
      exact abs_trg_dt2_sq_le hs1 hs2 hMin heq hein
    unfold w1L2Sq
    have hcube_l : ContOnCube (fun s u φ => G_T (unitRadiusEmbed s u φ) ^ 2) :=
      (ContOnCube.embed hGT_c0).pow 2
    have hcube_r : ContOnCube (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) :=
      (ContOnCube.embed hRout_c0).pow 2
    have hcube_a : ContOnCube (fun s u φ => G_A (unitRadiusEmbed s u φ) ^ 2) :=
      (ContOnCube.embed hGA_c0).pow 2
    have hcube_c : ContOnCube (fun _ _ _ => (48 : ℝ) * M_in ^ 2) := ContOnCube.const _
    have hi_l : IntervalIntegrable (sphereAvg (fun s u φ => G_T (unitRadiusEmbed s u φ) ^ 2))
        MeasureTheory.volume (-1) 1 :=
      hcube_l.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    have hi_r : IntervalIntegrable (sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2))
        MeasureTheory.volume (-1) 1 :=
      hcube_r.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    have hi_a : IntervalIntegrable (sphereAvg (fun s u φ => G_A (unitRadiusEmbed s u φ) ^ 2))
        MeasureTheory.volume (-1) 1 :=
      hcube_a.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    have hi_c := intervalIntegrable_const (μ := MeasureTheory.volume) (a := (-1 : ℝ)) (b := 1)
      (c := (96 : ℝ) * M_in ^ 2)
    have h_rhs :
        192 * M_in ^ 2 +
          12 * (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) s) +
          192 * (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => G_A (unitRadiusEmbed s u φ) ^ 2) s) =
        ∫ s in (-1 : ℝ)..1,
          (96 * M_in ^ 2 +
            12 * sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) s +
            192 * sphereAvg (fun s u φ => G_A (unitRadiusEmbed s u φ) ^ 2) s) := by
      rw [intervalIntegral.integral_add (hi_c.add (hi_r.const_mul 12)) (hi_a.const_mul 192),
        intervalIntegral.integral_add hi_c (hi_r.const_mul 12),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      simp only [smul_eq_mul]; ring
    rw [h_rhs]
    refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hi_l
      ((hi_c.add (hi_r.const_mul 12)).add (hi_a.const_mul 192)) fun s hs => ?_
    have hs_avg :
        96 * M_in ^ 2 +
          12 * sphereAvg (fun s u φ => R_out (unitRadiusEmbed s u φ) ^ 2) s +
          192 * sphereAvg (fun s u φ => G_A (unitRadiusEmbed s u φ) ^ 2) s =
        sphereAvg (fun s u φ => 48 * M_in ^ 2 +
          12 * R_out (unitRadiusEmbed s u φ) ^ 2 + 192 * G_A (unitRadiusEmbed s u φ) ^ 2) s := by
      have hc2 : 96 * M_in ^ 2 = sphereAvg (fun _ _ _ => (48 : ℝ) * M_in ^ 2) s := by
        rw [sphereAvg_const]; ring
      rw [hc2, ← ContOnCube.sphereAvg_cmul 12 hcube_r hs,
        ← ContOnCube.sphereAvg_cmul 192 hcube_a hs,
        ← ContOnCube.sphereAvg_add hcube_c (hcube_r.cmul 12) hs,
        ← ContOnCube.sphereAvg_add (hcube_c.add (hcube_r.cmul 12)) (hcube_a.cmul 192) hs]
    rw [hs_avg]
    exact ContOnCube.sphereAvg_mono hcube_l
      ((hcube_c.add (hcube_r.cmul 12)).add (hcube_a.cmul 192)) hs
      fun u hu φ _hφ => hpt _ (unitRadiusEmbed_mem_unitSlice hs hu φ)
  have hdtT_l2 : w1L2Sq (dtWithin T) ≤ 20000 * E_tot := by
    have hH := w1_biweighted_hardy hdtT_c1 hdtT_in
    have hdt2_eq : w1L2Sq (fun x => (1 - x 0) * dtWithin (dtWithin T) x) = w1L2Sq G_T := by
      refine w1L2Sq_congr_unitSlice fun x _ => rfl
    rw [hdt2_eq] at hH
    have hgt_b : w1L2Sq G_T ≤ 5000 * E_tot := by
      dsimp [E_tot]
      linarith [hGT_l2, hRout_l2, hGA_bound, sq_nonneg M_in, sq_nonneg M_out, sq_nonneg M_Q, hKP]
    linarith [hH, hgt_b]
  have hT_l2 : w1L2Sq T ≤ 80000 * E_tot := by
    have hP : w1L2Sq T ≤ 4 * w1L2Sq (dtWithin T) :=
      w1_poincare_incoming (hT_c2.of_le (by norm_num)) hT_in
    linarith [hP, hdtT_l2]
  exact ⟨hGA_bound, hA_l2, hdtT_l2, hT_l2⟩

theorem exists_alpha_trg_quartic_bounds :
    ∃ C_at : ℝ, 1 ≤ C_at ∧
    ∀ {g : Spacetime4 → MetricTensor4} {ε B : ℝ},
      0 ≤ B → B ≤ (1 / 16 : ℝ) →
      (∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => g y μ ν) SelfSimilarDoubleCone) →
      IsVShiftDoubleNullVacuumMetric g →
      HasIncomingFGQuadrupoleData g ε →
      BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) B →
      let R := fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)
      w1L2Sq (dnAlpha R) ≤ C_at * B ^ 4 ∧
      w1L2Sq (fun x => (1 - x 0) * dtWithin (dnAlpha R) x) ≤ C_at * B ^ 4 ∧
      (∀ m : Fin 3, w1L2Sq (so3DerivWithin m (dnAlpha R)) ≤ C_at * B ^ 4) ∧
      (∀ m : Fin 3, w1L2Sq (fun x => (1 - x 0) * dtWithin (so3DerivWithin m (dnAlpha R)) x) ≤
        C_at * B ^ 4) ∧
      w1L2Sq (dnTrG R) ≤ C_at * B ^ 4 ∧
      w1L2Sq (dtWithin (dnTrG R)) ≤ C_at * B ^ 4 ∧
      (∀ m : Fin 3, w1L2Sq (so3DerivWithin m (dnTrG R)) ≤ C_at * B ^ 4) ∧
      (∀ m : Fin 3, w1L2Sq (dtWithin (so3DerivWithin m (dnTrG R))) ≤ C_at * B ^ 4) := by
  obtain ⟨C_E, M_pr, hCE1, hMpr1, _, hfp⟩ := exists_frame_proj_dric_bounds
  obtain ⟨C_sh, hCsh1, hsh⟩ := exists_psi_shift_quartic_bounds
  let C_at := 80000 * (2 * (6291456 * C_E) ^ 2 + (64 * C_E) ^ 2 + C_sh)
  have hCat1 : 1 ≤ C_at := by
    have h1 : (1 : ℝ) ≤ C_E ^ 2 := by nlinarith
    have h2 : 0 ≤ C_sh := by linarith
    dsimp [C_at]; nlinarith
  refine ⟨C_at, hCat1, ?_⟩
  intro g ε B hB0 hB16 hgC7 hg hIn hBk R
  have hR7 : IsVShiftDoubleNullLinearPerturbation 7 R :=
    isVShiftDoubleNullLinearPerturbation_remainder (by norm_num : 1 ≤ 7) ε hgC7 hg
  have hR2 : IsVShiftDoubleNullLinearPerturbation 2 R :=
    ⟨fun μ ν => (hR7.cn μ ν).of_le (by norm_num), hR7.symm, hR7.homog, hR7.null_in, hR7.orth_in⟩
  have hR3 : IsVShiftDoubleNullLinearPerturbation 3 R :=
    ⟨fun μ ν => (hR7.cn μ ν).of_le (by norm_num), hR7.symm, hR7.homog, hR7.null_in, hR7.orth_in⟩
  have hA_c7 : ContDiffOn ℝ 7 (dnAlpha R) SelfSimilarDoubleCone := contDiffOn_dnAlpha hR7.cn
  have hT_c7 : ContDiffOn ℝ 7 (dnTrG R) SelfSimilarDoubleCone := contDiffOn_dnTrG hR7.cn
  have hQ_c7 : ContDiffOn ℝ 7 (dnQvv R) SelfSimilarDoubleCone := contDiffOn_dnQvv hR7.cn
  have hPsiD_c6 : ContDiffOn ℝ 6 (dnPsiDiv R) SelfSimilarDoubleCone := contDiffOn_dnPsiDiv hR7.cn
  have h1f := remainder_frame_1jet_eq_zero_on_incomingNullCone ε
    (fun μ ν => (hgC7 μ ν).of_le (by norm_num)) hg hIn
  have hA_in : ∀ x ∈ IncomingNullCone, dnAlpha R x = 0 := fun x hx => (h1f x hx).1
  have hT_in : ∀ x ∈ IncomingNullCone, dnTrG R x = 0 := fun x hx => (h1f x hx).2.2.1
  have hdtT_in : ∀ x ∈ IncomingNullCone, dtWithin (dnTrG R) x = 0 := fun x hx =>
    (h1f x hx).2.2.2.2.2.2.2.1 0
  have hrem_in := remainder_ricci_incoming_vanishing ε hgC7 hg hIn
  have hfp_g := hfp g ε B hgC7 hg hBk hB16
  have hsh_g := hsh hB0 hB16 hgC7 hg hIn hBk
  let DR := linearizedRicciWithin SelfSimilarDoubleCone R
  let E_in_in : Spacetime4 → ℝ := fun x =>
    bilinearEval (DR x) (incomingNullGen x) (incomingNullGen x)
  let E_out_out : Spacetime4 → ℝ := fun x =>
    bilinearEval (DR x) (outgoingNullGen x) (outgoingNullGen x)
  let M := C_E * B ^ 2
  have hM0 : 0 ≤ M := by positivity
  have hQ_b : BoundedCkWithinRec 7 (dnQvv R) M := hfp_g.1
  have hEin_b : BoundedCkWithinRec 5 E_in_in M := hfp_g.2.1
  have hEout_b : BoundedCkWithinRec 5 E_out_out M := hfp_g.2.2.1
  have hEin_lin : ∀ x ∈ UnitRadiusDoubleConeSlice, |E_in_in x| ≤ (1 + x 0) * M :=
    abs_le_one_add_mul_on_unitSlice hM0 (hEin_b.contDiffOn.of_le (by norm_num))
      (fun x hxU hxI => (hrem_in x hxU hxI).1) (fun x hx => (hEin_b.pd 0).abs_le hx)
  have hLapQ_b : BoundedCkWithinRec 5 (sphereLapWithin (dnQvv R)) (98304 * M) :=
    hQ_b.sphereLap.mono (by norm_num [mul_assoc]; linarith)
  have hBase := w1L2Sq_alpha_trg_from_in_out
    hM0 hM0 (by positivity : 0 ≤ 98304 * M) (by positivity : 0 ≤ C_sh * B ^ 4)
    (hA_c7.of_le (by norm_num)) (hT_c7.of_le (by norm_num))
    (hPsiD_c6.of_le (by norm_num)) (hQ_c7.of_le (by norm_num))
    hEin_b.contDiffOn.continuousOn hEout_b.contDiffOn.continuousOn
    hA_in hT_in hdtT_in
    (fun x hx => linearizedRicciWithin_in_in_unit hR2 x hx)
    (fun x hx => linearizedRicciWithin_out_out_unit hR2 x hx)
    hEin_lin
    (fun x hx => hEout_b.abs_le hx)
    (fun x hx => le_trans ((hQ_b.pd 0).abs_le hx) (by linarith))
    (fun x hx => hLapQ_b.abs_le hx)
    hsh_g.2.2.2.1 hsh_g.2.2.2.2.1
  have hSO3 : ∀ m : Fin 3,
      let E_tot := (64 * M) ^ 2 + (64 * M) ^ 2 + (6291456 * M) ^ 2 + C_sh * B ^ 4
      w1L2Sq (fun x => (1 - x 0) * dtWithin (so3DerivWithin m (dnAlpha R)) x) ≤ 15 * E_tot ∧
      w1L2Sq (so3DerivWithin m (dnAlpha R)) ≤ 60 * E_tot ∧
      w1L2Sq (dtWithin (so3DerivWithin m (dnTrG R))) ≤ 20000 * E_tot ∧
      w1L2Sq (so3DerivWithin m (dnTrG R)) ≤ 80000 * E_tot := by
    intro m
    have hso3Ein_b : BoundedCkWithinRec 4 (so3DerivWithin m E_in_in) (64 * M) :=
      (hEin_b.so3 m).mono (by norm_num [mul_assoc]; linarith)
    have hso3Eout_b : BoundedCkWithinRec 4 (so3DerivWithin m E_out_out) (64 * M) :=
      (hEout_b.so3 m).mono (by norm_num [mul_assoc]; linarith)
    have hso3Q_b : BoundedCkWithinRec 6 (so3DerivWithin m (dnQvv R)) (256 * M) :=
      (hQ_b.so3 m).mono (by norm_num [mul_assoc]; linarith)
    have hLapso3Q_b : BoundedCkWithinRec 4 (sphereLapWithin (so3DerivWithin m (dnQvv R)))
        (6291456 * M) :=
      hso3Q_b.sphereLap.mono (by norm_num [mul_assoc]; linarith)
    have hso3Ein_lin : ∀ x ∈ UnitRadiusDoubleConeSlice,
        |so3DerivWithin m E_in_in x| ≤ (1 + x 0) * (64 * M) :=
      abs_le_one_add_mul_on_unitSlice (by positivity)
        (hso3Ein_b.contDiffOn.of_le (by norm_num))
        (fun x hxU hxI => (hrem_in x hxU hxI).2.2.1 m)
        (fun x hx => (hso3Ein_b.pd 0).abs_le hx)
    have hso3A_c2 : ContDiffOn ℝ 2 (so3DerivWithin m (dnAlpha R)) SelfSimilarDoubleCone :=
      contDiffOn_so3DerivWithin (n := 2) m (hA_c7.of_le (by norm_num))
    have hso3T_c3 : ContDiffOn ℝ 3 (so3DerivWithin m (dnTrG R)) SelfSimilarDoubleCone :=
      contDiffOn_so3DerivWithin (n := 3) m (hT_c7.of_le (by norm_num))
    have hso3P_c2 : ContDiffOn ℝ 2 (so3DerivWithin m (dnPsiDiv R)) SelfSimilarDoubleCone :=
      contDiffOn_so3DerivWithin (n := 2) m (hPsiD_c6.of_le (by norm_num))
    have hso3Q_c3 : ContDiffOn ℝ 3 (so3DerivWithin m (dnQvv R)) SelfSimilarDoubleCone :=
      contDiffOn_so3DerivWithin (n := 3) m (hQ_c7.of_le (by norm_num))
    have hso3A_in : ∀ x ∈ IncomingNullCone, so3DerivWithin m (dnAlpha R) x = 0 :=
      fun x hx => so3DerivWithin_eq_zero_on_incomingNullCone m (hA_c7.of_le (by norm_num)) hA_in hx
    have hso3T_in : ∀ x ∈ IncomingNullCone, so3DerivWithin m (dnTrG R) x = 0 :=
      fun x hx => so3DerivWithin_eq_zero_on_incomingNullCone m (hT_c7.of_le (by norm_num)) hT_in hx
    have hdtso3T_in : ∀ x ∈ IncomingNullCone, dtWithin (so3DerivWithin m (dnTrG R)) x = 0 := by
      intro x hx
      unfold dtWithin
      rw [← so3DerivWithin_comm_dt m (hT_c7.of_le (by norm_num)) x
        (incomingNullCone_subset_selfSimilarDoubleCone hx)]
      exact so3DerivWithin_eq_zero_on_incomingNullCone m
        (contDiffOn_dtWithin (n := 1) (hT_c7.of_le (by norm_num))) hdtT_in hx
    have hso3_in_eq : ∀ x ∈ UnitRadiusDoubleConeSlice,
        so3DerivWithin m E_in_in x =
          -(1 / 2 : ℝ) * (1 + x 0) ^ 2 * dt2Within (so3DerivWithin m (dnTrG R)) x -
            4 * (1 + x 0) * dtWithin (so3DerivWithin m (dnAlpha R)) x := by
      intro x hx
      have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
      have hcongr := so3DerivWithin_congr_unitSlice m
        (hEin_b.contDiffOn.of_le (by norm_num))
        (((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 1 0)).pow 2)).mul
            ((contDiffOn_dt2Within (n := 1) (hT_c7.of_le (by norm_num))).of_le (by norm_num))).sub
          ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 1 0))).mul
            ((contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num))).of_le (by norm_num))))
        (fun y hy => linearizedRicciWithin_in_in_unit hR2 y hy) x hx
      rw [hcongr]
      rw [so3DerivWithin_sub m
        ((contDiffOn_const.mul ((contDiffOn_const.add (contDiffOn_coord 1 0)).pow 2)).mul
          ((contDiffOn_dt2Within (n := 1) (hT_c7.of_le (by norm_num))).of_le (by norm_num)))
        ((contDiffOn_const.mul (contDiffOn_const.add (contDiffOn_coord 1 0))).mul
          ((contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num))).of_le (by norm_num))) hx_cone]
      have h1 := so3DerivWithin_x0_poly_mul m
        (P := fun s => -(1 / 2 : ℝ) * (1 + s) ^ 2)
        ((contDiff_const.mul ((contDiff_const.add contDiff_id).pow 2)))
        ((contDiffOn_dt2Within (n := 1) (hT_c7.of_le (by norm_num))).of_le (by norm_num)) hx_cone
      have h2 := so3DerivWithin_x0_poly_mul m
        (P := fun s => (4 : ℝ) * (1 + s))
        (contDiff_const.mul (contDiff_const.add contDiff_id))
        ((contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num))).of_le (by norm_num)) hx_cone
      change so3DerivWithin m (fun y => (-(1 / 2 : ℝ) * (1 + y 0) ^ 2) * dt2Within (dnTrG R) y) x -
        so3DerivWithin m (fun y => (4 * (1 + y 0)) * dtWithin (dnAlpha R) y) x = _
      rw [h1, h2, so3DerivWithin_comm_dt2 m (hT_c7.of_le (by norm_num)) x hx_cone]
      unfold dtWithin
      rw [so3DerivWithin_comm_dt m (hA_c7.of_le (by norm_num)) x hx_cone]
    have hso3_out_eq : ∀ x ∈ UnitRadiusDoubleConeSlice,
        so3DerivWithin m E_out_out x =
          -(1 / 2 : ℝ) * (1 - x 0) ^ 2 * dt2Within (so3DerivWithin m (dnTrG R)) x +
            4 * (1 - x 0) * dtWithin (so3DerivWithin m (dnAlpha R)) x -
            (1 - x 0) * dtWithin (so3DerivWithin m (dnPsiDiv R)) x -
            so3DerivWithin m (dnPsiDiv R) x +
            dtWithin (so3DerivWithin m (dnQvv R)) x -
            (1 / 2 : ℝ) * sphereLapWithin (so3DerivWithin m (dnQvv R)) x := by
      intro x hx
      have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
      have hT1 : ContDiffOn ℝ 1 (fun y => -(1 / 2 : ℝ) * (1 - y 0) ^ 2 * dt2Within (dnTrG R) y)
          SelfSimilarDoubleCone :=
        (contDiffOn_const.mul ((contDiffOn_const.sub (contDiffOn_coord 1 0)).pow 2)).mul
          ((contDiffOn_dt2Within (n := 1) (hT_c7.of_le (by norm_num))).of_le (by norm_num))
      have hT2 : ContDiffOn ℝ 1 (fun y => 4 * (1 - y 0) * dtWithin (dnAlpha R) y)
          SelfSimilarDoubleCone :=
        (contDiffOn_const.mul (contDiffOn_const.sub (contDiffOn_coord 1 0))).mul
          ((contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num))).of_le (by norm_num))
      have hT3 : ContDiffOn ℝ 1 (fun y => (1 - y 0) * dtWithin (dnPsiDiv R) y)
          SelfSimilarDoubleCone :=
        (contDiffOn_const.sub (contDiffOn_coord 1 0)).mul
          ((contDiffOn_dtWithin (n := 1) (hPsiD_c6.of_le (by norm_num))).of_le (by norm_num))
      have hT4 : ContDiffOn ℝ 1 (dnPsiDiv R) SelfSimilarDoubleCone := hPsiD_c6.of_le (by norm_num)
      have hT5 : ContDiffOn ℝ 1 (dtWithin (dnQvv R)) SelfSimilarDoubleCone :=
        (contDiffOn_dtWithin (n := 1) (hQ_c7.of_le (by norm_num))).of_le (by norm_num)
      have hT6 : ContDiffOn ℝ 1 (fun y => (1 / 2 : ℝ) * sphereLapWithin (dnQvv R) y)
          SelfSimilarDoubleCone :=
        contDiffOn_const.mul ((contDiffOn_sphereLapWithin (n := 1) (hQ_c7.of_le (by norm_num))).of_le (by norm_num))
      have hcongr := so3DerivWithin_congr_unitSlice m
        (hEout_b.contDiffOn.of_le (by norm_num))
        (((((hT1.add hT2).sub hT3).sub hT4).add hT5).sub hT6)
        (fun y hy => linearizedRicciWithin_out_out_unit hR2 y hy) x hx
      rw [hcongr,
        so3DerivWithin_sub m ((((hT1.add hT2).sub hT3).sub hT4).add hT5) hT6 hx_cone,
        so3DerivWithin_add m (((hT1.add hT2).sub hT3).sub hT4) hT5 hx_cone,
        so3DerivWithin_sub m ((hT1.add hT2).sub hT3) hT4 hx_cone,
        so3DerivWithin_sub m (hT1.add hT2) hT3 hx_cone,
        so3DerivWithin_add m hT1 hT2 hx_cone]
      have h1 := so3DerivWithin_x0_poly_mul m
        (P := fun s => -(1 / 2 : ℝ) * (1 - s) ^ 2)
        (contDiff_const.mul ((contDiff_const.sub contDiff_id).pow 2))
        ((contDiffOn_dt2Within (n := 1) (hT_c7.of_le (by norm_num))).of_le (by norm_num)) hx_cone
      have h2 := so3DerivWithin_x0_poly_mul m
        (P := fun s => (4 : ℝ) * (1 - s))
        (contDiff_const.mul (contDiff_const.sub contDiff_id))
        ((contDiffOn_dtWithin (n := 1) (hA_c7.of_le (by norm_num))).of_le (by norm_num)) hx_cone
      have h3 := so3DerivWithin_x0_poly_mul m
        (P := fun s => (1 - s))
        (contDiff_const.sub contDiff_id)
        ((contDiffOn_dtWithin (n := 1) (hPsiD_c6.of_le (by norm_num))).of_le (by norm_num)) hx_cone
      have h6 : so3DerivWithin m (fun y => (1 / 2 : ℝ) * sphereLapWithin (dnQvv R) y) x =
          (1 / 2 : ℝ) * sphereLapWithin (so3DerivWithin m (dnQvv R)) x := by
        rw [so3DerivWithin_x0_poly_mul m (P := fun _ => (1 / 2 : ℝ)) contDiff_const
          ((contDiffOn_sphereLapWithin (n := 1) (hQ_c7.of_le (by norm_num))).of_le (by norm_num)) hx_cone,
          so3DerivWithin_comm_sphereLapWithin m (hQ_c7.of_le (by norm_num)) x hx_cone]
      change so3DerivWithin m (fun y => (-(1 / 2 : ℝ) * (1 - y 0) ^ 2) * dt2Within (dnTrG R) y) x +
        so3DerivWithin m (fun y => (4 * (1 - y 0)) * dtWithin (dnAlpha R) y) x -
        so3DerivWithin m (fun y => (1 - y 0) * dtWithin (dnPsiDiv R) y) x -
        so3DerivWithin m (dnPsiDiv R) x +
        so3DerivWithin m (dtWithin (dnQvv R)) x -
        so3DerivWithin m (fun y => (1 / 2 : ℝ) * sphereLapWithin (dnQvv R) y) x = _
      rw [h1, h2, h3, h6, so3DerivWithin_comm_dt2 m (hT_c7.of_le (by norm_num)) x hx_cone]
      unfold dtWithin
      rw [so3DerivWithin_comm_dt m (hA_c7.of_le (by norm_num)) x hx_cone,
        so3DerivWithin_comm_dt m (hPsiD_c6.of_le (by norm_num)) x hx_cone,
        so3DerivWithin_comm_dt m (hQ_c7.of_le (by norm_num)) x hx_cone]
    exact w1L2Sq_alpha_trg_from_in_out
      (by positivity : 0 ≤ 64 * M) (by positivity : 0 ≤ 64 * M)
      (by positivity : 0 ≤ 6291456 * M) (by positivity : 0 ≤ C_sh * B ^ 4)
      (hso3A_c2.of_le (by norm_num)) (hso3T_c3.of_le (by norm_num))
      (hso3P_c2.of_le (by norm_num)) (hso3Q_c3.of_le (by norm_num))
      hso3Ein_b.contDiffOn.continuousOn hso3Eout_b.contDiffOn.continuousOn
      hso3A_in hso3T_in hdtso3T_in hso3_in_eq hso3_out_eq hso3Ein_lin
      (fun x hx => hso3Eout_b.abs_le hx)
      (fun x hx => le_trans ((hso3Q_b.pd 0).abs_le hx) (by linarith))
      (fun x hx => hLapso3Q_b.abs_le hx)
      (hsh_g.2.2.2.2.2.1 m) (hsh_g.2.2.2.2.2.2.1 m)
  have hE1_le : M ^ 2 + M ^ 2 + (98304 * M) ^ 2 + C_sh * B ^ 4 ≤
      (2 * (6291456 * C_E) ^ 2 + (64 * C_E) ^ 2 + C_sh) * B ^ 4 := by
    have h1 : M ^ 2 + M ^ 2 + (98304 * M) ^ 2 = (2 + 98304 ^ 2) * (C_E ^ 2 * B ^ 4) := by
      dsimp [M]; ring
    have h2 : (2 * (6291456 * C_E) ^ 2 + (64 * C_E) ^ 2 + C_sh) * B ^ 4 =
        (2 * 6291456 ^ 2 + 64 ^ 2) * (C_E ^ 2 * B ^ 4) + C_sh * B ^ 4 := by ring
    have hCE2_nn : 0 ≤ C_E ^ 2 * B ^ 4 := by positivity
    linarith
  have hE2_le : (64 * M) ^ 2 + (64 * M) ^ 2 + (6291456 * M) ^ 2 + C_sh * B ^ 4 ≤
      (2 * (6291456 * C_E) ^ 2 + (64 * C_E) ^ 2 + C_sh) * B ^ 4 := by
    have h1 : (64 * M) ^ 2 + (64 * M) ^ 2 + (6291456 * M) ^ 2 =
        (2 * 64 ^ 2 + 6291456 ^ 2) * (C_E ^ 2 * B ^ 4) := by dsimp [M]; ring
    have h2 : (2 * (6291456 * C_E) ^ 2 + (64 * C_E) ^ 2 + C_sh) * B ^ 4 =
        (2 * 6291456 ^ 2 + 64 ^ 2) * (C_E ^ 2 * B ^ 4) + C_sh * B ^ 4 := by ring
    have hCE2_nn : 0 ≤ C_E ^ 2 * B ^ 4 := by positivity
    linarith
  have hE_nn : 0 ≤ (2 * (6291456 * C_E) ^ 2 + (64 * C_E) ^ 2 + C_sh) * B ^ 4 := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [C_at]; linarith [hBase.2.1, hE1_le, hE_nn]
  · dsimp [C_at]; linarith [hBase.1, hE1_le, hE_nn]
  · intro m; dsimp [C_at]; linarith [(hSO3 m).2.1, hE2_le, hE_nn]
  · intro m; dsimp [C_at]; linarith [(hSO3 m).1, hE2_le, hE_nn]
  · dsimp [C_at]; linarith [hBase.2.2.2, hE1_le, hE_nn]
  · dsimp [C_at]; linarith [hBase.2.2.1, hE1_le, hE_nn]
  · intro m; dsimp [C_at]; linarith [(hSO3 m).2.2.2, hE2_le, hE_nn]
  · intro m; dsimp [C_at]; linarith [(hSO3 m).2.2.1, hE2_le, hE_nn]

/-! ### Section 4: Spin-2 shear `dnGamma` quartic bound and full remainder `W₁` `L²` bound -/

private lemma sq_sum9_le (a1 a2 a3 a4 a5 a6 a7 a8 a9 : ℝ) :
    (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) ^ 2 ≤
      9 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2 + a7 ^ 2 + a8 ^ 2 + a9 ^ 2) := by
  have h : (a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9) ^ 2 ≤
      3 * ((a1 + a2 + a3) ^ 2 + (a4 + a5 + a6) ^ 2 + (a7 + a8 + a9) ^ 2) := by
    nlinarith [sq_nonneg ((a1 + a2 + a3) - (a4 + a5 + a6)),
      sq_nonneg ((a1 + a2 + a3) - (a7 + a8 + a9)),
      sq_nonneg ((a4 + a5 + a6) - (a7 + a8 + a9))]
  have h1 : (a1 + a2 + a3) ^ 2 ≤ 3 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) := by
    nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a2 - a3)]
  have h2 : (a4 + a5 + a6) ^ 2 ≤ 3 * (a4 ^ 2 + a5 ^ 2 + a6 ^ 2) := by
    nlinarith [sq_nonneg (a4 - a5), sq_nonneg (a4 - a6), sq_nonneg (a5 - a6)]
  have h3 : (a7 + a8 + a9) ^ 2 ≤ 3 * (a7 ^ 2 + a8 ^ 2 + a9 ^ 2) := by
    nlinarith [sq_nonneg (a7 - a8), sq_nonneg (a7 - a9), sq_nonneg (a8 - a9)]
  linarith

private lemma abs_unitSlice_coord_le_one {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice)
    (α : Fin 4) : |x α| ≤ 1 := by
  fin_cases α
  · exact hx.2
  · have hsq : x 1 ^ 2 ≤ 1 := by
      have := hx.1; unfold spatialRadiusSq at this
      nlinarith [sq_nonneg (x 2), sq_nonneg (x 3)]
    rw [← Real.sqrt_sq_eq_abs]; calc Real.sqrt (_ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
      _ = 1 := Real.sqrt_one
  · have hsq : x 2 ^ 2 ≤ 1 := by
      have := hx.1; unfold spatialRadiusSq at this
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 3)]
    rw [← Real.sqrt_sq_eq_abs]; calc Real.sqrt (_ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
      _ = 1 := Real.sqrt_one
  · have hsq : x 3 ^ 2 ≤ 1 := by
      have := hx.1; unfold spatialRadiusSq at this
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2)]
    rw [← Real.sqrt_sq_eq_abs]; calc Real.sqrt (_ ^ 2) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq
      _ = 1 := Real.sqrt_one

private lemma abs_duCovec_le_one_on_unitSlice {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice)
    (μ : Fin 4) : |duCovec x μ| ≤ 1 := by
  have hr : spatialRadius x = 1 := by unfold spatialRadius; rw [hx.1, Real.sqrt_one]
  unfold duCovec
  fin_cases μ
  · simp [fin4Select]; norm_num
  · have := abs_unitSlice_coord_le_one hx 1
    simp [fin4Select, hr, abs_div]; linarith
  · have := abs_unitSlice_coord_le_one hx 2
    simp [fin4Select, hr, abs_div]; linarith
  · have := abs_unitSlice_coord_le_one hx 3
    simp [fin4Select, hr, abs_div]; linarith

private lemma abs_dvCovec_le_one_on_unitSlice {x : Spacetime4} (hx : x ∈ UnitRadiusDoubleConeSlice)
    (μ : Fin 4) : |dvCovec x μ| ≤ 1 := by
  have hr : spatialRadius x = 1 := by unfold spatialRadius; rw [hx.1, Real.sqrt_one]
  unfold dvCovec
  fin_cases μ
  · simp [fin4Select]; norm_num
  · have := abs_unitSlice_coord_le_one hx 1
    simp [fin4Select, hr, abs_div]; linarith
  · have := abs_unitSlice_coord_le_one hx 2
    simp [fin4Select, hr, abs_div]; linarith
  · have := abs_unitSlice_coord_le_one hx 3
    simp [fin4Select, hr, abs_div]; linarith

private lemma abs_sphereProjVec_le_two_on_unitSlice {x : Spacetime4}
    (hx : x ∈ UnitRadiusDoubleConeSlice) (i j : Fin 3) :
    |sphereProjVec i x j.succ| ≤ 2 := by
  unfold sphereProjVec
  have h1 := abs_unitSlice_coord_le_one hx i.succ
  have h2 := abs_unitSlice_coord_le_one hx j.succ
  have hprod : |x i.succ * x j.succ| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg (x i.succ), abs_nonneg (x j.succ)]
  simp only [hx.1, div_one, Fin.succ_ne_zero, ↓reduceIte]
  split_ifs
  · rw [abs_le] at hprod ⊢; constructor <;> linarith
  · rw [abs_le] at hprod ⊢; constructor <;> linarith

private lemma subinterval_integral_le_w1L2Sq {F : Spacetime4 → ℝ}
    (hF : ContinuousOn F SelfSimilarDoubleCone) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s) ≤
      w1L2Sq F := by
  have hcube : ContOnCube (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) :=
    (ContOnCube.embed hF).pow 2
  have hcont : ContinuousOn (sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2))
      (Set.Icc (-1 : ℝ) 1) := hcube.continuousOn_sphereAvg
  have hi1 : IntervalIntegrable (sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2))
      MeasureTheory.volume (-1) (-1 + δ) :=
    (hcont.mono (Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable_of_Icc (by linarith)
  have hi2 : IntervalIntegrable (sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2))
      MeasureTheory.volume (-1 + δ) 1 :=
    (hcont.mono (Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable_of_Icc (by linarith)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hnn : 0 ≤ ∫ s in (-1 : ℝ)..(-1 + δ),
      sphereAvg (fun t u φ => F (unitRadiusEmbed t u φ) ^ 2) s :=
    intervalIntegral.integral_nonneg (by linarith) fun s hs =>
      hcube.sphereAvg_nonneg ⟨hs.1, by linarith [hs.2]⟩ fun _ _ _ _ => sq_nonneg _
  unfold w1L2Sq
  linarith

private lemma w1L2Sq_remainder_le_five_sectors
    {R : Spacetime4 → MetricTensor4}
    (hR7 : IsVShiftDoubleNullLinearPerturbation 7 R) (μ ν : Fin 4) :
    w1L2Sq (fun x => R x μ ν) ≤
      5 * (64 * w1L2Sq (dnAlpha R) + w1L2Sq (dnQvv R) +
        12 * (∑ i : Fin 3, w1L2Sq (dnShift R i)) +
        81 * w1L2Sq (dnTrG R) +
        9 * (∑ k : Fin 3, ∑ i : Fin 3, w1L2Sq (dnGamma R k i))) := by
  have hA_c7 : ContDiffOn ℝ 7 (dnAlpha R) SelfSimilarDoubleCone := contDiffOn_dnAlpha hR7.cn
  have hQ_c7 : ContDiffOn ℝ 7 (dnQvv R) SelfSimilarDoubleCone := contDiffOn_dnQvv hR7.cn
  have hS_c7 : ∀ i : Fin 3, ContDiffOn ℝ 7 (dnShift R i) SelfSimilarDoubleCone :=
    fun i => contDiffOn_dnShift hR7.cn i
  have hT_c7 : ContDiffOn ℝ 7 (dnTrG R) SelfSimilarDoubleCone := contDiffOn_dnTrG hR7.cn
  have hG_c7 : ∀ k i : Fin 3, ContDiffOn ℝ 7 (dnGamma R k i) SelfSimilarDoubleCone :=
    fun k i => contDiffOn_dnGamma hR7.cn k i
  have hpt_R : ∀ x ∈ UnitRadiusDoubleConeSlice,
      (R x μ ν) ^ 2 ≤
        5 * (64 * dnAlpha R x ^ 2 + dnQvv R x ^ 2 +
          12 * (∑ i : Fin 3, dnShift R i x ^ 2) +
          81 * dnTrG R x ^ 2 +
          9 * (∑ k : Fin 3, ∑ i : Fin 3, dnGamma R k i x ^ 2)) := by
    intro x hx
    have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
    have h5 := congrArg (fun M : MetricTensor4 => M μ ν) (perturbation_eq_five_sectors hR7 hx_cone)
    simp only [Matrix.add_apply] at h5
    rw [h5]
    have hdu_μ := abs_duCovec_le_one_on_unitSlice hx μ
    have hdu_ν := abs_duCovec_le_one_on_unitSlice hx ν
    have hdv_μ := abs_dvCovec_le_one_on_unitSlice hx μ
    have hdv_ν := abs_dvCovec_le_one_on_unitSlice hx ν
    have hA_t : (sectorAlpha (dnAlpha R) x μ ν) ^ 2 ≤ 64 * dnAlpha R x ^ 2 := by
      unfold sectorAlpha; simp only [Matrix.of_apply]
      have habs : |(-4 : ℝ) * ((duCovec x μ * dvCovec x ν + dvCovec x μ * duCovec x ν) * dnAlpha R x)| ≤
          8 * |dnAlpha R x| := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have hsum : |duCovec x μ * dvCovec x ν + dvCovec x μ * duCovec x ν| ≤ 2 := by
          have htri := abs_add_le (duCovec x μ * dvCovec x ν) (dvCovec x μ * duCovec x ν)
          rw [abs_mul, abs_mul] at htri
          nlinarith [abs_nonneg (duCovec x μ), abs_nonneg (dvCovec x ν),
            abs_nonneg (dvCovec x μ), abs_nonneg (duCovec x ν)]
        nlinarith [abs_nonneg (dnAlpha R x)]
      calc ((-4 : ℝ) * ((duCovec x μ * dvCovec x ν + dvCovec x μ * duCovec x ν) * dnAlpha R x)) ^ 2
          = |(-4 : ℝ) * ((duCovec x μ * dvCovec x ν + dvCovec x μ * duCovec x ν) * dnAlpha R x)| ^ 2 :=
            (sq_abs _).symm
        _ ≤ (8 * |dnAlpha R x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 64 * dnAlpha R x ^ 2 := by rw [mul_pow, sq_abs]; ring
    have hQ_t : (sectorQvv (dnQvv R) x μ ν) ^ 2 ≤ dnQvv R x ^ 2 := by
      unfold sectorQvv; simp only [Matrix.of_apply]
      have habs : |(dvCovec x μ * dvCovec x ν) * dnQvv R x| ≤ |dnQvv R x| := by
        rw [abs_mul, abs_mul]
        calc |dvCovec x μ| * |dvCovec x ν| * |dnQvv R x|
            ≤ 1 * 1 * |dnQvv R x| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul hdv_μ hdv_ν (abs_nonneg _) (by norm_num)) (abs_nonneg _)
          _ = |dnQvv R x| := by ring
      calc ((dvCovec x μ * dvCovec x ν) * dnQvv R x) ^ 2
          = |(dvCovec x μ * dvCovec x ν) * dnQvv R x| ^ 2 := (sq_abs _).symm
        _ ≤ |dnQvv R x| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = dnQvv R x ^ 2 := sq_abs _
    have hS_t : (sectorShift (dnShift R) x μ ν) ^ 2 ≤ 12 * ∑ i : Fin 3, dnShift R i x ^ 2 := by
      unfold sectorShift; simp only [Matrix.of_apply]
      have habs : |∑ i : Fin 3, ((if i.succ = ν then (1 : ℝ) else 0) * (dvCovec x μ * (-dnShift R i x)) +
          (if i.succ = μ then (1 : ℝ) else 0) * (dvCovec x ν * (-dnShift R i x)))| ≤
          ∑ i : Fin 3, 2 * |dnShift R i x| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => ?_)
        have htri := abs_add_le
          ((if i.succ = ν then (1 : ℝ) else 0) * (dvCovec x μ * (-dnShift R i x)))
          ((if i.succ = μ then (1 : ℝ) else 0) * (dvCovec x ν * (-dnShift R i x)))
        have h1 : |(if i.succ = ν then (1 : ℝ) else 0) * (dvCovec x μ * (-dnShift R i x))| ≤ |dnShift R i x| := by
          split_ifs <;> simp [abs_mul]
          nlinarith [abs_nonneg (dnShift R i x)]
        have h2 : |(if i.succ = μ then (1 : ℝ) else 0) * (dvCovec x ν * (-dnShift R i x))| ≤ |dnShift R i x| := by
          split_ifs <;> simp [abs_mul]
          nlinarith [abs_nonneg (dnShift R i x)]
        linarith
      have hsq1 : (∑ i : Fin 3, ((if i.succ = ν then (1 : ℝ) else 0) * (dvCovec x μ * (-dnShift R i x)) +
          (if i.succ = μ then (1 : ℝ) else 0) * (dvCovec x ν * (-dnShift R i x)))) ^ 2 ≤
          (∑ i : Fin 3, 2 * |dnShift R i x|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsq2 : (∑ i : Fin 3, 2 * |dnShift R i x|) ^ 2 ≤ 12 * ∑ i : Fin 3, dnShift R i x ^ 2 := by
        simp only [Fin.sum_univ_three]
        have hcs : (2 * |dnShift R 0 x| + 2 * |dnShift R 1 x| + 2 * |dnShift R 2 x|) ^ 2 ≤
            3 * ((2 * |dnShift R 0 x|) ^ 2 + (2 * |dnShift R 1 x|) ^ 2 + (2 * |dnShift R 2 x|) ^ 2) := by
          nlinarith [sq_nonneg (2 * |dnShift R 0 x| - 2 * |dnShift R 1 x|),
            sq_nonneg (2 * |dnShift R 0 x| - 2 * |dnShift R 2 x|),
            sq_nonneg (2 * |dnShift R 1 x| - 2 * |dnShift R 2 x|)]
        have hrw : 3 * ((2 * |dnShift R 0 x|) ^ 2 + (2 * |dnShift R 1 x|) ^ 2 + (2 * |dnShift R 2 x|) ^ 2) =
            12 * (dnShift R 0 x ^ 2 + dnShift R 1 x ^ 2 + dnShift R 2 x ^ 2) := by
          rw [mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]; ring
        linarith
      exact le_trans hsq1 hsq2
    have hT_t : (sectorTrG (dnTrG R) x μ ν) ^ 2 ≤ 81 * dnTrG R x ^ 2 := by
      unfold sectorTrG; simp only [Matrix.of_apply]
      have habs : |∑ i : Fin 3, ∑ j : Fin 3,
          (if i.succ = μ then (1 : ℝ) else 0) * (if j.succ = ν then (1 : ℝ) else 0) *
            ((1 / 2 : ℝ) * (dnTrG R x * sphereProjVec i x j.succ))| ≤
          9 * |dnTrG R x| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        calc _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, |dnTrG R x| := Finset.sum_le_sum fun i _ =>
              le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun j _ => by
                have hsp := abs_sphereProjVec_le_two_on_unitSlice hx i j
                split_ifs <;> simp [abs_mul]
                nlinarith [abs_nonneg (dnTrG R x)])
          _ = 9 * |dnTrG R x| := by simp; ring
      calc (∑ i : Fin 3, ∑ j : Fin 3,
            (if i.succ = μ then (1 : ℝ) else 0) * (if j.succ = ν then (1 : ℝ) else 0) *
              ((1 / 2 : ℝ) * (dnTrG R x * sphereProjVec i x j.succ))) ^ 2
          = |∑ i : Fin 3, ∑ j : Fin 3,
              (if i.succ = μ then (1 : ℝ) else 0) * (if j.succ = ν then (1 : ℝ) else 0) *
                ((1 / 2 : ℝ) * (dnTrG R x * sphereProjVec i x j.succ))| ^ 2 := (sq_abs _).symm
        _ ≤ (9 * |dnTrG R x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
        _ = 81 * dnTrG R x ^ 2 := by rw [mul_pow, sq_abs]; ring
    have hG_t : (sectorGamma (dnGamma R) x μ ν) ^ 2 ≤
        9 * ∑ k : Fin 3, ∑ i : Fin 3, dnGamma R k i x ^ 2 := by
      unfold sectorGamma; simp only [Matrix.of_apply]
      have habs : |∑ k : Fin 3, ∑ i : Fin 3,
          (if k.succ = μ then (1 : ℝ) else 0) * (if i.succ = ν then (1 : ℝ) else 0) * dnGamma R k i x| ≤
          ∑ k : Fin 3, ∑ i : Fin 3, |dnGamma R k i x| := by
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun k _ =>
          le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun i _ => by
            split_ifs <;> simp [abs_nonneg]))
      have hsq1 : (∑ k : Fin 3, ∑ i : Fin 3,
          (if k.succ = μ then (1 : ℝ) else 0) * (if i.succ = ν then (1 : ℝ) else 0) * dnGamma R k i x) ^ 2 ≤
          (∑ k : Fin 3, ∑ i : Fin 3, |dnGamma R k i x|) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hsq2 : (∑ k : Fin 3, ∑ i : Fin 3, |dnGamma R k i x|) ^ 2 ≤
          9 * ∑ k : Fin 3, ∑ i : Fin 3, dnGamma R k i x ^ 2 := by
        simp only [Fin.sum_univ_three]
        have h9 := sq_sum9_le |dnGamma R 0 0 x| |dnGamma R 0 1 x| |dnGamma R 0 2 x|
          |dnGamma R 1 0 x| |dnGamma R 1 1 x| |dnGamma R 1 2 x|
          |dnGamma R 2 0 x| |dnGamma R 2 1 x| |dnGamma R 2 2 x|
        simp only [sq_abs] at h9
        linarith
      exact le_trans hsq1 hsq2
    have hcs5 : ∀ a b c d e : ℝ, (a + b + c + d + e) ^ 2 ≤ 5 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2) := by
      intro a b c d e
      nlinarith [sq_nonneg (a - b), sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (a - e),
        sq_nonneg (b - c), sq_nonneg (b - d), sq_nonneg (b - e),
        sq_nonneg (c - d), sq_nonneg (c - e), sq_nonneg (d - e)]
    linarith [hcs5 (sectorAlpha (dnAlpha R) x μ ν) (sectorQvv (dnQvv R) x μ ν)
      (sectorShift (dnShift R) x μ ν) (sectorTrG (dnTrG R) x μ ν) (sectorGamma (dnGamma R) x μ ν)]
  unfold w1L2Sq
  have hc_l : ContOnCube (fun s u φ => R (unitRadiusEmbed s u φ) μ ν ^ 2) :=
    (ContOnCube.embed (hR7.cn μ ν).continuousOn).pow 2
  have hc_A : ContOnCube (fun s u φ => dnAlpha R (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.embed hA_c7.continuousOn).pow 2
  have hc_Q : ContOnCube (fun s u φ => dnQvv R (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.embed hQ_c7.continuousOn).pow 2
  have hc_S : ∀ i : Fin 3, ContOnCube (fun s u φ => dnShift R i (unitRadiusEmbed s u φ) ^ 2) :=
    fun i => (ContOnCube.embed (hS_c7 i).continuousOn).pow 2
  have hc_T : ContOnCube (fun s u φ => dnTrG R (unitRadiusEmbed s u φ) ^ 2) :=
    (ContOnCube.embed hT_c7.continuousOn).pow 2
  have hc_G : ∀ k i : Fin 3, ContOnCube (fun s u φ => dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) :=
    fun k i => (ContOnCube.embed (hG_c7 k i).continuousOn).pow 2
  have hi_of : ∀ {F : ℝ → ℝ → ℝ → ℝ}, ContOnCube F →
      IntervalIntegrable (sphereAvg F) MeasureTheory.volume (-1) 1 :=
    fun hF => hF.continuousOn_sphereAvg.intervalIntegrable_of_Icc (by norm_num : (-1 : ℝ) ≤ 1)
  have hi_l := hi_of hc_l
  have hi_A := hi_of hc_A
  have hi_Q := hi_of hc_Q
  have hi_S : ∀ i : Fin 3, IntervalIntegrable
      (sphereAvg (fun s u φ => dnShift R i (unitRadiusEmbed s u φ) ^ 2))
      MeasureTheory.volume (-1) 1 := fun i => hi_of (hc_S i)
  have hi_T := hi_of hc_T
  have hi_G : ∀ k i : Fin 3, IntervalIntegrable
      (sphereAvg (fun s u φ => dnGamma R k i (unitRadiusEmbed s u φ) ^ 2))
      MeasureTheory.volume (-1) 1 := fun k i => hi_of (hc_G k i)
  have hi_sumS : IntervalIntegrable (fun s => ∑ i : Fin 3,
      sphereAvg (fun s u φ => dnShift R i (unitRadiusEmbed s u φ) ^ 2) s)
      MeasureTheory.volume (-1) 1 :=
    IntervalIntegrable.sum Finset.univ fun i _ => hi_S i
  have hi_sumG_inner : ∀ k : Fin 3, IntervalIntegrable (fun s => ∑ i : Fin 3,
      sphereAvg (fun s u φ => dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) s)
      MeasureTheory.volume (-1) 1 :=
    fun k => IntervalIntegrable.sum Finset.univ fun i _ => hi_G k i
  have hi_sumG : IntervalIntegrable (fun s => ∑ k : Fin 3, ∑ i : Fin 3,
      sphereAvg (fun s u φ => dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) s)
      MeasureTheory.volume (-1) 1 :=
    IntervalIntegrable.sum Finset.univ fun k _ => hi_sumG_inner k
  have h_rhs_eq :
      5 * (64 * (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => dnAlpha R (unitRadiusEmbed s u φ) ^ 2) s) +
        (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => dnQvv R (unitRadiusEmbed s u φ) ^ 2) s) +
        12 * (∑ i : Fin 3, ∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => dnShift R i (unitRadiusEmbed s u φ) ^ 2) s) +
        81 * (∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => dnTrG R (unitRadiusEmbed s u φ) ^ 2) s) +
        9 * (∑ k : Fin 3, ∑ i : Fin 3, ∫ s in (-1 : ℝ)..1, sphereAvg (fun s u φ => dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) s)) =
      ∫ s in (-1 : ℝ)..1,
        5 * (64 * sphereAvg (fun s u φ => dnAlpha R (unitRadiusEmbed s u φ) ^ 2) s +
          sphereAvg (fun s u φ => dnQvv R (unitRadiusEmbed s u φ) ^ 2) s +
          12 * (∑ i : Fin 3, sphereAvg (fun s u φ => dnShift R i (unitRadiusEmbed s u φ) ^ 2) s) +
          81 * sphereAvg (fun s u φ => dnTrG R (unitRadiusEmbed s u φ) ^ 2) s +
          9 * (∑ k : Fin 3, ∑ i : Fin 3, sphereAvg (fun s u φ => dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) s)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add
        ((((hi_A.const_mul 64).add hi_Q).add (hi_sumS.const_mul 12)).add (hi_T.const_mul 81))
        (hi_sumG.const_mul 9),
      intervalIntegral.integral_add
        (((hi_A.const_mul 64).add hi_Q).add (hi_sumS.const_mul 12))
        (hi_T.const_mul 81),
      intervalIntegral.integral_add ((hi_A.const_mul 64).add hi_Q) (hi_sumS.const_mul 12),
      intervalIntegral.integral_add (hi_A.const_mul 64) hi_Q,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_finsetSum (fun i _ => hi_S i),
      intervalIntegral.integral_finsetSum (fun k _ => hi_sumG_inner k)]
    congr 1; congr 1; congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    exact (intervalIntegral.integral_finsetSum (fun i _ => hi_G k i)).symm
  rw [h_rhs_eq]
  refine intervalIntegral.integral_mono_on (by norm_num : (-1 : ℝ) ≤ 1) hi_l
    (((((hi_A.const_mul 64).add hi_Q).add (hi_sumS.const_mul 12)).add (hi_T.const_mul 81)).add
      (hi_sumG.const_mul 9) |>.const_mul 5) fun s hs => ?_
  have hc_sumS : ContOnCube (fun s u φ => ∑ i : Fin 3, dnShift R i (unitRadiusEmbed s u φ) ^ 2) := by
    simp only [Fin.sum_univ_three]; exact ((hc_S 0).add (hc_S 1)).add (hc_S 2)
  have hc_sumG_k : ∀ k : Fin 3, ContOnCube (fun s u φ => ∑ i : Fin 3, dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) := by
    intro k; simp only [Fin.sum_univ_three]; exact ((hc_G k 0).add (hc_G k 1)).add (hc_G k 2)
  have hsumG_eq : (fun s u φ => ∑ k : Fin 3, ∑ i : Fin 3, dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) =
      fun s u φ => (∑ i : Fin 3, dnGamma R 0 i (unitRadiusEmbed s u φ) ^ 2) +
        (∑ i : Fin 3, dnGamma R 1 i (unitRadiusEmbed s u φ) ^ 2) +
        (∑ i : Fin 3, dnGamma R 2 i (unitRadiusEmbed s u φ) ^ 2) := by
    funext s u φ; exact Fin.sum_univ_three _
  have hc_sumG : ContOnCube (fun s u φ => ∑ k : Fin 3, ∑ i : Fin 3, dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) := by
    rw [hsumG_eq]; exact ((hc_sumG_k 0).add (hc_sumG_k 1)).add (hc_sumG_k 2)
  have hS_avg : (∑ i : Fin 3, sphereAvg (fun s u φ => dnShift R i (unitRadiusEmbed s u φ) ^ 2) s) =
      sphereAvg (fun s u φ => ∑ i : Fin 3, dnShift R i (unitRadiusEmbed s u φ) ^ 2) s := by
    simp only [Fin.sum_univ_three]
    rw [← ContOnCube.sphereAvg_add (hc_S 0) (hc_S 1) hs,
      ← ContOnCube.sphereAvg_add ((hc_S 0).add (hc_S 1)) (hc_S 2) hs]
  have hG_avg : (∑ k : Fin 3, ∑ i : Fin 3, sphereAvg (fun s u φ => dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) s) =
      sphereAvg (fun s u φ => ∑ k : Fin 3, ∑ i : Fin 3, dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) s := by
    have h1 : ∀ k : Fin 3, (∑ i : Fin 3, sphereAvg (fun s u φ => dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) s) =
        sphereAvg (fun s u φ => ∑ i : Fin 3, dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) s := by
      intro k; simp only [Fin.sum_univ_three]
      rw [← ContOnCube.sphereAvg_add (hc_G k 0) (hc_G k 1) hs,
        ← ContOnCube.sphereAvg_add ((hc_G k 0).add (hc_G k 1)) (hc_G k 2) hs]
    simp_rw [h1]
    rw [hsumG_eq, Fin.sum_univ_three,
      ← ContOnCube.sphereAvg_add (hc_sumG_k 0) (hc_sumG_k 1) hs,
      ← ContOnCube.sphereAvg_add ((hc_sumG_k 0).add (hc_sumG_k 1)) (hc_sumG_k 2) hs]
  have hs_avg :
      5 * (64 * sphereAvg (fun s u φ => dnAlpha R (unitRadiusEmbed s u φ) ^ 2) s +
        sphereAvg (fun s u φ => dnQvv R (unitRadiusEmbed s u φ) ^ 2) s +
        12 * (∑ i : Fin 3, sphereAvg (fun s u φ => dnShift R i (unitRadiusEmbed s u φ) ^ 2) s) +
        81 * sphereAvg (fun s u φ => dnTrG R (unitRadiusEmbed s u φ) ^ 2) s +
        9 * (∑ k : Fin 3, ∑ i : Fin 3, sphereAvg (fun s u φ => dnGamma R k i (unitRadiusEmbed s u φ) ^ 2) s)) =
      sphereAvg (fun s u φ =>
        5 * (64 * dnAlpha R (unitRadiusEmbed s u φ) ^ 2 +
          dnQvv R (unitRadiusEmbed s u φ) ^ 2 +
          12 * (∑ i : Fin 3, dnShift R i (unitRadiusEmbed s u φ) ^ 2) +
          81 * dnTrG R (unitRadiusEmbed s u φ) ^ 2 +
          9 * (∑ k : Fin 3, ∑ i : Fin 3, dnGamma R k i (unitRadiusEmbed s u φ) ^ 2))) s := by
    rw [hS_avg, hG_avg,
      ← ContOnCube.sphereAvg_cmul 64 hc_A hs,
      ← ContOnCube.sphereAvg_cmul 12 hc_sumS hs,
      ← ContOnCube.sphereAvg_cmul 81 hc_T hs,
      ← ContOnCube.sphereAvg_cmul 9 hc_sumG hs,
      ← ContOnCube.sphereAvg_add (hc_A.cmul 64) hc_Q hs,
      ← ContOnCube.sphereAvg_add ((hc_A.cmul 64).add hc_Q) (hc_sumS.cmul 12) hs,
      ← ContOnCube.sphereAvg_add (((hc_A.cmul 64).add hc_Q).add (hc_sumS.cmul 12))
        (hc_T.cmul 81) hs,
      ← ContOnCube.sphereAvg_add ((((hc_A.cmul 64).add hc_Q).add (hc_sumS.cmul 12)).add
        (hc_T.cmul 81)) (hc_sumG.cmul 9) hs,
      ← ContOnCube.sphereAvg_cmul 5
        (((((hc_A.cmul 64).add hc_Q).add (hc_sumS.cmul 12)).add
          (hc_T.cmul 81)).add (hc_sumG.cmul 9)) hs]
  rw [hs_avg]
  exact ContOnCube.sphereAvg_mono hc_l
    ((((((hc_A.cmul 64).add hc_Q).add (hc_sumS.cmul 12)).add
      (hc_T.cmul 81)).add (hc_sumG.cmul 9)).cmul 5)
    hs fun u hu φ _hφ => hpt_R _ (unitRadiusEmbed_mem_unitSlice hs hu φ)

theorem exists_remainder_w1L2Sq_quartic_bound :
    ∃ C_R : ℝ, 1 ≤ C_R ∧
    ∀ {g : Spacetime4 → MetricTensor4} {ε B : ℝ},
      0 ≤ B → B ≤ (1 / 16 : ℝ) →
      (∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => g y μ ν) SelfSimilarDoubleCone) →
      IsVShiftDoubleNullVacuumMetric g →
      HasIncomingFGQuadrupoleData g ε →
      BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) B →
      let R := fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)
      ∀ μ ν : Fin 4, w1L2Sq (fun x => R x μ ν) ≤ C_R * B ^ 4 := by
  obtain ⟨C_E, M_pr, hCE1, hMpr1, _, hfp⟩ := exists_frame_proj_dric_bounds
  obtain ⟨C_sh, hCsh1, hsh⟩ := exists_psi_shift_quartic_bounds
  obtain ⟨C_at, hCat1, hat⟩ := exists_alpha_trg_quartic_bounds
  let K_D := 9 * (4 * (5 * C_E ^ 2 + 3 * (128 * C_E) ^ 2) + 6 * C_sh + 126 * C_at)
  let C_gam := 24 * K_D
  let C_R := 5 * (64 * C_at + 4 * C_E ^ 2 + 36 * C_sh + 81 * C_at + 81 * C_gam)
  have hKD_nn : 0 ≤ K_D := by dsimp [K_D]; positivity
  have hCR1 : 1 ≤ C_R := by
    have h1 : (1 : ℝ) ≤ C_E ^ 2 := by nlinarith
    dsimp [C_R, C_gam, K_D]; nlinarith
  refine ⟨C_R, hCR1, ?_⟩
  intro g ε B hB0 hB16 hgC7 hg hIn hBk R
  have hR7 : IsVShiftDoubleNullLinearPerturbation 7 R :=
    isVShiftDoubleNullLinearPerturbation_remainder (by norm_num : 1 ≤ 7) ε hgC7 hg
  have hR2 : IsVShiftDoubleNullLinearPerturbation 2 R :=
    ⟨fun μ ν => (hR7.cn μ ν).of_le (by norm_num), hR7.symm, hR7.homog, hR7.null_in, hR7.orth_in⟩
  have hA_c7 : ContDiffOn ℝ 7 (dnAlpha R) SelfSimilarDoubleCone := contDiffOn_dnAlpha hR7.cn
  have hT_c7 : ContDiffOn ℝ 7 (dnTrG R) SelfSimilarDoubleCone := contDiffOn_dnTrG hR7.cn
  have hQ_c7 : ContDiffOn ℝ 7 (dnQvv R) SelfSimilarDoubleCone := contDiffOn_dnQvv hR7.cn
  have hS_c7 : ∀ i : Fin 3, ContDiffOn ℝ 7 (dnShift R i) SelfSimilarDoubleCone :=
    fun i => contDiffOn_dnShift hR7.cn i
  have hG_c7 : ∀ k i : Fin 3, ContDiffOn ℝ 7 (dnGamma R k i) SelfSimilarDoubleCone :=
    fun k i => contDiffOn_dnGamma hR7.cn k i
  have hPsiC_c6 : ContDiffOn ℝ 6 (dnPsiCurl R) SelfSimilarDoubleCone := contDiffOn_dnPsiCurl hR7.cn
  have h1f := remainder_frame_1jet_eq_zero_on_incomingNullCone ε
    (fun μ ν => (hgC7 μ ν).of_le (by norm_num)) hg hIn
  have hA_in : ∀ x ∈ IncomingNullCone, dnAlpha R x = 0 := fun x hx => (h1f x hx).1
  have hS_in : ∀ i : Fin 3, ∀ x ∈ IncomingNullCone, dnShift R i x = 0 :=
    fun i x hx => (h1f x hx).2.2.2.1 i
  have hG_in : ∀ k i : Fin 3, ∀ x ∈ IncomingNullCone, dnGamma R k i x = 0 :=
    fun k i x hx => (h1f x hx).2.2.2.2.1 k i
  have hrem_in := remainder_ricci_incoming_vanishing ε hgC7 hg hIn
  have hfp_g := hfp g ε B hgC7 hg hBk hB16
  have hsh_g := hsh hB0 hB16 hgC7 hg hIn hBk
  have hat_g := hat hB0 hB16 hgC7 hg hIn hBk
  let DR := linearizedRicciWithin SelfSimilarDoubleCone R
  let E_in_proj : Fin 3 → Spacetime4 → ℝ := fun i x =>
    bilinearEval (DR x) (incomingNullGen x) (sphereProjVec i x)
  let E_out_proj : Fin 3 → Spacetime4 → ℝ := fun i x =>
    bilinearEval (DR x) (outgoingNullGen x) (sphereProjVec i x)
  let M := C_E * B ^ 2
  have hM0 : 0 ≤ M := by positivity
  have hQ_b : BoundedCkWithinRec 7 (dnQvv R) M := hfp_g.1
  have hEin_proj_b : ∀ i : Fin 3, BoundedCkWithinRec 5 (E_in_proj i) M := hfp_g.2.2.2.1
  have hEout_proj_b : ∀ i : Fin 3, BoundedCkWithinRec 5 (E_out_proj i) M := hfp_g.2.2.2.2.1
  -- Step 1: Bound `w1L2Sq (fun x => (1 - x 0) * ∑ k, sphereProjDerivWithin k (dtWithin (dnGamma R k i)) x)`.
  let D_gam : Fin 3 → Spacetime4 → ℝ := fun i x =>
    (1 - x 0) * ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnGamma R k i)) x
  have hDgam_c0 : ∀ i : Fin 3, ContinuousOn (D_gam i) SelfSimilarDoubleCone := by
    intro i
    refine (continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul ?_
    refine continuousOn_finsetSum Finset.univ fun k _ => ?_
    exact (contDiffOn_sphereProjDerivWithin (n := 0) k
      (contDiffOn_dtWithin (n := 1) ((hG_c7 k i).of_le (by norm_num)))).continuousOn
  have hDgam_l2 : ∀ i : Fin 3, w1L2Sq (D_gam i) ≤ K_D * B ^ 4 := by
    intro i
    have hEin_lin : ∀ x ∈ UnitRadiusDoubleConeSlice, |E_in_proj i x| ≤ (1 + x 0) * M :=
      abs_le_one_add_mul_on_unitSlice hM0 ((hEin_proj_b i).contDiffOn.of_le (by norm_num))
        (fun x hxU hxI => (hrem_in x hxU hxI).2.2.2.2.2.2.2.2.1 i)
        (fun x hx => ((hEin_proj_b i).pd 0).abs_le hx)
    obtain ⟨M_S, hMS_ge1, hMS_rec⟩ := exists_boundedCkWithinRec_of_contDiffOn 0
      (contDiffOn_dtWithin (n := 0) ((hS_c7 i).of_le (by norm_num)))
    have hMS0 : 0 ≤ M_S := by linarith
    have hMA_ex : ∀ m : Fin 3, ∃ M_A : ℝ, 1 ≤ M_A ∧
        BoundedCkWithinRec 0 (dtWithin (so3DerivWithin m (dnAlpha R))) M_A :=
      fun m => exists_boundedCkWithinRec_of_contDiffOn 0
        (contDiffOn_dtWithin (n := 0) (contDiffOn_so3DerivWithin (n := 1) m (hA_c7.of_le (by norm_num))))
    choose M_A hMA_ge1 hMA_rec using hMA_ex
    let C_δ := 9 * (6 * M_S ^ 2 + 32 * ∑ m : Fin 3, 6 * (M_A m) ^ 2)
    refine w1L2Sq_le_of_subinterval_delta (hDgam_c0 i) (K := K_D * B ^ 4) (C_δ := C_δ) ?_
    intro δ hδ0 hδ1
    let Q_S : Spacetime4 → ℝ := fun x => dnShift R i x / max (1 + x 0) δ
    let Q_A : Fin 3 → Spacetime4 → ℝ := fun m x =>
      so3DerivWithin m (dnAlpha R) x / max (1 + x 0) δ
    have hQS_c0 : ContinuousOn Q_S SelfSimilarDoubleCone :=
      (hS_c7 i).continuousOn.div
        (((continuous_const (y := (1 : ℝ))).add (continuous_apply 0)).max
          (continuous_const (y := δ))).continuousOn
        fun _ _ => ne_of_gt (lt_of_lt_of_le hδ0 (le_max_right _ _))
    have hQA_c0 : ∀ m : Fin 3, ContinuousOn (Q_A m) SelfSimilarDoubleCone := fun m =>
      (contDiffOn_so3DerivWithin (n := 0) m (hA_c7.of_le (by norm_num))).continuousOn.div
        (((continuous_const (y := (1 : ℝ))).add (continuous_apply 0)).max
          (continuous_const (y := δ))).continuousOn
        fun _ _ => ne_of_gt (lt_of_lt_of_le hδ0 (le_max_right _ _))
    have hpt_sub : ∀ x ∈ UnitRadiusDoubleConeSlice, δ ≤ 1 + x 0 →
        D_gam i x ^ 2 ≤
          9 * (5 * M ^ 2 + 3 * (128 * M) ^ 2 +
            dtWithin (dnShift R i) x ^ 2 + Q_S x ^ 2 +
            so3DerivWithin i (dnPsiCurl R) x ^ 2 +
            8 * (∑ m : Fin 3, ((1 - x 0) * dtWithin (so3DerivWithin m (dnAlpha R)) x) ^ 2) +
            32 * (∑ m : Fin 3, Q_A m x ^ 2) +
            2 * (∑ m : Fin 3, dtWithin (so3DerivWithin m (dnTrG R)) x ^ 2)) := by
      intro x hx h1px_ge
      have hx_cone := unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx
      have h1px_pos : 0 < 1 + x 0 := lt_of_lt_of_le hδ0 h1px_ge
      have h1px_ne : 1 + x 0 ≠ 0 := ne_of_gt h1px_pos
      have hmax_eq : max (1 + x 0) δ = 1 + x 0 := max_eq_left h1px_ge
      have hs1 : -1 ≤ x 0 := (abs_le.mp hx.2).1
      have hs2 : x 0 ≤ 1 := (abs_le.mp hx.2).2
      have hspin := linearizedRicciWithin_spin2_div_unit hR2 i hx
      have hdiv_eq : D_gam i x =
          E_out_proj i x +
          ((1 - x 0) / (1 + x 0)) * E_in_proj i x +
          dtWithin (dnShift R i) x +
          (-(x 0 / (1 + x 0)) * dnShift R i x) +
          (-(1 / 2 : ℝ) * so3DerivWithin i (dnPsiCurl R) x) +
          (2 * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnAlpha R)) x) +
          (-(4 * x 0 / (1 + x 0)) * sphereProjDerivWithin i (dnAlpha R) x) +
          ((1 / 2 : ℝ) * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnTrG R)) x) +
          ((1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnQvv R)) x) := by
        apply mul_left_cancel₀ h1px_ne
        have hlhs : (1 + x 0) * D_gam i x =
            (1 - x 0 ^ 2) * ∑ k : Fin 3, sphereProjDerivWithin k (dtWithin (dnGamma R k i)) x := by
          dsimp [D_gam]; ring
        rw [hlhs, hspin]
        dsimp [E_out_proj, E_in_proj, DR]
        field_simp [h1px_ne]; ring
      rw [hdiv_eq]
      have hsq9 := sq_sum9_le
        (E_out_proj i x)
        (((1 - x 0) / (1 + x 0)) * E_in_proj i x)
        (dtWithin (dnShift R i) x)
        (-(x 0 / (1 + x 0)) * dnShift R i x)
        (-(1 / 2 : ℝ) * so3DerivWithin i (dnPsiCurl R) x)
        (2 * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnAlpha R)) x)
        (-(4 * x 0 / (1 + x 0)) * sphereProjDerivWithin i (dnAlpha R) x)
        ((1 / 2 : ℝ) * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnTrG R)) x)
        ((1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnQvv R)) x)
      have ht1 : E_out_proj i x ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hEout_proj_b i).abs_le hx) 2
      have ht2 : (((1 - x 0) / (1 + x 0)) * E_in_proj i x) ^ 2 ≤ 4 * M ^ 2 := by
        have habs : |((1 - x 0) / (1 + x 0)) * E_in_proj i x| ≤ 2 * M := by
          rw [abs_mul, abs_div, abs_of_pos h1px_pos]
          have h1ms : |1 - x 0| ≤ 2 := by rw [abs_le]; constructor <;> linarith
          calc |1 - x 0| / (1 + x 0) * |E_in_proj i x|
              ≤ (2 / (1 + x 0)) * ((1 + x 0) * M) :=
                mul_le_mul (div_le_div_of_nonneg_right h1ms (le_of_lt h1px_pos))
                  (hEin_lin x hx) (abs_nonneg _) (by positivity)
            _ = 2 * M := by field_simp [h1px_ne]
        calc (((1 - x 0) / (1 + x 0)) * E_in_proj i x) ^ 2
            = |((1 - x 0) / (1 + x 0)) * E_in_proj i x| ^ 2 := (sq_abs _).symm
          _ ≤ (2 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = 4 * M ^ 2 := by ring
      have hx0_sq : x 0 ^ 2 ≤ 1 := by
        calc x 0 ^ 2 = |x 0| ^ 2 := (sq_abs _).symm
          _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx.2 2
          _ = 1 := one_pow 2
      have ht4 : (-(x 0 / (1 + x 0)) * dnShift R i x) ^ 2 ≤ Q_S x ^ 2 := by
        have hrew : (-(x 0 / (1 + x 0)) * dnShift R i x) ^ 2 = x 0 ^ 2 * Q_S x ^ 2 := by
          dsimp [Q_S]; rw [hmax_eq]; ring
        rw [hrew]
        calc x 0 ^ 2 * Q_S x ^ 2 ≤ 1 * Q_S x ^ 2 := mul_le_mul_of_nonneg_right hx0_sq (sq_nonneg _)
          _ = Q_S x ^ 2 := one_mul _
      have ht5 : (-(1 / 2 : ℝ) * so3DerivWithin i (dnPsiCurl R) x) ^ 2 ≤
          so3DerivWithin i (dnPsiCurl R) x ^ 2 := by
        have hrew : (-(1 / 2 : ℝ) * so3DerivWithin i (dnPsiCurl R) x) ^ 2 =
            (1 / 4 : ℝ) * so3DerivWithin i (dnPsiCurl R) x ^ 2 := by ring
        rw [hrew]
        calc (1 / 4 : ℝ) * so3DerivWithin i (dnPsiCurl R) x ^ 2
            ≤ 1 * so3DerivWithin i (dnPsiCurl R) x ^ 2 :=
              mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
          _ = so3DerivWithin i (dnPsiCurl R) x ^ 2 := one_mul _
      have ht6 : (2 * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnAlpha R)) x) ^ 2 ≤
          8 * ∑ m : Fin 3, ((1 - x 0) * dtWithin (so3DerivWithin m (dnAlpha R)) x) ^ 2 := by
        have hsp := sphereProjDerivWithin_sq_le_sum_so3_sq i (F := dtWithin (dnAlpha R)) hx
        have hcomm : ∑ m : Fin 3, so3DerivWithin m (dtWithin (dnAlpha R)) x ^ 2 =
            ∑ m : Fin 3, dtWithin (so3DerivWithin m (dnAlpha R)) x ^ 2 :=
          Finset.sum_congr rfl fun m _ => by
            unfold dtWithin; rw [so3DerivWithin_comm_dt m (hA_c7.of_le (by norm_num)) x hx_cone]
        rw [hcomm] at hsp
        have hmul : (2 * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnAlpha R)) x) ^ 2 =
            4 * (1 - x 0) ^ 2 * sphereProjDerivWithin i (dtWithin (dnAlpha R)) x ^ 2 := by ring
        rw [hmul]
        calc 4 * (1 - x 0) ^ 2 * sphereProjDerivWithin i (dtWithin (dnAlpha R)) x ^ 2
            ≤ 4 * (1 - x 0) ^ 2 * (2 * ∑ m : Fin 3, dtWithin (so3DerivWithin m (dnAlpha R)) x ^ 2) :=
              mul_le_mul_of_nonneg_left hsp (by positivity)
          _ = 8 * ∑ m : Fin 3, ((1 - x 0) * dtWithin (so3DerivWithin m (dnAlpha R)) x) ^ 2 := by
              have : 4 * (1 - x 0) ^ 2 * (2 * ∑ m : Fin 3, dtWithin (so3DerivWithin m (dnAlpha R)) x ^ 2) =
                  8 * ((1 - x 0) ^ 2 * ∑ m : Fin 3, dtWithin (so3DerivWithin m (dnAlpha R)) x ^ 2) := by ring
              rw [this, Finset.mul_sum]; congr 1; refine Finset.sum_congr rfl fun m _ => by ring
      have ht7 : (-(4 * x 0 / (1 + x 0)) * sphereProjDerivWithin i (dnAlpha R) x) ^ 2 ≤
          32 * ∑ m : Fin 3, Q_A m x ^ 2 := by
        have hsp := sphereProjDerivWithin_sq_le_sum_so3_sq i (F := dnAlpha R) hx
        have hrew : (-(4 * x 0 / (1 + x 0)) * sphereProjDerivWithin i (dnAlpha R) x) ^ 2 =
            16 * x 0 ^ 2 * (sphereProjDerivWithin i (dnAlpha R) x ^ 2 / (1 + x 0) ^ 2) := by
          field_simp [ne_of_gt (by linarith : (0 : ℝ) < 1 + x 0)]; ring
        rw [hrew]
        have hdiv : sphereProjDerivWithin i (dnAlpha R) x ^ 2 / (1 + x 0) ^ 2 ≤
            2 * ∑ m : Fin 3, Q_A m x ^ 2 := by
          calc sphereProjDerivWithin i (dnAlpha R) x ^ 2 / (1 + x 0) ^ 2
              ≤ (2 * ∑ m : Fin 3, so3DerivWithin m (dnAlpha R) x ^ 2) / (1 + x 0) ^ 2 :=
                div_le_div_of_nonneg_right hsp (sq_nonneg _)
            _ = 2 * ((∑ m : Fin 3, so3DerivWithin m (dnAlpha R) x ^ 2) / (1 + x 0) ^ 2) := by ring
            _ = 2 * ∑ m : Fin 3, Q_A m x ^ 2 := by
                congr 1; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun m _ => ?_
                dsimp [Q_A]; rw [hmax_eq, div_pow]
        have hdiv_nn : 0 ≤ sphereProjDerivWithin i (dnAlpha R) x ^ 2 / (1 + x 0) ^ 2 :=
          div_nonneg (sq_nonneg _) (sq_nonneg _)
        calc 16 * x 0 ^ 2 * (sphereProjDerivWithin i (dnAlpha R) x ^ 2 / (1 + x 0) ^ 2)
            ≤ 16 * 1 * (sphereProjDerivWithin i (dnAlpha R) x ^ 2 / (1 + x 0) ^ 2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx0_sq (by norm_num)) hdiv_nn
          _ = 16 * (sphereProjDerivWithin i (dnAlpha R) x ^ 2 / (1 + x 0) ^ 2) := by ring
          _ ≤ 16 * (2 * ∑ m : Fin 3, Q_A m x ^ 2) := mul_le_mul_of_nonneg_left hdiv (by norm_num)
          _ = 32 * ∑ m : Fin 3, Q_A m x ^ 2 := by ring
      have ht8 : ((1 / 2 : ℝ) * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnTrG R)) x) ^ 2 ≤
          2 * ∑ m : Fin 3, dtWithin (so3DerivWithin m (dnTrG R)) x ^ 2 := by
        have hsp := sphereProjDerivWithin_sq_le_sum_so3_sq i (F := dtWithin (dnTrG R)) hx
        have hcomm : ∑ m : Fin 3, so3DerivWithin m (dtWithin (dnTrG R)) x ^ 2 =
            ∑ m : Fin 3, dtWithin (so3DerivWithin m (dnTrG R)) x ^ 2 :=
          Finset.sum_congr rfl fun m _ => by
            unfold dtWithin; rw [so3DerivWithin_comm_dt m (hT_c7.of_le (by norm_num)) x hx_cone]
        rw [hcomm] at hsp
        have hc : ((1 / 2 : ℝ) * (1 - x 0)) ^ 2 ≤ 1 := by
          have h1ms : |(1 / 2 : ℝ) * (1 - x 0)| ≤ 1 := by rw [abs_le]; constructor <;> linarith
          calc ((1 / 2 : ℝ) * (1 - x 0)) ^ 2 = |(1 / 2 : ℝ) * (1 - x 0)| ^ 2 := (sq_abs _).symm
            _ ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1ms 2
            _ = 1 := one_pow 2
        have hmul : ((1 / 2 : ℝ) * (1 - x 0) * sphereProjDerivWithin i (dtWithin (dnTrG R)) x) ^ 2 =
            ((1 / 2 : ℝ) * (1 - x 0)) ^ 2 * sphereProjDerivWithin i (dtWithin (dnTrG R)) x ^ 2 := by
          ring
        rw [hmul]
        calc ((1 / 2 : ℝ) * (1 - x 0)) ^ 2 * sphereProjDerivWithin i (dtWithin (dnTrG R)) x ^ 2
            ≤ 1 * sphereProjDerivWithin i (dtWithin (dnTrG R)) x ^ 2 :=
              mul_le_mul_of_nonneg_right hc (sq_nonneg _)
          _ ≤ 2 * ∑ m : Fin 3, dtWithin (so3DerivWithin m (dnTrG R)) x ^ 2 := by linarith
      have ht9 : ((1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnQvv R)) x) ^ 2 ≤
          3 * (128 * M) ^ 2 := by
        have hsp := sphereProjDerivWithin_sq_le_sum_so3_sq i (F := dtWithin (dnQvv R)) hx
        have hsum_le : ∑ m : Fin 3, so3DerivWithin m (dtWithin (dnQvv R)) x ^ 2 ≤ 3 * (128 * M) ^ 2 := by
          have hterm : ∀ m : Fin 3, so3DerivWithin m (dtWithin (dnQvv R)) x ^ 2 ≤ (128 * M) ^ 2 := by
            intro m
            have hb := ((hQ_b.pd 0).so3 m).mono (by norm_num [mul_assoc]; linarith : 4 * ((2 : ℝ) ^ 5 * M) ≤ 128 * M)
            calc so3DerivWithin m (dtWithin (dnQvv R)) x ^ 2
                = |so3DerivWithin m (dtWithin (dnQvv R)) x| ^ 2 := (sq_abs _).symm
              _ ≤ (128 * M) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hb.abs_le hx) 2
          calc ∑ m : Fin 3, so3DerivWithin m (dtWithin (dnQvv R)) x ^ 2
              ≤ ∑ _m : Fin 3, (128 * M) ^ 2 := Finset.sum_le_sum fun m _ => hterm m
            _ = 3 * (128 * M) ^ 2 := by simp
        have hc : ((1 / 4 : ℝ) * (1 + x 0)) ^ 2 ≤ 1 / 2 := by
          have h1ps : |(1 / 4 : ℝ) * (1 + x 0)| ≤ 1 / 2 := by
            rw [abs_le]; constructor <;> linarith
          calc ((1 / 4 : ℝ) * (1 + x 0)) ^ 2 = |(1 / 4 : ℝ) * (1 + x 0)| ^ 2 := (sq_abs _).symm
            _ ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1ps 2
            _ ≤ 1 / 2 := by norm_num
        have hmul : ((1 / 4 : ℝ) * (1 + x 0) * sphereProjDerivWithin i (dtWithin (dnQvv R)) x) ^ 2 =
            ((1 / 4 : ℝ) * (1 + x 0)) ^ 2 * sphereProjDerivWithin i (dtWithin (dnQvv R)) x ^ 2 := by
          ring
        rw [hmul]
        calc ((1 / 4 : ℝ) * (1 + x 0)) ^ 2 * sphereProjDerivWithin i (dtWithin (dnQvv R)) x ^ 2
            ≤ (1 / 2) * sphereProjDerivWithin i (dtWithin (dnQvv R)) x ^ 2 :=
              mul_le_mul_of_nonneg_right hc (sq_nonneg _)
          _ ≤ (1 / 2) * (2 * ∑ m : Fin 3, so3DerivWithin m (dtWithin (dnQvv R)) x ^ 2) :=
              mul_le_mul_of_nonneg_left hsp (by norm_num)
          _ = ∑ m : Fin 3, so3DerivWithin m (dtWithin (dnQvv R)) x ^ 2 := by ring
          _ ≤ 3 * (128 * M) ^ 2 := hsum_le
      linarith
    -- Integrate `hpt_sub` over `s ∈ [-1 + δ, 1]` and bound each RHS piece by `w1L2Sq`.
    let c0 : ℝ := 5 * M ^ 2 + 3 * (128 * M) ^ 2
    have hc_l : ContOnCube (fun s u φ => D_gam i (unitRadiusEmbed s u φ) ^ 2) :=
      (ContOnCube.embed (hDgam_c0 i)).pow 2
    have hc_c0 : ContOnCube (fun _ _ _ => c0) := ContOnCube.const c0
    have hc_dtS : ContOnCube (fun s u φ => dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2) :=
      (ContOnCube.embed (contDiffOn_dtWithin (n := 0) ((hS_c7 i).of_le (by norm_num))).continuousOn).pow 2
    have hc_QS : ContOnCube (fun s u φ => Q_S (unitRadiusEmbed s u φ) ^ 2) :=
      (ContOnCube.embed hQS_c0).pow 2
    have hc_Curl : ContOnCube (fun s u φ => so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2) :=
      (ContOnCube.embed (contDiffOn_so3DerivWithin (n := 0) i (hPsiC_c6.of_le (by norm_num))).continuousOn).pow 2
    have hc_dtA : ∀ m : Fin 3, ContOnCube (fun s u φ =>
        ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) :=
      fun m => (ContOnCube.embed ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
        (contDiffOn_dtWithin (n := 0) (contDiffOn_so3DerivWithin (n := 1) m (hA_c7.of_le (by norm_num)))).continuousOn)).pow 2
    have hc_QA : ∀ m : Fin 3, ContOnCube (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) :=
      fun m => (ContOnCube.embed (hQA_c0 m)).pow 2
    have hc_dtT : ∀ m : Fin 3, ContOnCube (fun s u φ =>
        dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) :=
      fun m => (ContOnCube.embed (contDiffOn_dtWithin (n := 0)
        (contDiffOn_so3DerivWithin (n := 1) m (hT_c7.of_le (by norm_num)))).continuousOn).pow 2
    have hsub_le : Set.Icc (-1 + δ : ℝ) 1 ⊆ Set.Icc (-1 : ℝ) 1 := Set.Icc_subset_Icc (by linarith) le_rfl
    have hle_ab : (-1 + δ : ℝ) ≤ 1 := by linarith
    have hi_of : ∀ {F : ℝ → ℝ → ℝ → ℝ}, ContOnCube F →
        IntervalIntegrable (sphereAvg F) MeasureTheory.volume (-1 + δ) 1 :=
      fun hF => (hF.continuousOn_sphereAvg.mono hsub_le).intervalIntegrable_of_Icc hle_ab
    have hi_l := hi_of hc_l
    have hi_c0 : IntervalIntegrable (fun _ : ℝ => 2 * c0) MeasureTheory.volume (-1 + δ) 1 :=
      intervalIntegrable_const
    have hi_dtS := hi_of hc_dtS
    have hi_QS := hi_of hc_QS
    have hi_Curl := hi_of hc_Curl
    have hi_dtA : ∀ m : Fin 3, IntervalIntegrable
        (sphereAvg (fun s u φ => ((1 - (unitRadiusEmbed s u φ) 0) *
          dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2))
        MeasureTheory.volume (-1 + δ) 1 := fun m => hi_of (hc_dtA m)
    have hi_QA : ∀ m : Fin 3, IntervalIntegrable
        (sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2))
        MeasureTheory.volume (-1 + δ) 1 := fun m => hi_of (hc_QA m)
    have hi_dtT : ∀ m : Fin 3, IntervalIntegrable
        (sphereAvg (fun s u φ => dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2))
        MeasureTheory.volume (-1 + δ) 1 := fun m => hi_of (hc_dtT m)
    have hsum_dtA_int : IntervalIntegrable (fun s => ∑ m : Fin 3,
        sphereAvg (fun s u φ => ((1 - (unitRadiusEmbed s u φ) 0) *
          dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) s)
        MeasureTheory.volume (-1 + δ) 1 :=
      IntervalIntegrable.sum Finset.univ fun m _ => hi_dtA m
    have hsum_QA_int : IntervalIntegrable (fun s => ∑ m : Fin 3,
        sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) s)
        MeasureTheory.volume (-1 + δ) 1 :=
      IntervalIntegrable.sum Finset.univ fun m _ => hi_QA m
    have hsum_dtT_int : IntervalIntegrable (fun s => ∑ m : Fin 3,
        sphereAvg (fun s u φ => dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) s)
        MeasureTheory.volume (-1 + δ) 1 :=
      IntervalIntegrable.sum Finset.univ fun m _ => hi_dtT m
    have hstep1 :
        (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => D_gam i (unitRadiusEmbed s u φ) ^ 2) s) ≤
          9 * ((2 - δ) * (2 * c0) +
            (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2) s) +
            (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => Q_S (unitRadiusEmbed s u φ) ^ 2) s) +
            (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2) s) +
            8 * (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ =>
              ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) s) +
            32 * (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) s) +
            2 * (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ =>
              dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) s)) := by
      have h_rhs_eq :
          9 * ((2 - δ) * (2 * c0) +
            (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2) s) +
            (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => Q_S (unitRadiusEmbed s u φ) ^ 2) s) +
            (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2) s) +
            8 * (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ =>
              ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) s) +
            32 * (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) s) +
            2 * (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ =>
              dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) s)) =
          ∫ s in (-1 + δ : ℝ)..1,
            9 * (2 * c0 +
              sphereAvg (fun s u φ => dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => Q_S (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2) s +
              8 * (∑ m : Fin 3, sphereAvg (fun s u φ =>
                ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) s) +
              32 * (∑ m : Fin 3, sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) s) +
              2 * (∑ m : Fin 3, sphereAvg (fun s u φ =>
                dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) s)) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add
            (((((hi_c0.add hi_dtS).add hi_QS).add hi_Curl).add (hsum_dtA_int.const_mul 8)).add (hsum_QA_int.const_mul 32))
            (hsum_dtT_int.const_mul 2),
          intervalIntegral.integral_add
            ((((hi_c0.add hi_dtS).add hi_QS).add hi_Curl).add (hsum_dtA_int.const_mul 8))
            (hsum_QA_int.const_mul 32),
          intervalIntegral.integral_add
            (((hi_c0.add hi_dtS).add hi_QS).add hi_Curl)
            (hsum_dtA_int.const_mul 8),
          intervalIntegral.integral_add ((hi_c0.add hi_dtS).add hi_QS) hi_Curl,
          intervalIntegral.integral_add (hi_c0.add hi_dtS) hi_QS,
          intervalIntegral.integral_add hi_c0 hi_dtS,
          intervalIntegral.integral_const, smul_eq_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_finsetSum (fun m _ => hi_dtA m),
          intervalIntegral.integral_finsetSum (fun m _ => hi_QA m),
          intervalIntegral.integral_finsetSum (fun m _ => hi_dtT m)]
        ring
      rw [h_rhs_eq]
      refine intervalIntegral.integral_mono_on hle_ab hi_l
        ((((((hi_c0.add hi_dtS).add hi_QS).add hi_Curl).add (hsum_dtA_int.const_mul 8)).add
          (hsum_QA_int.const_mul 32)).add (hsum_dtT_int.const_mul 2) |>.const_mul 9) fun s hs => ?_
      have hsI : s ∈ Set.Icc (-1 : ℝ) 1 := hsub_le hs
      have hc_sum_dtA : ContOnCube (fun s u φ => ∑ m : Fin 3,
          ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) := by
        simp only [Fin.sum_univ_three]
        exact ((hc_dtA 0).add (hc_dtA 1)).add (hc_dtA 2)
      have hc_sum_QA : ContOnCube (fun s u φ => ∑ m : Fin 3, Q_A m (unitRadiusEmbed s u φ) ^ 2) := by
        simp only [Fin.sum_univ_three]
        exact ((hc_QA 0).add (hc_QA 1)).add (hc_QA 2)
      have hc_sum_dtT : ContOnCube (fun s u φ => ∑ m : Fin 3,
          dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) := by
        simp only [Fin.sum_univ_three]
        exact ((hc_dtT 0).add (hc_dtT 1)).add (hc_dtT 2)
      have hs_avg :
          9 * (2 * c0 +
            sphereAvg (fun s u φ => dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2) s +
            sphereAvg (fun s u φ => Q_S (unitRadiusEmbed s u φ) ^ 2) s +
            sphereAvg (fun s u φ => so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2) s +
            8 * (∑ m : Fin 3, sphereAvg (fun s u φ =>
              ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) s) +
            32 * (∑ m : Fin 3, sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) s) +
            2 * (∑ m : Fin 3, sphereAvg (fun s u φ =>
              dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) s)) =
          sphereAvg (fun s u φ =>
            9 * (c0 + dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2 +
              Q_S (unitRadiusEmbed s u φ) ^ 2 +
              so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2 +
              8 * (∑ m : Fin 3, ((1 - (unitRadiusEmbed s u φ) 0) *
                dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) +
              32 * (∑ m : Fin 3, Q_A m (unitRadiusEmbed s u φ) ^ 2) +
              2 * (∑ m : Fin 3, dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2))) s := by
        have hc0_avg : 2 * c0 = sphereAvg (fun _ _ _ => c0) s := (sphereAvg_const c0 s).symm
        calc 9 * (2 * c0 +
              sphereAvg (fun s u φ => dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => Q_S (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2) s +
              8 * (∑ m : Fin 3, sphereAvg (fun s u φ =>
                ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) s) +
              32 * (∑ m : Fin 3, sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) s) +
              2 * (∑ m : Fin 3, sphereAvg (fun s u φ =>
                dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) s))
            = 9 * (sphereAvg (fun _ _ _ => c0) s +
              sphereAvg (fun s u φ => dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => Q_S (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => 8 * ∑ m : Fin 3,
                ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) s +
              sphereAvg (fun s u φ => 32 * ∑ m : Fin 3, Q_A m (unitRadiusEmbed s u φ) ^ 2) s +
              sphereAvg (fun s u φ => 2 * ∑ m : Fin 3,
                dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) s) := by
              rw [← hc0_avg,
                ← ContOnCube.sphereAvg_fin3_sum hc_dtA hsI,
                ← ContOnCube.sphereAvg_fin3_sum hc_QA hsI,
                ← ContOnCube.sphereAvg_fin3_sum hc_dtT hsI,
                ← ContOnCube.sphereAvg_cmul 8 hc_sum_dtA hsI,
                ← ContOnCube.sphereAvg_cmul 32 hc_sum_QA hsI,
                ← ContOnCube.sphereAvg_cmul 2 hc_sum_dtT hsI]
          _ = _ := by
              rw [← ContOnCube.sphereAvg_add hc_c0 hc_dtS hsI,
                ← ContOnCube.sphereAvg_add (hc_c0.add hc_dtS) hc_QS hsI,
                ← ContOnCube.sphereAvg_add ((hc_c0.add hc_dtS).add hc_QS) hc_Curl hsI,
                ← ContOnCube.sphereAvg_add (((hc_c0.add hc_dtS).add hc_QS).add hc_Curl)
                  (hc_sum_dtA.cmul 8) hsI,
                ← ContOnCube.sphereAvg_add ((((hc_c0.add hc_dtS).add hc_QS).add hc_Curl).add
                  (hc_sum_dtA.cmul 8)) (hc_sum_QA.cmul 32) hsI,
                ← ContOnCube.sphereAvg_add (((((hc_c0.add hc_dtS).add hc_QS).add hc_Curl).add
                  (hc_sum_dtA.cmul 8)).add (hc_sum_QA.cmul 32)) (hc_sum_dtT.cmul 2) hsI,
                ← ContOnCube.sphereAvg_cmul 9
                  ((((((hc_c0.add hc_dtS).add hc_QS).add hc_Curl).add
                    (hc_sum_dtA.cmul 8)).add (hc_sum_QA.cmul 32)).add (hc_sum_dtT.cmul 2)) hsI]
      rw [hs_avg]
      refine ContOnCube.sphereAvg_mono hc_l
        (((((((hc_c0.add hc_dtS).add hc_QS).add hc_Curl).add
          (hc_sum_dtA.cmul 8)).add (hc_sum_QA.cmul 32)).add (hc_sum_dtT.cmul 2)).cmul 9)
        hsI fun u hu φ _hφ => ?_
      have hxU := unitRadiusEmbed_mem_unitSlice hsI hu φ
      have hx0 : (unitRadiusEmbed s u φ) 0 = s := rfl
      exact hpt_sub _ hxU (by rw [hx0]; linarith [hs.1])
    -- Bound each subinterval integral by the full `w1L2Sq`, and apply `w1_biweighted_hardy_quot_max`.
    have hb_dtS : (∫ s in (-1 + δ : ℝ)..1,
        sphereAvg (fun s u φ => dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2) s) ≤
        C_sh * B ^ 4 :=
      le_trans (subinterval_integral_le_w1L2Sq
        (contDiffOn_dtWithin (n := 0) ((hS_c7 i).of_le (by norm_num))).continuousOn hδ0 hδ1)
        (hsh_g.2.2.2.2.2.2.2.2 i)
    have hb_QS : (∫ s in (-1 + δ : ℝ)..1,
        sphereAvg (fun s u φ => Q_S (unitRadiusEmbed s u φ) ^ 2) s) ≤
        4 * C_sh * B ^ 4 + 6 * M_S ^ 2 * δ := by
      have h1 := subinterval_integral_le_w1L2Sq hQS_c0 hδ0 hδ1
      have h2 := w1_biweighted_hardy_quot_max hMS0 ((hS_c7 i).of_le (by norm_num)) (hS_in i)
        (fun x hx => hMS_rec.abs_le hx) hδ0 hδ1
      have h3 : w1L2Sq (fun x => (1 - x 0) * dtWithin (dnShift R i) x) ≤
          4 * w1L2Sq (dtWithin (dnShift R i)) :=
        w1L2Sq_pointwise_sq_le
          ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
            (contDiffOn_dtWithin (n := 0) ((hS_c7 i).of_le (by norm_num))).continuousOn)
          (contDiffOn_dtWithin (n := 0) ((hS_c7 i).of_le (by norm_num))).continuousOn
          fun x hx => by
            have h1ms : (1 - x 0) ^ 2 ≤ 4 := by nlinarith [(abs_le.mp hx.2).1, (abs_le.mp hx.2).2]
            rw [mul_pow]; exact mul_le_mul_of_nonneg_right h1ms (sq_nonneg _)
      linarith [hsh_g.2.2.2.2.2.2.2.2 i]
    have hb_Curl : (∫ s in (-1 + δ : ℝ)..1,
        sphereAvg (fun s u φ => so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2) s) ≤
        C_sh * B ^ 4 :=
      le_trans (subinterval_integral_le_w1L2Sq
        (contDiffOn_so3DerivWithin (n := 0) i (hPsiC_c6.of_le (by norm_num))).continuousOn hδ0 hδ1)
        (hsh_g.2.2.1 i)
    have hb_dtA : (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ =>
        ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) s) ≤
        3 * C_at * B ^ 4 := by
      calc _ ≤ ∑ _m : Fin 3, C_at * B ^ 4 := Finset.sum_le_sum fun m _ =>
            le_trans (subinterval_integral_le_w1L2Sq
              ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
                (contDiffOn_dtWithin (n := 0) (contDiffOn_so3DerivWithin (n := 1) m
                  (hA_c7.of_le (by norm_num)))).continuousOn) hδ0 hδ1)
              (hat_g.2.2.2.1 m)
        _ = 3 * C_at * B ^ 4 := by simp; ring
    have hb_QA : (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1,
        sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) s) ≤
        3 * C_at * B ^ 4 + (∑ m : Fin 3, 6 * (M_A m) ^ 2) * δ := by
      have hterm : ∀ m : Fin 3,
          (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) s) ≤
            C_at * B ^ 4 + 6 * (M_A m) ^ 2 * δ := by
        intro m
        have h1 := subinterval_integral_le_w1L2Sq (hQA_c0 m) hδ0 hδ1
        have hso3A_in : ∀ x ∈ IncomingNullCone, so3DerivWithin m (dnAlpha R) x = 0 :=
          fun x hx => so3DerivWithin_eq_zero_on_incomingNullCone m (hA_c7.of_le (by norm_num)) hA_in hx
        have h2 := w1_biweighted_hardy_quot_max (by linarith [hMA_ge1 m] : 0 ≤ M_A m)
          (contDiffOn_so3DerivWithin (n := 1) m (hA_c7.of_le (by norm_num))) hso3A_in
          (fun x hx => (hMA_rec m).abs_le hx) hδ0 hδ1
        linarith [hat_g.2.2.2.1 m]
      calc _ ≤ ∑ m : Fin 3, (C_at * B ^ 4 + 6 * (M_A m) ^ 2 * δ) :=
            Finset.sum_le_sum fun m _ => hterm m
        _ = 3 * C_at * B ^ 4 + (∑ m : Fin 3, 6 * (M_A m) ^ 2) * δ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.sum_mul]
            push_cast; ring
    have hb_dtT : (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ =>
        dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) s) ≤
        3 * C_at * B ^ 4 := by
      calc _ ≤ ∑ _m : Fin 3, C_at * B ^ 4 := Finset.sum_le_sum fun m _ =>
            le_trans (subinterval_integral_le_w1L2Sq
              (contDiffOn_dtWithin (n := 0) (contDiffOn_so3DerivWithin (n := 1) m
                (hT_c7.of_le (by norm_num)))).continuousOn hδ0 hδ1)
              (hat_g.2.2.2.2.2.2.2 m)
        _ = 3 * C_at * B ^ 4 := by simp; ring
    have hc0_le : (2 - δ) * (2 * c0) ≤ 4 * (5 * C_E ^ 2 + 3 * (128 * C_E) ^ 2) * B ^ 4 := by
      have hc0_eq : c0 = (5 * C_E ^ 2 + 3 * (128 * C_E) ^ 2) * B ^ 4 := by
        dsimp [c0, M]; ring
      have hc0_nn : 0 ≤ c0 := by dsimp [c0]; positivity
      have h2m : 2 - δ ≤ 2 := by linarith
      calc (2 - δ) * (2 * c0) ≤ 2 * (2 * c0) := mul_le_mul_of_nonneg_right h2m (by linarith)
        _ = 4 * (5 * C_E ^ 2 + 3 * (128 * C_E) ^ 2) * B ^ 4 := by rw [hc0_eq]; ring
    have hfin : 9 * ((2 - δ) * (2 * c0) +
        (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => dtWithin (dnShift R i) (unitRadiusEmbed s u φ) ^ 2) s) +
        (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => Q_S (unitRadiusEmbed s u φ) ^ 2) s) +
        (∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => so3DerivWithin i (dnPsiCurl R) (unitRadiusEmbed s u φ) ^ 2) s) +
        8 * (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ =>
          ((1 - (unitRadiusEmbed s u φ) 0) * dtWithin (so3DerivWithin m (dnAlpha R)) (unitRadiusEmbed s u φ)) ^ 2) s) +
        32 * (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ => Q_A m (unitRadiusEmbed s u φ) ^ 2) s) +
        2 * (∑ m : Fin 3, ∫ s in (-1 + δ : ℝ)..1, sphereAvg (fun s u φ =>
          dtWithin (so3DerivWithin m (dnTrG R)) (unitRadiusEmbed s u φ) ^ 2) s)) ≤
        K_D * B ^ 4 + C_δ * δ := by
      have hK_eq : K_D * B ^ 4 =
          9 * (4 * (5 * C_E ^ 2 + 3 * (128 * C_E) ^ 2) * B ^ 4 + C_sh * B ^ 4 + 4 * C_sh * B ^ 4 +
            C_sh * B ^ 4 + 8 * (3 * C_at * B ^ 4) + 32 * (3 * C_at * B ^ 4) + 2 * (3 * C_at * B ^ 4)) := by
        dsimp [K_D]; ring
      have hCδ_eq : C_δ * δ =
          9 * (6 * M_S ^ 2 * δ + 32 * ((∑ m : Fin 3, 6 * (M_A m) ^ 2) * δ)) := by
        dsimp [C_δ]; ring
      linarith
    exact le_trans hstep1 hfin
  -- Step 2: Apply spin-2 Bochner inequality and bi-weighted Hardy to `dnGamma R k i`.
  have hdt_congr : ∀ {f₁ f₂ : Spacetime4 → ℝ},
      (∀ y ∈ SelfSimilarDoubleCone, f₁ y = f₂ y) →
      ∀ {x : Spacetime4}, x ∈ SelfSimilarDoubleCone → dtWithin f₁ x = dtWithin f₂ x := by
    intro f₁ f₂ h x hx
    unfold dtWithin partialDerivWithin
    exact congrArg (fun L : Spacetime4 →L[ℝ] ℝ => L (Pi.single 0 1))
      (fderivWithin_congr (fun y hy => h y hy) (h x hx))
  have hdtG_symm : ∀ x ∈ SelfSimilarDoubleCone, ∀ k i : Fin 3,
      dtWithin (dnGamma R k i) x = dtWithin (dnGamma R i k) x :=
    fun x hx k i => hdt_congr (fun y hy => dnGamma_symm (hR7.symm y hy) k i) hx
  have hdtG_tan : ∀ x ∈ SelfSimilarDoubleCone, ∀ i : Fin 3,
      x 1 * dtWithin (dnGamma R 0 i) x + x 2 * dtWithin (dnGamma R 1 i) x +
        x 3 * dtWithin (dnGamma R 2 i) x = 0 := by
    intro x hx i
    have h0 : dtWithin (fun y => y 1 * dnGamma R 0 i y + y 2 * dnGamma R 1 i y +
        y 3 * dnGamma R 2 i y) x = 0 := by
      rw [hdt_congr (f₂ := fun _ => (0 : ℝ))
        (fun y hy => dnGamma_tangent R hy.1 i) hx]
      exact partialDerivWithin_const SelfSimilarDoubleCone 0 0 x
    have h123 : dtWithin (fun y => y 1 * dnGamma R 0 i y + y 2 * dnGamma R 1 i y +
        y 3 * dnGamma R 2 i y) x =
        x 1 * dtWithin (dnGamma R 0 i) x + x 2 * dtWithin (dnGamma R 1 i) x +
          x 3 * dtWithin (dnGamma R 2 i) x := by
      unfold dtWithin
      have hc0 := (hG_c7 0 i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 7)
      have hc1 := (hG_c7 1 i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 7)
      have hc2 := (hG_c7 2 i).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 7)
      rw [partialDerivWithin_cone_add_fn
          (((contDiffOn_coord 1 1).mul hc0).add ((contDiffOn_coord 1 2).mul hc1))
          ((contDiffOn_coord 1 3).mul hc2) 0 x hx,
        partialDerivWithin_cone_add_fn ((contDiffOn_coord 1 1).mul hc0)
          ((contDiffOn_coord 1 2).mul hc1) 0 x hx,
        partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 1) hc0 0 x hx,
        partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 2) hc1 0 x hx,
        partialDerivWithin_cone_mul_fn (contDiffOn_coord 1 3) hc2 0 x hx,
        partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx) 1 0,
        partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx) 2 0,
        partialDerivWithin_coord (uniqueDiffOn_selfSimilarDoubleCone x hx) 3 0]
      simp
    linarith
  have hdtG_tr : ∀ x ∈ SelfSimilarDoubleCone,
      dtWithin (dnGamma R 0 0) x + dtWithin (dnGamma R 1 1) x + dtWithin (dnGamma R 2 2) x = 0 := by
    intro x hx
    have h0 : dtWithin (fun y => dnGamma R 0 0 y + dnGamma R 1 1 y + dnGamma R 2 2 y) x = 0 := by
      rw [hdt_congr (f₂ := fun _ => (0 : ℝ))
        (fun y hy => dnGamma_trace_eq_zero R hy.1) hx]
      exact partialDerivWithin_const SelfSimilarDoubleCone 0 0 x
    unfold dtWithin at h0 ⊢
    rw [partialDerivWithin_cone_add_fn
        (((hG_c7 0 0).of_le (by norm_num)).add ((hG_c7 1 1).of_le (by norm_num)))
        ((hG_c7 2 2).of_le (by norm_num)) 0 x hx,
      partialDerivWithin_cone_add_fn ((hG_c7 0 0).of_le (by norm_num))
        ((hG_c7 1 1).of_le (by norm_num)) 0 x hx] at h0
    exact h0
  have hBoch := w1L2Sq_spin2_bochner_weighted_sum
    (G := fun k i => dtWithin (dnGamma R k i))
    (fun k i => contDiffOn_dtWithin (n := 2) ((hG_c7 k i).of_le (by norm_num)))
    hdtG_symm hdtG_tan hdtG_tr
  have hBoch_bound :
      (∑ k : Fin 3, ∑ i : Fin 3, w1L2Sq (fun x => (1 - x 0) * dtWithin (dnGamma R k i) x)) ≤
        6 * K_D * B ^ 4 := by
    have hsum_D : (∑ i : Fin 3, w1L2Sq (D_gam i)) ≤ 3 * K_D * B ^ 4 := by
      calc ∑ i : Fin 3, w1L2Sq (D_gam i)
          ≤ ∑ _i : Fin 3, K_D * B ^ 4 := Finset.sum_le_sum fun i _ => hDgam_l2 i
        _ = 3 * K_D * B ^ 4 := by simp; ring
    linarith [hBoch, hsum_D]
  have hG_l2 : ∀ k i : Fin 3, w1L2Sq (dnGamma R k i) ≤ C_gam * B ^ 4 := by
    intro k i
    have hH := w1_biweighted_hardy ((hG_c7 k i).of_le (by norm_num)) (hG_in k i)
    have hnn_inner : ∀ a : Fin 3, 0 ≤ ∑ b : Fin 3, w1L2Sq (fun x => (1 - x 0) * dtWithin (dnGamma R a b) x) :=
      fun a => Finset.sum_nonneg fun b _ =>
        w1L2Sq_nonneg ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
          (contDiffOn_dtWithin (n := 0) ((hG_c7 a b).of_le (by norm_num))).continuousOn)
    have hle1 : w1L2Sq (fun x => (1 - x 0) * dtWithin (dnGamma R k i) x) ≤
        ∑ b : Fin 3, w1L2Sq (fun x => (1 - x 0) * dtWithin (dnGamma R k b) x) :=
      Finset.single_le_sum (fun b _ =>
        w1L2Sq_nonneg ((continuousOn_const.sub (contDiffOn_coord 0 0).continuousOn).mul
          (contDiffOn_dtWithin (n := 0) ((hG_c7 k b).of_le (by norm_num))).continuousOn))
        (Finset.mem_univ i)
    have hle2 : (∑ b : Fin 3, w1L2Sq (fun x => (1 - x 0) * dtWithin (dnGamma R k b) x)) ≤
        ∑ a : Fin 3, ∑ b : Fin 3, w1L2Sq (fun x => (1 - x 0) * dtWithin (dnGamma R a b) x) :=
      Finset.single_le_sum (fun a _ => hnn_inner a) (Finset.mem_univ k)
    dsimp [C_gam]
    linarith [hH, hle1, hle2, hBoch_bound]
  -- Step 3: Recombine all 5 sectors into `R x μ ν`.
  intro μ ν
  have hQ_l2 : w1L2Sq (dnQvv R) ≤ 4 * C_E ^ 2 * B ^ 4 := by
    have h1 := w1L2Sq_le_two_mul_sq_of_abs_le hM0 hQ_c7.continuousOn (fun x hx => hQ_b.abs_le hx)
    have h2 : 4 * M ^ 2 = 4 * C_E ^ 2 * B ^ 4 := by dsimp [M]; ring
    linarith
  have hR_int := w1L2Sq_remainder_le_five_sectors hR7 μ ν
  have hsumS_le : (∑ i : Fin 3, w1L2Sq (dnShift R i)) ≤ 3 * C_sh * B ^ 4 := by
    calc _ ≤ ∑ _i : Fin 3, C_sh * B ^ 4 := Finset.sum_le_sum fun i _ => hsh_g.2.2.2.2.2.2.2.1 i
      _ = 3 * C_sh * B ^ 4 := by simp; ring
  have hsumG_le : (∑ k : Fin 3, ∑ i : Fin 3, w1L2Sq (dnGamma R k i)) ≤ 9 * C_gam * B ^ 4 := by
    calc _ ≤ ∑ _k : Fin 3, ∑ _i : Fin 3, C_gam * B ^ 4 :=
          Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hG_l2 k i
      _ = 9 * C_gam * B ^ 4 := by simp; ring
  have hCR_eq : 5 * (64 * (C_at * B ^ 4) + 4 * C_E ^ 2 * B ^ 4 + 12 * (3 * C_sh * B ^ 4) +
      81 * (C_at * B ^ 4) + 9 * (9 * C_gam * B ^ 4)) ≤ C_R * B ^ 4 := by
    dsimp [C_R]
    have hnn_at : 0 ≤ C_at * B ^ 4 := by positivity
    have hnn_sh : 0 ≤ C_sh * B ^ 4 := by positivity
    nlinarith
  linarith [hR_int, hat_g.1, hQ_l2, hsumS_le, hat_g.2.2.2.2.1, hsumG_le, hCR_eq]

/-! ### Section 5: Bi-Cone `C⁷` Non-Existence Theorem and Finite-`ε ≠ 0` Satisfiability Witnesses -/

/-- **Non-Existence of `C⁷` Bi-Cone `v`-Shift Self-Similar Vacuum Continuations of Incoming
Fefferman–Graham Quadrupole Data** (conditional / `C⁷(W)` bi-cone regularity-breakdown theorem
toward Question 1 of Yakov Shlapentokh-Rothman, *Twisted Self-Similarity and the Einstein Vacuum
Equations*, *Commun. Math. Phys.* **401**(2) (2023), 2269–2325, §1.3, p. 9; `arXiv:2205.11715v2`):

For every `C_0 > 0`, there exists `ε_0 > 0` such that for every `ε : ℝ` with `0 < |ε| < ε_0`,
there is **no** `C⁷` `v`-shift self-similar double-null 4D Einstein vacuum metric `g` on the closed
double-cone wedge `SelfSimilarDoubleCone` (`{r > 0, -r ≤ t ≤ r}`) carrying the incoming
Fefferman–Graham quadrupole seed datum `HasIncomingFGQuadrupoleData g ε` with `C⁷(W₁)` smallness
`BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) (C_0 * |ε|)` — with **no** outgoing
boundary assumption on `{t = +r}`.

Equivalently, small-data `v`-shift self-similar 4D Einstein vacuum evolutions of the incoming
Fefferman–Graham quadrupole seed `(g_round, ε h^(1)_FG)` cannot extend in `v`-shift double-null
gauge across `SelfSimilarDoubleCone` up to `{t = +r}` with `C⁷(W₁)` norm `O(|ε|)`. -/
theorem no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole :
    ∀ C_0 : ℝ, 0 < C_0 →
    ∃ ε_0 : ℝ, 0 < ε_0 ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε_0 →
      ∀ g : Spacetime4 → MetricTensor4,
        (∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => g y μ ν) SelfSimilarDoubleCone) →
        IsVShiftDoubleNullVacuumMetric g →
        HasIncomingFGQuadrupoleData g ε →
        BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) (C_0 * |ε|) →
        False := by
  intro C_0 hC0_pos
  obtain ⟨δ_vDN, ε_vDN, hδv_pos, hεv_pos, hObs⟩ := biConeVDNLinearFiniteEpsObstruction
  obtain ⟨C_R, hCR1, hR_l2⟩ := exists_remainder_w1L2Sq_quartic_bound
  have hlin_ex : ∀ μ ν : Fin 4, ∃ M_l : ℝ, 1 ≤ M_l ∧
      BoundedCkWithinRec 7 (fun x => fgVDNLinearWave x μ ν) M_l := fun μ ν =>
    exists_boundedCkWithinRec_of_contDiffOn 7 ((isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 7).cn μ ν)
  choose M_l hMl1 hMl_rec using hlin_ex
  let C_lin : ℝ := ∑ μ : Fin 4, ∑ ν : Fin 4, M_l μ ν
  have hClin_pos : 0 < C_lin := by
    have h1 : 1 ≤ M_l 0 0 := hMl1 0 0
    have hnn : ∀ μ ν : Fin 4, 0 ≤ M_l μ ν := fun μ ν => by linarith [hMl1 μ ν]
    have hle : M_l 0 0 ≤ C_lin :=
      le_trans (Finset.single_le_sum (fun ν _ => hnn 0 ν) (Finset.mem_univ (0 : Fin 4)))
        (Finset.single_le_sum (fun μ _ => Finset.sum_nonneg fun ν _ => hnn μ ν) (Finset.mem_univ (0 : Fin 4)))
    linarith
  have hMl_le : ∀ μ ν : Fin 4, M_l μ ν ≤ C_lin := by
    intro μ ν
    have hnn : ∀ a b : Fin 4, 0 ≤ M_l a b := fun a b => by linarith [hMl1 a b]
    exact le_trans (Finset.single_le_sum (fun b _ => hnn μ b) (Finset.mem_univ ν))
      (Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => hnn a b) (Finset.mem_univ μ))
  let K_tot : ℝ := (6 * 10 ^ 28 : ℝ) * (Real.sqrt C_R * C_0 ^ 2 + (C_0 + C_lin))
  have hKtot_pos : 0 < K_tot := by
    have hsqrt : 0 < Real.sqrt C_R := Real.sqrt_pos.mpr (by linarith)
    positivity
  let η : ℝ := min (1 / 2 : ℝ) (δ_vDN / (2 * K_tot))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hδv_pos (by positivity))
  have hη_le_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_le_ratio : η ≤ δ_vDN / (2 * K_tot) := min_le_right _ _
  let ε_0 : ℝ := min ε_vDN (min (1 / (16 * C_0)) (η ^ 16))
  have hε0_pos : 0 < ε_0 :=
    lt_min hεv_pos (lt_min (div_pos zero_lt_one (by positivity)) (pow_pos hη_pos 16))
  refine ⟨ε_0, hε0_pos, ?_⟩
  intro ε hε_pos hε_lt g hgC7 hg hIn hBk
  have hε_lt_vDN : |ε| < ε_vDN := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_lt_B : |ε| < 1 / (16 * C_0) :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hε_lt_η16 : |ε| < η ^ 16 :=
    lt_of_lt_of_le hε_lt (le_trans (min_le_right _ _) (min_le_right _ _))
  have hB0 : 0 ≤ C_0 * |ε| := by positivity
  have hB16 : C_0 * |ε| ≤ 1 / 16 := by
    have h1 : |ε| * (16 * C_0) < 1 := by
      rwa [lt_div_iff₀ (by positivity : (0 : ℝ) < 16 * C_0)] at hε_lt_B
    linarith
  let R : Spacetime4 → MetricTensor4 := fun x => g x - (minkowskiMetric + ε • fgVDNLinearWave x)
  have hR7 : IsVShiftDoubleNullLinearPerturbation 7 R :=
    isVShiftDoubleNullLinearPerturbation_remainder (by norm_num : 1 ≤ 7) ε hgC7 hg
  have hR_w1 := hR_l2 hB0 hB16 hgC7 hg hIn hBk
  -- Define `v = |ε|^{1/16}` and `h = v^2 = |ε|^{1/8}` via iterated square roots.
  let s1 := Real.sqrt |ε|
  let s2 := Real.sqrt s1
  let h := Real.sqrt s2
  let v := Real.sqrt h
  have hs1_pos : 0 < s1 := Real.sqrt_pos.mpr hε_pos
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hs1_pos
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hs2_pos
  have hv_pos : 0 < v := Real.sqrt_pos.mpr hh_pos
  have hv2 : v ^ 2 = h := Real.sq_sqrt (le_of_lt hh_pos)
  have hh2 : h ^ 2 = s2 := Real.sq_sqrt (le_of_lt hs2_pos)
  have hs2_2 : s2 ^ 2 = s1 := Real.sq_sqrt (le_of_lt hs1_pos)
  have hs1_2 : s1 ^ 2 = |ε| := Real.sq_sqrt (le_of_lt hε_pos)
  have hv16 : v ^ 16 = |ε| := by
    calc v ^ 16 = (((v ^ 2) ^ 2) ^ 2) ^ 2 := by ring
      _ = ((h ^ 2) ^ 2) ^ 2 := by rw [hv2]
      _ = (s2 ^ 2) ^ 2 := by rw [hh2]
      _ = s1 ^ 2 := by rw [hs2_2]
      _ = |ε| := hs1_2
  have hh8 : h ^ 8 = |ε| := by
    calc h ^ 8 = ((h ^ 2) ^ 2) ^ 2 := by ring
      _ = (s2 ^ 2) ^ 2 := by rw [hh2]
      _ = s1 ^ 2 := by rw [hs2_2]
      _ = |ε| := hs1_2
  have hh4 : h ^ 4 = s1 := by
    calc h ^ 4 = (h ^ 2) ^ 2 := by ring
      _ = s2 ^ 2 := by rw [hh2]
      _ = s1 := hs2_2
  have hv_lt_η : v < η := by
    by_contra hge
    push Not at hge
    have hpow : η ^ 16 ≤ v ^ 16 := pow_le_pow_left₀ (le_of_lt hη_pos) hge 16
    linarith [hv16, hε_lt_η16]
  have hv_le_half : v ≤ 1 / 2 := le_trans (le_of_lt hv_lt_η) hη_le_half
  have hh_le_half : h ≤ 1 / 2 := by
    rw [← hv2]; nlinarith [hv_pos, hv_le_half]
  have hrpow32 : |ε| ^ ((3 : ℝ) / 2) = |ε| * s1 := by
    have h32 : ((3 : ℝ) / 2) = (1 : ℝ) + (1 / 2 : ℝ) := by norm_num
    rw [h32, Real.rpow_add hε_pos, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hC2_R : BoundedC2WithinOnUnitSlice R (δ_vDN * |ε| ^ ((3 : ℝ) / 2)) := by
    rw [← boundedCkWithinOnUnitSlice_two_iff]
    intro x hx μ ν I hI
    have hR_rec : BoundedCkWithinRec 7 (fun z => R z μ ν) ((C_0 + C_lin) * |ε|) := by
      have hg_rec : BoundedCkWithinRec 7 (fun z => (g z - minkowskiMetric) μ ν) (C_0 * |ε|) :=
        boundedCkWithinRec_of_iterated
          (by simpa [Matrix.sub_apply] using (hgC7 μ ν).sub contDiffOn_const)
          (fun z hz J hJ => hBk z hz μ ν J hJ)
      have hl_rec : BoundedCkWithinRec 7 (fun z => ε * fgVDNLinearWave z μ ν) (C_lin * |ε|) := by
        have h1 := ((hMl_rec μ ν).mono (hMl_le μ ν)).const_mul ε
        have h2 : |ε| * C_lin = C_lin * |ε| := mul_comm _ _
        rwa [h2] at h1
      have hsub := hg_rec.sub hl_rec
      have hsum_eq : C_0 * |ε| + C_lin * |ε| = (C_0 + C_lin) * |ε| := by ring
      rw [hsum_eq] at hsub
      exact hsub.congr fun z _ => by
        change (g z - minkowskiMetric) μ ν - ε * fgVDNLinearWave z μ ν =
          (g z - (minkowskiMetric + ε • fgVDNLinearWave z)) μ ν
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ring
    have hHom : IsZeroHomogOnCone (fun z => R z μ ν) :=
      isZeroHomogOnCone_entry_of_perturbation hR7 μ ν
    have hinterp := w1_c2_interpolation_of_l2_and_c7 hR_rec hHom hh_pos hh_le_half hx I hI
    -- Bound the L² term and the C^7 term by `v * (|ε| * s1)` (`= |ε|^(25/16)`).
    have hl2_sqrt : Real.sqrt (w1L2Sq (fun z => R z μ ν)) ≤ Real.sqrt C_R * C_0 ^ 2 * h ^ 16 := by
      have hle : w1L2Sq (fun z => R z μ ν) ≤ C_R * (C_0 ^ 2 * h ^ 16) ^ 2 := by
        have hrw : C_R * (C_0 * |ε|) ^ 4 = C_R * (C_0 ^ 2 * h ^ 16) ^ 2 := by
          rw [← hh8]; ring
        rw [← hrw]; exact hR_w1 μ ν
      calc Real.sqrt (w1L2Sq (fun z => R z μ ν))
          ≤ Real.sqrt (C_R * (C_0 ^ 2 * h ^ 16) ^ 2) := Real.sqrt_le_sqrt hle
        _ = Real.sqrt C_R * Real.sqrt ((C_0 ^ 2 * h ^ 16) ^ 2) :=
            Real.sqrt_mul (by linarith) _
        _ = Real.sqrt C_R * (C_0 ^ 2 * h ^ 16) := by
            rw [Real.sqrt_sq (by positivity)]
        _ = Real.sqrt C_R * C_0 ^ 2 * h ^ 16 := by ring
    have hsqrt_h3 : Real.sqrt (h ^ 3) = h * v := by
      have h3 : h ^ 3 = h ^ 2 * h := by ring
      rw [h3, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq (le_of_lt hh_pos)]
    have hterm1 : (h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq (fun z => R z μ ν)) ≤
        Real.sqrt C_R * C_0 ^ 2 * v * (|ε| * s1) := by
      calc (h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq (fun z => R z μ ν))
          ≤ (h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * (Real.sqrt C_R * C_0 ^ 2 * h ^ 16) :=
            mul_le_mul_of_nonneg_left hl2_sqrt (by positivity)
        _ = Real.sqrt C_R * C_0 ^ 2 * v * (|ε| * s1) := by
            rw [hsqrt_h3, ← hh8, ← hh4]
            have hh_ne : h ≠ 0 := ne_of_gt hh_pos
            have hv_ne : v ≠ 0 := ne_of_gt hv_pos
            field_simp [hh_ne, hv_ne]
            exact hv2.symm
    have hterm2 : h ^ 5 * ((C_0 + C_lin) * |ε|) ≤ (C_0 + C_lin) * v * (|ε| * s1) := by
      have hh_le_v : h ≤ v := by rw [← hv2]; nlinarith [hv_pos, hv_le_half]
      have h5 : h ^ 5 = h * s1 := by rw [← hh4]; ring
      calc h ^ 5 * ((C_0 + C_lin) * |ε|)
          = (C_0 + C_lin) * h * (|ε| * s1) := by rw [h5]; ring
        _ ≤ (C_0 + C_lin) * v * (|ε| * s1) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hh_le_v (by positivity))
              (by positivity)
    have hsum_le : (6 * 10 ^ 28 : ℝ) *
        ((h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq (fun z => R z μ ν)) +
          h ^ 5 * ((C_0 + C_lin) * |ε|)) ≤
        K_tot * v * (|ε| * s1) := by
      have h1 : (h ^ 2)⁻¹ * (Real.sqrt (h ^ 3))⁻¹ * Real.sqrt (w1L2Sq (fun z => R z μ ν)) +
          h ^ 5 * ((C_0 + C_lin) * |ε|) ≤
          (Real.sqrt C_R * C_0 ^ 2 + (C_0 + C_lin)) * v * (|ε| * s1) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 6 * 10 ^ 28)
      have h3 : (6 * 10 ^ 28 : ℝ) * ((Real.sqrt C_R * C_0 ^ 2 + (C_0 + C_lin)) * v * (|ε| * s1)) =
          K_tot * v * (|ε| * s1) := by dsimp [K_tot]; ring
      linarith
    have hKv_le : K_tot * v ≤ δ_vDN := by
      have h1 : v ≤ δ_vDN / (2 * K_tot) := le_trans (le_of_lt hv_lt_η) hη_le_ratio
      have h2 : v * (2 * K_tot) ≤ δ_vDN := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * K_tot)).mp h1
      linarith [hKtot_pos, hv_pos]
    calc |iteratedPDWithin I (fun z => R z μ ν) x|
        ≤ K_tot * v * (|ε| * s1) := le_trans hinterp hsum_le
      _ ≤ δ_vDN * (|ε| * s1) := mul_le_mul_of_nonneg_right hKv_le (by positivity)
      _ = δ_vDN * |ε| ^ ((3 : ℝ) / 2) := by rw [hrpow32]
  exact hObs ε hε_pos hε_lt_vDN g (fun μ ν => (hgC7 μ ν).of_le (by norm_num)) hg.1 hC2_R

/-- Any symmetric `4 × 4` matrix within `1 / 16` entrywise of `minkowskiMetric` has `(1, 3)`
Lorentzian signature. -/
private lemma isLorentzianSignature4_of_symm_maxDiff_le_one_sixteenth
    {G : MetricTensor4} (hSymm : G.IsSymm)
    (hDiff : ∀ μ ν : Fin 4, |G μ ν - minkowskiMetric μ ν| ≤ (1 / 16 : ℝ)) :
    IsLorentzianSignature4 G := by
  refine ⟨hSymm, ?_, ?_, ?_⟩
  · have hdet := det_le_neg_of_maxDiff_le_one_eighth G fun μ ν =>
      le_trans (hDiff μ ν) (by norm_num)
    linarith
  · have h00 := (abs_le.mp (hDiff 0 0)).2
    have hm00 : minkowskiMetric 0 0 = -1 := rfl
    linarith
  · intro v hv
    have hsv_pos : 0 < v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      by_contra hle
      push Not at hle
      have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      have hv2 : v 2 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
      exact hv (by ext i; fin_cases i <;> assumption)
    have hpair : ∀ i j : Fin 3,
        -(1 / 32 : ℝ) * (v i ^ 2 + v j ^ 2) ≤
          v i * (G i.succ j.succ - minkowskiMetric i.succ j.succ) * v j := by
      intro i j
      have habs : |v i * (G i.succ j.succ - minkowskiMetric i.succ j.succ) * v j| ≤
          (1 / 16 : ℝ) * (|v i| * |v j|) := by
        rw [abs_mul, abs_mul]
        calc |v i| * |G i.succ j.succ - minkowskiMetric i.succ j.succ| * |v j|
            = |G i.succ j.succ - minkowskiMetric i.succ j.succ| * (|v i| * |v j|) := by ring
          _ ≤ (1 / 16 : ℝ) * (|v i| * |v j|) :=
              mul_le_mul_of_nonneg_right (hDiff i.succ j.succ) (by positivity)
      have hgm : |v i| * |v j| ≤ (1 / 2 : ℝ) * (v i ^ 2 + v j ^ 2) := by
        nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
      have hlow := (abs_le.mp habs).1
      linarith
    have hm11 : minkowskiMetric 1 1 = 1 := rfl
    have hm22 : minkowskiMetric 2 2 = 1 := rfl
    have hm33 : minkowskiMetric 3 3 = 1 := rfl
    have hmoff : ∀ a b : Fin 4, a ≠ b → minkowskiMetric a b = 0 :=
      fun _ _ hne => Matrix.diagonal_apply_ne _ hne
    have hmink_q : (∑ i : Fin 3, ∑ j : Fin 3, v i * minkowskiMetric i.succ j.succ * v j) =
        v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      simp only [Fin.sum_univ_three, fin3_succ_zero, fin3_succ_one, fin3_succ_two]
      rw [hm11, hm22, hm33,
        hmoff 1 2 (by decide), hmoff 1 3 (by decide),
        hmoff 2 1 (by decide), hmoff 2 3 (by decide),
        hmoff 3 1 (by decide), hmoff 3 2 (by decide)]
      ring
    have hsplit : (∑ i : Fin 3, ∑ j : Fin 3, v i * G i.succ j.succ * v j) =
        (∑ i : Fin 3, ∑ j : Fin 3, v i * minkowskiMetric i.succ j.succ * v j) +
        (∑ i : Fin 3, ∑ j : Fin 3,
          v i * (G i.succ j.succ - minkowskiMetric i.succ j.succ) * v j) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hsplit, hmink_q]
    simp only [Fin.sum_univ_three]
    linarith [hpair 0 0, hpair 0 1, hpair 0 2, hpair 1 0, hpair 1 1, hpair 1 2,
      hpair 2 0, hpair 2 1, hpair 2 2]

/-- Any `C¹` tensor field `g` on `SelfSimilarDoubleCone` invariant under positive radial scaling
`c • x` (`c > 0`) satisfies the homothetic self-similarity equation `L_K g = 2 • g`. -/
private lemma lieDerivMetricWithin_eq_two_smul_of_ray_const
    {g : Spacetime4 → MetricTensor4}
    (hgC1 : ∀ μ ν : Fin 4, ContDiffOn ℝ 1 (fun y => g y μ ν) SelfSimilarDoubleCone)
    (hRay : ∀ x ∈ SelfSimilarDoubleCone, ∀ c : ℝ, 0 < c → g (c • x) = g x)
    {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone) :
    lieDerivMetricWithin SelfSimilarDoubleCone homotheticVec g x = (2 : ℝ) • g x := by
  ext μ ν
  rw [lieDerivMetricWithin_homotheticVec_apply _ (uniqueDiffOn_selfSimilarDoubleCone x hx)]
  let f : Spacetime4 → ℝ := fun y => g y μ ν
  let Lray : ℝ →L[ℝ] Spacetime4 := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) x
  have hmaps : Set.MapsTo Lray (Set.Ioi (0 : ℝ)) SelfSimilarDoubleCone :=
    fun τ hτ => smul_mem_selfSimilarDoubleCone hx hτ
  have hdf : DifferentiableWithinAt ℝ f SelfSimilarDoubleCone x :=
    ((hgC1 μ ν) x hx).differentiableWithinAt one_ne_zero
  have hL1 : Lray 1 = x := by ext β; simp [Lray]
  have hfd1 : HasFDerivWithinAt f (fderivWithin ℝ f SelfSimilarDoubleCone x)
      SelfSimilarDoubleCone (Lray 1) := by
    rw [hL1]; exact hdf.hasFDerivWithinAt
  have hray_d : HasDerivWithinAt Lray x (Set.Ioi (0 : ℝ)) 1 := by
    have h0 := (Lray.hasDerivAt (x := (1 : ℝ))).hasDerivWithinAt (s := Set.Ioi (0 : ℝ))
    rwa [hL1] at h0
  have hcomp := (hfd1.comp_hasDerivWithinAt 1 hray_d hmaps).hasDerivAt
    (Ioi_mem_nhds zero_lt_one)
  have hconst_ev : (f ∘ Lray) =ᶠ[nhds (1 : ℝ)] fun _ => f x := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with τ hτ
    exact congrFun (congrFun (hRay x hx τ hτ) μ) ν
  have hLx0 : (fderivWithin ℝ f SelfSimilarDoubleCone x) x = 0 :=
    hcomp.unique ((hasDerivAt_const (1 : ℝ) (f x)).congr_of_eventuallyEq hconst_ev)
  have hsum0 : (∑ α : Fin 4, x α * partialDerivWithin SelfSimilarDoubleCone f α x) = 0 := by
    have hx_dec : x = ∑ α : Fin 4, x α • Pi.single α (1 : ℝ) := by
      ext β; simp [Pi.single_apply]
    conv at hLx0 => lhs; arg 2; rw [hx_dec]
    rw [map_sum] at hLx0
    have hrw : (∑ α : Fin 4,
        (fderivWithin ℝ f SelfSimilarDoubleCone x) (x α • Pi.single α (1 : ℝ))) =
        ∑ α : Fin 4, x α * partialDerivWithin SelfSimilarDoubleCone f α x :=
      Finset.sum_congr rfl fun α _ => by rw [map_smul, smul_eq_mul]; rfl
    rwa [hrw] at hLx0
  change (∑ α : Fin 4, x α * partialDerivWithin SelfSimilarDoubleCone f α x) + 2 * g x μ ν =
    ((2 : ℝ) • g x) μ ν
  rw [hsum0, zero_add]
  simp only [Matrix.smul_apply, smul_eq_mul]

private lemma mul_minkowskiMetric_apply (M : MetricTensor4) (a κ : Fin 4) :
    (M * minkowskiMetric) a κ = M a κ * minkowskiMetric κ κ := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_single κ (fun b _ hne => ?_) (fun hm => False.elim (hm (Finset.mem_univ κ)))
  have h0 : minkowskiMetric b κ = 0 := Matrix.diagonal_apply_ne _ hne
  rw [h0, mul_zero]

private lemma minkowskiMetric_entry_abs_le_one (μ ν : Fin 4) : |minkowskiMetric μ ν| ≤ 1 := by
  fin_cases μ <;> fin_cases ν <;> norm_num [minkowskiMetric]

private lemma bilinearEval_minkowskiMetric_duCovec_self {x : Spacetime4}
    (hx : x ∈ SelfSimilarDoubleCone) :
    bilinearEval minkowskiMetric (duCovec x) (duCovec x) = 0 := by
  have h := isVShiftDoubleNullVacuumMetric_minkowski.2.2.2.1 x hx
  rwa [minkowskiMetric_inv] at h

/-- Universal `C⁷(W₁)` bound for `(g ·)⁻¹` whenever `g` has `C⁷(W₁)` entry bound `≤ 2` and
`(g y).det ≤ -(349 / 2048)` on `SelfSimilarDoubleCone`. -/
private noncomputable def univInvCk7Const : ℝ :=
  let C_sub3 : ℝ := 6 * ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ 7 * 2 * 2) * 2)
  let C_det : ℝ := 4 * ((2 : ℝ) ^ 7 * 2 * C_sub3)
  (2 : ℝ) ^ 7 * invCkBound (1 / 8 : ℝ) C_det 7 * C_sub3

private lemma univInvCk7Const_pos : 0 < univInvCk7Const := by
  unfold univInvCk7Const
  dsimp only
  have hd : 0 < invCkBound (1 / 8 : ℝ)
      (4 * ((2 : ℝ) ^ 7 * 2 * (6 * ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ 7 * 2 * 2) * 2)))) 7 :=
    invCkBound_pos (by norm_num) 7
  positivity

private lemma boundedCkWithinRec_seven_inv_of_le_two
    {g : Spacetime4 → MetricTensor4}
    (hg_rec : ∀ μ ν : Fin 4, BoundedCkWithinRec 7 (fun y => g y μ ν) 2)
    (hdet_le : ∀ y ∈ SelfSimilarDoubleCone, (g y).det ≤ -(349 / 2048 : ℝ))
    (γ δ : Fin 4) :
    BoundedCkWithinRec 7 (fun y => (g y)⁻¹ γ δ) univInvCk7Const := by
  let C_sub3 : ℝ := 6 * ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ 7 * 2 * 2) * 2)
  let C_det : ℝ := 4 * ((2 : ℝ) ^ 7 * 2 * C_sub3)
  have hdet_ne : ∀ y ∈ SelfSimilarDoubleCone, (g y).det ≠ 0 :=
    fun y hy => ne_of_lt (lt_of_le_of_lt (hdet_le y hy) (by norm_num))
  have hdet3 : ∀ (r_idx c_idx : Fin 3 → Fin 4),
      BoundedCkWithinRec 7
        (fun y => (Matrix.of fun p q : Fin 3 => g y (r_idx p) (c_idx q)).det) C_sub3 := by
    intro r_idx c_idx
    have h3 : (fun y => (Matrix.of fun p q : Fin 3 => g y (r_idx p) (c_idx q)).det) =
        fun y =>
          (((g y (r_idx 0) (c_idx 0) * g y (r_idx 1) (c_idx 1)) * g y (r_idx 2) (c_idx 2) +
            (g y (r_idx 0) (c_idx 1) * g y (r_idx 1) (c_idx 2)) * g y (r_idx 2) (c_idx 0)) +
           (g y (r_idx 0) (c_idx 2) * g y (r_idx 1) (c_idx 0)) * g y (r_idx 2) (c_idx 1)) -
          (((g y (r_idx 0) (c_idx 2) * g y (r_idx 1) (c_idx 1)) * g y (r_idx 2) (c_idx 0) +
            (g y (r_idx 0) (c_idx 0) * g y (r_idx 1) (c_idx 2)) * g y (r_idx 2) (c_idx 1)) +
           (g y (r_idx 0) (c_idx 1) * g y (r_idx 1) (c_idx 0)) * g y (r_idx 2) (c_idx 2)) := by
      funext y; rw [Matrix.det_fin_three]; simp only [Matrix.of_apply]; ring
    have m3 : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Fin 3),
        BoundedCkWithinRec 7
          (fun y => (g y (r_idx a₁) (c_idx b₁) * g y (r_idx a₂) (c_idx b₂)) *
            g y (r_idx a₃) (c_idx b₃))
          ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ 7 * 2 * 2) * 2) :=
      fun a₁ b₁ a₂ b₂ a₃ b₃ => ((hg_rec _ _).mul (hg_rec _ _)).mul (hg_rec _ _)
    exact (((((m3 0 0 1 1 2 2).add (m3 0 1 1 2 2 0)).add (m3 0 2 1 0 2 1)).sub
      (((m3 0 2 1 1 2 0).add (m3 0 0 1 2 2 1)).add (m3 0 1 1 0 2 2))).mono
      (by dsimp only [C_sub3]; linarith)).congr fun y _ => (congrFun h3 y).symm
  have hdet_rec : BoundedCkWithinRec 7 (fun y => (g y).det) C_det := by
    have hterm : ∀ j : Fin 4,
        BoundedCkWithinRec 7
          (fun y => (-1 : ℝ) ^ (j : ℕ) *
            (g y 0 j * (Matrix.of fun p q : Fin 3 => g y p.succ (j.succAbove q)).det))
          ((2 : ℝ) ^ 7 * 2 * C_sub3) := by
      intro j
      have hm := ((hg_rec 0 j).mul (hdet3 Fin.succ j.succAbove)).const_mul ((-1 : ℝ) ^ (j : ℕ))
      have hsign : |(-1 : ℝ) ^ (j : ℕ)| = 1 := by simp
      rwa [hsign, one_mul] at hm
    refine (BoundedCkWithinRec.fin4_sum hterm).congr fun y _ => ?_
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [Matrix.submatrix]; ring
  have hdet_inv_rec : BoundedCkWithinRec 7 (fun y => ((g y).det)⁻¹)
      (invCkBound (1 / 8 : ℝ) C_det 7) :=
    hdet_rec.inv_of_abs_ge (by norm_num) hdet_ne fun x hx => by
      have hle := hdet_le x (unitRadiusDoubleConeSlice_subset_selfSimilarDoubleCone hx)
      rw [abs_of_neg (lt_of_le_of_lt hle (by norm_num))]; linarith
  have hadj : BoundedCkWithinRec 7 (fun y => (g y).adjugate γ δ) C_sub3 := by
    have hm := (hdet3 δ.succAbove γ.succAbove).const_mul ((-1 : ℝ) ^ ((δ : ℕ) + (γ : ℕ)))
    have hsign : |(-1 : ℝ) ^ ((δ : ℕ) + (γ : ℕ))| = 1 := by simp
    rw [hsign, one_mul] at hm
    refine hm.congr fun y _ => ?_
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]; rfl
  change BoundedCkWithinRec 7 (fun y => (g y)⁻¹ γ δ)
    ((2 : ℝ) ^ 7 * invCkBound (1 / 8 : ℝ) C_det 7 * C_sub3)
  refine (hdet_inv_rec.mul hadj).congr fun y _ => ?_
  rw [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv', smul_eq_mul]

attribute [irreducible] univInvCk7Const

private noncomputable def witG0 (ε : ℝ) (x : Spacetime4) : MetricTensor4 :=
  minkowskiMetric + ε • fgVDNLinearWave x

private noncomputable def witCEik (ε : ℝ) (x : Spacetime4) : ℝ :=
  4 * bilinearEval (witG0 ε x)⁻¹ (duCovec x) (duCovec x)

private noncomputable def witEikMat (ε : ℝ) (x : Spacetime4) : MetricTensor4 :=
  Matrix.of fun μ ν => witCEik ε x * (dvCovec x μ * dvCovec x ν)

private noncomputable def witMetric (ε : ℝ) (x : Spacetime4) : MetricTensor4 :=
  witG0 ε x + witEikMat ε x

private noncomputable def witPert (ε : ℝ) (x : Spacetime4) : MetricTensor4 :=
  witMetric ε x - minkowskiMetric

private lemma witG0_apply (ε : ℝ) (x : Spacetime4) (μ ν : Fin 4) :
    witG0 ε x μ ν = minkowskiMetric μ ν + ε * fgVDNLinearWave x μ ν := by
  unfold witG0
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

private lemma witEikMat_apply (ε : ℝ) (x : Spacetime4) (μ ν : Fin 4) :
    witEikMat ε x μ ν = witCEik ε x * (dvCovec x μ * dvCovec x ν) := rfl

private lemma witMetric_apply (ε : ℝ) (x : Spacetime4) (μ ν : Fin 4) :
    witMetric ε x μ ν =
      minkowskiMetric μ ν + ε * fgVDNLinearWave x μ ν +
        witCEik ε x * (dvCovec x μ * dvCovec x ν) := by
  unfold witMetric
  rw [Matrix.add_apply, witG0_apply, witEikMat_apply]

private lemma witPert_apply (ε : ℝ) (x : Spacetime4) (μ ν : Fin 4) :
    witPert ε x μ ν =
      ε * fgVDNLinearWave x μ ν + witCEik ε x * (dvCovec x μ * dvCovec x ν) := by
  unfold witPert
  rw [Matrix.sub_apply, witMetric_apply]
  ring

private lemma witMetric_ray_const (ε : ℝ) {x : Spacetime4} (hx : x ∈ SelfSimilarDoubleCone)
    {c : ℝ} (hc : 0 < c) :
    witMetric ε (c • x) = witMetric ε x := by
  have hH : fgVDNLinearWave (c • x) = fgVDNLinearWave x := by
    ext μ ν
    exact eq_of_isZeroHomogOnCone_smul
      ((isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 1).cn μ ν)
      (isZeroHomogOnCone_entry_of_perturbation
        (isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 1) μ ν) hx hc
  have hr : spatialRadius x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hx.1)
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hdu : duCovec (c • x) = duCovec x := by
    ext μ; fin_cases μ <;>
      (simp [duCovec, Pi.smul_apply, smul_eq_mul, spatialRadius_smul_pos hc x];
       try field_simp [hr, hc_ne])
  have hdv : dvCovec (c • x) = dvCovec x := by
    ext μ; fin_cases μ <;>
      (simp [dvCovec, Pi.smul_apply, smul_eq_mul, spatialRadius_smul_pos hc x];
       try field_simp [hr, hc_ne])
  have hg0 : witG0 ε (c • x) = witG0 ε x := by unfold witG0; rw [hH]
  have hcE : witCEik ε (c • x) = witCEik ε x := by unfold witCEik; rw [hg0, hdu]
  have heik : witEikMat ε (c • x) = witEikMat ε x := by
    ext μ ν; simp only [witEikMat_apply, hcE, hdv]
  unfold witMetric; rw [hg0, heik]

private lemma witMetric_isSymm (ε : ℝ) (y : Spacetime4) : (witMetric ε y).IsSymm := by
  ext μ ν
  rw [Matrix.transpose_apply, witMetric_apply, witMetric_apply,
    minkowskiMetric_isSymm.apply μ ν, (fgVDNLinearWave_isSymm y).apply μ ν]
  ring

private lemma witMetric_isVShiftDoubleNullGaugeMetric (ε : ℝ)
    (hc7 : ∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => witMetric ε y μ ν) SelfSimilarDoubleCone)
    (hg0_det_ne : ∀ y ∈ SelfSimilarDoubleCone, (witG0 ε y).det ≠ 0)
    (hdiff : ∀ y ∈ SelfSimilarDoubleCone, ∀ μ ν : Fin 4,
      |witMetric ε y μ ν - minkowskiMetric μ ν| ≤ (1 / 16 : ℝ)) :
    IsVShiftDoubleNullGaugeMetric (witMetric ε) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨isLorentzianSignature4_of_symm_maxDiff_le_one_sixteenth
      (witMetric_isSymm ε x) (hdiff x hx),
      lieDerivMetricWithin_eq_two_smul_of_ray_const
        (fun μ ν => (hc7 μ ν).of_le (by norm_num))
        (fun y hy c hc => witMetric_ray_const ε hy hc) hx⟩
  · intro x hx
    have h1 := bilinearEval_minkowski_incomingNullGen_self hx.1
    have h2 : bilinearEval (fgVDNLinearWave x) (incomingNullGen x) (incomingNullGen x) = 0 := by
      rw [bilinearEval_eq_dotProduct_mulVec, fgVDNLinearWave_mulVec_incomingNullGen hx.1,
        dotProduct_zero]
    have h3 : dotProduct (dvCovec x) (incomingNullGen x) = 0 := dvCovec_dot_incomingNullGen hx.1
    have hbil : bilinearEval (witMetric ε x) (incomingNullGen x) (incomingNullGen x) =
        bilinearEval minkowskiMetric (incomingNullGen x) (incomingNullGen x) +
        ε * bilinearEval (fgVDNLinearWave x) (incomingNullGen x) (incomingNullGen x) +
        witCEik ε x * dotProduct (dvCovec x) (incomingNullGen x) ^ 2 := by
      unfold bilinearEval dotProduct
      simp only [witMetric_apply, Fin.sum_univ_four]
      ring
    rw [hbil, h1, h2, h3]; ring
  · intro x hx i
    have h1 := bilinearEval_minkowski_incoming_of_isSphereTangentVec
      (isSphereTangentVec_sphereProjVec i hx.1)
    have h2 : bilinearEval (fgVDNLinearWave x) (incomingNullGen x) (sphereProjVec i x) = 0 := by
      rw [bilinearEval_symm (fgVDNLinearWave_isSymm x), bilinearEval_eq_dotProduct_mulVec,
        fgVDNLinearWave_mulVec_incomingNullGen hx.1, dotProduct_zero]
    have h3 : dotProduct (dvCovec x) (incomingNullGen x) = 0 := dvCovec_dot_incomingNullGen hx.1
    have hbil : bilinearEval (witMetric ε x) (incomingNullGen x) (sphereProjVec i x) =
        bilinearEval minkowskiMetric (incomingNullGen x) (sphereProjVec i x) +
        ε * bilinearEval (fgVDNLinearWave x) (incomingNullGen x) (sphereProjVec i x) +
        witCEik ε x * dotProduct (dvCovec x) (incomingNullGen x) *
          dotProduct (dvCovec x) (sphereProjVec i x) := by
      unfold bilinearEval dotProduct
      simp only [witMetric_apply, Fin.sum_univ_four]
      ring
    rw [hbil, h1, h2, h3]; ring
  · intro x hx
    -- Exact Sherman–Morrison rank-1 inverse of `witMetric ε x`:
    let A_wit : MetricTensor4 :=
      (witG0 ε x)⁻¹ -
        Matrix.of fun γ δ => (witCEik ε x / 4) * (incomingNullGen x γ * incomingNullGen x δ)
    have hU0 : IsUnit (witG0 ε x).det := isUnit_iff_ne_zero.mpr (hg0_det_ne x hx)
    have hright0 : witG0 ε x * (witG0 ε x)⁻¹ = 1 := Matrix.mul_nonsing_inv (witG0 ε x) hU0
    have hg0_Lm : ∀ μ : Fin 4,
        (∑ κ : Fin 4, witG0 ε x μ κ * incomingNullGen x κ) = -2 * dvCovec x μ := by
      intro μ
      have hfg_Lm := congrFun (fgVDNLinearWave_mulVec_incomingNullGen hx.1) μ
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hfg_Lm
      have heta_Lm : (∑ κ : Fin 4, minkowskiMetric μ κ * incomingNullGen x κ) =
          -2 * dvCovec x μ := by
        have hm0 : minkowskiMetric 0 0 = -1 := rfl
        have hm1 : minkowskiMetric 1 1 = 1 := rfl
        have hm2 : minkowskiMetric 2 2 = 1 := rfl
        have hm3 : minkowskiMetric 3 3 = 1 := rfl
        have hmoff : ∀ a b : Fin 4, a ≠ b → minkowskiMetric a b = 0 :=
          fun _ _ hne => Matrix.diagonal_apply_ne _ hne
        fin_cases μ <;>
          (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three, Fin.sum_univ_four,
             dvCovec, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
             incomingNullGen_zero, incomingNullGen_one, incomingNullGen_two, incomingNullGen_three]
           try rw [hm0]
           try rw [hm1]
           try rw [hm2]
           try rw [hm3]
           try rw [hmoff 0 1 (by decide), hmoff 0 2 (by decide), hmoff 0 3 (by decide)]
           try rw [hmoff 1 0 (by decide), hmoff 1 2 (by decide), hmoff 1 3 (by decide)]
           try rw [hmoff 2 0 (by decide), hmoff 2 1 (by decide), hmoff 2 3 (by decide)]
           try rw [hmoff 3 0 (by decide), hmoff 3 1 (by decide), hmoff 3 2 (by decide)]
           ring)
      have hsplit : (∑ κ : Fin 4, witG0 ε x μ κ * incomingNullGen x κ) =
          (∑ κ : Fin 4, minkowskiMetric μ κ * incomingNullGen x κ) +
          ε * (∑ κ : Fin 4, fgVDNLinearWave x μ κ * incomingNullGen x κ) := by
        simp only [witG0_apply, Fin.sum_univ_four]
        ring
      rw [hsplit, heta_Lm, hfg_Lm, mul_zero, add_zero]
    have hdv_g0inv : ∀ ν : Fin 4,
        (∑ μ : Fin 4, dvCovec x μ * (witG0 ε x)⁻¹ μ ν) = -(1 / 2 : ℝ) * incomingNullGen x ν := by
      intro ν
      have hg0_sym : ∀ μ κ : Fin 4, witG0 ε x μ κ = witG0 ε x κ μ := by
        intro μ κ
        rw [witG0_apply, witG0_apply, minkowskiMetric_isSymm.apply κ μ,
          (fgVDNLinearWave_isSymm x).apply κ μ]
      have h1 : -2 * (∑ μ : Fin 4, dvCovec x μ * (witG0 ε x)⁻¹ μ ν) =
          ∑ μ : Fin 4, (∑ κ : Fin 4, witG0 ε x μ κ * incomingNullGen x κ) * (witG0 ε x)⁻¹ μ ν := by
        simp_rw [hg0_Lm]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
      have h2 : (∑ μ : Fin 4, (∑ κ : Fin 4, witG0 ε x μ κ * incomingNullGen x κ) * (witG0 ε x)⁻¹ μ ν) =
          ∑ κ : Fin 4, incomingNullGen x κ * (witG0 ε x * (witG0 ε x)⁻¹) κ ν := by
        simp only [Matrix.mul_apply, hg0_sym, Fin.sum_univ_four]; ring
      have h3 : (∑ κ : Fin 4, incomingNullGen x κ * (witG0 ε x * (witG0 ε x)⁻¹) κ ν) =
          incomingNullGen x ν := by
        rw [hright0]; simp [Matrix.one_apply]
      linarith
    have hdv_Lm : (∑ κ : Fin 4, dvCovec x κ * incomingNullGen x κ) = 0 :=
      dvCovec_dot_incomingNullGen hx.1
    have hGA : witMetric ε x * A_wit = 1 := by
      ext μ ν
      rw [Matrix.mul_apply]
      have hA_ap : ∀ κ δ : Fin 4,
          A_wit κ δ = (witG0 ε x)⁻¹ κ δ -
            (witCEik ε x / 4) * (incomingNullGen x κ * incomingNullGen x δ) :=
        fun _ _ => rfl
      have hM_ap : ∀ α κ : Fin 4,
          witMetric ε x α κ = witG0 ε x α κ + witCEik ε x * (dvCovec x α * dvCovec x κ) :=
        fun _ _ => rfl
      have hrew : (∑ κ : Fin 4, witMetric ε x μ κ * A_wit κ ν) =
          (witG0 ε x * (witG0 ε x)⁻¹) μ ν -
          (witCEik ε x / 4) * incomingNullGen x ν * (∑ κ : Fin 4, witG0 ε x μ κ * incomingNullGen x κ) +
          witCEik ε x * dvCovec x μ * (∑ κ : Fin 4, dvCovec x κ * (witG0 ε x)⁻¹ κ ν) -
          (witCEik ε x * (witCEik ε x / 4) * dvCovec x μ * incomingNullGen x ν) *
            (∑ κ : Fin 4, dvCovec x κ * incomingNullGen x κ) := by
        simp only [hM_ap, hA_ap, Matrix.mul_apply, Fin.sum_univ_four]
        ring
      rw [hrew, hright0, hg0_Lm μ, hdv_g0inv ν, hdv_Lm]
      ring
    have hinv_eq : (witMetric ε x)⁻¹ = A_wit := Matrix.inv_eq_right_inv hGA
    rw [hinv_eq]
    have hdu_Lm : dotProduct (duCovec x) (incomingNullGen x) = 1 :=
      duCovec_dot_incomingNullGen hx.1
    have hA_ap : ∀ κ δ : Fin 4,
        A_wit κ δ = (witG0 ε x)⁻¹ κ δ -
          (witCEik ε x / 4) * (incomingNullGen x κ * incomingNullGen x δ) :=
      fun _ _ => rfl
    have heik_eval : bilinearEval A_wit (duCovec x) (duCovec x) =
        bilinearEval (witG0 ε x)⁻¹ (duCovec x) (duCovec x) -
          (witCEik ε x / 4) * dotProduct (duCovec x) (incomingNullGen x) ^ 2 := by
      unfold bilinearEval dotProduct
      simp only [hA_ap, Fin.sum_univ_four]
      ring
    rw [heik_eval, hdu_Lm]
    unfold witCEik; ring
  · intro x hx
    have h1 := bilinearEval_minkowski_incoming_outgoing hx.1
    have h2 : bilinearEval (fgVDNLinearWave x) (incomingNullGen x) (outgoingNullGen x) = 0 := by
      rw [bilinearEval_symm (fgVDNLinearWave_isSymm x), bilinearEval_eq_dotProduct_mulVec,
        fgVDNLinearWave_mulVec_incomingNullGen hx.1, dotProduct_zero]
    have h3 : dotProduct (dvCovec x) (incomingNullGen x) = 0 := dvCovec_dot_incomingNullGen hx.1
    have hbil : bilinearEval (witMetric ε x) (incomingNullGen x) (outgoingNullGen x) =
        bilinearEval minkowskiMetric (incomingNullGen x) (outgoingNullGen x) +
        ε * bilinearEval (fgVDNLinearWave x) (incomingNullGen x) (outgoingNullGen x) +
        witCEik ε x * dotProduct (dvCovec x) (incomingNullGen x) *
          dotProduct (dvCovec x) (outgoingNullGen x) := by
      unfold bilinearEval dotProduct
      simp only [witMetric_apply, Fin.sum_univ_four]
      ring
    rw [hbil, h1, h2, h3]; norm_num

/-- **Finite-`ε` (`ε ≠ 0`) Satisfiability Witness for `v`-Shift Double-Null Gauge, Incoming
Fefferman–Graham Quadrupole Data, `O(|ε|)` `C⁷(W₁)` Smallness, and `O(ε²)` `C⁵(W₁)` Approximate
Vacuum**:

There exist `ε_wit > 0` and `C_wit > 0` such that for every `ε : ℝ` with `0 < |ε| < ε_wit`,
the rank-1 Sherman–Morrison eikonal completion `g_ε` of `η + ε • fgVDNLinearWave` on
`SelfSimilarDoubleCone` simultaneously satisfies:
1. `C⁷` regularity on `SelfSimilarDoubleCone`,
2. exact nonlinear `v`-shift self-similar double-null Lorentzian gauge
   `IsVShiftDoubleNullGaugeMetric g_ε` (including `(1, 3)`-Lorentzian signature, `L_K g_ε = 2 g_ε`,
   `g_ε(L_-, L_-) = g_ε(L_-, P_i) = 0`, exact outgoing null eikonal `(du)ᵀ g_ε⁻¹ (du) = 0`, and
   `g_ε(L_-, L_+) < 0`),
3. exact incoming Fefferman–Graham quadrupole characteristic data
   `HasIncomingFGQuadrupoleData g_ε ε`,
4. non-vanishing incoming quadrupole transverse shear (`= 6 * ε ≠ 0`) at `sampleIncomingConePoint`
   (in particular `g_ε` is genuinely non-Minkowski for every `0 < |ε| < ε_wit`),
5. `O(|ε|)` `C⁷(W₁)` smallness
   `BoundedCkWithinOnUnitSlice 7 (fun x => g_ε x - minkowskiMetric) (C_wit * |ε|)`, and
6. `O(ε²)` `C⁵(W₁)` nonlinear Einstein vacuum residual
   `BoundedCkWithinOnUnitSlice 5 (ricciTensorWithin SelfSimilarDoubleCone g_ε) (C_wit * ε ^ 2)`.

Together with `no_c7_biCone_vShiftDoubleNull_continuation_of_fgQuadrupole`, this demonstrates that
all kinematic, gauge, regularity, incoming quadrupole seed, and `O(|ε|)` `C⁷(W₁)` smallness
hypotheses are mutually consistent at finite `ε ≠ 0` up to first order in `Ric(g_ε)`, and that the
obstruction arises specifically from the nonlinear Einstein vacuum equation `Ric(g) = 0`. -/
theorem exists_finiteEps_vShiftGauge_quadrupole_approxVacuum_witness :
    ∃ (ε_wit C_wit : ℝ), 0 < ε_wit ∧ 0 < C_wit ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| < ε_wit →
      ∃ g : Spacetime4 → MetricTensor4,
        (∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => g y μ ν) SelfSimilarDoubleCone) ∧
        IsVShiftDoubleNullGaugeMetric g ∧
        HasIncomingFGQuadrupoleData g ε ∧
        (let Dg := fun a b : Fin 3 =>
          bilinearEval (outgoingNullDerivWithin g sampleIncomingConePoint)
            (sphereProjVec a sampleIncomingConePoint)
            (sphereProjVec b sampleIncomingConePoint)
         Dg 1 2 - (1 / 2 : ℝ) * (∑ k : Fin 3, Dg k k) *
           sphereProjVec 1 sampleIncomingConePoint (2 : Fin 3).succ ≠ 0) ∧
        BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) (C_wit * |ε|) ∧
        BoundedCkWithinOnUnitSlice 5
          (ricciTensorWithin SelfSimilarDoubleCone g) (C_wit * ε ^ 2) := by
  have hdu_c7 : ∀ ν : Fin 4, ContDiffOn ℝ 7 (fun x => duCovec x ν) SelfSimilarDoubleCone := by
    intro ν; fin_cases ν
    · simp only [fin4_mk_zero, duCovec, fin4Select_zero]; exact contDiffOn_const
    · simp only [fin4_mk_one, duCovec, fin4Select_one]
      exact (contDiffOn_coord 7 1).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 7))
        fun x hx => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))
    · simp only [fin4_mk_two, duCovec, fin4Select_two]
      exact (contDiffOn_coord 7 2).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 7))
        fun x hx => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))
    · simp only [fin4_mk_three, duCovec, fin4Select_three]
      exact (contDiffOn_coord 7 3).neg.div (contDiffOn_const.mul (contDiffOn_spatialRadius 7))
        fun x hx => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))
  have hdv_c7 : ∀ ν : Fin 4, ContDiffOn ℝ 7 (fun x => dvCovec x ν) SelfSimilarDoubleCone := by
    intro ν; fin_cases ν
    · simp only [fin4_mk_zero, dvCovec, fin4Select_zero]; exact contDiffOn_const
    · simp only [fin4_mk_one, dvCovec, fin4Select_one]
      exact (contDiffOn_coord 7 1).div (contDiffOn_const.mul (contDiffOn_spatialRadius 7))
        fun x hx => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))
    · simp only [fin4_mk_two, dvCovec, fin4Select_two]
      exact (contDiffOn_coord 7 2).div (contDiffOn_const.mul (contDiffOn_spatialRadius 7))
        fun x hx => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))
    · simp only [fin4_mk_three, dvCovec, fin4Select_three]
      exact (contDiffOn_coord 7 3).div (contDiffOn_const.mul (contDiffOn_spatialRadius 7))
        fun x hx => ne_of_gt (mul_pos two_pos (Real.sqrt_pos.mpr hx.1))
  obtain ⟨M_H, hMH_ge1, hH_rec⟩ :
      ∃ M_H : ℝ, 1 ≤ M_H ∧
        ∀ μ ν : Fin 4, BoundedCkWithinRec 7 (fun x => fgVDNLinearWave x μ ν) M_H := by
    choose M_Hij hMHij1 hb_Hij using fun (p : Fin 4 × Fin 4) =>
      exists_boundedCkWithinRec_of_contDiffOn 7
        ((isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 7).cn p.1 p.2)
    refine ⟨1 + ∑ p : Fin 4 × Fin 4, M_Hij p, ?_, fun μ ν => (hb_Hij (μ, ν)).mono ?_⟩
    · have hs : 0 ≤ ∑ p : Fin 4 × Fin 4, M_Hij p :=
        Finset.sum_nonneg fun p _ => by linarith [hMHij1 p]
      linarith
    · have hle := Finset.single_le_sum (fun p _ => show 0 ≤ M_Hij p by linarith [hMHij1 p])
        (Finset.mem_univ (μ, ν))
      linarith
  obtain ⟨M_uv, hMuv_ge1, hdu_rec, hdv_rec⟩ :
      ∃ M_uv : ℝ, 1 ≤ M_uv ∧
        (∀ ν : Fin 4, BoundedCkWithinRec 7 (fun x => duCovec x ν) M_uv) ∧
        (∀ ν : Fin 4, BoundedCkWithinRec 7 (fun x => dvCovec x ν) M_uv) := by
    choose M_duv hMduv1 hb_du using fun ν : Fin 4 =>
      exists_boundedCkWithinRec_of_contDiffOn 7 (hdu_c7 ν)
    choose M_dvv hMdvv1 hb_dv using fun ν : Fin 4 =>
      exists_boundedCkWithinRec_of_contDiffOn 7 (hdv_c7 ν)
    refine ⟨1 + (∑ ν : Fin 4, M_duv ν) + (∑ ν : Fin 4, M_dvv ν), ?_,
      fun ν => (hb_du ν).mono ?_, fun ν => (hb_dv ν).mono ?_⟩
    · have hs1 : 0 ≤ ∑ ν : Fin 4, M_duv ν := Finset.sum_nonneg fun ν _ => by linarith [hMduv1 ν]
      have hs2 : 0 ≤ ∑ ν : Fin 4, M_dvv ν := Finset.sum_nonneg fun ν _ => by linarith [hMdvv1 ν]
      linarith
    · have hle := Finset.single_le_sum (fun a _ => show 0 ≤ M_duv a by linarith [hMduv1 a])
        (Finset.mem_univ ν)
      have hs2 : 0 ≤ ∑ a : Fin 4, M_dvv a := Finset.sum_nonneg fun a _ => by linarith [hMdvv1 a]
      linarith
    · have hle := Finset.single_le_sum (fun a _ => show 0 ≤ M_dvv a by linarith [hMdvv1 a])
        (Finset.mem_univ ν)
      have hs1 : 0 ≤ ∑ a : Fin 4, M_duv a := Finset.sum_nonneg fun a _ => by linarith [hMduv1 a]
      linarith
  let C_Lmat : ℝ := 4 * ((2 : ℝ) ^ 7 * univInvCk7Const * M_H)
  let C_Qmat : ℝ := 4 * ((2 : ℝ) ^ 7 * C_Lmat * M_H)
  let C_c : ℝ := 4 * (16 * ((2 : ℝ) ^ 7 * ((2 : ℝ) ^ 7 * M_uv * C_Qmat) * M_uv))
  let C_eik : ℝ := (2 : ℝ) ^ 7 * C_c * ((2 : ℝ) ^ 7 * M_uv * M_uv)
  let C_K : ℝ := M_H + C_eik
  let C_dA : ℝ := 4 * ((2 : ℝ) ^ 7 * univInvCk7Const)
  let C_Gamma : ℝ := 4 * ((2 : ℝ) ^ 6 * univInvCk7Const * (3 / 2 : ℝ))
  let C_dGamma : ℝ := 4 * ((2 : ℝ) ^ 6 * C_dA * (3 / 2 : ℝ))
  let C_ric_nl : ℝ := 4 * (2 * C_dGamma + 4 * (2 * ((2 : ℝ) ^ 5 * C_Gamma * C_Gamma)))
  let C_ric_eik : ℝ := 12 * C_eik
  let C_wit : ℝ := max C_K (C_ric_nl * C_K ^ 2 + C_ric_eik)
  have hCinv_pos : 0 < univInvCk7Const := univInvCk7Const_pos
  have hMH_pos : 0 < M_H := lt_of_lt_of_le zero_lt_one hMH_ge1
  have hMuv_pos : 0 < M_uv := lt_of_lt_of_le zero_lt_one hMuv_ge1
  have hCLmat_pos : 0 < C_Lmat := by dsimp only [C_Lmat]; exact mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hCinv_pos) hMH_pos)
  have hCQmat_pos : 0 < C_Qmat := by dsimp only [C_Qmat]; exact mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hCLmat_pos) hMH_pos)
  have hCc_pos : 0 < C_c := by
    dsimp only [C_c]
    exact mul_pos (by norm_num) (mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) (mul_pos (mul_pos (by norm_num) hMuv_pos) hCQmat_pos)) hMuv_pos))
  have hCeik_pos : 0 < C_eik := by
    dsimp only [C_eik]
    exact mul_pos (mul_pos (by norm_num) hCc_pos) (mul_pos (mul_pos (by norm_num) hMuv_pos) hMuv_pos)
  have hCK_pos : 0 < C_K := by dsimp only [C_K]; linarith [hMH_ge1, hCeik_pos]
  have hCwit_pos : 0 < C_wit := lt_of_lt_of_le hCK_pos (le_max_left _ _)
  let ε_wit : ℝ := min 1 (1 / (16 * C_K))
  have hεwit_pos : 0 < ε_wit := lt_min zero_lt_one (div_pos zero_lt_one (mul_pos (by norm_num) hCK_pos))
  refine ⟨ε_wit, C_wit, hεwit_pos, hCwit_pos, ?_⟩
  intro ε hε_pos hε_lt
  have hε_le1 : |ε| ≤ 1 := le_of_lt (lt_of_lt_of_le hε_lt (min_le_left _ _))
  have hε_lt_CK : |ε| < 1 / (16 * C_K) := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hCK_eps_le : C_K * |ε| ≤ 1 / 16 := by
    have h1 : |ε| * (16 * C_K) < 1 := by
      rwa [lt_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 16) hCK_pos)] at hε_lt_CK
    linarith
  have hMH_eps_le : M_H * |ε| ≤ 1 / 16 := by
    have hle : M_H ≤ C_K := by dsimp only [C_K]; linarith [hCeik_pos]
    calc M_H * |ε| ≤ C_K * |ε| := mul_le_mul_of_nonneg_right hle (abs_nonneg ε)
      _ ≤ 1 / 16 := hCK_eps_le
  -- Step 1: C^7 bounds on `(witG0 ε ·)⁻¹`, `witCEik ε = O(ε^2)`, `witEikMat ε = O(ε^2)`, `witPert ε = O(|ε|)`:
  have hK0_rec : ∀ μ ν : Fin 4,
      BoundedCkWithinRec 7 (fun y => ε * fgVDNLinearWave y μ ν) (M_H * |ε|) := by
    intro μ ν
    have hm := (hH_rec μ ν).const_mul ε
    rwa [mul_comm |ε| M_H] at hm
  have hK0_cone_le : ∀ y ∈ SelfSimilarDoubleCone, ∀ μ ν : Fin 4,
      |witG0 ε y μ ν - minkowskiMetric μ ν| ≤ 1 / 8 := by
    intro y hy μ ν
    have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
    have hmem := inv_spatialRadius_smul_mem_unitRadiusDoubleConeSlice hy
    have hH_sc : fgVDNLinearWave y μ ν = fgVDNLinearWave ((spatialRadius y)⁻¹ • y) μ ν :=
      (eq_of_isZeroHomogOnCone_smul
        ((isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 1).cn μ ν)
        (isZeroHomogOnCone_entry_of_perturbation
          (isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 1) μ ν)
        hy (inv_pos.mpr hr_pos)).symm
    have hdiff : witG0 ε y μ ν - minkowskiMetric μ ν =
        ε * fgVDNLinearWave ((spatialRadius y)⁻¹ • y) μ ν := by
      rw [witG0_apply, hH_sc]; ring
    rw [hdiff]
    exact le_trans ((hK0_rec μ ν).abs_le hmem) (by linarith [hMH_eps_le])
  have hg0_rec : ∀ μ ν : Fin 4, BoundedCkWithinRec 7 (fun y => witG0 ε y μ ν) 2 := by
    intro μ ν
    exact (((BoundedCkWithinRec.const 7 (minkowskiMetric μ ν)).add (hK0_rec μ ν)).mono
      (by linarith [minkowskiMetric_entry_abs_le_one μ ν, hMH_eps_le])).congr
      fun y _ => (witG0_apply ε y μ ν).symm
  have hg0_det_le : ∀ y ∈ SelfSimilarDoubleCone, (witG0 ε y).det ≤ -(349 / 2048 : ℝ) :=
    fun y hy => det_le_neg_of_maxDiff_le_one_eighth (witG0 ε y) (hK0_cone_le y hy)
  have hg0_det_ne : ∀ y ∈ SelfSimilarDoubleCone, (witG0 ε y).det ≠ 0 :=
    fun y hy => ne_of_lt (lt_of_le_of_lt (hg0_det_le y hy) (by norm_num))
  have hg0_inv_rec : ∀ γ δ : Fin 4,
      BoundedCkWithinRec 7 (fun y => (witG0 ε y)⁻¹ γ δ) univInvCk7Const :=
    boundedCkWithinRec_seven_inv_of_le_two hg0_rec hg0_det_le
  -- Second-order Neumann factorization of `witCEik ε`:
  let L_mat : Spacetime4 → MetricTensor4 :=
    fun y => (witG0 ε y)⁻¹ * fgVDNLinearWave y * minkowskiMetric
  let R_mat : Spacetime4 → MetricTensor4 :=
    fun y => fgVDNLinearWave y * minkowskiMetric
  have hcEik_eq_quad : ∀ y ∈ SelfSimilarDoubleCone,
      witCEik ε y = 4 * ε ^ 2 * bilinearEval (L_mat y * R_mat y) (duCovec y) (duCovec y) := by
    intro y hy
    have hU0 : IsUnit (witG0 ε y).det := isUnit_iff_ne_zero.mpr (hg0_det_ne y hy)
    have hleft : (witG0 ε y)⁻¹ * witG0 ε y = 1 := Matrix.nonsing_inv_mul (witG0 ε y) hU0
    have hstep1 : (witG0 ε y)⁻¹ = minkowskiMetric - ε • L_mat y := by
      have h2 := congrArg (· * minkowskiMetric) hleft
      unfold witG0 at h2
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_assoc _ minkowskiMetric minkowskiMetric,
        minkowskiMetric_mul_self, Matrix.mul_one, Matrix.one_mul] at h2
      exact eq_sub_of_add_eq h2
    have hL_sub : L_mat y =
        minkowskiMetric * fgVDNLinearWave y * minkowskiMetric - ε • (L_mat y * R_mat y) := by
      calc L_mat y = ((minkowskiMetric - ε • L_mat y) * fgVDNLinearWave y) * minkowskiMetric := by
              dsimp only [L_mat]; rw [← hstep1]
        _ = minkowskiMetric * fgVDNLinearWave y * minkowskiMetric -
              ε • (L_mat y * R_mat y) := by
              dsimp only [R_mat]
              simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
    have hstep2 : (witG0 ε y)⁻¹ =
        minkowskiMetric - ε • (minkowskiMetric * fgVDNLinearWave y * minkowskiMetric) +
          (ε ^ 2) • (L_mat y * R_mat y) := by
      calc (witG0 ε y)⁻¹ = minkowskiMetric - ε • L_mat y := hstep1
        _ = minkowskiMetric -
              ε • (minkowskiMetric * fgVDNLinearWave y * minkowskiMetric -
                ε • (L_mat y * R_mat y)) := congrArg (fun M => minkowskiMetric - ε • M) hL_sub
        _ = minkowskiMetric - ε • (minkowskiMetric * fgVDNLinearWave y * minkowskiMetric) +
              (ε ^ 2) • (L_mat y * R_mat y) := by
              ext a b
              simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              ring
    have hdu_mink : bilinearEval minkowskiMetric (duCovec y) (duCovec y) = 0 :=
      bilinearEval_minkowskiMetric_duCovec_self hy
    have heta_du : minkowskiMetric.mulVec (duCovec y) = (-(1 / 2 : ℝ)) • outgoingNullGen y := by
      have hm0 : minkowskiMetric 0 0 = -1 := rfl
      have hm1 : minkowskiMetric 1 1 = 1 := rfl
      have hm2 : minkowskiMetric 2 2 = 1 := rfl
      have hm3 : minkowskiMetric 3 3 = 1 := rfl
      have hmoff : ∀ a b : Fin 4, a ≠ b → minkowskiMetric a b = 0 :=
        fun _ _ hne => Matrix.diagonal_apply_ne _ hne
      ext μ; fin_cases μ <;>
        (simp only [fin4_mk_zero, fin4_mk_one, fin4_mk_two, fin4_mk_three,
           Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul,
           duCovec, fin4Select_zero, fin4Select_one, fin4Select_two, fin4Select_three,
           outgoingNullGen_zero, outgoingNullGen_one, outgoingNullGen_two, outgoingNullGen_three]
         try rw [hm0]
         try rw [hm1]
         try rw [hm2]
         try rw [hm3]
         try rw [hmoff 0 1 (by decide), hmoff 0 2 (by decide), hmoff 0 3 (by decide)]
         try rw [hmoff 1 0 (by decide), hmoff 1 2 (by decide), hmoff 1 3 (by decide)]
         try rw [hmoff 2 0 (by decide), hmoff 2 1 (by decide), hmoff 2 3 (by decide)]
         try rw [hmoff 3 0 (by decide), hmoff 3 1 (by decide), hmoff 3 2 (by decide)]
         ring)
    have hdu_H : bilinearEval (minkowskiMetric * fgVDNLinearWave y * minkowskiMetric)
        (duCovec y) (duCovec y) = 0 := by
      have hconj : bilinearEval (minkowskiMetric * fgVDNLinearWave y * minkowskiMetric)
          (duCovec y) (duCovec y) =
          bilinearEval (fgVDNLinearWave y)
            (minkowskiMetric.mulVec (duCovec y)) (minkowskiMetric.mulVec (duCovec y)) := by
        unfold bilinearEval Matrix.mulVec dotProduct
        simp only [Matrix.mul_apply, Fin.sum_univ_four, minkowskiMetric_isSymm.apply]
        ring
      rw [hconj, heta_du, bilinearEval_smul_left, bilinearEval_smul_right,
        bilinearEval_eq_dotProduct_mulVec, fgVDNLinearWave_quad_outgoingNullGen hy.1]
      ring
    unfold witCEik
    rw [hstep2]
    have hlin : bilinearEval
        (minkowskiMetric - ε • (minkowskiMetric * fgVDNLinearWave y * minkowskiMetric) +
          (ε ^ 2) • (L_mat y * R_mat y)) (duCovec y) (duCovec y) =
        bilinearEval minkowskiMetric (duCovec y) (duCovec y) -
          ε * bilinearEval (minkowskiMetric * fgVDNLinearWave y * minkowskiMetric)
            (duCovec y) (duCovec y) +
          ε ^ 2 * bilinearEval (L_mat y * R_mat y) (duCovec y) (duCovec y) := by
      unfold bilinearEval
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
        Fin.sum_univ_four]
      ring
    rw [hlin, hdu_mink, hdu_H]
    ring
  have hLmat_rec : ∀ μ κ : Fin 4, BoundedCkWithinRec 7 (fun y => L_mat y μ κ) C_Lmat := by
    intro μ κ
    have hs := (BoundedCkWithinRec.fin4_sum fun a => (hg0_inv_rec μ a).mul (hH_rec a κ)).const_mul
      (minkowskiMetric κ κ)
    refine (hs.mono ?_).congr fun y _ => ?_
    · calc |minkowskiMetric κ κ| * (4 * ((2 : ℝ) ^ 7 * univInvCk7Const * M_H))
          ≤ 1 * (4 * ((2 : ℝ) ^ 7 * univInvCk7Const * M_H)) :=
            mul_le_mul_of_nonneg_right (minkowskiMetric_entry_abs_le_one κ κ) (le_of_lt hCLmat_pos)
        _ = C_Lmat := by dsimp only [C_Lmat]; ring
    · dsimp only [L_mat]; rw [mul_minkowskiMetric_apply, Matrix.mul_apply]; ring
  have hRmat_rec : ∀ κ ν : Fin 4, BoundedCkWithinRec 7 (fun y => R_mat y κ ν) M_H := by
    intro κ ν
    refine (((hH_rec κ ν).const_mul (minkowskiMetric ν ν)).mono (by
      calc |minkowskiMetric ν ν| * M_H ≤ 1 * M_H :=
            mul_le_mul_of_nonneg_right (minkowskiMetric_entry_abs_le_one ν ν) (by linarith [hMH_ge1])
        _ = M_H := one_mul _)).congr fun y _ => ?_
    dsimp only [R_mat]; rw [mul_minkowskiMetric_apply]; ring
  have hQmat_rec : ∀ μ ν : Fin 4,
      BoundedCkWithinRec 7 (fun y => (L_mat y * R_mat y) μ ν) C_Qmat := by
    intro μ ν
    have hs := BoundedCkWithinRec.fin4_sum fun κ => (hLmat_rec μ κ).mul (hRmat_rec κ ν)
    exact hs.congr fun _ _ => Matrix.mul_apply.symm
  have hcEik_rec : BoundedCkWithinRec 7 (witCEik ε) (C_c * ε ^ 2) := by
    have hbil := BoundedCkWithinRec.fin4_sum fun μ =>
      BoundedCkWithinRec.fin4_sum fun ν =>
        ((hdu_rec μ).mul (hQmat_rec μ ν)).mul (hdu_rec ν)
    have hcm := hbil.const_mul (4 * ε ^ 2)
    refine (hcm.mono (le_of_eq ?_)).congr fun y hy => (hcEik_eq_quad y hy).symm
    rw [abs_of_nonneg (by positivity : 0 ≤ 4 * ε ^ 2)]
    dsimp only [C_c]; ring
  have heik_rec : ∀ μ ν : Fin 4,
      BoundedCkWithinRec 7 (fun y => witEikMat ε y μ ν) (C_eik * ε ^ 2) := by
    intro μ ν
    exact (hcEik_rec.mul ((hdv_rec μ).mul (hdv_rec ν))).mono
      (le_of_eq (by dsimp only [C_eik]; ring))
  have hKwit_rec : ∀ μ ν : Fin 4,
      BoundedCkWithinRec 7 (fun y => witPert ε y μ ν) (C_K * |ε|) := by
    intro μ ν
    refine (((hK0_rec μ ν).add (heik_rec μ ν)).mono ?_).congr
      fun y _ => (witPert_apply ε y μ ν).symm
    have he2 : ε ^ 2 ≤ |ε| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ε, hε_le1]
    dsimp only [C_K]
    nlinarith [hCeik_pos]
  have hgWit_c7 : ∀ μ ν : Fin 4,
      ContDiffOn ℝ 7 (fun y => witMetric ε y μ ν) SelfSimilarDoubleCone := by
    intro μ ν
    have hrew : (fun y => witMetric ε y μ ν) = fun y => minkowskiMetric μ ν + witPert ε y μ ν := by
      funext y; rw [witMetric_apply, witPert_apply]; ring
    rw [hrew]; exact contDiffOn_const.add (hKwit_rec μ ν).contDiffOn
  have hKwit_cone_le : ∀ y ∈ SelfSimilarDoubleCone, ∀ μ ν : Fin 4,
      |witMetric ε y μ ν - minkowskiMetric μ ν| ≤ 1 / 16 := by
    intro y hy μ ν
    have hr_pos : 0 < spatialRadius y := Real.sqrt_pos.mpr hy.1
    have hmem := inv_spatialRadius_smul_mem_unitRadiusDoubleConeSlice hy
    have hsc : witMetric ε y μ ν = witMetric ε ((spatialRadius y)⁻¹ • y) μ ν := by
      have h := witMetric_ray_const ε hy (inv_pos.mpr hr_pos)
      exact (congrFun (congrFun h μ) ν).symm
    rw [hsc]
    have hsub : witMetric ε ((spatialRadius y)⁻¹ • y) μ ν - minkowskiMetric μ ν =
        witPert ε ((spatialRadius y)⁻¹ • y) μ ν := rfl
    rw [hsub]
    exact le_trans ((hKwit_rec μ ν).abs_le hmem) hCK_eps_le
  -- Step 2: `IsVShiftDoubleNullGaugeMetric (witMetric ε)`:
  have hgWit_gauge : IsVShiftDoubleNullGaugeMetric (witMetric ε) :=
    witMetric_isVShiftDoubleNullGaugeMetric ε hgWit_c7 hg0_det_ne hKwit_cone_le
  -- Step 3: `1`-jet vanishing of `witCEik ε` on `IncomingNullCone` => `HasIncomingFGQuadrupoleData`:
  have hcEik_in_1jet : ∀ x ∈ IncomingNullCone,
      witCEik ε x = 0 ∧ ∀ α : Fin 4, partialDerivWithin SelfSimilarDoubleCone (witCEik ε) α x = 0 := by
    intro x hx
    have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx
    have hHx : fgVDNLinearWave x = 0 := fgVDNLinearWave_eq_zero_on_incomingNullCone hx
    have hLx : ∀ μ κ : Fin 4, L_mat x μ κ = 0 := by
      intro μ κ; dsimp only [L_mat]; rw [hHx]; simp
    have hRx : ∀ κ ν : Fin 4, R_mat x κ ν = 0 := by
      intro κ ν; dsimp only [R_mat]; rw [hHx]; simp
    have hc0 : witCEik ε x = 0 := by
      rw [hcEik_eq_quad x hx_cone]
      unfold bilinearEval
      have hLR0 : L_mat x * R_mat x = 0 := by
        ext μ ν; rw [Matrix.mul_apply]; simp [hLx]
      rw [hLR0]; simp
    refine ⟨hc0, fun α => ?_⟩
    have hcongr_c : ∀ y ∈ SelfSimilarDoubleCone,
        witCEik ε y = 4 * ε ^ 2 * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ κ : Fin 4,
          (duCovec y μ * L_mat y μ κ) * (R_mat y κ ν * duCovec y ν) := by
      intro y hy
      rw [hcEik_eq_quad y hy]
      unfold bilinearEval
      simp only [Matrix.mul_apply, Fin.sum_univ_four]
      ring
    rw [partialDerivWithin_cone_congr hcongr_c hx_cone α]
    have hdu1 : ∀ a : Fin 4, ContDiffOn ℝ 1 (fun y => duCovec y a) SelfSimilarDoubleCone :=
      fun a => (hdu_rec a).contDiffOn.of_le (by norm_num)
    have hL1 : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun y => L_mat y a b) SelfSimilarDoubleCone :=
      fun a b => (hLmat_rec a b).contDiffOn.of_le (by norm_num)
    have hR1 : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun y => R_mat y a b) SelfSimilarDoubleCone :=
      fun a b => (hRmat_rec a b).contDiffOn.of_le (by norm_num)
    rw [partialDerivWithin_cone_const_mul_fn (4 * ε ^ 2)
      (ContDiffOn.sum fun μ _ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun κ _ =>
        ((hdu1 μ).mul (hL1 μ κ)).mul ((hR1 κ ν).mul (hdu1 ν))) α x hx_cone,
      partialDerivWithin_cone_fin4_sum_fn
        (fun μ => ContDiffOn.sum fun ν _ => ContDiffOn.sum fun κ _ =>
          ((hdu1 μ).mul (hL1 μ κ)).mul ((hR1 κ ν).mul (hdu1 ν))) α x hx_cone]
    suffices hsum0 : (∑ μ : Fin 4,
        partialDerivWithin SelfSimilarDoubleCone
          (fun y => ∑ ν : Fin 4, ∑ κ : Fin 4,
            (duCovec y μ * L_mat y μ κ) * (R_mat y κ ν * duCovec y ν)) α x) = 0 by
      rw [hsum0, mul_zero]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [partialDerivWithin_cone_fin4_sum_fn
      (fun ν => ContDiffOn.sum fun κ _ =>
        ((hdu1 μ).mul (hL1 μ κ)).mul ((hR1 κ ν).mul (hdu1 ν))) α x hx_cone]
    refine Finset.sum_eq_zero fun ν _ => ?_
    rw [partialDerivWithin_cone_fin4_sum_fn
      (fun κ => ((hdu1 μ).mul (hL1 μ κ)).mul ((hR1 κ ν).mul (hdu1 ν))) α x hx_cone]
    refine Finset.sum_eq_zero fun κ _ => ?_
    rw [partialDerivWithin_cone_mul_fn
      ((hdu1 μ).mul (hL1 μ κ)) ((hR1 κ ν).mul (hdu1 ν)) α x hx_cone]
    rw [hLx μ κ, hRx κ ν]; ring
  have hout_gWit_in : ∀ x ∈ IncomingNullCone,
      outgoingNullDerivWithin (witMetric ε) x =
        ε • outgoingNullDerivWithin fgVDNLinearWave x := by
    intro x hx
    have hx_cone := incomingNullCone_subset_selfSimilarDoubleCone hx
    have hc_c1 : ContDiffOn ℝ 1 (witCEik ε) SelfSimilarDoubleCone :=
      hcEik_rec.contDiffOn.of_le (by norm_num)
    have hdv_c1 : ∀ a : Fin 4, ContDiffOn ℝ 1 (fun y => dvCovec y a) SelfSimilarDoubleCone :=
      fun a => (hdv_rec a).contDiffOn.of_le (by norm_num)
    have hH_c1 : ∀ a b : Fin 4, ContDiffOn ℝ 1 (fun y => fgVDNLinearWave y a b) SelfSimilarDoubleCone :=
      fun a b => (hH_rec a b).contDiffOn.of_le (by norm_num)
    ext μ ν
    simp only [outgoingNullDerivWithin, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hpd_eik0 : partialDerivWithin SelfSimilarDoubleCone
        (fun y => witCEik ε y * (dvCovec y μ * dvCovec y ν)) α x = 0 := by
      rw [partialDerivWithin_cone_mul_fn hc_c1 ((hdv_c1 μ).mul (hdv_c1 ν)) α x hx_cone,
        (hcEik_in_1jet x hx).1, (hcEik_in_1jet x hx).2 α]
      ring
    have hrew : (fun y => witMetric ε y μ ν) =
        fun y => (minkowskiMetric μ ν + ε * fgVDNLinearWave y μ ν) +
          witCEik ε y * (dvCovec y μ * dvCovec y ν) :=
      funext fun y => witMetric_apply ε y μ ν
    rw [hrew,
      partialDerivWithin_cone_add_fn
        (contDiffOn_const.add (contDiffOn_const.mul (hH_c1 μ ν)))
        (hc_c1.mul ((hdv_c1 μ).mul (hdv_c1 ν))) α x hx_cone,
      partialDerivWithin_cone_add_fn contDiffOn_const (contDiffOn_const.mul (hH_c1 μ ν)) α x hx_cone,
      partialDerivWithin_cone_const_mul_fn ε (hH_c1 μ ν) α x hx_cone,
      partialDerivWithin_const, hpd_eik0]
    ring
  have htr_fg_in0 : ∀ z ∈ IncomingNullCone,
      (∑ k : Fin 3,
        bilinearEval (outgoingNullDerivWithin fgVDNLinearWave z)
          (sphereProjVec k z) (sphereProjVec k z)) = 0 := by
    intro z hz
    have hz_cone := incomingNullCone_subset_selfSimilarDoubleCone hz
    have hF_pert := isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 2
    have hF_in0 : ∀ w ∈ IncomingNullCone, fgVDNLinearWave w = 0 :=
      fun _ hw => fgVDNLinearWave_eq_zero_on_incomingNullCone hw
    have hF_Sp0 : ∀ k : Fin 3, ∀ w ∈ IncomingNullCone, dnSphereMat fgVDNLinearWave k k w = 0 := by
      intro k w hw; unfold dnSphereMat; rw [hF_in0 w hw]; simp [bilinearEval]
    have hout_F : ∀ k : Fin 3,
        bilinearEval (outgoingNullDerivWithin fgVDNLinearWave z)
          (sphereProjVec k z) (sphereProjVec k z) =
        2 * dtWithin (dnSphereMat fgVDNLinearWave k k) z := by
      intro k
      have htg := (partialDerivWithin_eq_two_dvCovec_mul_dtWithin_on_incomingNullCone
        ((contDiffOn_dnSphereMat hF_pert.cn k k).of_le (by norm_num)) (hF_Sp0 k) hz).2.2.1
      rw [← htg]
      have hF1 := (isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 1).cn
      have hP1 := contDiffOn_sphereProjVec 1
      have hpd_sp : ∀ α : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone (dnSphereMat fgVDNLinearWave k k) α z =
            ∑ μ : Fin 4, ∑ ν : Fin 4,
              sphereProjVec k z μ *
                partialDerivWithin SelfSimilarDoubleCone (fun w => fgVDNLinearWave w μ ν) α z *
                sphereProjVec k z ν := by
        intro α
        unfold dnSphereMat bilinearEval
        rw [partialDerivWithin_cone_fin4_sum_fn
          (fun μ => ContDiffOn.sum fun ν _ => ((hP1 k μ).mul (hF1 μ ν)).mul (hP1 k ν)) α z hz_cone]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [partialDerivWithin_cone_fin4_sum_fn
          (fun ν => ((hP1 k μ).mul (hF1 μ ν)).mul (hP1 k ν)) α z hz_cone]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [partialDerivWithin_cone_mul_fn ((hP1 k μ).mul (hF1 μ ν)) (hP1 k ν) α z hz_cone,
          partialDerivWithin_cone_mul_fn (hP1 k μ) (hF1 μ ν) α z hz_cone]
        have hFz : fgVDNLinearWave z μ ν = 0 := by rw [hF_in0 z hz]; rfl
        rw [hFz]; ring
      simp only [hpd_sp]
      unfold bilinearEval outgoingNullDerivWithin
      simp only [Matrix.of_apply, Fin.sum_univ_four]
      ring
    simp only [hout_F]
    have hsum_dt : (∑ k : Fin 3, 2 * dtWithin (dnSphereMat fgVDNLinearWave k k) z) =
        2 * dtWithin (dnTrG fgVDNLinearWave) z := by
      unfold dnTrG dtWithin
      rw [partialDerivWithin_cone_fin3_sum_fn
        (fun k => (contDiffOn_dnSphereMat hF_pert.cn k k).of_le (by norm_num)) 0 z hz_cone]
      simp only [Fin.sum_univ_three]; ring
    rw [hsum_dt]
    unfold dtWithin
    rw [partialDerivWithin_cone_congr
      (fun w hw => dnTrG_fgVDNLinearWave_eq_zero hw.1) hz_cone 0,
      partialDerivWithin_const, mul_zero]
  have hgWit_inFG : HasIncomingFGQuadrupoleData (witMetric ε) ε := by
    have hgWit_eq_mink : ∀ x ∈ IncomingNullCone, witMetric ε x = minkowskiMetric := by
      intro x hx
      ext μ ν
      rw [witMetric_apply, fgVDNLinearWave_eq_zero_on_incomingNullCone hx,
        (hcEik_in_1jet x hx).1]
      simp
    refine ⟨fun x hx => ?_, fun x hx i j => ?_, fun x hx i j => ?_⟩
    · rw [hgWit_eq_mink x hx]; exact bilinearEval_minkowski_incoming_outgoing hx.1
    · rw [hgWit_eq_mink x hx]
    · dsimp only
      have hbil_sm : ∀ a b : Fin 3,
          bilinearEval (outgoingNullDerivWithin (witMetric ε) x)
            (sphereProjVec a x) (sphereProjVec b x) =
          ε * bilinearEval (outgoingNullDerivWithin fgVDNLinearWave x)
            (sphereProjVec a x) (sphereProjVec b x) := by
        intro a b
        rw [hout_gWit_in x hx]
        unfold bilinearEval
        simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
        ring
      simp only [hbil_sm, ← Finset.mul_sum, htr_fg_in0 x hx]
      ring
  have hgWit_shear_ne :
      (let Dg := fun a b : Fin 3 =>
        bilinearEval (outgoingNullDerivWithin (witMetric ε) sampleIncomingConePoint)
          (sphereProjVec a sampleIncomingConePoint)
          (sphereProjVec b sampleIncomingConePoint)
       Dg 1 2 - (1 / 2 : ℝ) * (∑ k : Fin 3, Dg k k) *
         sphereProjVec 1 sampleIncomingConePoint (2 : Fin 3).succ) ≠ 0 := by
    have heq := hgWit_inFG.2.2 sampleIncomingConePoint sampleIncomingConePoint_mem 1 2
    dsimp only at heq ⊢
    rw [heq, incomingFGQuadrupoleShear_sample_eq_six]
    have hε_ne : ε ≠ 0 := fun h0 => by simp [h0] at hε_pos
    exact mul_ne_zero hε_ne (by norm_num)
  -- Step 4: Bound `ricciTensorWithin SelfSimilarDoubleCone (witMetric ε)` in `C^5(W₁)` by `C_wit * ε ^ 2`:
  let B_ε : ℝ := C_K * |ε|
  have hgWit_rec2 : ∀ μ ν : Fin 4, BoundedCkWithinRec 7 (fun y => witMetric ε y μ ν) 2 := by
    intro μ ν
    refine (((BoundedCkWithinRec.const 7 (minkowskiMetric μ ν)).add (hKwit_rec μ ν)).mono
      (le_trans (add_le_add (minkowskiMetric_entry_abs_le_one μ ν) hCK_eps_le)
        (by norm_num))).congr fun y _ => ?_
    rw [witMetric_apply, witPert_apply]; ring
  have hgWit_det_le : ∀ y ∈ SelfSimilarDoubleCone, (witMetric ε y).det ≤ -(349 / 2048 : ℝ) :=
    fun y hy => det_le_neg_of_maxDiff_le_one_eighth (witMetric ε y) fun μ ν =>
      le_trans (hKwit_cone_le y hy μ ν) (by norm_num)
  have hgWit_det_ne : ∀ y ∈ SelfSimilarDoubleCone, (witMetric ε y).det ≠ 0 :=
    fun y hy => ne_of_lt (lt_of_le_of_lt (hgWit_det_le y hy) (by norm_num))
  have hgWit_inv_rec : ∀ γ δ : Fin 4,
      BoundedCkWithinRec 7 (fun y => (witMetric ε y)⁻¹ γ δ) univInvCk7Const :=
    boundedCkWithinRec_seven_inv_of_le_two hgWit_rec2 hgWit_det_le
  have hdA_rec : ∀ γ δ : Fin 4,
      BoundedCkWithinRec 7 (fun y => (witMetric ε y)⁻¹ γ δ - minkowskiMetric γ δ) (C_dA * B_ε) := by
    intro γ δ
    have hEq : ∀ y ∈ SelfSimilarDoubleCone,
        (witMetric ε y)⁻¹ γ δ - minkowskiMetric γ δ =
          -minkowskiMetric δ δ * ∑ μ : Fin 4, (witMetric ε y)⁻¹ γ μ * witPert ε y μ δ := by
      intro y hy
      have hUnit : IsUnit (witMetric ε y).det := isUnit_iff_ne_zero.mpr (hgWit_det_ne y hy)
      have hright : (witMetric ε y)⁻¹ * (minkowskiMetric + witPert ε y) = 1 := by
        have hgy : minkowskiMetric + witPert ε y = witMetric ε y := by
          ext a b; unfold witPert; simp
        rw [hgy]; exact Matrix.nonsing_inv_mul (witMetric ε y) hUnit
      have h1 := congrArg (· * minkowskiMetric) hright
      rw [Matrix.mul_add, Matrix.add_mul,
        Matrix.mul_assoc (witMetric ε y)⁻¹ minkowskiMetric minkowskiMetric,
        minkowskiMetric_mul_self, Matrix.mul_one, Matrix.one_mul] at h1
      have hstep := congrFun (congrFun h1 γ) δ
      simp only [Matrix.add_apply] at hstep
      rw [mul_minkowskiMetric_apply ((witMetric ε y)⁻¹ * witPert ε y) γ δ,
        Matrix.mul_apply] at hstep
      linarith
    have hsum := BoundedCkWithinRec.fin4_sum fun μ => (hgWit_inv_rec γ μ).mul (hKwit_rec μ δ)
    have hcm := hsum.const_mul (-minkowskiMetric δ δ)
    have h1 : |-minkowskiMetric δ δ| * (4 * ((2 : ℝ) ^ 7 * univInvCk7Const * B_ε)) ≤ C_dA * B_ε := by
      rw [abs_neg]
      calc |minkowskiMetric δ δ| * (4 * ((2 : ℝ) ^ 7 * univInvCk7Const * B_ε))
          ≤ 1 * (4 * ((2 : ℝ) ^ 7 * univInvCk7Const * B_ε)) :=
            mul_le_mul_of_nonneg_right (minkowskiMetric_entry_abs_le_one δ δ) (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (le_of_lt hCinv_pos)) (mul_nonneg (le_of_lt hCK_pos) (abs_nonneg ε))))
        _ = C_dA * B_ε := by dsimp only [C_dA]; ring
    exact (hcm.mono h1).congr fun y hy => (hEq y hy).symm
  have hpre_rec : ∀ δ a b : Fin 4,
      BoundedCkWithinRec 6
        (fun y => preChristoffelWithin SelfSimilarDoubleCone (witPert ε) y δ a b)
        ((3 / 2 : ℝ) * B_ε) := by
    intro δ a b
    have hs := ((((hKwit_rec δ b).pd a).add ((hKwit_rec δ a).pd b)).sub
      ((hKwit_rec a b).pd δ)).const_mul (1 / 2 : ℝ)
    exact (hs.mono (by rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith)).congr
      fun _ _ => rfl
  have hg_pd_eq : ∀ μ ν σ : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
      partialDerivWithin SelfSimilarDoubleCone (fun z => witMetric ε z μ ν) σ y =
        partialDerivWithin SelfSimilarDoubleCone (fun z => witPert ε z μ ν) σ y := by
    intro μ ν σ y hy
    have hrew : (fun z => witMetric ε z μ ν) = fun z => minkowskiMetric μ ν + witPert ε z μ ν := by
      funext z; rw [witMetric_apply, witPert_apply]; ring
    rw [hrew, partialDerivWithin_cone_add_fn contDiffOn_const
      ((hKwit_rec μ ν).contDiffOn.of_le (by norm_num)) σ y hy,
      partialDerivWithin_const, zero_add]
  have hchr_eq : ∀ γ a b : Fin 4, ∀ y ∈ SelfSimilarDoubleCone,
      christoffelWithin SelfSimilarDoubleCone (witMetric ε) y γ a b =
        ∑ δ : Fin 4, (witMetric ε y)⁻¹ γ δ *
          preChristoffelWithin SelfSimilarDoubleCone (witPert ε) y δ a b := by
    intro γ a b y hy
    unfold christoffelWithin preChristoffelWithin
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    rw [hg_pd_eq δ b a y hy, hg_pd_eq δ a b y hy, hg_pd_eq a b δ y hy]
    ring
  have hGamma_rec : ∀ γ a b : Fin 4,
      BoundedCkWithinRec 6
        (fun y => christoffelWithin SelfSimilarDoubleCone (witMetric ε) y γ a b) (C_Gamma * B_ε) := by
    intro γ a b
    have hs := BoundedCkWithinRec.fin4_sum fun δ =>
      (hgWit_inv_rec γ δ).of_succ.mul (hpre_rec δ a b)
    exact (hs.mono (le_of_eq (by dsimp only [C_Gamma]; ring))).congr
      fun y hy => (hchr_eq γ a b y hy).symm
  have hdGamma_rec : ∀ γ a b : Fin 4,
      BoundedCkWithinRec 6
        (fun y => christoffelWithin SelfSimilarDoubleCone (witMetric ε) y γ a b -
          linearizedChristoffelWithin SelfSimilarDoubleCone (witPert ε) y γ a b)
        (C_dGamma * B_ε ^ 2) := by
    intro γ a b
    have hs := BoundedCkWithinRec.fin4_sum fun δ =>
      (hdA_rec γ δ).of_succ.mul (hpre_rec δ a b)
    refine (hs.mono (le_of_eq (by dsimp only [C_dGamma]; ring))).congr fun y hy => ?_
    rw [hchr_eq γ a b y hy]
    unfold linearizedChristoffelWithin preChristoffelWithin
    simp only [Fin.sum_univ_four]
    ring
  have hlchr_eik_rec : ∀ γ a b : Fin 4,
      BoundedCkWithinRec 6
        (fun y => linearizedChristoffelWithin SelfSimilarDoubleCone (witEikMat ε) y γ a b)
        ((3 / 2 : ℝ) * (C_eik * ε ^ 2)) := by
    intro γ a b
    have hpre_eik : BoundedCkWithinRec 6
        (fun y => partialDerivWithin SelfSimilarDoubleCone (fun z => witEikMat ε z γ b) a y +
          partialDerivWithin SelfSimilarDoubleCone (fun z => witEikMat ε z γ a) b y -
          partialDerivWithin SelfSimilarDoubleCone (fun z => witEikMat ε z a b) γ y)
        (3 * (C_eik * ε ^ 2)) :=
      ((((heik_rec γ b).pd a).add ((heik_rec γ a).pd b)).sub ((heik_rec a b).pd γ)).mono
        (by linarith)
    refine ((hpre_eik.const_mul ((1 / 2 : ℝ) * minkowskiMetric γ γ)).mono ?_).congr fun y _ => ?_
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |minkowskiMetric γ γ| * (3 * (C_eik * ε ^ 2))
          ≤ (1 / 2 : ℝ) * 1 * (3 * (C_eik * ε ^ 2)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (minkowskiMetric_entry_abs_le_one γ γ) (by norm_num))
              (mul_nonneg (by norm_num) (mul_nonneg (le_of_lt hCeik_pos) (sq_nonneg ε)))
        _ = (3 / 2 : ℝ) * (C_eik * ε ^ 2) := by ring
    · unfold linearizedChristoffelWithin
      rw [Finset.sum_eq_single γ
        (fun δ _ hne => by
          have h0 : minkowskiMetric γ δ = 0 := Matrix.diagonal_apply_ne _ (Ne.symm hne)
          rw [h0, zero_mul])
        (fun hm => False.elim (hm (Finset.mem_univ γ)))]
      ring
  have hdric_eik_rec : ∀ α β : Fin 4,
      BoundedCkWithinRec 5
        (fun y => linearizedRicciWithin SelfSimilarDoubleCone (witEikMat ε) y α β)
        (C_ric_eik * ε ^ 2) := by
    intro α β
    have hs := BoundedCkWithinRec.fin4_sum fun γ =>
      ((hlchr_eik_rec γ α β).pd γ).sub ((hlchr_eik_rec γ α γ).pd β)
    exact (hs.mono (le_of_eq (by dsimp only [C_ric_eik]; ring))).congr fun _ _ => rfl
  have hric_rec : ∀ α β : Fin 4,
      BoundedCkWithinRec 5
        (fun y => ricciTensorWithin SelfSimilarDoubleCone (witMetric ε) y α β)
        (C_wit * ε ^ 2) := by
    intro α β
    have hF_c2 : ∀ μ ν : Fin 4,
        ContDiffOn ℝ 2 (fun y => (ε • fgVDNLinearWave y) μ ν) SelfSimilarDoubleCone :=
      fun μ ν => contDiffOn_const.mul ((isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 2).cn μ ν)
    have hE_c2 : ∀ μ ν : Fin 4,
        ContDiffOn ℝ 2 (fun y => witEikMat ε y μ ν) SelfSimilarDoubleCone :=
      fun μ ν => (heik_rec μ ν).contDiffOn.of_le (by norm_num)
    have hEq_ric : ∀ y ∈ SelfSimilarDoubleCone,
        ricciTensorWithin SelfSimilarDoubleCone (witMetric ε) y α β =
          (∑ γ : Fin 4,
            ((partialDerivWithin SelfSimilarDoubleCone
                (fun z => christoffelWithin SelfSimilarDoubleCone (witMetric ε) z γ α β -
                  linearizedChristoffelWithin SelfSimilarDoubleCone (witPert ε) z γ α β) γ y -
              partialDerivWithin SelfSimilarDoubleCone
                (fun z => christoffelWithin SelfSimilarDoubleCone (witMetric ε) z γ α γ -
                  linearizedChristoffelWithin SelfSimilarDoubleCone (witPert ε) z γ α γ) β y) +
            ∑ ρ : Fin 4,
              (christoffelWithin SelfSimilarDoubleCone (witMetric ε) y γ γ ρ *
                  christoffelWithin SelfSimilarDoubleCone (witMetric ε) y ρ α β -
                christoffelWithin SelfSimilarDoubleCone (witMetric ε) y γ β ρ *
                  christoffelWithin SelfSimilarDoubleCone (witMetric ε) y ρ α γ))) +
          linearizedRicciWithin SelfSimilarDoubleCone (witEikMat ε) y α β := by
      intro y hy
      have hKE : witPert ε = fun z => ε • fgVDNLinearWave z + witEikMat ε z := by
        funext z; ext μ ν; rw [witPert_apply]; simp [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, witEikMat_apply]
      have hdric_K : linearizedRicciWithin SelfSimilarDoubleCone (witPert ε) y α β =
          linearizedRicciWithin SelfSimilarDoubleCone (witEikMat ε) y α β := by
        conv_lhs => rw [hKE]
        rw [linearizedRicciWithin_cone_add hF_c2 hE_c2 y hy α β,
          linearizedRicciWithin_cone_smul ε
            (isVShiftDoubleNullLinearPerturbation_fgVDNLinearWave 2).cn y hy α β,
          linearizedRicciWithin_fgVDNLinearWave_eq_zero hy,
          Matrix.zero_apply, mul_zero, zero_add]
      rw [← hdric_K]
      simp only [ricciTensorWithin, riemannTensorWithin, linearizedRicciWithin, Matrix.of_apply]
      have hchr_c1 : ∀ γ' a b : Fin 4,
          ContDiffOn ℝ 1 (fun z => christoffelWithin SelfSimilarDoubleCone (witMetric ε) z γ' a b)
            SelfSimilarDoubleCone :=
        fun γ' a b => ((hGamma_rec γ' a b).contDiffOn).of_le (by norm_num)
      have hlchr_c1 : ∀ γ' a b : Fin 4,
          ContDiffOn ℝ 1 (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone (witPert ε) z γ' a b)
            SelfSimilarDoubleCone :=
        fun γ' a b => contDiffOn_linearizedChristoffelWithin (n := 1)
          (fun μ ν => (hKwit_rec μ ν).contDiffOn.of_le (by norm_num)) γ' a b
      have hpd1 : ∀ γ' : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => christoffelWithin SelfSimilarDoubleCone (witMetric ε) z γ' α β -
              linearizedChristoffelWithin SelfSimilarDoubleCone (witPert ε) z γ' α β) γ' y =
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => christoffelWithin SelfSimilarDoubleCone (witMetric ε) z γ' α β) γ' y -
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone (witPert ε) z γ' α β) γ' y :=
        fun γ' => partialDerivWithin_cone_sub_fn (hchr_c1 γ' α β) (hlchr_c1 γ' α β) γ' y hy
      have hpd2 : ∀ γ' : Fin 4,
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => christoffelWithin SelfSimilarDoubleCone (witMetric ε) z γ' α γ' -
              linearizedChristoffelWithin SelfSimilarDoubleCone (witPert ε) z γ' α γ') β y =
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => christoffelWithin SelfSimilarDoubleCone (witMetric ε) z γ' α γ') β y -
          partialDerivWithin SelfSimilarDoubleCone
            (fun z => linearizedChristoffelWithin SelfSimilarDoubleCone (witPert ε) z γ' α γ') β y :=
        fun γ' => partialDerivWithin_cone_sub_fn (hchr_c1 γ' α γ') (hlchr_c1 γ' α γ') β y hy
      simp only [hpd1, hpd2, Fin.sum_univ_four]
      ring
    have hnl_rec := BoundedCkWithinRec.fin4_sum fun γ =>
      (((hdGamma_rec γ α β).pd γ).sub ((hdGamma_rec γ α γ).pd β)).add
        (BoundedCkWithinRec.fin4_sum fun ρ =>
          (((hGamma_rec γ γ ρ).of_succ.mul (hGamma_rec ρ α β).of_succ).sub
            ((hGamma_rec γ β ρ).of_succ.mul (hGamma_rec ρ α γ).of_succ)))
    have hnl_bound : 4 * ((C_dGamma * B_ε ^ 2 + C_dGamma * B_ε ^ 2) +
        4 * ((2 : ℝ) ^ 5 * (C_Gamma * B_ε) * (C_Gamma * B_ε) +
          (2 : ℝ) ^ 5 * (C_Gamma * B_ε) * (C_Gamma * B_ε))) =
        (C_ric_nl * C_K ^ 2) * ε ^ 2 := by
      dsimp only [C_ric_nl, B_ε]
      rw [← sq_abs ε]; ring
    have hnl_rec' := hnl_rec.mono (le_of_eq hnl_bound)
    have htot := hnl_rec'.add (hdric_eik_rec α β)
    refine (htot.mono ?_).congr fun y hy => (hEq_ric y hy).symm
    have hle : C_ric_nl * C_K ^ 2 + C_ric_eik ≤ C_wit := le_max_right _ _
    calc (C_ric_nl * C_K ^ 2) * ε ^ 2 + C_ric_eik * ε ^ 2
        = (C_ric_nl * C_K ^ 2 + C_ric_eik) * ε ^ 2 := by ring
      _ ≤ C_wit * ε ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg ε)
  refine ⟨witMetric ε, hgWit_c7, hgWit_gauge, hgWit_inFG, hgWit_shear_ne, ?_, ?_⟩
  · intro x hx μ ν I hlen
    exact ((hKwit_rec μ ν).mono
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg ε))).abs_iteratedPDWithin_le
      x hx I hlen
  · intro x hx α β I hlen
    exact (hric_rec α β).abs_iteratedPDWithin_le x hx I hlen

/-- **Finite-`ε` (`ε ≠ 0`) Satisfiability Witness for Exact `v`-Shift Self-Similar Vacuum**:
for every `ε : ℝ` with `0 < |ε| ≤ 1 / 16`, the rescaled Lorentzian metric
`g_ε(x) = (1 + ε) • minkowskiMetric` is `C⁷` on `SelfSimilarDoubleCone`, satisfies the full
nonlinear `v`-shift self-similar double-null vacuum predicate `IsVShiftDoubleNullVacuumMetric g_ε`
(including exact `ricciTensorWithin SelfSimilarDoubleCone g_ε = 0`), satisfies
`BoundedCkWithinOnUnitSlice 7 (fun x => g_ε x - minkowskiMetric) |ε|`, and is strictly
non-Minkowski (`g_ε sampleIncomingConePoint ≠ minkowskiMetric`). -/
theorem exists_finiteEps_vShiftVacuum_nonMinkowski_witness :
    ∀ ε : ℝ, 0 < |ε| → |ε| ≤ (1 / 16 : ℝ) →
    ∃ g : Spacetime4 → MetricTensor4,
      (∀ μ ν : Fin 4, ContDiffOn ℝ 7 (fun y => g y μ ν) SelfSimilarDoubleCone) ∧
      IsVShiftDoubleNullVacuumMetric g ∧
      BoundedCkWithinOnUnitSlice 7 (fun x => g x - minkowskiMetric) |ε| ∧
      g sampleIncomingConePoint ≠ minkowskiMetric := by
  intro ε hε_pos hε_le
  have h1p_pos : 0 < 1 + ε := by linarith [(abs_le.mp hε_le).1]
  have h1p_ne : 1 + ε ≠ 0 := ne_of_gt h1p_pos
  have hdiff_le : ∀ μ ν : Fin 4,
      |((1 + ε) • minkowskiMetric) μ ν - minkowskiMetric μ ν| ≤ 1 / 16 := by
    intro μ ν
    have heq : ((1 + ε) • minkowskiMetric) μ ν - minkowskiMetric μ ν =
        ε * minkowskiMetric μ ν := by
      simp only [Matrix.smul_apply, smul_eq_mul]; ring
    rw [heq, abs_mul]
    calc |ε| * |minkowskiMetric μ ν| ≤ |ε| * 1 :=
          mul_le_mul_of_nonneg_left (minkowskiMetric_entry_abs_le_one μ ν) (abs_nonneg ε)
      _ ≤ 1 / 16 := by linarith
  have hsymm : ((1 + ε) • minkowskiMetric).IsSymm := by
    ext μ ν
    have hs := minkowskiMetric_isSymm.apply μ ν
    simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] at hs ⊢
    rw [hs]
  have hinv : ((1 + ε) • minkowskiMetric)⁻¹ = (1 + ε)⁻¹ • minkowskiMetric := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ h1p_ne,
      minkowskiMetric_mul_self, one_smul]
  have hsmul_bil : ∀ (c : ℝ) (u v : Spacetime4),
      bilinearEval (c • minkowskiMetric) u v = c * bilinearEval minkowskiMetric u v := by
    intro c u v
    unfold bilinearEval
    simp only [Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  refine ⟨fun _ => (1 + ε) • minkowskiMetric, fun _ _ => contDiffOn_const, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      refine ⟨isLorentzianSignature4_of_symm_maxDiff_le_one_sixteenth hsymm hdiff_le, ?_,
        ricciTensorWithin_const _ _ x⟩
      ext μ ν
      rw [lieDerivMetricWithin_homotheticVec_apply _ (uniqueDiffOn_selfSimilarDoubleCone x hx)]
      simp only [partialDerivWithin_const, mul_zero, Finset.sum_const_zero, zero_add,
        Matrix.smul_apply, smul_eq_mul]
    · intro x hx
      rw [hsmul_bil, bilinearEval_minkowski_incomingNullGen_self hx.1, mul_zero]
    · intro x hx i
      rw [hsmul_bil, bilinearEval_minkowski_incoming_of_isSphereTangentVec
        (isSphereTangentVec_sphereProjVec i hx.1), mul_zero]
    · intro x hx
      rw [hinv, hsmul_bil, bilinearEval_minkowskiMetric_duCovec_self hx, mul_zero]
    · intro x hx
      rw [hsmul_bil, bilinearEval_minkowski_incoming_outgoing hx.1]
      linarith
  · intro x hx μ ν I hlen
    have hrec : BoundedCkWithinRec 7
        (fun _ : Spacetime4 => (((1 + ε) • minkowskiMetric) - minkowskiMetric) μ ν) |ε| := by
      refine (BoundedCkWithinRec.const 7
        ((((1 + ε) • minkowskiMetric) - minkowskiMetric) μ ν)).mono ?_
      have heq : (((1 + ε) • minkowskiMetric) - minkowskiMetric) μ ν =
          ε * minkowskiMetric μ ν := by
        simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [heq, abs_mul]
      calc |ε| * |minkowskiMetric μ ν| ≤ |ε| * 1 :=
            mul_le_mul_of_nonneg_left (minkowskiMetric_entry_abs_le_one μ ν) (abs_nonneg ε)
        _ = |ε| := mul_one _
    exact hrec.abs_iteratedPDWithin_le x hx I hlen
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    have hm00 : minkowskiMetric 0 0 = -1 := rfl
    simp only [Matrix.smul_apply, smul_eq_mul, hm00] at h00
    have hε0 : ε = 0 := by linarith
    simp [hε0] at hε_pos

end

end TruthMines.SelfSimilarVacuumTwist
