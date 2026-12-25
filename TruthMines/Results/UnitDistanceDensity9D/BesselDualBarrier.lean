module

public import TruthMines.Results.UnitDistanceDensity9D.MainBound

/-!
# Exact 4-Atom Bessel Dual Barrier, Optimality, and All-Arity Hypermetric Resolution in `ℝ⁹`

Constructs the exact 4-atom primal radial correlation kernel
`F₉*(r) = w₀ + w₁ Ω₉(z₁ r) + w₂ Ω₉(z₂ r) + w_∞ · 1_{r = 0}`
(`dualNormCorr`, with smooth part `dualSmoothKernel`), where `z₁ < z₂` are the first two
positive zeros of `Ω₁₁` and `w₀ = B₉* = besselDualOpt`.

Main results:
1. `dualNormCorr_zero` (`= 1`), `dualNormCorr_one` (`= 0`), `dualNormCorr_nonneg` (`∀ r, 0 ≤ F₉*(r)`).
2. `allArityHypermetric_dualNormCorr`: for **every** arity `m : ℕ`, **every** pure integer
   hypermetric vector `b : Fin m → ℤ` with `∑ i, b i = 1`, and **every** point configuration
   `pts : Fin m → Space9`, `0 ≤ ∑ i, ∑ j, coeff i j * F₉*(dist (pts i) (pts j))`.
   This unconditionally resolves Carson Crocker's October 2026 `d = 9`
   hypermetric-insensitivity conjecture (`doi:10.5281/zenodo.23452776`, §5 / `LIMITATIONS.md` §6).
3. `isLeast_radialDual_besselDualOpt` and `isLeast_generalCutDual_besselDualOpt`:
   `besselDualOpt` is the exact minimum objective value over all radial dual profiles and all
   radial + planar integer hypermetric dual profiles (`dualProfile`).
4. Barriers (A)–(D): DNN SDP matrices, all-arity pure integer hypermetrics, 3-point avoiding
   `BQP₃` facets, and centered 9D regular-polytope / `D₉` / `E₈` / Johnson kissing shells.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity9D

open MeasureTheory

/-! ## Section 1: Exact 4-Atom Primal Weights and Kernel -/

/-- Constant-mode (zero-frequency) primal weight `w₀ = besselDualOpt`. -/
noncomputable def w0Atom : ℝ := besselDualOpt

/-- First Bessel-root (`z₁`) primal weight `w₁`. -/
noncomputable def w1Atom : ℝ :=
  besselDualOpt * secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) /
    (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2))

/-- Second Bessel-root (`z₂`) primal weight `w₂`. -/
noncomputable def w2Atom : ℝ :=
  besselDualOpt * firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D) /
    (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2))

/-- High-frequency (`t → ∞`) Dirac-at-origin weight `w_∞`. -/
noncomputable def wInfAtom : ℝ :=
  besselDualOpt * firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105

theorem w0Atom_pos : 0 < w0Atom := besselDualOpt_pos

theorem w1Atom_pos : 0 < w1Atom := by
  unfold w1Atom
  have hB := besselDualOpt_pos
  have hz2 := secondBesselRoot9D_pos
  have hdz := secondBesselRoot9D_sq_sub_first_pos
  have hr1 : 0 < Real.sqrt (besselRadicand firstBesselRoot9D) :=
    Real.sqrt_pos.mpr (besselRadicand_pos _)
  positivity

theorem w2Atom_pos : 0 < w2Atom := by
  unfold w2Atom
  have hB := besselDualOpt_pos
  have hz1 := firstBesselRoot9D_pos
  have hdz := secondBesselRoot9D_sq_sub_first_pos
  have hr2 : 0 < Real.sqrt (besselRadicand secondBesselRoot9D) :=
    Real.sqrt_pos.mpr (besselRadicand_pos _)
  positivity

theorem wInfAtom_pos : 0 < wInfAtom := by
  unfold wInfAtom
  have hB := besselDualOpt_pos
  have hz1 := firstBesselRoot9D_pos
  have hz2 := secondBesselRoot9D_pos
  positivity

theorem w0_add_w1_add_w2_add_wInf : w0Atom + w1Atom + w2Atom + wInfAtom = 1 := by
  unfold w0Atom w1Atom w2Atom wInfAtom
  have hdz : (105 : ℝ) * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) ≠ 0 := by
    have := secondBesselRoot9D_sq_sub_first_pos
    positivity
  have hden :
      1 + firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 +
        (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
          firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
          (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)) ≠ 0 := by
    have hz1 := firstBesselRoot9D_pos
    have hz2 := secondBesselRoot9D_pos
    have hdzp := secondBesselRoot9D_sq_sub_first_pos
    have hr1 : 0 < Real.sqrt (besselRadicand firstBesselRoot9D) :=
      Real.sqrt_pos.mpr (besselRadicand_pos _)
    have hr2 : 0 < Real.sqrt (besselRadicand secondBesselRoot9D) :=
      Real.sqrt_pos.mpr (besselRadicand_pos _)
    positivity
  have hB : besselDualOpt =
      (1 + firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 +
        (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
          firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
          (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)))⁻¹ := rfl
  have hsum :
      besselDualOpt +
        besselDualOpt * secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) /
          (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)) +
        besselDualOpt * firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D) /
          (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2)) +
        besselDualOpt * firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 =
      besselDualOpt *
        (1 + firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 / 105 +
          (secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) +
            firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D)) /
            (105 * (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2))) := by
    field_simp [hdz]
    ring
  rw [hsum, hB, inv_mul_cancel₀ hden]

theorem w1Atom_bounds :
    (2547 : ℝ) / 10000 < w1Atom ∧ w1Atom < (2548 : ℝ) / 10000 := by
  unfold w1Atom
  have hz1_lo := firstBesselRoot9D_gt
  have hz1_hi := firstBesselRoot9D_lt
  have hz2_lo := secondBesselRoot9D_gt
  have hz2_hi := secondBesselRoot9D_lt
  have hB_lo := besselDualOpt_gt
  have hB_hi := besselDualOpt_lt
  have hR1_lo := sqrt_besselRadicand_first_bounds.1
  have hR1_hi := sqrt_besselRadicand_first_bounds.2
  have hz1_pos := firstBesselRoot9D_pos
  have hz2_pos := secondBesselRoot9D_pos
  have hB_pos := besselDualOpt_pos
  have hdz_pos := secondBesselRoot9D_sq_sub_first_pos
  have hz2sq_lo : (1370048 : ℝ) / 10000 < secondBesselRoot9D ^ 2 := by
    nlinarith only [hz2_lo]
  have hz2sq_hi : secondBesselRoot9D ^ 2 < (1370049 : ℝ) / 10000 := by
    nlinarith only [hz2_hi, hz2_pos]
  have hz1sq_lo : (669543 : ℝ) / 10000 < firstBesselRoot9D ^ 2 := by
    nlinarith only [hz1_lo]
  have hz1sq_hi : firstBesselRoot9D ^ 2 < (669544 : ℝ) / 10000 := by
    nlinarith only [hz1_hi, hz1_pos]
  have hdz_lo : (700504 : ℝ) / 10000 < secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 := by linarith
  have hdz_hi : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 < (700506 : ℝ) / 10000 := by linarith
  have hBz2_lo : (28018681 : ℝ) / 10 ^ 10 * ((1370048 : ℝ) / 10000) <
      besselDualOpt * secondBesselRoot9D ^ 2 := by
    nlinarith only [hB_lo, hz2sq_lo]
  have hBz2_hi : besselDualOpt * secondBesselRoot9D ^ 2 <
      (14009341 : ℝ) / 5000000000 * ((1370049 : ℝ) / 10000) := by
    nlinarith only [hB_hi, hz2sq_hi, hB_pos]
  have hnum_lo : (28018681 : ℝ) / 10 ^ 10 * ((1370048 : ℝ) / 10000) *
      ((61006352463 : ℝ) / 12500000) <
      besselDualOpt * secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) := by
    nlinarith only [hBz2_lo, hR1_lo]
  have hnum_hi : besselDualOpt * secondBesselRoot9D ^ 2 * Real.sqrt (besselRadicand firstBesselRoot9D) <
      (14009341 : ℝ) / 5000000000 * ((1370049 : ℝ) / 10000) *
      ((122012704983 : ℝ) / 25000000) := by
    have hBz2_nn : 0 ≤ besselDualOpt * secondBesselRoot9D ^ 2 := by positivity
    nlinarith only [hBz2_hi, hR1_hi, hBz2_nn]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hnum_lo, hdz_hi]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hnum_hi, hdz_lo]

theorem w2Atom_bounds :
    (4977 : ℝ) / 10000 < w2Atom ∧ w2Atom < (4978 : ℝ) / 10000 := by
  unfold w2Atom
  have hz1_lo := firstBesselRoot9D_gt
  have hz1_hi := firstBesselRoot9D_lt
  have hz2_lo := secondBesselRoot9D_gt
  have hz2_hi := secondBesselRoot9D_lt
  have hB_lo := besselDualOpt_gt
  have hB_hi := besselDualOpt_lt
  have hR2_lo := sqrt_besselRadicand_second_bounds.1
  have hR2_hi := sqrt_besselRadicand_second_bounds.2
  have hz1_pos := firstBesselRoot9D_pos
  have hz2_pos := secondBesselRoot9D_pos
  have hB_pos := besselDualOpt_pos
  have hdz_pos := secondBesselRoot9D_sq_sub_first_pos
  have hz2sq_lo : (1370048 : ℝ) / 10000 < secondBesselRoot9D ^ 2 := by
    nlinarith only [hz2_lo]
  have hz2sq_hi : secondBesselRoot9D ^ 2 < (1370049 : ℝ) / 10000 := by
    nlinarith only [hz2_hi, hz2_pos]
  have hz1sq_lo : (669543 : ℝ) / 10000 < firstBesselRoot9D ^ 2 := by
    nlinarith only [hz1_lo]
  have hz1sq_hi : firstBesselRoot9D ^ 2 < (669544 : ℝ) / 10000 := by
    nlinarith only [hz1_hi, hz1_pos]
  have hdz_lo : (700504 : ℝ) / 10000 < secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 := by linarith
  have hdz_hi : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 < (700506 : ℝ) / 10000 := by linarith
  have hBz1_lo : (28018681 : ℝ) / 10 ^ 10 * ((669543 : ℝ) / 10000) <
      besselDualOpt * firstBesselRoot9D ^ 2 := by
    nlinarith only [hB_lo, hz1sq_lo]
  have hBz1_hi : besselDualOpt * firstBesselRoot9D ^ 2 <
      (14009341 : ℝ) / 5000000000 * ((669544 : ℝ) / 10000) := by
    nlinarith only [hB_hi, hz1sq_hi, hB_pos]
  have hnum_lo : (28018681 : ℝ) / 10 ^ 10 * ((669543 : ℝ) / 10000) *
      ((1951415709381 : ℝ) / 100000000) <
      besselDualOpt * firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D) := by
    nlinarith only [hBz1_lo, hR2_lo]
  have hnum_hi : besselDualOpt * firstBesselRoot9D ^ 2 * Real.sqrt (besselRadicand secondBesselRoot9D) <
      (14009341 : ℝ) / 5000000000 * ((669544 : ℝ) / 10000) *
      ((487853927509 : ℝ) / 25000000) := by
    have hBz1_nn : 0 ≤ besselDualOpt * firstBesselRoot9D ^ 2 := by positivity
    nlinarith only [hBz1_hi, hR2_hi, hBz1_nn]
  constructor
  · rw [lt_div_iff₀ (by positivity)]
    nlinarith only [hnum_lo, hdz_hi]
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith only [hnum_hi, hdz_lo]

theorem wInfAtom_bounds :
    (2447 : ℝ) / 10000 < wInfAtom ∧ wInfAtom < (2448 : ℝ) / 10000 := by
  unfold wInfAtom
  have hz1_lo := firstBesselRoot9D_gt
  have hz1_hi := firstBesselRoot9D_lt
  have hz2_lo := secondBesselRoot9D_gt
  have hz2_hi := secondBesselRoot9D_lt
  have hB_lo := besselDualOpt_gt
  have hB_hi := besselDualOpt_lt
  have hz1_pos := firstBesselRoot9D_pos
  have hz2_pos := secondBesselRoot9D_pos
  have hB_pos := besselDualOpt_pos
  have hz1sq_lo : (669543 : ℝ) / 10000 < firstBesselRoot9D ^ 2 := by nlinarith only [hz1_lo]
  have hz1sq_hi : firstBesselRoot9D ^ 2 < (669544 : ℝ) / 10000 := by nlinarith only [hz1_hi, hz1_pos]
  have hz2sq_lo : (1370048 : ℝ) / 10000 < secondBesselRoot9D ^ 2 := by nlinarith only [hz2_lo]
  have hz2sq_hi : secondBesselRoot9D ^ 2 < (1370049 : ℝ) / 10000 := by nlinarith only [hz2_hi, hz2_pos]
  have hBz1_lo : (28018681 : ℝ) / 10 ^ 10 * ((669543 : ℝ) / 10000) <
      besselDualOpt * firstBesselRoot9D ^ 2 := by nlinarith only [hB_lo, hz1sq_lo]
  have hBz1_hi : besselDualOpt * firstBesselRoot9D ^ 2 <
      (14009341 : ℝ) / 5000000000 * ((669544 : ℝ) / 10000) := by
    nlinarith only [hB_hi, hz1sq_hi, hB_pos]
  have hnum_lo : (28018681 : ℝ) / 10 ^ 10 * ((669543 : ℝ) / 10000) * ((1370048 : ℝ) / 10000) <
      besselDualOpt * firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 := by
    nlinarith only [hBz1_lo, hz2sq_lo]
  have hnum_hi : besselDualOpt * firstBesselRoot9D ^ 2 * secondBesselRoot9D ^ 2 <
      (14009341 : ℝ) / 5000000000 * ((669544 : ℝ) / 10000) * ((1370049 : ℝ) / 10000) := by
    have hBz1_nn : 0 ≤ besselDualOpt * firstBesselRoot9D ^ 2 := by positivity
    nlinarith only [hBz1_hi, hz2sq_hi, hBz1_nn]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- Smooth part `G₉*(r) = w₀ + w₁ Ω₉(z₁ r) + w₂ Ω₉(z₂ r)` of the 4-atom primal kernel. -/
noncomputable def dualSmoothKernel (r : ℝ) : ℝ :=
  w0Atom + w1Atom * omega9 (firstBesselRoot9D * r) + w2Atom * omega9 (secondBesselRoot9D * r)

/-- Exact 4-atom primal radial correlation kernel `F₉*(r)`: `F₉*(0) = 1` and `F₉*(r) = G₉*(r)`
for `r ≠ 0`. -/
noncomputable def dualNormCorr (r : ℝ) : ℝ :=
  if r = 0 then 1 else dualSmoothKernel r

@[simp] theorem dualNormCorr_zero : dualNormCorr 0 = 1 := by simp [dualNormCorr]

theorem dualSmoothKernel_zero : dualSmoothKernel 0 = 1 - wInfAtom := by
  unfold dualSmoothKernel
  simp only [mul_zero, omega9_zero, mul_one]
  linarith [w0_add_w1_add_w2_add_wInf]

theorem dualNormCorr_eq_dualSmoothKernel {r : ℝ} (hr : r ≠ 0) :
    dualNormCorr r = dualSmoothKernel r := by
  simp [dualNormCorr, hr]

theorem dualSmoothKernel_neg (r : ℝ) : dualSmoothKernel (-r) = dualSmoothKernel r := by
  unfold dualSmoothKernel
  have hneg : ∀ x : ℝ, omega9 (-x) = omega9 x := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · rw [omega9_of_ne_zero hx, omega9_of_ne_zero (neg_ne_zero.mpr hx)]
      simp only [neg_sq, Real.sin_neg, Real.cos_neg]
      ring
  simp only [mul_neg, hneg]

theorem continuous_dualSmoothKernel : Continuous dualSmoothKernel := by
  unfold dualSmoothKernel
  exact (continuous_const.add
    (continuous_const.mul (continuous_omega9.comp (continuous_const.mul continuous_id)))).add
    (continuous_const.mul (continuous_omega9.comp (continuous_const.mul continuous_id)))

theorem w1_mul_omega9_first :
    w1Atom * omega9 firstBesselRoot9D =
      -besselDualOpt * secondBesselRoot9D ^ 2 / (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) := by
  rw [w1Atom, omega9_firstBesselRoot9D]
  have hR : Real.sqrt (besselRadicand firstBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hdz : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 ≠ 0 :=
    secondBesselRoot9D_sq_sub_first_pos.ne'
  field_simp [hR, hdz]

theorem w2_mul_omega9_second :
    w2Atom * omega9 secondBesselRoot9D =
      besselDualOpt * firstBesselRoot9D ^ 2 / (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) := by
  rw [w2Atom, omega9_secondBesselRoot9D]
  have hR : Real.sqrt (besselRadicand secondBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hdz : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 ≠ 0 :=
    secondBesselRoot9D_sq_sub_first_pos.ne'
  field_simp [hR, hdz]

@[simp] theorem dualSmoothKernel_one : dualSmoothKernel 1 = 0 := by
  unfold dualSmoothKernel
  simp only [mul_one]
  rw [w1_mul_omega9_first, w2_mul_omega9_second]
  have hdz : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 ≠ 0 :=
    secondBesselRoot9D_sq_sub_first_pos.ne'
  change besselDualOpt +
    -besselDualOpt * secondBesselRoot9D ^ 2 / (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) +
    besselDualOpt * firstBesselRoot9D ^ 2 / (secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) = 0
  field_simp [hdz]
  ring

@[simp] theorem dualNormCorr_one : dualNormCorr 1 = 0 := by
  rw [dualNormCorr_eq_dualSmoothKernel one_ne_zero, dualSmoothKernel_one]

theorem w1_sq_omega9_add_w2_sq_omega9 :
    w1Atom * firstBesselRoot9D ^ 2 * omega9 firstBesselRoot9D +
      w2Atom * secondBesselRoot9D ^ 2 * omega9 secondBesselRoot9D = 0 := by
  have h1 : w1Atom * firstBesselRoot9D ^ 2 * omega9 firstBesselRoot9D =
      firstBesselRoot9D ^ 2 * (w1Atom * omega9 firstBesselRoot9D) := by ring
  have h2 : w2Atom * secondBesselRoot9D ^ 2 * omega9 secondBesselRoot9D =
      secondBesselRoot9D ^ 2 * (w2Atom * omega9 secondBesselRoot9D) := by ring
  rw [h1, h2, w1_mul_omega9_first, w2_mul_omega9_second]
  have hdz : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 ≠ 0 :=
    secondBesselRoot9D_sq_sub_first_pos.ne'
  field_simp [hdz]
  ring

theorem hasDerivAt_dualSmoothKernel {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt dualSmoothKernel
      (-(r / 9) * (w1Atom * firstBesselRoot9D ^ 2 * omega11 (firstBesselRoot9D * r) +
        w2Atom * secondBesselRoot9D ^ 2 * omega11 (secondBesselRoot9D * r))) r := by
  unfold dualSmoothKernel
  have h1 : HasDerivAt (fun x : ℝ => omega9 (firstBesselRoot9D * x))
      ((-(firstBesselRoot9D * r / 9) * omega11 (firstBesselRoot9D * r)) * firstBesselRoot9D) r := by
    have hmul : HasDerivAt (fun x : ℝ => firstBesselRoot9D * x) firstBesselRoot9D r := by
      simpa using (hasDerivAt_id r).const_mul firstBesselRoot9D
    exact (hasDerivAt_omega9_eq_omega11 (mul_ne_zero firstBesselRoot9D_pos.ne' hr)).comp r hmul
  have h2 : HasDerivAt (fun x : ℝ => omega9 (secondBesselRoot9D * x))
      ((-(secondBesselRoot9D * r / 9) * omega11 (secondBesselRoot9D * r)) * secondBesselRoot9D) r := by
    have hmul : HasDerivAt (fun x : ℝ => secondBesselRoot9D * x) secondBesselRoot9D r := by
      simpa using (hasDerivAt_id r).const_mul secondBesselRoot9D
    exact (hasDerivAt_omega9_eq_omega11 (mul_ne_zero secondBesselRoot9D_pos.ne' hr)).comp r hmul
  have htot := ((hasDerivAt_const r w0Atom).add (h1.const_mul w1Atom)).add (h2.const_mul w2Atom)
  convert htot using 1
  ring

theorem dualSmoothKernel_antitoneOn_early :
    AntitoneOn dualSmoothKernel (Set.Icc 0 ((69 : ℝ) / 100)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun r : ℝ => -(r / 9) *
      (w1Atom * firstBesselRoot9D ^ 2 * omega11 (firstBesselRoot9D * r) +
        w2Atom * secondBesselRoot9D ^ 2 * omega11 (secondBesselRoot9D * r)))
    (convex_Icc _ _) continuous_dualSmoothKernel.continuousOn ?_ ?_
  · intro r hr
    have hr_mem : r ∈ Set.Ioo 0 ((69 : ℝ) / 100) := by simpa [interior_Icc] using hr
    exact (hasDerivAt_dualSmoothKernel hr_mem.1.ne').hasDerivWithinAt
  · intro r hr
    have hr_mem : r ∈ Set.Ioo 0 ((69 : ℝ) / 100) := by simpa [interior_Icc] using hr
    have hr_pos : 0 < r := hr_mem.1
    have hr_lt : r < (69 : ℝ) / 100 := hr_mem.2
    have hz1_pos : 0 ≤ firstBesselRoot9D * r := mul_nonneg firstBesselRoot9D_pos.le hr_pos.le
    have hz2_pos : 0 ≤ secondBesselRoot9D * r := mul_nonneg secondBesselRoot9D_pos.le hr_pos.le
    have hz1_lt : firstBesselRoot9D * r < firstBesselRoot9D :=
      mul_lt_of_lt_one_right firstBesselRoot9D_pos (by linarith)
    have hz2_lt : secondBesselRoot9D * r < firstBesselRoot9D := by
      have h2 : secondBesselRoot9D < (11704907155 : ℝ) / 10 ^ 9 := secondBesselRoot9D_lt
      have h1 : (8182561452 : ℝ) / 10 ^ 9 < firstBesselRoot9D := firstBesselRoot9D_gt
      have hz2_pos : 0 ≤ secondBesselRoot9D := secondBesselRoot9D_pos.le
      nlinarith only [h1, h2, hr_lt, hz2_pos, hr_pos]
    have ho1 : 0 ≤ omega11 (firstBesselRoot9D * r) := (omega11_pos_of_lt_first hz1_pos hz1_lt).le
    have ho2 : 0 ≤ omega11 (secondBesselRoot9D * r) := (omega11_pos_of_lt_first hz2_pos hz2_lt).le
    have hw1 := w1Atom_pos.le
    have hw2 := w2Atom_pos.le
    have hsum : 0 ≤ w1Atom * firstBesselRoot9D ^ 2 * omega11 (firstBesselRoot9D * r) +
        w2Atom * secondBesselRoot9D ^ 2 * omega11 (secondBesselRoot9D * r) := by positivity
    nlinarith only [hr_pos, hsum]

/-! ## Section 2: Alternating Taylor Envelopes of `Ω₉` and Global Positivity of `G₉*` -/

private lemma integral_one_sub_sq_cube_mul_even (k : ℕ) :
    (∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * u ^ (2 * k)) =
      96 / ((2 * k + 1 : ℝ) * (2 * k + 3) * (2 * k + 5) * (2 * k + 7)) := by
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun v : ℝ =>
        v ^ (2 * k + 1) / (2 * k + 1 : ℝ) - 3 * v ^ (2 * k + 3) / (2 * k + 3 : ℝ) +
          3 * v ^ (2 * k + 5) / (2 * k + 5 : ℝ) - v ^ (2 * k + 7) / (2 * k + 7 : ℝ))
        ((1 - u ^ 2) ^ 3 * u ^ (2 * k)) u := by
    intro u _
    have hp1 : HasDerivAt (fun v : ℝ => v ^ (2 * k + 1) / (2 * k + 1 : ℝ)) (u ^ (2 * k)) u := by
      have h := (hasDerivAt_pow (2 * k + 1) u).div_const (2 * k + 1 : ℝ)
      convert h using 1
      have hne : (2 * k + 1 : ℝ) ≠ 0 := by positivity
      simp [Nat.cast_add, mul_div_cancel_left₀ _ hne]
    have hp3 : HasDerivAt (fun v : ℝ => 3 * v ^ (2 * k + 3) / (2 * k + 3 : ℝ))
        (3 * u ^ (2 * k + 2)) u := by
      have h := ((hasDerivAt_pow (2 * k + 3) u).const_mul 3).div_const (2 * k + 3 : ℝ)
      convert h using 1
      have hne : (2 * k + 3 : ℝ) ≠ 0 := by positivity
      rw [show 2 * k + 3 - 1 = 2 * k + 2 by omega]
      push_cast
      field_simp [hne]
    have hp5 : HasDerivAt (fun v : ℝ => 3 * v ^ (2 * k + 5) / (2 * k + 5 : ℝ))
        (3 * u ^ (2 * k + 4)) u := by
      have h := ((hasDerivAt_pow (2 * k + 5) u).const_mul 3).div_const (2 * k + 5 : ℝ)
      convert h using 1
      have hne : (2 * k + 5 : ℝ) ≠ 0 := by positivity
      rw [show 2 * k + 5 - 1 = 2 * k + 4 by omega]
      push_cast
      field_simp [hne]
    have hp7 : HasDerivAt (fun v : ℝ => v ^ (2 * k + 7) / (2 * k + 7 : ℝ))
        (u ^ (2 * k + 6)) u := by
      have h := (hasDerivAt_pow (2 * k + 7) u).div_const (2 * k + 7 : ℝ)
      convert h using 1
      have hne : (2 * k + 7 : ℝ) ≠ 0 := by positivity
      simp [Nat.cast_add, mul_div_cancel_left₀ _ hne]
    convert ((hp1.sub hp3).add hp5).sub hp7 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) (-1) 1)]
  have hneg1 : ∀ m : ℕ, (-1 : ℝ) ^ (2 * m + 1) = -1 := fun m => by
    rw [pow_add, pow_mul, neg_one_sq]; norm_num
  have hn1 : (-1 : ℝ) ^ (2 * k + 1) = -1 := hneg1 k
  have hn3 : (-1 : ℝ) ^ (2 * k + 3) = -1 := by convert hneg1 (k + 1) using 2
  have hn5 : (-1 : ℝ) ^ (2 * k + 5) = -1 := by convert hneg1 (k + 2) using 2
  have hn7 : (-1 : ℝ) ^ (2 * k + 7) = -1 := by convert hneg1 (k + 3) using 2
  simp only [one_pow, hn1, hn3, hn5, hn7]
  have hk1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  have hk3 : (2 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hk5 : (2 * (k : ℝ) + 5) ≠ 0 := by positivity
  have hk7 : (2 * (k : ℝ) + 7) ≠ 0 := by positivity
  field_simp [hk1, hk3, hk5, hk7]
  ring

private lemma omega9_taylor_integral (x : ℝ) (N : ℕ) :
    (35 / 32 : ℝ) * ∫ u in (-1 : ℝ)..1,
      (1 - u ^ 2) ^ 3 * ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) =
      ∑ k ∈ Finset.range N,
        ((-1 : ℝ) ^ k) * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
          (105 / ((2 * k + 1 : ℝ) * (2 * k + 3) * (2 * k + 5) * (2 * k + 7))) := by
  have hrew : (fun u : ℝ => (1 - u ^ 2) ^ 3 * ∑ k ∈ Finset.range N,
      ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))) =
      fun u : ℝ => ∑ k ∈ Finset.range N,
        (((-1 : ℝ) ^ k) * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))) *
          ((1 - u ^ 2) ^ 3 * u ^ (2 * k)) := by
    ext u
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow]
    ring
  rw [hrew, intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_const_mul, integral_one_sub_sq_cube_mul_even k]
    ring
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem omega9_ge_deg14 (x : ℝ) :
    1 - x ^ 2 / 18 + x ^ 4 / 792 - x ^ 6 / 61776 + x ^ 8 / 7413120 -
      x ^ 10 / 1260230400 + x ^ 12 / 287332531200 - x ^ 14 / 84475764172800 ≤ omega9 x := by
  rw [omega9_eq_integral]
  have hsum_eq : ∀ u : ℝ,
      (∑ k ∈ Finset.range 8, ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))) =
      1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24 - (x * u) ^ 6 / 720 + (x * u) ^ 8 / 40320 -
        (x * u) ^ 10 / 3628800 + (x * u) ^ 12 / 479001600 - (x * u) ^ 14 / 87178291200 := by
    intro u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    ring
  have hmono :
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 *
        ∑ k ∈ Finset.range 8, ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) ≤
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (x * u) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro u hu
    have hu1 : u ^ 2 ≤ 1 := by
      have h1 : -1 ≤ u := hu.1
      have h2 : u ≤ 1 := hu.2
      nlinarith
    rw [hsum_eq u]
    exact mul_le_mul_of_nonneg_left (cos_ge_deg14 (x * u)) (pow_nonneg (sub_nonneg.mpr hu1) 3)
  have heval := omega9_taylor_integral x 8
  have hrhs :
      (∑ k ∈ Finset.range 8, ((-1 : ℝ) ^ k) * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
        (105 / ((2 * k + 1 : ℝ) * (2 * k + 3) * (2 * k + 5) * (2 * k + 7)))) =
      1 - x ^ 2 / 18 + x ^ 4 / 792 - x ^ 6 / 61776 + x ^ 8 / 7413120 -
        x ^ 10 / 1260230400 + x ^ 12 / 287332531200 - x ^ 14 / 84475764172800 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    ring
  rw [hrhs] at heval
  linarith

theorem omega9_le_deg16 (x : ℝ) :
    omega9 x ≤
      1 - x ^ 2 / 18 + x ^ 4 / 792 - x ^ 6 / 61776 + x ^ 8 / 7413120 -
        x ^ 10 / 1260230400 + x ^ 12 / 287332531200 - x ^ 14 / 84475764172800 +
          x ^ 16 / 31087081215590400 := by
  rw [omega9_eq_integral]
  have hsum_eq : ∀ u : ℝ,
      (∑ k ∈ Finset.range 9, ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))) =
      1 - (x * u) ^ 2 / 2 + (x * u) ^ 4 / 24 - (x * u) ^ 6 / 720 + (x * u) ^ 8 / 40320 -
        (x * u) ^ 10 / 3628800 + (x * u) ^ 12 / 479001600 - (x * u) ^ 14 / 87178291200 +
          (x * u) ^ 16 / 20922789888000 := by
    intro u
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    ring
  have hmono :
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 * Real.cos (x * u) ≤
      ∫ u in (-1 : ℝ)..1, (1 - u ^ 2) ^ 3 *
        ∑ k ∈ Finset.range 9, ((-1 : ℝ) ^ k) * ((x * u) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) := by
    refine intervalIntegral.integral_mono_on (by norm_num)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
    intro u hu
    have hu1 : u ^ 2 ≤ 1 := by
      have h1 : -1 ≤ u := hu.1
      have h2 : u ≤ 1 := hu.2
      nlinarith
    rw [hsum_eq u]
    exact mul_le_mul_of_nonneg_left (cos_le_deg16 (x * u)) (pow_nonneg (sub_nonneg.mpr hu1) 3)
  have heval := omega9_taylor_integral x 9
  have hrhs :
      (∑ k ∈ Finset.range 9, ((-1 : ℝ) ^ k) * (x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)) *
        (105 / ((2 * k + 1 : ℝ) * (2 * k + 3) * (2 * k + 5) * (2 * k + 7)))) =
      1 - x ^ 2 / 18 + x ^ 4 / 792 - x ^ 6 / 61776 + x ^ 8 / 7413120 -
        x ^ 10 / 1260230400 + x ^ 12 / 287332531200 - x ^ 14 / 84475764172800 +
          x ^ 16 / 31087081215590400 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.factorial]
    ring
  rw [hrhs] at heval
  linarith


/-! ## Section 3: Global Non-Negativity of `dualSmoothKernel` and `dualNormCorr` -/

theorem sin_firstBesselRoot9D :
    Real.sin firstBesselRoot9D =
      besselCubic firstBesselRoot9D / Real.sqrt (besselRadicand firstBesselRoot9D) := by
  have h0 : omega11Num firstBesselRoot9D = 0 := omega11Num_firstBesselRoot9D
  unfold omega11Num at h0
  have hp4 : besselQuartic firstBesselRoot9D ≠ 0 :=
    (besselQuartic_pos_of_ge (by linarith [firstBesselRoot9D_gt])).ne'
  rw [cos_firstBesselRoot9D] at h0
  have h1 : besselQuartic firstBesselRoot9D * Real.sin firstBesselRoot9D =
      besselQuartic firstBesselRoot9D *
        (besselCubic firstBesselRoot9D / Real.sqrt (besselRadicand firstBesselRoot9D)) := by
    ring_nf at h0 ⊢; linarith
  exact mul_left_cancel₀ hp4 h1

theorem sin_secondBesselRoot9D :
    Real.sin secondBesselRoot9D =
      -besselCubic secondBesselRoot9D / Real.sqrt (besselRadicand secondBesselRoot9D) := by
  have h0 : omega11Num secondBesselRoot9D = 0 := omega11Num_secondBesselRoot9D
  unfold omega11Num at h0
  have hp4 : besselQuartic secondBesselRoot9D ≠ 0 :=
    (besselQuartic_pos_of_ge (by linarith [secondBesselRoot9D_gt])).ne'
  rw [cos_secondBesselRoot9D] at h0
  have h1 : besselQuartic secondBesselRoot9D * Real.sin secondBesselRoot9D =
      besselQuartic secondBesselRoot9D *
        (-besselCubic secondBesselRoot9D / Real.sqrt (besselRadicand secondBesselRoot9D)) := by
    ring_nf at h0 ⊢; linarith
  exact mul_left_cancel₀ hp4 h1

private lemma abs_cos_sub_deg6_le (u : ℝ) :
    |Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24)| ≤ u ^ 6 / 720 := by
  have h1 := cos_ge_deg6 u
  have h2 := cos_le_one_sub_sq_add_pow_four u
  rw [abs_le]
  constructor <;> linarith

private lemma abs_sin_sub_deg5_le (u : ℝ) :
    |Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120)| ≤ |u| ^ 7 / 5040 := by
  wlog hu : 0 ≤ u generalizing u
  · have h := this (-u) (by linarith)
    rw [Real.sin_neg, abs_neg] at h
    have hneg : |Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120)| =
        |-Real.sin u - (-u - (-u) ^ 3 / 6 + (-u) ^ 5 / 120)| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [hneg]
    exact h
  have h1 := sin_ge_deg7 hu
  have h2 := sin_le_deg5 hu
  rw [abs_of_nonneg hu, abs_le]
  constructor <;> linarith

private lemma abs_cos_sub_deg14_le (u : ℝ) :
    |Real.cos u - (1 - u ^ 2 / 2 + u ^ 4 / 24 - u ^ 6 / 720 + u ^ 8 / 40320 -
      u ^ 10 / 3628800 + u ^ 12 / 479001600 - u ^ 14 / 87178291200)| ≤
      u ^ 16 / 20922789888000 := by
  have h1 := cos_ge_deg14 u
  have h2 := cos_le_deg16 u
  rw [abs_le]
  constructor <;> linarith

private lemma abs_sin_sub_deg15_le (u : ℝ) :
    |Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 -
      u ^ 11 / 39916800 + u ^ 13 / 6227020800 - u ^ 15 / 1307674368000)| ≤
      |u| ^ 15 / 1307674368000 := by
  wlog hu : 0 ≤ u generalizing u
  · have h := this (-u) (by linarith)
    rw [Real.sin_neg, abs_neg] at h
    have hneg : |Real.sin u - (u - u ^ 3 / 6 + u ^ 5 / 120 - u ^ 7 / 5040 + u ^ 9 / 362880 -
        u ^ 11 / 39916800 + u ^ 13 / 6227020800 - u ^ 15 / 1307674368000)| =
        |-Real.sin u - (-u - (-u) ^ 3 / 6 + (-u) ^ 5 / 120 - (-u) ^ 7 / 5040 + (-u) ^ 9 / 362880 -
        (-u) ^ 11 / 39916800 + (-u) ^ 13 / 6227020800 - (-u) ^ 15 / 1307674368000)| := by
      rw [← abs_neg]; congr 1; ring
    rw [hneg]
    exact h
  have h1 := sin_ge_deg15 hu
  have h2 := sin_le_deg13 hu
  rw [abs_of_nonneg hu, abs_le]
  constructor
  · have : 0 ≤ u ^ 15 / 1307674368000 := by positivity
    linarith
  · linarith

/-- Cauchy–Schwarz asymptotic envelope `|Ω₉(x)| ≤ 105 (x⁻⁴ + 3 x⁻⁶ + 15 x⁻⁷)` for `x > 0`. -/
theorem abs_omega9_le_cs_tail {x : ℝ} (hx : 0 < x) :
    |omega9 x| ≤ 105 * (1 / x ^ 4 + 3 / x ^ 6 + 15 / x ^ 7) := by
  rw [omega9_of_ne_zero hx.ne']
  let a : ℝ := 15 - 6 * x ^ 2
  let b : ℝ := x ^ 3 - 15 * x
  have hnum_eq : (15 - 6 * x ^ 2) * Real.sin x - (15 * x - x ^ 3) * Real.cos x =
      a * Real.sin x + b * Real.cos x := by dsimp [a, b]; ring
  have hcs : (a * Real.sin x + b * Real.cos x) ^ 2 ≤ (x ^ 3 + 3 * x + 15) ^ 2 := by
    have htrig : (a * Real.sin x + b * Real.cos x) ^ 2 + (a * Real.cos x - b * Real.sin x) ^ 2 =
        (a ^ 2 + b ^ 2) * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
    rw [Real.sin_sq_add_cos_sq, mul_one] at htrig
    have hdiff : (x ^ 3 + 3 * x + 15) ^ 2 - (a ^ 2 + b ^ 2) =
        6 * x * (5 * (x - 3 / 5) ^ 2 + 66 / 5) := by dsimp [a, b]; ring
    have hnn1 : 0 ≤ (a * Real.cos x - b * Real.sin x) ^ 2 := sq_nonneg _
    have hnn2 : 0 ≤ 6 * x * (5 * (x - 3 / 5) ^ 2 + 66 / 5) := by positivity
    linarith
  have habs : |a * Real.sin x + b * Real.cos x| ≤ x ^ 3 + 3 * x + 15 := by
    have hpos : 0 ≤ x ^ 3 + 3 * x + 15 := by positivity
    exact (sq_le_sq.mp hcs).trans_eq (abs_of_nonneg hpos)
  have hrew : 105 * (1 / x ^ 4 + 3 / x ^ 6 + 15 / x ^ 7) =
      105 * (x ^ 3 + 3 * x + 15) / x ^ 7 := by
    field_simp [hx.ne']
  rw [hnum_eq, hrew, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 105),
    abs_of_pos (pow_pos hx 7)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left habs (by norm_num)) (pow_pos hx 7).le

theorem dualSmoothKernel_nonneg_tail {r : ℝ} (hr : (135 : ℝ) / 100 ≤ r) :
    0 ≤ dualSmoothKernel r := by
  unfold dualSmoothKernel
  have hz1_lo := firstBesselRoot9D_gt
  have hz2_lo := secondBesselRoot9D_gt
  have hx1_pos : (1104 : ℝ) / 100 < firstBesselRoot9D * r := by nlinarith only [hz1_lo, hr]
  have hx2_pos : (1580 : ℝ) / 100 < secondBesselRoot9D * r := by nlinarith only [hz2_lo, hr]
  have htail1 : |omega9 (firstBesselRoot9D * r)| ≤
      105 * (1 / ((1104 / 100 : ℝ) ^ 4) + 3 / ((1104 / 100 : ℝ) ^ 6) +
        15 / ((1104 / 100 : ℝ) ^ 7)) := by
    let x := firstBesselRoot9D * r
    have h0 : 0 < x := by linarith
    have ht := abs_omega9_le_cs_tail h0
    have h4 : 1 / x ^ 4 ≤ 1 / ((1104 / 100 : ℝ) ^ 4) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hx1_pos.le 4)
    have h6 : 3 / x ^ 6 ≤ 3 / ((1104 / 100 : ℝ) ^ 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx1_pos.le 6)
    have h7 : 15 / x ^ 7 ≤ 15 / ((1104 / 100 : ℝ) ^ 7) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx1_pos.le 7)
    linarith
  have htail2 : |omega9 (secondBesselRoot9D * r)| ≤
      105 * (1 / ((1580 / 100 : ℝ) ^ 4) + 3 / ((1580 / 100 : ℝ) ^ 6) +
        15 / ((1580 / 100 : ℝ) ^ 7)) := by
    let x := secondBesselRoot9D * r
    have h0 : 0 < x := by linarith
    have ht := abs_omega9_le_cs_tail h0
    have h4 : 1 / x ^ 4 ≤ 1 / ((1580 / 100 : ℝ) ^ 4) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hx2_pos.le 4)
    have h6 : 3 / x ^ 6 ≤ 3 / ((1580 / 100 : ℝ) ^ 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx2_pos.le 6)
    have h7 : 15 / x ^ 7 ≤ 15 / ((1580 / 100 : ℝ) ^ 7) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx2_pos.le 7)
    linarith
  have hw0 := besselDualOpt_gt
  change (28018681 : ℝ) / 10 ^ 10 < w0Atom at hw0
  have hw1_hi := w1Atom_bounds.2
  have hw2_hi := w2Atom_bounds.2
  have hw1_pos := w1Atom_pos
  have hw2_pos := w2Atom_pos
  have h1 : -(w1Atom * (105 * (1 / ((1104 / 100 : ℝ) ^ 4) + 3 / ((1104 / 100 : ℝ) ^ 6) +
      15 / ((1104 / 100 : ℝ) ^ 7)))) ≤
      w1Atom * omega9 (firstBesselRoot9D * r) := by
    have ha := neg_abs_le (omega9 (firstBesselRoot9D * r))
    nlinarith only [hw1_pos, htail1, ha]
  have h2 : -(w2Atom * (105 * (1 / ((1580 / 100 : ℝ) ^ 4) + 3 / ((1580 / 100 : ℝ) ^ 6) +
      15 / ((1580 / 100 : ℝ) ^ 7)))) ≤
      w2Atom * omega9 (secondBesselRoot9D * r) := by
    have ha := neg_abs_le (omega9 (secondBesselRoot9D * r))
    nlinarith only [hw2_pos, htail2, ha]
  nlinarith only [hw0, hw1_hi, hw2_hi, h1, h2]

set_option maxHeartbeats 1600000 in
private lemma dualSmoothKernel_near_one_small {d : ℝ} (hd : |d| ≤ (8 : ℝ) / 100) :
    0 ≤ dualSmoothKernel (1 + d) := by
  have hr_pos : 0 < 1 + d := by
    have := abs_le.mp hd; linarith
  have hpow_pos : 0 < (1 + d) ^ 7 := pow_pos hr_pos 7
  suffices h : 0 ≤ (1 + d) ^ 7 * dualSmoothKernel (1 + d) from
    (mul_nonneg_iff_of_pos_left hpow_pos).mp h
  let z1 := firstBesselRoot9D
  let z2 := secondBesselRoot9D
  let P1 := besselQuartic z1
  let Q1 := besselCubic z1
  let R1 := Real.sqrt (besselRadicand z1)
  let P2 := besselQuartic z2
  let Q2 := besselCubic z2
  let R2 := Real.sqrt (besselRadicand z2)
  have hz1_pos : 0 < z1 := firstBesselRoot9D_pos
  have hz2_pos : 0 < z2 := secondBesselRoot9D_pos
  have hR1_pos : 0 < R1 := Real.sqrt_pos.mpr (besselRadicand_pos z1)
  have hR2_pos : 0 < R2 := Real.sqrt_pos.mpr (besselRadicand_pos z2)
  have hcos1 : Real.cos z1 = -P1 / R1 := by simpa [P1, R1, z1] using cos_firstBesselRoot9D
  have hsin1 : Real.sin z1 = Q1 / R1 := by simpa [Q1, R1, z1] using sin_firstBesselRoot9D
  have hcos2 : Real.cos z2 = P2 / R2 := by simpa [P2, R2, z2] using cos_secondBesselRoot9D
  have hsin2 : Real.sin z2 = -Q2 / R2 := by simpa [Q2, R2, z2] using sin_secondBesselRoot9D
  let A1 (t : ℝ) : ℝ :=
    t ^ 3 * (z1 ^ 7 - 45 * z1 ^ 5 + 105 * z1 ^ 3) +
      t ^ 2 * (3 * z1 ^ 7 - 75 * z1 ^ 5 - 315 * z1 ^ 3) +
      t * (3 * z1 ^ 7 - 30 * z1 ^ 5 - 270 * z1 ^ 3 - 1575 * z1) + z1 ^ 7
  let B1 (t : ℝ) : ℝ :=
    t ^ 3 * (10 * z1 ^ 6 - 105 * z1 ^ 4) +
      t ^ 2 * (24 * z1 ^ 6 - 45 * z1 ^ 4 - 630 * z1 ^ 2) +
      t * (18 * z1 ^ 6 + 75 * z1 ^ 4 + 315 * z1 ^ 2) +
      (4 * z1 ^ 6 + 30 * z1 ^ 4 + 270 * z1 ^ 2 + 1575)
  let A2 (t : ℝ) : ℝ :=
    t ^ 3 * (z2 ^ 7 - 45 * z2 ^ 5 + 105 * z2 ^ 3) +
      t ^ 2 * (3 * z2 ^ 7 - 75 * z2 ^ 5 - 315 * z2 ^ 3) +
      t * (3 * z2 ^ 7 - 30 * z2 ^ 5 - 270 * z2 ^ 3 - 1575 * z2) + z2 ^ 7
  let B2 (t : ℝ) : ℝ :=
    t ^ 3 * (10 * z2 ^ 6 - 105 * z2 ^ 4) +
      t ^ 2 * (24 * z2 ^ 6 - 45 * z2 ^ 4 - 630 * z2 ^ 2) +
      t * (18 * z2 ^ 6 + 75 * z2 ^ 4 + 315 * z2 ^ 2) +
      (4 * z2 ^ 6 + 30 * z2 ^ 4 + 270 * z2 ^ 2 + 1575)
  have homega1 : (1 + d) ^ 7 * omega9 (z1 * (1 + d)) =
      (105 / (z1 ^ 7 * R1)) * (A1 d * (-Real.cos (z1 * d)) + B1 d * (-Real.sin (z1 * d))) := by
    rw [omega9_of_ne_zero (mul_ne_zero hz1_pos.ne' hr_pos.ne')]
    have hsa : Real.sin (z1 * (1 + d)) =
        Real.sin z1 * Real.cos (z1 * d) + Real.cos z1 * Real.sin (z1 * d) := by
      rw [show z1 * (1 + d) = z1 + z1 * d by ring, Real.sin_add]
    have hca : Real.cos (z1 * (1 + d)) =
        Real.cos z1 * Real.cos (z1 * d) - Real.sin z1 * Real.sin (z1 * d) := by
      rw [show z1 * (1 + d) = z1 + z1 * d by ring, Real.cos_add]
    rw [hsa, hca, hcos1, hsin1]
    dsimp [A1, B1, P1, Q1, besselQuartic, besselCubic]
    field_simp [hz1_pos.ne', hR1_pos.ne', hr_pos.ne']
    ring
  have homega2 : (1 + d) ^ 7 * omega9 (z2 * (1 + d)) =
      (105 / (z2 ^ 7 * R2)) * (A2 d * Real.cos (z2 * d) + B2 d * Real.sin (z2 * d)) := by
    rw [omega9_of_ne_zero (mul_ne_zero hz2_pos.ne' hr_pos.ne')]
    have hsa : Real.sin (z2 * (1 + d)) =
        Real.sin z2 * Real.cos (z2 * d) + Real.cos z2 * Real.sin (z2 * d) := by
      rw [show z2 * (1 + d) = z2 + z2 * d by ring, Real.sin_add]
    have hca : Real.cos (z2 * (1 + d)) =
        Real.cos z2 * Real.cos (z2 * d) - Real.sin z2 * Real.sin (z2 * d) := by
      rw [show z2 * (1 + d) = z2 + z2 * d by ring, Real.cos_add]
    rw [hsa, hca, hcos2, hsin2]
    dsimp [A2, B2, P2, Q2, besselQuartic, besselCubic]
    field_simp [hz2_pos.ne', hR2_pos.ne', hr_pos.ne']
    ring
  let cP4 (u : ℝ) : ℝ := 1 - u ^ 2 / 2 + u ^ 4 / 24
  let sQ5 (u : ℝ) : ℝ := u - u ^ 3 / 6 + u ^ 5 / 120
  let tailPoly (z t : ℝ) : ℝ :=
    (z ^ 4 / 24 - 9 * z ^ 2 / 2 + 35) +
      (19 * z ^ 4 / 120 - 11 * z ^ 2 / 2 + 21) * t +
      (11 * z ^ 4 / 40 - 25 * z ^ 2 / 6 + 7) * t ^ 2 +
      (29 * z ^ 4 / 120 - 9 * z ^ 2 / 4 - 7 / 8) * t ^ 3 +
      (z ^ 2 * (2 * z ^ 2 - 21) / 24) * t ^ 4
  have hpoly1 : A1 d * cP4 (z1 * d) + B1 d * sQ5 (z1 * d) =
      z1 ^ 7 * (1 + 7 * d + (21 - z1 ^ 2 / 2) * d ^ 2 + (35 - 13 * z1 ^ 2 / 6) * d ^ 3 +
        d ^ 4 * tailPoly z1 d) := by
    dsimp [A1, B1, cP4, sQ5, tailPoly]; ring
  have hpoly2 : A2 d * cP4 (z2 * d) + B2 d * sQ5 (z2 * d) =
      z2 ^ 7 * (1 + 7 * d + (21 - z2 ^ 2 / 2) * d ^ 2 + (35 - 13 * z2 ^ 2 / 6) * d ^ 3 +
        d ^ 4 * tailPoly z2 d) := by
    dsimp [A2, B2, cP4, sQ5, tailPoly]; ring
  have hsum0 : w0Atom + w1Atom * omega9 z1 + w2Atom * omega9 z2 = 0 := by
    simpa [dualSmoothKernel, mul_one] using dualSmoothKernel_one
  have hsum2 : w1Atom * z1 ^ 2 * omega9 z1 + w2Atom * z2 ^ 2 * omega9 z2 = 0 :=
    w1_sq_omega9_add_w2_sq_omega9
  have h01 : w0Atom * (1 + 7 * d + 21 * d ^ 2 + 35 * d ^ 3) +
      w1Atom * omega9 z1 * (1 + 7 * d + (21 - z1 ^ 2 / 2) * d ^ 2 + (35 - 13 * z1 ^ 2 / 6) * d ^ 3) +
      w2Atom * omega9 z2 * (1 + 7 * d + (21 - z2 ^ 2 / 2) * d ^ 2 + (35 - 13 * z2 ^ 2 / 6) * d ^ 3) = 0 := by
    linear_combination (1 + 7 * d + 21 * d ^ 2 + 35 * d ^ 3) * hsum0 -
      (d ^ 2 / 2 + 13 * d ^ 3 / 6) * hsum2
  have hc1_eq : w1Atom * (105 / (z1 ^ 7 * R1)) * (-z1 ^ 7) = w1Atom * omega9 z1 := by
    dsimp [z1, R1]
    rw [omega9_firstBesselRoot9D]
    have hz1' : firstBesselRoot9D ≠ 0 := hz1_pos.ne'
    have hR1' : Real.sqrt (besselRadicand firstBesselRoot9D) ≠ 0 := hR1_pos.ne'
    field_simp [hz1', hR1']
  have hc2_eq : w2Atom * (105 / (z2 ^ 7 * R2)) * z2 ^ 7 = w2Atom * omega9 z2 := by
    dsimp [z2, R2]
    rw [omega9_secondBesselRoot9D]
    have hz2' : secondBesselRoot9D ≠ 0 := hz2_pos.ne'
    have hR2' : Real.sqrt (besselRadicand secondBesselRoot9D) ≠ 0 := hR2_pos.ne'
    field_simp [hz2', hR2']
  have hmain_eq : (1 + d) ^ 7 * dualSmoothKernel (1 + d) =
      d ^ 4 * (w0Atom * (35 + 21 * d + 7 * d ^ 2 + d ^ 3) +
        w1Atom * omega9 z1 * tailPoly z1 d +
        w2Atom * omega9 z2 * tailPoly z2 d) +
      w1Atom * (105 / (z1 ^ 7 * R1)) *
        (A1 d * (-(Real.cos (z1 * d) - cP4 (z1 * d))) +
         B1 d * (-(Real.sin (z1 * d) - sQ5 (z1 * d)))) +
      w2Atom * (105 / (z2 ^ 7 * R2)) *
        (A2 d * (Real.cos (z2 * d) - cP4 (z2 * d)) +
         B2 d * (Real.sin (z2 * d) - sQ5 (z2 * d))) := by
    unfold dualSmoothKernel
    have hm1 : (1 + d) ^ 7 * (w1Atom * omega9 (z1 * (1 + d))) =
        w1Atom * ((1 + d) ^ 7 * omega9 (z1 * (1 + d))) := by ring
    have hm2 : (1 + d) ^ 7 * (w2Atom * omega9 (z2 * (1 + d))) =
        w2Atom * ((1 + d) ^ 7 * omega9 (z2 * (1 + d))) := by ring
    rw [mul_add, mul_add]
    dsimp [z1, z2] at hm1 hm2 ⊢
    rw [hm1, hm2, homega1, homega2]
    have hsplit1 : A1 d * (-Real.cos (z1 * d)) + B1 d * (-Real.sin (z1 * d)) =
        -(A1 d * cP4 (z1 * d) + B1 d * sQ5 (z1 * d)) +
        (A1 d * (-(Real.cos (z1 * d) - cP4 (z1 * d))) +
         B1 d * (-(Real.sin (z1 * d) - sQ5 (z1 * d)))) := by ring
    have hsplit2 : A2 d * Real.cos (z2 * d) + B2 d * Real.sin (z2 * d) =
        (A2 d * cP4 (z2 * d) + B2 d * sQ5 (z2 * d)) +
        (A2 d * (Real.cos (z2 * d) - cP4 (z2 * d)) +
         B2 d * (Real.sin (z2 * d) - sQ5 (z2 * d))) := by ring
    rw [hsplit1, hsplit2, hpoly1, hpoly2]
    have h1 : w1Atom * (105 / (z1 ^ 7 * R1)) * -(z1 ^ 7 *
        (1 + 7 * d + (21 - z1 ^ 2 / 2) * d ^ 2 + (35 - 13 * z1 ^ 2 / 6) * d ^ 3 +
          d ^ 4 * tailPoly z1 d)) =
        (w1Atom * omega9 z1) *
          (1 + 7 * d + (21 - z1 ^ 2 / 2) * d ^ 2 + (35 - 13 * z1 ^ 2 / 6) * d ^ 3 +
            d ^ 4 * tailPoly z1 d) := by
      calc _ = (w1Atom * (105 / (z1 ^ 7 * R1)) * (-z1 ^ 7)) *
              (1 + 7 * d + (21 - z1 ^ 2 / 2) * d ^ 2 + (35 - 13 * z1 ^ 2 / 6) * d ^ 3 +
                d ^ 4 * tailPoly z1 d) := by ring
           _ = _ := by rw [hc1_eq]
    have h2 : w2Atom * (105 / (z2 ^ 7 * R2)) * (z2 ^ 7 *
        (1 + 7 * d + (21 - z2 ^ 2 / 2) * d ^ 2 + (35 - 13 * z2 ^ 2 / 6) * d ^ 3 +
          d ^ 4 * tailPoly z2 d)) =
        (w2Atom * omega9 z2) *
          (1 + 7 * d + (21 - z2 ^ 2 / 2) * d ^ 2 + (35 - 13 * z2 ^ 2 / 6) * d ^ 3 +
            d ^ 4 * tailPoly z2 d) := by
      calc _ = (w2Atom * (105 / (z2 ^ 7 * R2)) * z2 ^ 7) *
              (1 + 7 * d + (21 - z2 ^ 2 / 2) * d ^ 2 + (35 - 13 * z2 ^ 2 / 6) * d ^ 3 +
                d ^ 4 * tailPoly z2 d) := by ring
           _ = _ := by rw [hc2_eq]
    have hpow7 : (1 + d) ^ 7 = (1 + 7 * d + 21 * d ^ 2 + 35 * d ^ 3) +
        d ^ 4 * (35 + 21 * d + 7 * d ^ 2 + d ^ 3) := by ring
    have hmul1 : w1Atom * (105 / (z1 ^ 7 * R1) *
        (-(z1 ^ 7 * (1 + 7 * d + (21 - z1 ^ 2 / 2) * d ^ 2 + (35 - 13 * z1 ^ 2 / 6) * d ^ 3 + d ^ 4 * tailPoly z1 d)) +
          (A1 d * -(Real.cos (z1 * d) - cP4 (z1 * d)) + B1 d * -(Real.sin (z1 * d) - sQ5 (z1 * d))))) =
        w1Atom * omega9 z1 * (1 + 7 * d + (21 - z1 ^ 2 / 2) * d ^ 2 + (35 - 13 * z1 ^ 2 / 6) * d ^ 3 + d ^ 4 * tailPoly z1 d) +
        w1Atom * (105 / (z1 ^ 7 * R1)) *
          (A1 d * -(Real.cos (z1 * d) - cP4 (z1 * d)) + B1 d * -(Real.sin (z1 * d) - sQ5 (z1 * d))) := by
      rw [← mul_assoc, mul_add, h1]
    have hmul2 : w2Atom * (105 / (z2 ^ 7 * R2) *
        (z2 ^ 7 * (1 + 7 * d + (21 - z2 ^ 2 / 2) * d ^ 2 + (35 - 13 * z2 ^ 2 / 6) * d ^ 3 + d ^ 4 * tailPoly z2 d) +
          (A2 d * (Real.cos (z2 * d) - cP4 (z2 * d)) + B2 d * (Real.sin (z2 * d) - sQ5 (z2 * d))))) =
        w2Atom * omega9 z2 * (1 + 7 * d + (21 - z2 ^ 2 / 2) * d ^ 2 + (35 - 13 * z2 ^ 2 / 6) * d ^ 3 + d ^ 4 * tailPoly z2 d) +
        w2Atom * (105 / (z2 ^ 7 * R2)) *
          (A2 d * (Real.cos (z2 * d) - cP4 (z2 * d)) + B2 d * (Real.sin (z2 * d) - sQ5 (z2 * d))) := by
      rw [← mul_assoc, mul_add, h2]
    rw [hmul1, hmul2]
    dsimp [z1, z2] at hpow7 h01 ⊢
    linear_combination w0Atom * hpow7 + h01
  rw [hmain_eq]
  -- Now bound the d^4 polynomial term from below by 0.50 * d^4 and the remainders by 0.25 * d^4
  have hd_bounds : -(8 / 100 : ℝ) ≤ d ∧ d ≤ 8 / 100 := abs_le.mp hd
  have hd2_le : d ^ 2 ≤ ((8 : ℝ) / 100) ^ 2 := by nlinarith only [hd_bounds]
  have hd4_nn : 0 ≤ d ^ 4 := by positivity
  have hz1_lo := firstBesselRoot9D_gt
  have hz1_hi := firstBesselRoot9D_lt
  have hz2_lo := secondBesselRoot9D_gt
  have hz2_hi := secondBesselRoot9D_lt
  have hB_lo := besselDualOpt_gt
  have hB_hi := besselDualOpt_lt
  have hsum4 : w1Atom * z1 ^ 4 * omega9 z1 + w2Atom * z2 ^ 4 * omega9 z2 =
      besselDualOpt * z1 ^ 2 * z2 ^ 2 := by
    have h1 : w1Atom * z1 ^ 4 * omega9 z1 = z1 ^ 4 * (w1Atom * omega9 z1) := by ring
    have h2 : w2Atom * z2 ^ 4 * omega9 z2 = z2 ^ 4 * (w2Atom * omega9 z2) := by ring
    rw [h1, h2]
    change z1 ^ 4 * (w1Atom * omega9 firstBesselRoot9D) +
      z2 ^ 4 * (w2Atom * omega9 secondBesselRoot9D) = besselDualOpt * z1 ^ 2 * z2 ^ 2
    rw [w1_mul_omega9_first, w2_mul_omega9_second]
    have hdz : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 ≠ 0 :=
      secondBesselRoot9D_sq_sub_first_pos.ne'
    dsimp [z1, z2]; field_simp [hdz]; ring
  have h_lin : w0Atom * 35 + w1Atom * omega9 z1 * (z1 ^ 4 / 24 - 9 * z1 ^ 2 / 2 + 35) +
      w2Atom * omega9 z2 * (z2 ^ 4 / 24 - 9 * z2 ^ 2 / 2 + 35) =
      besselDualOpt * z1 ^ 2 * z2 ^ 2 / 24 := by
    linear_combination 35 * hsum0 - (9 / 2) * hsum2 + (1 / 24) * hsum4
  have h_c4 : (107 : ℝ) / 100 < besselDualOpt * z1 ^ 2 * z2 ^ 2 / 24 := by
    have hz1sq : (669543 : ℝ) / 10000 < z1 ^ 2 := by nlinarith only [hz1_lo]
    have hz2sq : (1370048 : ℝ) / 10000 < z2 ^ 2 := by nlinarith only [hz2_lo]
    have h1 : (28018681 : ℝ) / 10 ^ 10 * (669543 / 10000) < besselDualOpt * z1 ^ 2 := by
      nlinarith only [hB_lo, hz1sq]
    nlinarith only [h1, hz2sq]
  have h_c5 : w0Atom * 21 + w1Atom * omega9 z1 * (19 * z1 ^ 4 / 120 - 11 * z1 ^ 2 / 2 + 21) +
      w2Atom * omega9 z2 * (19 * z2 ^ 4 / 120 - 11 * z2 ^ 2 / 2 + 21) =
      19 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 120 := by
    linear_combination 21 * hsum0 - (11 / 2) * hsum2 + (19 / 120) * hsum4
  have h_c5_ub : 19 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 120 < (41 : ℝ) / 10 := by
    have hz1sq : z1 ^ 2 < (669544 : ℝ) / 10000 := by nlinarith only [hz1_hi, hz1_pos]
    have hz2sq : z2 ^ 2 < (1370049 : ℝ) / 10000 := by nlinarith only [hz2_hi, hz2_pos]
    have hB_pos := besselDualOpt_pos
    have h1 : besselDualOpt * z1 ^ 2 < (14009341 : ℝ) / 5000000000 * (669544 / 10000) := by
      nlinarith only [hB_hi, hz1sq, hB_pos]
    have h2 : 0 ≤ besselDualOpt * z1 ^ 2 := by positivity
    nlinarith only [h1, hz2sq, h2]
  have h_c5_lb : 0 < 19 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 120 := by
    have hz1p := hz1_pos; have hz2p := hz2_pos; have hBp := besselDualOpt_pos; positivity
  -- Crude bounds on |w1Atom * omega9 z1| ≤ 1 and |w2Atom * omega9 z2| ≤ 1, z1 ≤ 8.2, z2 ≤ 11.8
  have hw1_om_pos : w1Atom * omega9 z1 < 0 := by
    dsimp [z1]
    rw [w1_mul_omega9_first]
    have hBp := besselDualOpt_pos; have hdz := secondBesselRoot9D_sq_sub_first_pos
    have h2sq : 0 < secondBesselRoot9D ^ 2 := sq_pos_of_pos secondBesselRoot9D_pos
    exact div_neg_of_neg_of_pos (by nlinarith only [hBp, h2sq]) hdz
  have hw2_om_pos : 0 < w2Atom * omega9 z2 := by
    dsimp [z2]
    rw [w2_mul_omega9_second]
    have hBp := besselDualOpt_pos; have hdz := secondBesselRoot9D_sq_sub_first_pos
    have h1sq : 0 < firstBesselRoot9D ^ 2 := sq_pos_of_pos firstBesselRoot9D_pos
    exact div_pos (by nlinarith only [hBp, h1sq]) hdz
  have hw1_om_abs : |w1Atom * omega9 z1| ≤ 1 := by
    have h1 := w1Atom_bounds.2; have h0 := w1Atom_pos.le; have ha := abs_omega9_le_one z1
    rw [abs_mul, abs_of_nonneg h0]
    calc w1Atom * |omega9 z1| ≤ 1 * 1 := mul_le_mul (by linarith only [h1]) ha (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hw2_om_abs : |w2Atom * omega9 z2| ≤ 1 := by
    have h2 := w2Atom_bounds.2; have h0 := w2Atom_pos.le; have ha := abs_omega9_le_one z2
    rw [abs_mul, abs_of_nonneg h0]
    calc w2Atom * |omega9 z2| ≤ 1 * 1 := mul_le_mul (by linarith only [h2]) ha (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hz1_le : z1 ≤ (82 : ℝ) / 10 := by dsimp [z1]; linarith only [hz1_hi]
  have hz2_le : z2 ≤ (118 : ℝ) / 10 := by dsimp [z2]; linarith only [hz2_hi]
  -- Bound the d^2, d^3, d^4 terms of the polynomial crudely by 0.25
  have h_poly_lb : (50 : ℝ) / 100 * d ^ 4 ≤
      d ^ 4 * (w0Atom * (35 + 21 * d + 7 * d ^ 2 + d ^ 3) +
        w1Atom * omega9 z1 * tailPoly z1 d +
        w2Atom * omega9 z2 * tailPoly z2 d) := by
    rw [mul_comm ((50 : ℝ) / 100) (d ^ 4)]
    refine mul_le_mul_of_nonneg_left ?_ hd4_nn
    have h_rew :
        w0Atom * (35 + 21 * d + 7 * d ^ 2 + d ^ 3) +
          w1Atom * omega9 z1 * tailPoly z1 d +
          w2Atom * omega9 z2 * tailPoly z2 d =
        (besselDualOpt * z1 ^ 2 * z2 ^ 2 / 24) +
          d * (19 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 120) +
          d ^ 2 * (w0Atom * (7 + d) +
            w1Atom * omega9 z1 * ((11 * z1 ^ 4 / 40 - 25 * z1 ^ 2 / 6 + 7) +
              (29 * z1 ^ 4 / 120 - 9 * z1 ^ 2 / 4 - 7 / 8) * d +
              (z1 ^ 2 * (2 * z1 ^ 2 - 21) / 24) * d ^ 2) +
            w2Atom * omega9 z2 * ((11 * z2 ^ 4 / 40 - 25 * z2 ^ 2 / 6 + 7) +
              (29 * z2 ^ 4 / 120 - 9 * z2 ^ 2 / 4 - 7 / 8) * d +
              (z2 ^ 2 * (2 * z2 ^ 2 - 21) / 24) * d ^ 2)) := by
      dsimp [tailPoly]
      linear_combination h_lin + d * h_c5
    rw [h_rew]
    have h_c6 : w0Atom * 7 + w1Atom * omega9 z1 * (11 * z1 ^ 4 / 40 - 25 * z1 ^ 2 / 6 + 7) +
        w2Atom * omega9 z2 * (11 * z2 ^ 4 / 40 - 25 * z2 ^ 2 / 6 + 7) =
        11 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 40 := by
      linear_combination 7 * hsum0 - (25 / 6) * hsum2 + (11 / 40) * hsum4
    have h_c7 : w0Atom + w1Atom * omega9 z1 * (29 * z1 ^ 4 / 120 - 9 * z1 ^ 2 / 4 - 7 / 8) +
        w2Atom * omega9 z2 * (29 * z2 ^ 4 / 120 - 9 * z2 ^ 2 / 4 - 7 / 8) =
        29 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 120 + (15 / 8) * w0Atom := by
      linear_combination -(7 / 8) * hsum0 - (9 / 4) * hsum2 + (29 / 120) * hsum4
    have h_c8 : w1Atom * omega9 z1 * (z1 ^ 2 * (2 * z1 ^ 2 - 21) / 24) +
        w2Atom * omega9 z2 * (z2 ^ 2 * (2 * z2 ^ 2 - 21) / 24) =
        (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 12 := by
      linear_combination -(21 / 24) * hsum2 + (1 / 12) * hsum4
    have h_rew2 :
        w0Atom * (7 + d) +
          w1Atom * omega9 z1 * ((11 * z1 ^ 4 / 40 - 25 * z1 ^ 2 / 6 + 7) +
            (29 * z1 ^ 4 / 120 - 9 * z1 ^ 2 / 4 - 7 / 8) * d +
            (z1 ^ 2 * (2 * z1 ^ 2 - 21) / 24) * d ^ 2) +
          w2Atom * omega9 z2 * ((11 * z2 ^ 4 / 40 - 25 * z2 ^ 2 / 6 + 7) +
            (29 * z2 ^ 4 / 120 - 9 * z2 ^ 2 / 4 - 7 / 8) * d +
            (z2 ^ 2 * (2 * z2 ^ 2 - 21) / 24) * d ^ 2) =
        11 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 40 +
          d * (29 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 120 + (15 / 8) * w0Atom) +
          d ^ 2 * ((besselDualOpt * z1 ^ 2 * z2 ^ 2) / 12) := by
      linear_combination h_c6 + d * h_c7 + d ^ 2 * h_c8
    rw [h_rew2]
    have ht1 : -(41 : ℝ) / 10 * ((8 : ℝ) / 100) ≤ d * (19 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 120) := by
      nlinarith only [hd_bounds, h_c5_ub, h_c5_lb]
    have hK_ub : besselDualOpt * z1 ^ 2 * z2 ^ 2 < 26 := by
      have hz1sq : z1 ^ 2 < (669544 : ℝ) / 10000 := by nlinarith only [hz1_hi, hz1_pos]
      have hz2sq : z2 ^ 2 < (1370049 : ℝ) / 10000 := by nlinarith only [hz2_hi, hz2_pos]
      have hB_pos := besselDualOpt_pos
      have h1 : besselDualOpt * z1 ^ 2 < (14009341 : ℝ) / 5000000000 * (669544 / 10000) := by
        nlinarith only [hB_hi, hz1sq, hB_pos]
      have h2 : 0 ≤ besselDualOpt * z1 ^ 2 := by positivity
      nlinarith only [h1, hz2sq, h2]
    have hK_nn : 0 ≤ besselDualOpt * z1 ^ 2 * z2 ^ 2 := by
      have := besselDualOpt_pos; positivity
    have hw0_ub : w0Atom < 1 := by
      change besselDualOpt < 1; linarith only [hB_hi]
    have hw0_nn : 0 ≤ w0Atom := w0Atom_pos.le
    have h_br_nn : 0 ≤ 11 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 40 +
        d * (29 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 120 + (15 / 8) * w0Atom) +
        d ^ 2 * ((besselDualOpt * z1 ^ 2 * z2 ^ 2) / 12) := by
      have ht_d : -(29 * 26 / 120 + 15 / 8 : ℝ) * (8 / 100) ≤
          d * (29 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 120 + (15 / 8) * w0Atom) := by
        nlinarith only [hd_bounds, hK_ub, hK_nn, hw0_ub, hw0_nn]
      have h_c6_lb : 11 * (107 / 100 * 24) / 40 ≤ 11 * (besselDualOpt * z1 ^ 2 * z2 ^ 2) / 40 := by
        nlinarith only [h_c4]
      have h_c8_nn : 0 ≤ d ^ 2 * ((besselDualOpt * z1 ^ 2 * z2 ^ 2) / 12) := by positivity
      linarith only [ht_d, h_c6_lb, h_c8_nn]
    nlinarith only [h_c4, ht1, h_br_nn, sq_nonneg d]
  -- Now bound the cos/sin remainders
  have h_rem_bnd :
      |w1Atom * (105 / (z1 ^ 7 * R1)) *
        (A1 d * (-(Real.cos (z1 * d) - cP4 (z1 * d))) +
         B1 d * (-(Real.sin (z1 * d) - sQ5 (z1 * d))))| +
      |w2Atom * (105 / (z2 ^ 7 * R2)) *
        (A2 d * (Real.cos (z2 * d) - cP4 (z2 * d)) +
         B2 d * (Real.sin (z2 * d) - sQ5 (z2 * d)))| ≤
      (40 : ℝ) / 100 * d ^ 4 := by
    have hw1_hi := w1Atom_bounds.2
    have hw2_hi := w2Atom_bounds.2
    have hrc1 := abs_cos_sub_deg6_le (z1 * d)
    have hrs1 := abs_sin_sub_deg5_le (z1 * d)
    have hrc2 := abs_cos_sub_deg6_le (z2 * d)
    have hrs2 := abs_sin_sub_deg5_le (z2 * d)
    have hd1 : |d| ≤ 8 / 100 := hd
    have hd2 : |d ^ 2| ≤ (8 / 100) ^ 2 := by rw [abs_of_nonneg (sq_nonneg d)]; exact hd2_le
    have hd3 : |d ^ 3| ≤ (8 / 100) ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg d) hd 3
    have hz1_7 : z1 ^ 7 ≤ (82 / 10 : ℝ) ^ 7 := pow_le_pow_left₀ hz1_pos.le hz1_le 7
    have hz1_6 : z1 ^ 6 ≤ (82 / 10 : ℝ) ^ 6 := pow_le_pow_left₀ hz1_pos.le hz1_le 6
    have hz1_5 : z1 ^ 5 ≤ (82 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ hz1_pos.le hz1_le 5
    have hz1_4 : z1 ^ 4 ≤ (82 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hz1_pos.le hz1_le 4
    have hz1_3 : z1 ^ 3 ≤ (82 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hz1_pos.le hz1_le 3
    have hz1_2 : z1 ^ 2 ≤ (82 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hz1_pos.le hz1_le 2
    have hz2_7 : z2 ^ 7 ≤ (118 / 10 : ℝ) ^ 7 := pow_le_pow_left₀ hz2_pos.le hz2_le 7
    have hz2_6 : z2 ^ 6 ≤ (118 / 10 : ℝ) ^ 6 := pow_le_pow_left₀ hz2_pos.le hz2_le 6
    have hz2_5 : z2 ^ 5 ≤ (118 / 10 : ℝ) ^ 5 := pow_le_pow_left₀ hz2_pos.le hz2_le 5
    have hz2_4 : z2 ^ 4 ≤ (118 / 10 : ℝ) ^ 4 := pow_le_pow_left₀ hz2_pos.le hz2_le 4
    have hz2_3 : z2 ^ 3 ≤ (118 / 10 : ℝ) ^ 3 := pow_le_pow_left₀ hz2_pos.le hz2_le 3
    have hz2_2 : z2 ^ 2 ≤ (118 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hz2_pos.le hz2_le 2
    have hz1_p7 : 0 ≤ z1 ^ 7 := pow_nonneg hz1_pos.le 7
    have hz1_p6 : 0 ≤ z1 ^ 6 := pow_nonneg hz1_pos.le 6
    have hz1_p5 : 0 ≤ z1 ^ 5 := pow_nonneg hz1_pos.le 5
    have hz1_p4 : 0 ≤ z1 ^ 4 := pow_nonneg hz1_pos.le 4
    have hz1_p3 : 0 ≤ z1 ^ 3 := pow_nonneg hz1_pos.le 3
    have hz1_p2 : 0 ≤ z1 ^ 2 := sq_nonneg z1
    have hz2_p7 : 0 ≤ z2 ^ 7 := pow_nonneg hz2_pos.le 7
    have hz2_p6 : 0 ≤ z2 ^ 6 := pow_nonneg hz2_pos.le 6
    have hz2_p5 : 0 ≤ z2 ^ 5 := pow_nonneg hz2_pos.le 5
    have hz2_p4 : 0 ≤ z2 ^ 4 := pow_nonneg hz2_pos.le 4
    have hz2_p3 : 0 ≤ z2 ^ 3 := pow_nonneg hz2_pos.le 3
    have hz2_p2 : 0 ≤ z2 ^ 2 := sq_nonneg z2
    have hA1 : |A1 d| ≤ 10 ^ 7 := by
      dsimp [A1]
      have htri1 := abs_add_three
        (d ^ 3 * (z1 ^ 7 - 45 * z1 ^ 5 + 105 * z1 ^ 3))
        (d ^ 2 * (3 * z1 ^ 7 - 75 * z1 ^ 5 - 315 * z1 ^ 3))
        (d * (3 * z1 ^ 7 - 30 * z1 ^ 5 - 270 * z1 ^ 3 - 1575 * z1))
      have htri2 := abs_add_le
        (d ^ 3 * (z1 ^ 7 - 45 * z1 ^ 5 + 105 * z1 ^ 3) +
          d ^ 2 * (3 * z1 ^ 7 - 75 * z1 ^ 5 - 315 * z1 ^ 3) +
          d * (3 * z1 ^ 7 - 30 * z1 ^ 5 - 270 * z1 ^ 3 - 1575 * z1))
        (z1 ^ 7)
      simp only [abs_mul] at htri1 htri2
      have hb1 : |d ^ 3| * |z1 ^ 7 - 45 * z1 ^ 5 + 105 * z1 ^ 3| ≤
          (8 / 100 : ℝ) ^ 3 * ((82 / 10 : ℝ) ^ 7 + 45 * (82 / 10) ^ 5 + 105 * (82 / 10) ^ 3) := by
        refine mul_le_mul hd3 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz1_p7, hz1_p5, hz1_p3, hz1_7, hz1_5, hz1_3]
      have hb2 : |d ^ 2| * |3 * z1 ^ 7 - 75 * z1 ^ 5 - 315 * z1 ^ 3| ≤
          (8 / 100 : ℝ) ^ 2 * (3 * (82 / 10 : ℝ) ^ 7 + 75 * (82 / 10) ^ 5 + 315 * (82 / 10) ^ 3) := by
        refine mul_le_mul hd2 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz1_p7, hz1_p5, hz1_p3, hz1_7, hz1_5, hz1_3]
      have hb3 : |d| * |3 * z1 ^ 7 - 30 * z1 ^ 5 - 270 * z1 ^ 3 - 1575 * z1| ≤
          (8 / 100 : ℝ) * (3 * (82 / 10 : ℝ) ^ 7 + 30 * (82 / 10) ^ 5 + 270 * (82 / 10) ^ 3 + 1575 * (82 / 10)) := by
        refine mul_le_mul hd1 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz1_p7, hz1_p5, hz1_p3, hz1_pos, hz1_7, hz1_5, hz1_3, hz1_le]
      have hb4 : |z1 ^ 7| ≤ (82 / 10 : ℝ) ^ 7 := by rw [abs_of_nonneg hz1_p7]; exact hz1_7
      have hnum : (8 / 100 : ℝ) ^ 3 * ((82 / 10 : ℝ) ^ 7 + 45 * (82 / 10) ^ 5 + 105 * (82 / 10) ^ 3) +
          (8 / 100 : ℝ) ^ 2 * (3 * (82 / 10 : ℝ) ^ 7 + 75 * (82 / 10) ^ 5 + 315 * (82 / 10) ^ 3) +
          (8 / 100 : ℝ) * (3 * (82 / 10 : ℝ) ^ 7 + 30 * (82 / 10) ^ 5 + 270 * (82 / 10) ^ 3 + 1575 * (82 / 10)) +
          (82 / 10 : ℝ) ^ 7 ≤ 10 ^ 7 := by norm_num
      linarith only [htri1, htri2, hb1, hb2, hb3, hb4, hnum]
    have hB1 : |B1 d| ≤ 10 ^ 7 := by
      dsimp [B1]
      have htri1 := abs_add_three
        (d ^ 3 * (10 * z1 ^ 6 - 105 * z1 ^ 4))
        (d ^ 2 * (24 * z1 ^ 6 - 45 * z1 ^ 4 - 630 * z1 ^ 2))
        (d * (18 * z1 ^ 6 + 75 * z1 ^ 4 + 315 * z1 ^ 2))
      have htri2 := abs_add_le
        (d ^ 3 * (10 * z1 ^ 6 - 105 * z1 ^ 4) +
          d ^ 2 * (24 * z1 ^ 6 - 45 * z1 ^ 4 - 630 * z1 ^ 2) +
          d * (18 * z1 ^ 6 + 75 * z1 ^ 4 + 315 * z1 ^ 2))
        (4 * z1 ^ 6 + 30 * z1 ^ 4 + 270 * z1 ^ 2 + 1575)
      simp only [abs_mul] at htri1 htri2
      have hb1 : |d ^ 3| * |10 * z1 ^ 6 - 105 * z1 ^ 4| ≤
          (8 / 100 : ℝ) ^ 3 * (10 * (82 / 10 : ℝ) ^ 6 + 105 * (82 / 10) ^ 4) := by
        refine mul_le_mul hd3 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz1_p6, hz1_p4, hz1_6, hz1_4]
      have hb2 : |d ^ 2| * |24 * z1 ^ 6 - 45 * z1 ^ 4 - 630 * z1 ^ 2| ≤
          (8 / 100 : ℝ) ^ 2 * (24 * (82 / 10 : ℝ) ^ 6 + 45 * (82 / 10) ^ 4 + 630 * (82 / 10) ^ 2) := by
        refine mul_le_mul hd2 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz1_p6, hz1_p4, hz1_p2, hz1_6, hz1_4, hz1_2]
      have hb3 : |d| * |18 * z1 ^ 6 + 75 * z1 ^ 4 + 315 * z1 ^ 2| ≤
          (8 / 100 : ℝ) * (18 * (82 / 10 : ℝ) ^ 6 + 75 * (82 / 10) ^ 4 + 315 * (82 / 10) ^ 2) := by
        refine mul_le_mul hd1 ?_ (abs_nonneg _) (by positivity)
        rw [abs_of_nonneg (by positivity)]; linarith only [hz1_6, hz1_4, hz1_2]
      have hb4 : |4 * z1 ^ 6 + 30 * z1 ^ 4 + 270 * z1 ^ 2 + 1575| ≤
          4 * (82 / 10 : ℝ) ^ 6 + 30 * (82 / 10) ^ 4 + 270 * (82 / 10) ^ 2 + 1575 := by
        rw [abs_of_nonneg (by positivity)]; linarith only [hz1_6, hz1_4, hz1_2]
      have hnum : (8 / 100 : ℝ) ^ 3 * (10 * (82 / 10 : ℝ) ^ 6 + 105 * (82 / 10) ^ 4) +
          (8 / 100 : ℝ) ^ 2 * (24 * (82 / 10 : ℝ) ^ 6 + 45 * (82 / 10) ^ 4 + 630 * (82 / 10) ^ 2) +
          (8 / 100 : ℝ) * (18 * (82 / 10 : ℝ) ^ 6 + 75 * (82 / 10) ^ 4 + 315 * (82 / 10) ^ 2) +
          (4 * (82 / 10 : ℝ) ^ 6 + 30 * (82 / 10) ^ 4 + 270 * (82 / 10) ^ 2 + 1575) ≤ 10 ^ 7 := by norm_num
      linarith only [htri1, htri2, hb1, hb2, hb3, hb4, hnum]
    have hA2 : |A2 d| ≤ 10 ^ 8 := by
      dsimp [A2]
      have htri1 := abs_add_three
        (d ^ 3 * (z2 ^ 7 - 45 * z2 ^ 5 + 105 * z2 ^ 3))
        (d ^ 2 * (3 * z2 ^ 7 - 75 * z2 ^ 5 - 315 * z2 ^ 3))
        (d * (3 * z2 ^ 7 - 30 * z2 ^ 5 - 270 * z2 ^ 3 - 1575 * z2))
      have htri2 := abs_add_le
        (d ^ 3 * (z2 ^ 7 - 45 * z2 ^ 5 + 105 * z2 ^ 3) +
          d ^ 2 * (3 * z2 ^ 7 - 75 * z2 ^ 5 - 315 * z2 ^ 3) +
          d * (3 * z2 ^ 7 - 30 * z2 ^ 5 - 270 * z2 ^ 3 - 1575 * z2))
        (z2 ^ 7)
      simp only [abs_mul] at htri1 htri2
      have hb1 : |d ^ 3| * |z2 ^ 7 - 45 * z2 ^ 5 + 105 * z2 ^ 3| ≤
          (8 / 100 : ℝ) ^ 3 * ((118 / 10 : ℝ) ^ 7 + 45 * (118 / 10) ^ 5 + 105 * (118 / 10) ^ 3) := by
        refine mul_le_mul hd3 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz2_p7, hz2_p5, hz2_p3, hz2_7, hz2_5, hz2_3]
      have hb2 : |d ^ 2| * |3 * z2 ^ 7 - 75 * z2 ^ 5 - 315 * z2 ^ 3| ≤
          (8 / 100 : ℝ) ^ 2 * (3 * (118 / 10 : ℝ) ^ 7 + 75 * (118 / 10) ^ 5 + 315 * (118 / 10) ^ 3) := by
        refine mul_le_mul hd2 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz2_p7, hz2_p5, hz2_p3, hz2_7, hz2_5, hz2_3]
      have hb3 : |d| * |3 * z2 ^ 7 - 30 * z2 ^ 5 - 270 * z2 ^ 3 - 1575 * z2| ≤
          (8 / 100 : ℝ) * (3 * (118 / 10 : ℝ) ^ 7 + 30 * (118 / 10) ^ 5 + 270 * (118 / 10) ^ 3 + 1575 * (118 / 10)) := by
        refine mul_le_mul hd1 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz2_p7, hz2_p5, hz2_p3, hz2_pos, hz2_7, hz2_5, hz2_3, hz2_le]
      have hb4 : |z2 ^ 7| ≤ (118 / 10 : ℝ) ^ 7 := by rw [abs_of_nonneg hz2_p7]; exact hz2_7
      have hnum : (8 / 100 : ℝ) ^ 3 * ((118 / 10 : ℝ) ^ 7 + 45 * (118 / 10) ^ 5 + 105 * (118 / 10) ^ 3) +
          (8 / 100 : ℝ) ^ 2 * (3 * (118 / 10 : ℝ) ^ 7 + 75 * (118 / 10) ^ 5 + 315 * (118 / 10) ^ 3) +
          (8 / 100 : ℝ) * (3 * (118 / 10 : ℝ) ^ 7 + 30 * (118 / 10) ^ 5 + 270 * (118 / 10) ^ 3 + 1575 * (118 / 10)) +
          (118 / 10 : ℝ) ^ 7 ≤ 10 ^ 8 := by norm_num
      linarith only [htri1, htri2, hb1, hb2, hb3, hb4, hnum]
    have hB2 : |B2 d| ≤ 10 ^ 8 := by
      dsimp [B2]
      have htri1 := abs_add_three
        (d ^ 3 * (10 * z2 ^ 6 - 105 * z2 ^ 4))
        (d ^ 2 * (24 * z2 ^ 6 - 45 * z2 ^ 4 - 630 * z2 ^ 2))
        (d * (18 * z2 ^ 6 + 75 * z2 ^ 4 + 315 * z2 ^ 2))
      have htri2 := abs_add_le
        (d ^ 3 * (10 * z2 ^ 6 - 105 * z2 ^ 4) +
          d ^ 2 * (24 * z2 ^ 6 - 45 * z2 ^ 4 - 630 * z2 ^ 2) +
          d * (18 * z2 ^ 6 + 75 * z2 ^ 4 + 315 * z2 ^ 2))
        (4 * z2 ^ 6 + 30 * z2 ^ 4 + 270 * z2 ^ 2 + 1575)
      simp only [abs_mul] at htri1 htri2
      have hb1 : |d ^ 3| * |10 * z2 ^ 6 - 105 * z2 ^ 4| ≤
          (8 / 100 : ℝ) ^ 3 * (10 * (118 / 10 : ℝ) ^ 6 + 105 * (118 / 10) ^ 4) := by
        refine mul_le_mul hd3 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz2_p6, hz2_p4, hz2_6, hz2_4]
      have hb2 : |d ^ 2| * |24 * z2 ^ 6 - 45 * z2 ^ 4 - 630 * z2 ^ 2| ≤
          (8 / 100 : ℝ) ^ 2 * (24 * (118 / 10 : ℝ) ^ 6 + 45 * (118 / 10) ^ 4 + 630 * (118 / 10) ^ 2) := by
        refine mul_le_mul hd2 ?_ (abs_nonneg _) (by positivity)
        rw [abs_le]; constructor <;> linarith only [hz2_p6, hz2_p4, hz2_p2, hz2_6, hz2_4, hz2_2]
      have hb3 : |d| * |18 * z2 ^ 6 + 75 * z2 ^ 4 + 315 * z2 ^ 2| ≤
          (8 / 100 : ℝ) * (18 * (118 / 10 : ℝ) ^ 6 + 75 * (118 / 10) ^ 4 + 315 * (118 / 10) ^ 2) := by
        refine mul_le_mul hd1 ?_ (abs_nonneg _) (by positivity)
        rw [abs_of_nonneg (by positivity)]; linarith only [hz2_6, hz2_4, hz2_2]
      have hb4 : |4 * z2 ^ 6 + 30 * z2 ^ 4 + 270 * z2 ^ 2 + 1575| ≤
          4 * (118 / 10 : ℝ) ^ 6 + 30 * (118 / 10) ^ 4 + 270 * (118 / 10) ^ 2 + 1575 := by
        rw [abs_of_nonneg (by positivity)]; linarith only [hz2_6, hz2_4, hz2_2]
      have hnum : (8 / 100 : ℝ) ^ 3 * (10 * (118 / 10 : ℝ) ^ 6 + 105 * (118 / 10) ^ 4) +
          (8 / 100 : ℝ) ^ 2 * (24 * (118 / 10 : ℝ) ^ 6 + 45 * (118 / 10) ^ 4 + 630 * (118 / 10) ^ 2) +
          (8 / 100 : ℝ) * (18 * (118 / 10 : ℝ) ^ 6 + 75 * (118 / 10) ^ 4 + 315 * (118 / 10) ^ 2) +
          (4 * (118 / 10 : ℝ) ^ 6 + 30 * (118 / 10) ^ 4 + 270 * (118 / 10) ^ 2 + 1575) ≤ 10 ^ 8 := by norm_num
      linarith only [htri1, htri2, hb1, hb2, hb3, hb4, hnum]
    have hpref1 : w1Atom * (105 / (z1 ^ 7 * R1)) ≤ (3 : ℝ) / 10 ^ 9 := by
      have hR1_lo : (4880 : ℝ) < R1 := by
        have := sqrt_besselRadicand_first_bounds.1; dsimp [R1, z1]; linarith
      have hz1_7_lo : (818 / 100 : ℝ) ^ 7 ≤ z1 ^ 7 := pow_le_pow_left₀ (by norm_num) (by dsimp [z1]; linarith only [hz1_lo]) 7
      have hw1_nn : 0 ≤ w1Atom := w1Atom_pos.le
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hden : (818 / 100 : ℝ) ^ 7 * 4880 ≤ z1 ^ 7 * R1 := by nlinarith only [hz1_7_lo, hR1_lo]
      nlinarith only [hw1_hi, hw1_nn, hden]
    have hpref2 : w2Atom * (105 / (z2 ^ 7 * R2)) ≤ (1 : ℝ) / 10 ^ 10 := by
      have hR2_lo : (19514 : ℝ) < R2 := by
        have := sqrt_besselRadicand_second_bounds.1; dsimp [R2, z2]; linarith
      have hz2_7_lo : (117 / 10 : ℝ) ^ 7 ≤ z2 ^ 7 := pow_le_pow_left₀ (by norm_num) (by dsimp [z2]; linarith only [hz2_lo]) 7
      have hw2_nn : 0 ≤ w2Atom := w2Atom_pos.le
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      have hden : (117 / 10 : ℝ) ^ 7 * 19514 ≤ z2 ^ 7 * R2 := by nlinarith only [hz2_7_lo, hR2_lo]
      nlinarith only [hw2_hi, hw2_nn, hden]
    have hc1_d : |Real.cos (z1 * d) - cP4 (z1 * d)| ≤ d ^ 4 * (z1 ^ 6 * (8 / 100) ^ 2 / 720) := by
      have h1 : (z1 * d) ^ 6 / 720 = d ^ 4 * (z1 ^ 6 * d ^ 2 / 720) := by ring
      have h2 : d ^ 4 * (z1 ^ 6 * d ^ 2 / 720) ≤ d ^ 4 * (z1 ^ 6 * ((8 : ℝ) / 100) ^ 2 / 720) := by
        refine mul_le_mul_of_nonneg_left ?_ hd4_nn
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2_le (pow_nonneg hz1_pos.le 6)) (by norm_num)
      linarith only [hrc1, h1, h2]
    have hs1_d : |Real.sin (z1 * d) - sQ5 (z1 * d)| ≤ d ^ 4 * (z1 ^ 7 * (8 / 100) ^ 3 / 5040) := by
      have h1 : |z1 * d| ^ 7 / 5040 = d ^ 4 * (z1 ^ 7 * |d| ^ 3 / 5040) := by
        rw [abs_mul, abs_of_pos hz1_pos, mul_pow]
        have hd4 : |d| ^ 7 = d ^ 4 * |d| ^ 3 := by
          rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, show |d| ^ 4 = d ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
        rw [hd4]; ring
      have hd3' : |d| ^ 3 ≤ ((8 : ℝ) / 100) ^ 3 := pow_le_pow_left₀ (abs_nonneg d) hd 3
      have h2 : d ^ 4 * (z1 ^ 7 * |d| ^ 3 / 5040) ≤ d ^ 4 * (z1 ^ 7 * ((8 : ℝ) / 100) ^ 3 / 5040) := by
        refine mul_le_mul_of_nonneg_left ?_ hd4_nn
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd3' (pow_nonneg hz1_pos.le 7)) (by norm_num)
      linarith only [hrs1, h1, h2]
    have hc2_d : |Real.cos (z2 * d) - cP4 (z2 * d)| ≤ d ^ 4 * (z2 ^ 6 * (8 / 100) ^ 2 / 720) := by
      have h1 : (z2 * d) ^ 6 / 720 = d ^ 4 * (z2 ^ 6 * d ^ 2 / 720) := by ring
      have h2 : d ^ 4 * (z2 ^ 6 * d ^ 2 / 720) ≤ d ^ 4 * (z2 ^ 6 * ((8 : ℝ) / 100) ^ 2 / 720) := by
        refine mul_le_mul_of_nonneg_left ?_ hd4_nn
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd2_le (pow_nonneg hz2_pos.le 6)) (by norm_num)
      linarith only [hrc2, h1, h2]
    have hs2_d : |Real.sin (z2 * d) - sQ5 (z2 * d)| ≤ d ^ 4 * (z2 ^ 7 * (8 / 100) ^ 3 / 5040) := by
      have h1 : |z2 * d| ^ 7 / 5040 = d ^ 4 * (z2 ^ 7 * |d| ^ 3 / 5040) := by
        rw [abs_mul, abs_of_pos hz2_pos, mul_pow]
        have hd4 : |d| ^ 7 = d ^ 4 * |d| ^ 3 := by
          rw [show (7 : ℕ) = 4 + 3 by rfl, pow_add, show |d| ^ 4 = d ^ 4 by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]]
        rw [hd4]; ring
      have hd3' : |d| ^ 3 ≤ ((8 : ℝ) / 100) ^ 3 := pow_le_pow_left₀ (abs_nonneg d) hd 3
      have h2 : d ^ 4 * (z2 ^ 7 * |d| ^ 3 / 5040) ≤ d ^ 4 * (z2 ^ 7 * ((8 : ℝ) / 100) ^ 3 / 5040) := by
        refine mul_le_mul_of_nonneg_left ?_ hd4_nn
        refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hd3' (pow_nonneg hz2_pos.le 7)) (by norm_num)
      linarith only [hrs2, h1, h2]
    have hterm1 :
        |w1Atom * (105 / (z1 ^ 7 * R1)) *
          (A1 d * (-(Real.cos (z1 * d) - cP4 (z1 * d))) +
           B1 d * (-(Real.sin (z1 * d) - sQ5 (z1 * d))))| ≤
        (3 : ℝ) / 10 ^ 9 * (10 ^ 7 * (d ^ 4 * ((82 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720)) +
          10 ^ 7 * (d ^ 4 * ((82 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040))) := by
      rw [abs_mul, abs_of_nonneg (by have := w1Atom_pos; positivity)]
      refine mul_le_mul hpref1 ?_ (abs_nonneg _) (by positivity)
      have htri := abs_add_le
        (A1 d * (-(Real.cos (z1 * d) - cP4 (z1 * d))))
        (B1 d * (-(Real.sin (z1 * d) - sQ5 (z1 * d))))
      simp only [abs_mul, abs_neg] at htri
      have h1a : |A1 d| * |Real.cos (z1 * d) - cP4 (z1 * d)| ≤
          10 ^ 7 * (d ^ 4 * ((82 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720)) := by
        refine mul_le_mul hA1 ?_ (abs_nonneg _) (by positivity)
        refine le_trans hc1_d (mul_le_mul_of_nonneg_left ?_ hd4_nn)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz1_6 (by positivity)) (by norm_num)
      have h1b : |B1 d| * |Real.sin (z1 * d) - sQ5 (z1 * d)| ≤
          10 ^ 7 * (d ^ 4 * ((82 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040)) := by
        refine mul_le_mul hB1 ?_ (abs_nonneg _) (by positivity)
        refine le_trans hs1_d (mul_le_mul_of_nonneg_left ?_ hd4_nn)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz1_7 (by positivity)) (by norm_num)
      linarith only [htri, h1a, h1b]
    have hterm2 :
        |w2Atom * (105 / (z2 ^ 7 * R2)) *
          (A2 d * (Real.cos (z2 * d) - cP4 (z2 * d)) +
           B2 d * (Real.sin (z2 * d) - sQ5 (z2 * d)))| ≤
        (1 : ℝ) / 10 ^ 10 * (10 ^ 8 * (d ^ 4 * ((118 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720)) +
          10 ^ 8 * (d ^ 4 * ((118 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040))) := by
      rw [abs_mul, abs_of_nonneg (by have := w2Atom_pos; positivity)]
      refine mul_le_mul hpref2 ?_ (abs_nonneg _) (by positivity)
      have htri := abs_add_le
        (A2 d * (Real.cos (z2 * d) - cP4 (z2 * d)))
        (B2 d * (Real.sin (z2 * d) - sQ5 (z2 * d)))
      simp only [abs_mul] at htri
      have h2a : |A2 d| * |Real.cos (z2 * d) - cP4 (z2 * d)| ≤
          10 ^ 8 * (d ^ 4 * ((118 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720)) := by
        refine mul_le_mul hA2 ?_ (abs_nonneg _) (by positivity)
        refine le_trans hc2_d (mul_le_mul_of_nonneg_left ?_ hd4_nn)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz2_6 (by positivity)) (by norm_num)
      have h2b : |B2 d| * |Real.sin (z2 * d) - sQ5 (z2 * d)| ≤
          10 ^ 8 * (d ^ 4 * ((118 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040)) := by
        refine mul_le_mul hB2 ?_ (abs_nonneg _) (by positivity)
        refine le_trans hs2_d (mul_le_mul_of_nonneg_left ?_ hd4_nn)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz2_7 (by positivity)) (by norm_num)
      linarith only [htri, h2a, h2b]
    have hnum_lt :
        (3 : ℝ) / 10 ^ 9 * (10 ^ 7 * ((82 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720) +
          10 ^ 7 * ((82 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040)) +
        (1 : ℝ) / 10 ^ 10 * (10 ^ 8 * ((118 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720) +
          10 ^ 8 * ((118 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040)) ≤ (40 : ℝ) / 100 := by
      norm_num
    have hcomb := add_le_add hterm1 hterm2
    have hfac :
        (3 : ℝ) / 10 ^ 9 * (10 ^ 7 * (d ^ 4 * ((82 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720)) +
          10 ^ 7 * (d ^ 4 * ((82 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040))) +
        (1 : ℝ) / 10 ^ 10 * (10 ^ 8 * (d ^ 4 * ((118 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720)) +
          10 ^ 8 * (d ^ 4 * ((118 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040))) =
        ((3 : ℝ) / 10 ^ 9 * (10 ^ 7 * ((82 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720) +
          10 ^ 7 * ((82 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040)) +
        (1 : ℝ) / 10 ^ 10 * (10 ^ 8 * ((118 / 10 : ℝ) ^ 6 * (8 / 100) ^ 2 / 720) +
          10 ^ 8 * ((118 / 10 : ℝ) ^ 7 * (8 / 100) ^ 3 / 5040))) * d ^ 4 := by ring
    rw [hfac] at hcomb
    exact hcomb.trans (mul_le_mul_of_nonneg_right hnum_lt hd4_nn)
  have h1 := neg_abs_le (w1Atom * (105 / (z1 ^ 7 * R1)) *
    (A1 d * (-(Real.cos (z1 * d) - cP4 (z1 * d))) +
     B1 d * (-(Real.sin (z1 * d) - sQ5 (z1 * d)))))
  have h2 := neg_abs_le (w2Atom * (105 / (z2 ^ 7 * R2)) *
    (A2 d * (Real.cos (z2 * d) - cP4 (z2 * d)) +
     B2 d * (Real.sin (z2 * d) - sQ5 (z2 * d))))
  linarith only [h_poly_lb, h_rem_bnd, h1, h2, hd4_nn]

/-! ### Fixed-Point `10¹⁸`-Scaled Integer Interval Arithmetic (`decide +kernel`) -/

private abbrev ZInt := ℤ × ℤ

private def zScale : ℤ := 1000000000000000000

private lemma zScale_pos : (0 : ℤ) < zScale := by decide
private lemma zScale_real_pos : (0 : ℝ) < (zScale : ℝ) := by exact_mod_cast zScale_pos

private def zIn (x : ℝ) (I : ZInt) : Prop :=
  (I.1 : ℝ) ≤ x * (zScale : ℝ) ∧ x * (zScale : ℝ) ≤ (I.2 : ℝ)

private def zMin (a b : ℤ) : ℤ := if a ≤ b then a else b
private def zMax (a b : ℤ) : ℤ := if a ≤ b then b else a

private lemma zMin_cast (a b : ℤ) : ((zMin a b : ℤ) : ℝ) = min (a : ℝ) (b : ℝ) := by
  unfold zMin; split_ifs with h
  · have hr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    simp [min_eq_left hr]
  · have hr : (b : ℝ) < (a : ℝ) := by exact_mod_cast lt_of_not_ge h
    simp [min_eq_right hr.le]

private lemma zMax_cast (a b : ℤ) : ((zMax a b : ℤ) : ℝ) = max (a : ℝ) (b : ℝ) := by
  unfold zMax; split_ifs with h
  · have hr : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    simp [max_eq_right hr]
  · have hr : (b : ℝ) < (a : ℝ) := by exact_mod_cast lt_of_not_ge h
    simp [max_eq_left hr.le]

private lemma zdiv_floor_le_real {p k : ℤ} {y : ℝ} (hk : 0 < k) (h : (p : ℝ) ≤ y * (k : ℝ)) :
    ((p / k : ℤ) : ℝ) ≤ y := by
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : ((p / k) * k : ℤ) ≤ p := Int.ediv_mul_le p hk.ne'
  have h1_r : ((p / k : ℤ) : ℝ) * (k : ℝ) ≤ (p : ℝ) := by exact_mod_cast h1
  exact le_of_mul_le_mul_right (h1_r.trans h) hk_r

private lemma le_zdiv_ceil_real {p k : ℤ} {y : ℝ} (hk : 0 < k) (h : y * (k : ℝ) ≤ (p : ℝ)) :
    y ≤ ((-((-p) / k) : ℤ) : ℝ) := by
  have hk_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : ((-p) / k) * k ≤ -p := Int.ediv_mul_le (-p) hk.ne'
  have h2 : p ≤ (-((-p) / k)) * k := by linarith
  have h2_r : (p : ℝ) ≤ ((-((-p) / k) : ℤ) : ℝ) * (k : ℝ) := by exact_mod_cast h2
  exact le_of_mul_le_mul_right (h.trans h2_r) hk_r

private def zAdd (A B : ZInt) : ZInt := (A.1 + B.1, A.2 + B.2)
private def zSub (A B : ZInt) : ZInt := (A.1 - B.2, A.2 - B.1)
private def zNeg (A : ZInt) : ZInt := (-A.2, -A.1)
private def zDivInt (A : ZInt) (k : ℤ) : ZInt := (A.1 / k, -((-A.2) / k))
private def zConst (n d : ℤ) : ZInt := ((n * zScale) / d, -((-(n * zScale)) / d))

private def zMul (A B : ZInt) : ZInt :=
  let p1 := A.1 * B.1
  let p2 := A.1 * B.2
  let p3 := A.2 * B.1
  let p4 := A.2 * B.2
  let lo := zMin (zMin p1 p2) (zMin p3 p4)
  let hi := zMax (zMax p1 p2) (zMax p3 p4)
  (lo / zScale, -((-hi) / zScale))

private def zPow (A : ZInt) : ℕ → ZInt
  | 0 => (zScale, zScale)
  | n + 1 => zMul A (zPow A n)

private lemma mem_zAdd {x y : ℝ} {A B : ZInt} (hx : zIn x A) (hy : zIn y B) :
    zIn (x + y) (zAdd A B) :=
  ⟨by dsimp [zAdd]; push_cast; linarith [hx.1, hy.1],
   by dsimp [zAdd]; push_cast; linarith [hx.2, hy.2]⟩

private lemma mem_zSub {x y : ℝ} {A B : ZInt} (hx : zIn x A) (hy : zIn y B) :
    zIn (x - y) (zSub A B) :=
  ⟨by dsimp [zSub]; push_cast; linarith [hx.1, hy.2],
   by dsimp [zSub]; push_cast; linarith [hx.2, hy.1]⟩

private lemma mem_zNeg {x : ℝ} {A : ZInt} (hx : zIn x A) : zIn (-x) (zNeg A) :=
  ⟨by dsimp [zNeg]; push_cast; linarith [hx.2],
   by dsimp [zNeg]; push_cast; linarith [hx.1]⟩

private lemma mem_zDivInt {x : ℝ} {A : ZInt} (hx : zIn x A) {k : ℤ} (hk : 0 < k) :
    zIn (x / (k : ℝ)) (zDivInt A k) := by
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have heq : x / (k : ℝ) * (zScale : ℝ) * (k : ℝ) = x * (zScale : ℝ) := by
    field_simp [hk_ne]
  exact ⟨zdiv_floor_le_real hk (by linarith [hx.1, heq]),
         le_zdiv_ceil_real hk (by linarith [hx.2, heq])⟩

private lemma mem_zConst (n : ℤ) {d : ℤ} (hd : 0 < d) :
    zIn ((n : ℝ) / (d : ℝ)) (zConst n d) := by
  have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : (n : ℝ) / (d : ℝ) * (zScale : ℝ) * (d : ℝ) = ((n * zScale : ℤ) : ℝ) := by
    push_cast; field_simp [hd_ne]
  exact ⟨zdiv_floor_le_real hd (by linarith [heq]),
         le_zdiv_ceil_real hd (by linarith [heq])⟩

private lemma mem_zMul {x y : ℝ} {A B : ZInt} (hx : zIn x A) (hy : zIn y B) :
    zIn (x * y) (zMul A B) := by
  let xs := x * (zScale : ℝ)
  let ys := y * (zScale : ℝ)
  have h_pt : ∀ a : ℝ, a * (B.1 : ℝ) ≤ a * ys ∧ a * ys ≤ a * (B.2 : ℝ) ∨
      a * (B.2 : ℝ) ≤ a * ys ∧ a * ys ≤ a * (B.1 : ℝ) := by
    intro a
    rcases le_total 0 a with ha | ha
    · left; exact ⟨mul_le_mul_of_nonneg_left hy.1 ha, mul_le_mul_of_nonneg_left hy.2 ha⟩
    · right; exact ⟨mul_le_mul_of_nonpos_left hy.2 ha, mul_le_mul_of_nonpos_left hy.1 ha⟩
  have h1 : min (min ((A.1 : ℝ) * B.1) (A.1 * B.2)) (min (A.2 * B.1) (A.2 * B.2)) ≤ xs * ys := by
    rcases le_total 0 ys with hy0 | hy0
    · have hxy : (A.1 : ℝ) * ys ≤ xs * ys := mul_le_mul_of_nonneg_right hx.1 hy0
      rcases h_pt A.1 with ⟨h, _⟩ | ⟨h, _⟩
      · exact le_trans (min_le_of_left_le (min_le_left _ _)) (le_trans h hxy)
      · exact le_trans (min_le_of_left_le (min_le_right _ _)) (le_trans h hxy)
    · have hxy : (A.2 : ℝ) * ys ≤ xs * ys := mul_le_mul_of_nonpos_right hx.2 hy0
      rcases h_pt A.2 with ⟨h, _⟩ | ⟨h, _⟩
      · exact le_trans (min_le_of_right_le (min_le_left _ _)) (le_trans h hxy)
      · exact le_trans (min_le_of_right_le (min_le_right _ _)) (le_trans h hxy)
  have h2 : xs * ys ≤ max (max ((A.1 : ℝ) * B.1) (A.1 * B.2)) (max (A.2 * B.1) (A.2 * B.2)) := by
    rcases le_total 0 ys with hy0 | hy0
    · have hxy : xs * ys ≤ (A.2 : ℝ) * ys := mul_le_mul_of_nonneg_right hx.2 hy0
      rcases h_pt A.2 with ⟨_, h⟩ | ⟨_, h⟩
      · exact le_trans (le_trans hxy h) (le_max_of_le_right (le_max_right _ _))
      · exact le_trans (le_trans hxy h) (le_max_of_le_right (le_max_left _ _))
    · have hxy : xs * ys ≤ (A.1 : ℝ) * ys := mul_le_mul_of_nonpos_right hx.1 hy0
      rcases h_pt A.1 with ⟨_, h⟩ | ⟨_, h⟩
      · exact le_trans (le_trans hxy h) (le_max_of_le_left (le_max_right _ _))
      · exact le_trans (le_trans hxy h) (le_max_of_le_left (le_max_left _ _))
  have heq : xs * ys = x * y * (zScale : ℝ) * (zScale : ℝ) := by dsimp [xs, ys]; ring
  refine ⟨zdiv_floor_le_real zScale_pos ?_, le_zdiv_ceil_real zScale_pos ?_⟩
  · rw [zMin_cast, zMin_cast, zMin_cast]; push_cast; linarith [h1, heq]
  · rw [zMax_cast, zMax_cast, zMax_cast]; push_cast; linarith [h2, heq]

private lemma mem_zPow {x : ℝ} {A : ZInt} (hx : zIn x A) (n : ℕ) : zIn (x ^ n) (zPow A n) := by
  induction n with
  | zero => exact ⟨by dsimp [zPow]; linarith, by dsimp [zPow]; linarith⟩
  | succ n ih => simpa [pow_succ', zPow] using mem_zMul hx ih

private def zCos14 (U : ZInt) : ZInt :=
  let U2 := zMul U U
  let U4 := zMul U2 U2
  let U6 := zMul U4 U2
  let U8 := zMul U4 U4
  let U10 := zMul U8 U2
  let U12 := zMul U8 U4
  let U14 := zMul U12 U2
  let U16 := zMul U8 U8
  let p := zSub (zAdd (zSub (zAdd (zSub (zAdd (zSub (zScale, zScale)
    (zDivInt U2 2)) (zDivInt U4 24)) (zDivInt U6 720))
    (zDivInt U8 40320)) (zDivInt U10 3628800))
    (zDivInt U12 479001600)) (zDivInt U14 87178291200)
  let err := zDivInt U16 20922789888000
  (p.1, p.2 + zMax 0 err.2)

private lemma mem_zCos14 {u : ℝ} {U : ZInt} (hu : zIn u U) : zIn (Real.cos u) (zCos14 U) := by
  have h1 := cos_ge_deg14 u
  have h2 := cos_le_deg16 u
  have h0 : zIn (1 : ℝ) (zScale, zScale) := ⟨by linarith, by linarith⟩
  have hu2 : zIn (u ^ 2) (zMul U U) := by simpa [sq] using mem_zMul hu hu
  have hu4 : zIn (u ^ 4) (zMul (zMul U U) (zMul U U)) := by
    have : u ^ 4 = u ^ 2 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu2 hu2
  have hu6 : zIn (u ^ 6) (zMul (zMul (zMul U U) (zMul U U)) (zMul U U)) := by
    have : u ^ 6 = u ^ 4 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu4 hu2
  have hu8 : zIn (u ^ 8) (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U))) := by
    have : u ^ 8 = u ^ 4 * u ^ 4 := by ring
    rw [this]; exact mem_zMul hu4 hu4
  have hu10 : zIn (u ^ 10) (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U))) (zMul U U)) := by
    have : u ^ 10 = u ^ 8 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu8 hu2
  have hu12 : zIn (u ^ 12) (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U))) (zMul (zMul U U) (zMul U U))) := by
    have : u ^ 12 = u ^ 8 * u ^ 4 := by ring
    rw [this]; exact mem_zMul hu8 hu4
  have hu14 : zIn (u ^ 14) (zMul (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U))) (zMul (zMul U U) (zMul U U))) (zMul U U)) := by
    have : u ^ 14 = u ^ 12 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu12 hu2
  have hu16 : zIn (u ^ 16) (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))
      (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))) := by
    have : u ^ 16 = u ^ 8 * u ^ 8 := by ring
    rw [this]; exact mem_zMul hu8 hu8
  have hp := mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub h0
    (by simpa using mem_zDivInt hu2 (by decide : (0 : ℤ) < 2)))
    (by simpa using mem_zDivInt hu4 (by decide : (0 : ℤ) < 24)))
    (by simpa using mem_zDivInt hu6 (by decide : (0 : ℤ) < 720)))
    (by simpa using mem_zDivInt hu8 (by decide : (0 : ℤ) < 40320)))
    (by simpa using mem_zDivInt hu10 (by decide : (0 : ℤ) < 3628800)))
    (by simpa using mem_zDivInt hu12 (by decide : (0 : ℤ) < 479001600)))
    (by simpa using mem_zDivInt hu14 (by decide : (0 : ℤ) < 87178291200))
  have he := mem_zDivInt hu16 (by decide : (0 : ℤ) < 20922789888000)
  have hS := zScale_real_pos
  refine ⟨?_, ?_⟩
  · dsimp [zCos14]
    have hle := mul_le_mul_of_nonneg_right h1 hS.le
    linarith [hp.1, hle]
  · dsimp [zCos14]
    rw [Int.cast_add, zMax_cast, Int.cast_zero]
    have hm : ((zDivInt (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))
        (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))) 20922789888000).2 : ℝ) ≤
        max (0 : ℝ) ((zDivInt (zMul (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))
          (zMul (zMul (zMul U U) (zMul U U)) (zMul (zMul U U) (zMul U U)))) 20922789888000).2 : ℝ) :=
      le_max_right _ _
    have hle := mul_le_mul_of_nonneg_right h2 hS.le
    rw [add_mul] at hle
    have hp2 : _ ≤ _ := hp.2
    have he2 : _ ≤ _ := he.2
    linarith only [hp2, he2, hle, hm]

private def zSin15 (U : ZInt) : ZInt :=
  let U2 := zMul U U
  let U3 := zMul U2 U
  let U5 := zMul U3 U2
  let U7 := zMul U5 U2
  let U9 := zMul U7 U2
  let U11 := zMul U9 U2
  let U13 := zMul U11 U2
  let U15 := zMul U13 U2
  let absU := zMax (-U.1) U.2
  let err := (zDivInt (zPow (0, absU) 15) 1307674368000).2
  let p := zSub (zAdd (zSub (zAdd (zSub (zAdd (zSub U
    (zDivInt U3 6)) (zDivInt U5 120)) (zDivInt U7 5040))
    (zDivInt U9 362880)) (zDivInt U11 39916800))
    (zDivInt U13 6227020800)) (zDivInt U15 1307674368000)
  (p.1 - err, p.2 + err)

private lemma mem_zSin15 {u : ℝ} {U : ZInt} (hu : zIn u U) : zIn (Real.sin u) (zSin15 U) := by
  have herr := abs_sin_sub_deg15_le u
  have hS := zScale_real_pos
  have hu2 : zIn (u ^ 2) (zMul U U) := by simpa [sq] using mem_zMul hu hu
  have hu3 : zIn (u ^ 3) (zMul (zMul U U) U) := by
    have : u ^ 3 = u ^ 2 * u := by ring
    rw [this]; exact mem_zMul hu2 hu
  have hu5 : zIn (u ^ 5) (zMul (zMul (zMul U U) U) (zMul U U)) := by
    have : u ^ 5 = u ^ 3 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu3 hu2
  have hu7 : zIn (u ^ 7) (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) := by
    have : u ^ 7 = u ^ 5 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu5 hu2
  have hu9 : zIn (u ^ 9) (zMul (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) (zMul U U)) := by
    have : u ^ 9 = u ^ 7 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu7 hu2
  have hu11 : zIn (u ^ 11) (zMul (zMul (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) := by
    have : u ^ 11 = u ^ 9 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu9 hu2
  have hu13 : zIn (u ^ 13) (zMul (zMul (zMul (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) := by
    have : u ^ 13 = u ^ 11 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu11 hu2
  have hu15 : zIn (u ^ 15) (zMul (zMul (zMul (zMul (zMul (zMul (zMul (zMul U U) U) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) (zMul U U)) := by
    have : u ^ 15 = u ^ 13 * u ^ 2 := by ring
    rw [this]; exact mem_zMul hu13 hu2
  have hp := mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub hu
    (by simpa using mem_zDivInt hu3 (by decide : (0 : ℤ) < 6)))
    (by simpa using mem_zDivInt hu5 (by decide : (0 : ℤ) < 120)))
    (by simpa using mem_zDivInt hu7 (by decide : (0 : ℤ) < 5040)))
    (by simpa using mem_zDivInt hu9 (by decide : (0 : ℤ) < 362880)))
    (by simpa using mem_zDivInt hu11 (by decide : (0 : ℤ) < 39916800)))
    (by simpa using mem_zDivInt hu13 (by decide : (0 : ℤ) < 6227020800)))
    (by simpa using mem_zDivInt hu15 (by decide : (0 : ℤ) < 1307674368000))
  have habs_in : zIn |u| (0, zMax (-U.1) U.2) := by
    refine ⟨by push_cast; positivity, ?_⟩
    rw [zMax_cast, ← abs_of_pos hS, ← abs_mul]
    push_cast
    exact abs_le.mpr ⟨by linarith [hu.1, le_max_left (-(U.1 : ℝ)) (U.2 : ℝ)],
      by linarith [hu.2, le_max_right (-(U.1 : ℝ)) (U.2 : ℝ)]⟩
  have herr_in := mem_zDivInt (mem_zPow habs_in 15) (by decide : (0 : ℤ) < 1307674368000)
  have hcast : ((1307674368000 : ℤ) : ℝ) = 1307674368000 := by norm_num
  rw [hcast] at herr_in
  rw [abs_le] at herr
  have hlo := mul_le_mul_of_nonneg_right herr.1 hS.le
  have hhi := mul_le_mul_of_nonneg_right herr.2 hS.le
  refine ⟨?_, ?_⟩
  · dsimp [zSin15]; push_cast; nlinarith [hp.1, hlo, herr_in.2, hS]
  · dsimp [zSin15]; push_cast; nlinarith [hp.2, hhi, herr_in.2, hS]

private def zOmega9 (X : ZInt) : ZInt :=
  let X2 := zMul X X
  let X4 := zMul X2 X2
  let X6 := zMul X4 X2
  let X8 := zMul X4 X4
  let X10 := zMul X8 X2
  let X12 := zMul X8 X4
  let X14 := zMul X12 X2
  let X16 := zMul X8 X8
  let lo := zSub (zAdd (zSub (zAdd (zSub (zAdd (zSub (zScale, zScale)
    (zDivInt X2 18)) (zDivInt X4 792)) (zDivInt X6 61776))
    (zDivInt X8 7413120)) (zDivInt X10 1260230400))
    (zDivInt X12 287332531200)) (zDivInt X14 84475764172800)
  let hi := zAdd lo (zDivInt X16 31087081215590400)
  (lo.1, hi.2)

private lemma mem_zOmega9 {x : ℝ} {X : ZInt} (hx : zIn x X) : zIn (omega9 x) (zOmega9 X) := by
  have h1 := omega9_ge_deg14 x
  have h2 := omega9_le_deg16 x
  have hS := zScale_real_pos
  have h0 : zIn (1 : ℝ) (zScale, zScale) := ⟨by linarith, by linarith⟩
  have hx2 : zIn (x ^ 2) (zMul X X) := by simpa [sq] using mem_zMul hx hx
  have hx4 : zIn (x ^ 4) (zMul (zMul X X) (zMul X X)) := by
    have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [this]; exact mem_zMul hx2 hx2
  have hx6 : zIn (x ^ 6) (zMul (zMul (zMul X X) (zMul X X)) (zMul X X)) := by
    have : x ^ 6 = x ^ 4 * x ^ 2 := by ring
    rw [this]; exact mem_zMul hx4 hx2
  have hx8 : zIn (x ^ 8) (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X))) := by
    have : x ^ 8 = x ^ 4 * x ^ 4 := by ring
    rw [this]; exact mem_zMul hx4 hx4
  have hx10 : zIn (x ^ 10) (zMul (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X))) (zMul X X)) := by
    have : x ^ 10 = x ^ 8 * x ^ 2 := by ring
    rw [this]; exact mem_zMul hx8 hx2
  have hx12 : zIn (x ^ 12) (zMul (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X))) (zMul (zMul X X) (zMul X X))) := by
    have : x ^ 12 = x ^ 8 * x ^ 4 := by ring
    rw [this]; exact mem_zMul hx8 hx4
  have hx14 : zIn (x ^ 14) (zMul (zMul (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X))) (zMul (zMul X X) (zMul X X))) (zMul X X)) := by
    have : x ^ 14 = x ^ 12 * x ^ 2 := by ring
    rw [this]; exact mem_zMul hx12 hx2
  have hx16 : zIn (x ^ 16) (zMul (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X)))
      (zMul (zMul (zMul X X) (zMul X X)) (zMul (zMul X X) (zMul X X)))) := by
    have : x ^ 16 = x ^ 8 * x ^ 8 := by ring
    rw [this]; exact mem_zMul hx8 hx8
  have hlo := mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub (mem_zAdd (mem_zSub h0
    (by simpa using mem_zDivInt hx2 (by decide : (0 : ℤ) < 18)))
    (by simpa using mem_zDivInt hx4 (by decide : (0 : ℤ) < 792)))
    (by simpa using mem_zDivInt hx6 (by decide : (0 : ℤ) < 61776)))
    (by simpa using mem_zDivInt hx8 (by decide : (0 : ℤ) < 7413120)))
    (by simpa using mem_zDivInt hx10 (by decide : (0 : ℤ) < 1260230400)))
    (by simpa using mem_zDivInt hx12 (by decide : (0 : ℤ) < 287332531200)))
    (by simpa using mem_zDivInt hx14 (by decide : (0 : ℤ) < 84475764172800))
  have hhi := mem_zAdd hlo
    (by simpa using mem_zDivInt hx16 (by decide : (0 : ℤ) < 31087081215590400))
  refine ⟨?_, ?_⟩
  · dsimp [zOmega9]
    have hle := mul_le_mul_of_nonneg_right h1 hS.le
    linarith [hlo.1, hle]
  · dsimp [zOmega9]
    have hle := mul_le_mul_of_nonneg_right h2 hS.le
    linarith [hhi.2, hle]

private def zZ1 : ZInt := (8182561452 * 1000000000, 8182561453 * 1000000000)
private def zZ2 : ZInt := (11704907154 * 1000000000, 11704907155 * 1000000000)
private def zW0 : ZInt := (28018681 * 100000000, 14009341 * 200000000)
private def zW1 : ZInt := (2547 * 100000000000000, 2548 * 100000000000000)
private def zW2 : ZInt := (4977 * 100000000000000, 4978 * 100000000000000)

private lemma mem_zZ1 : zIn firstBesselRoot9D zZ1 :=
  ⟨by dsimp [zZ1, zScale]; push_cast; linarith [firstBesselRoot9D_gt],
   by dsimp [zZ1, zScale]; push_cast; linarith [firstBesselRoot9D_lt]⟩

private lemma mem_zZ2 : zIn secondBesselRoot9D zZ2 :=
  ⟨by dsimp [zZ2, zScale]; push_cast; linarith [secondBesselRoot9D_gt],
   by dsimp [zZ2, zScale]; push_cast; linarith [secondBesselRoot9D_lt]⟩

private def zDualSmooth (R : ZInt) : ZInt :=
  zAdd (zAdd zW0 (zMul zW1 (zOmega9 (zMul zZ1 R)))) (zMul zW2 (zOmega9 (zMul zZ2 R)))

private lemma mem_zDualSmooth {r : ℝ} {R : ZInt} (hr : zIn r R) :
    zIn (dualSmoothKernel r) (zDualSmooth R) := by
  unfold dualSmoothKernel zDualSmooth
  have hw0 : zIn w0Atom zW0 :=
    ⟨by dsimp [zW0, zScale, w0Atom]; push_cast; linarith [besselDualOpt_gt],
     by dsimp [zW0, zScale, w0Atom]; push_cast; linarith [besselDualOpt_lt]⟩
  have hw1 : zIn w1Atom zW1 :=
    ⟨by dsimp [zW1, zScale]; push_cast; linarith [w1Atom_bounds.1],
     by dsimp [zW1, zScale]; push_cast; linarith [w1Atom_bounds.2]⟩
  have hw2 : zIn w2Atom zW2 :=
    ⟨by dsimp [zW2, zScale]; push_cast; linarith [w2Atom_bounds.1],
     by dsimp [zW2, zScale]; push_cast; linarith [w2Atom_bounds.2]⟩
  exact mem_zAdd (mem_zAdd hw0 (mem_zMul hw1 (mem_zOmega9 (mem_zMul mem_zZ1 hr))))
    (mem_zMul hw2 (mem_zOmega9 (mem_zMul mem_zZ2 hr)))

/-! ### Exact Radical-Free Derivative Factorization and Monotonicity on `[0.69, 0.92]` & `[1.08, 1.35]` -/

private noncomputable def derivPolyC (z d : ℝ) : ℝ :=
  (d * (10 * z ^ 7 + 135 * z ^ 5 + 1575 * z ^ 3 + 11025 * z) +
    d ^ 2 * (30 * z ^ 7 + 270 * z ^ 5 + 1575 * z ^ 3) +
    d ^ 3 * (30 * z ^ 7 + 30 * z ^ 5 - 1050 * z ^ 3) +
    d ^ 4 * (10 * z ^ 7 - 105 * z ^ 5)) / 10000000

private noncomputable def derivPolyS (z d : ℝ) : ℝ :=
  ((z ^ 8 + 10 * z ^ 6 + 135 * z ^ 4 + 1575 * z ^ 2 + 11025) +
    d * (4 * z ^ 8 + 30 * z ^ 6 + 270 * z ^ 4 + 1575 * z ^ 2) +
    d ^ 2 * (6 * z ^ 8 - 15 * z ^ 6 - 495 * z ^ 4 - 4725 * z ^ 2) +
    d ^ 3 * (4 * z ^ 8 - 80 * z ^ 6 - 630 * z ^ 4) +
    d ^ 4 * (z ^ 8 - 45 * z ^ 6 + 105 * z ^ 4)) / 10000000

private noncomputable def derivScaled (d : ℝ) : ℝ :=
  (secondBesselRoot9D / 10) ^ 9 *
    (derivPolyC firstBesselRoot9D d * Real.cos (firstBesselRoot9D * d) -
     derivPolyS firstBesselRoot9D d * Real.sin (firstBesselRoot9D * d)) +
  (firstBesselRoot9D / 10) ^ 9 *
    (derivPolyS secondBesselRoot9D d * Real.sin (secondBesselRoot9D * d) -
     derivPolyC secondBesselRoot9D d * Real.cos (secondBesselRoot9D * d))

private lemma derivPoly_identities (z d : ℝ) :
    ((105 - 45 * (z * (1 + d)) ^ 2 + (z * (1 + d)) ^ 4) * besselCubic z -
      (105 * (z * (1 + d)) - 10 * (z * (1 + d)) ^ 3) * (-besselQuartic z)) =
      10000000 * derivPolyC z d ∧
    ((105 - 45 * (z * (1 + d)) ^ 2 + (z * (1 + d)) ^ 4) * (-besselQuartic z) +
      (105 * (z * (1 + d)) - 10 * (z * (1 + d)) ^ 3) * besselCubic z) =
      -(10000000 * derivPolyS z d) := by
  unfold derivPolyC derivPolyS besselQuartic besselCubic
  constructor <;> ring

private lemma dualSmoothKernel_deriv_factor {d : ℝ} (hr : 0 < 1 + d) :
    w1Atom * firstBesselRoot9D ^ 2 * omega11 (firstBesselRoot9D * (1 + d)) +
      w2Atom * secondBesselRoot9D ^ 2 * omega11 (secondBesselRoot9D * (1 + d)) =
    (9 * besselDualOpt * 10 ^ 16 /
      ((secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) * (1 + d) ^ 9 *
        firstBesselRoot9D ^ 7 * secondBesselRoot9D ^ 7)) * derivScaled d := by
  have hz1 : firstBesselRoot9D ≠ 0 := firstBesselRoot9D_pos.ne'
  have hz2 : secondBesselRoot9D ≠ 0 := secondBesselRoot9D_pos.ne'
  have hR1 : Real.sqrt (besselRadicand firstBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos firstBesselRoot9D)).ne'
  have hR2 : Real.sqrt (besselRadicand secondBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos secondBesselRoot9D)).ne'
  have hdz : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 ≠ 0 :=
    secondBesselRoot9D_sq_sub_first_pos.ne'
  have hp9 : (1 + d) ^ 9 ≠ 0 := pow_ne_zero 9 hr.ne'
  have ht1 : w1Atom * firstBesselRoot9D ^ 2 * omega11 (firstBesselRoot9D * (1 + d)) =
      (9 * besselDualOpt * 10 ^ 16 /
        ((secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) * (1 + d) ^ 9 *
          firstBesselRoot9D ^ 7 * secondBesselRoot9D ^ 7)) *
      ((secondBesselRoot9D / 10) ^ 9 *
        (derivPolyC firstBesselRoot9D d * Real.cos (firstBesselRoot9D * d) -
         derivPolyS firstBesselRoot9D d * Real.sin (firstBesselRoot9D * d))) := by
    rw [omega11_of_ne_zero (mul_ne_zero hz1 hr.ne')]
    have hsa : Real.sin (firstBesselRoot9D * (1 + d)) =
        Real.sin firstBesselRoot9D * Real.cos (firstBesselRoot9D * d) +
        Real.cos firstBesselRoot9D * Real.sin (firstBesselRoot9D * d) := by
      rw [show firstBesselRoot9D * (1 + d) = firstBesselRoot9D + firstBesselRoot9D * d by ring,
        Real.sin_add]
    have hca : Real.cos (firstBesselRoot9D * (1 + d)) =
        Real.cos firstBesselRoot9D * Real.cos (firstBesselRoot9D * d) -
        Real.sin firstBesselRoot9D * Real.sin (firstBesselRoot9D * d) := by
      rw [show firstBesselRoot9D * (1 + d) = firstBesselRoot9D + firstBesselRoot9D * d by ring,
        Real.cos_add]
    rw [hsa, hca, cos_firstBesselRoot9D, sin_firstBesselRoot9D]
    have hp := derivPoly_identities firstBesselRoot9D d
    have hnum :
        (105 - 45 * (firstBesselRoot9D * (1 + d)) ^ 2 + (firstBesselRoot9D * (1 + d)) ^ 4) *
          (besselCubic firstBesselRoot9D / Real.sqrt (besselRadicand firstBesselRoot9D) *
            Real.cos (firstBesselRoot9D * d) +
           -besselQuartic firstBesselRoot9D / Real.sqrt (besselRadicand firstBesselRoot9D) *
            Real.sin (firstBesselRoot9D * d)) -
        (105 * (firstBesselRoot9D * (1 + d)) - 10 * (firstBesselRoot9D * (1 + d)) ^ 3) *
          (-besselQuartic firstBesselRoot9D / Real.sqrt (besselRadicand firstBesselRoot9D) *
            Real.cos (firstBesselRoot9D * d) -
           besselCubic firstBesselRoot9D / Real.sqrt (besselRadicand firstBesselRoot9D) *
            Real.sin (firstBesselRoot9D * d)) =
        10000000 * (derivPolyC firstBesselRoot9D d * Real.cos (firstBesselRoot9D * d) -
          derivPolyS firstBesselRoot9D d * Real.sin (firstBesselRoot9D * d)) /
          Real.sqrt (besselRadicand firstBesselRoot9D) := by
      field_simp [hR1]
      linear_combination
        Real.cos (firstBesselRoot9D * d) * hp.1 + Real.sin (firstBesselRoot9D * d) * hp.2
    rw [hnum, mul_pow]
    unfold w1Atom
    generalize (1 + d) ^ 9 = p9 at hp9 ⊢
    field_simp [hz1, hz2, hR1, hdz, hp9]
    ring
  have ht2 : w2Atom * secondBesselRoot9D ^ 2 * omega11 (secondBesselRoot9D * (1 + d)) =
      (9 * besselDualOpt * 10 ^ 16 /
        ((secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) * (1 + d) ^ 9 *
          firstBesselRoot9D ^ 7 * secondBesselRoot9D ^ 7)) *
      ((firstBesselRoot9D / 10) ^ 9 *
        (derivPolyS secondBesselRoot9D d * Real.sin (secondBesselRoot9D * d) -
         derivPolyC secondBesselRoot9D d * Real.cos (secondBesselRoot9D * d))) := by
    rw [omega11_of_ne_zero (mul_ne_zero hz2 hr.ne')]
    have hsa : Real.sin (secondBesselRoot9D * (1 + d)) =
        Real.sin secondBesselRoot9D * Real.cos (secondBesselRoot9D * d) +
        Real.cos secondBesselRoot9D * Real.sin (secondBesselRoot9D * d) := by
      rw [show secondBesselRoot9D * (1 + d) = secondBesselRoot9D + secondBesselRoot9D * d by ring,
        Real.sin_add]
    have hca : Real.cos (secondBesselRoot9D * (1 + d)) =
        Real.cos secondBesselRoot9D * Real.cos (secondBesselRoot9D * d) -
        Real.sin secondBesselRoot9D * Real.sin (secondBesselRoot9D * d) := by
      rw [show secondBesselRoot9D * (1 + d) = secondBesselRoot9D + secondBesselRoot9D * d by ring,
        Real.cos_add]
    rw [hsa, hca, cos_secondBesselRoot9D, sin_secondBesselRoot9D]
    have hp := derivPoly_identities secondBesselRoot9D d
    have hnum :
        (105 - 45 * (secondBesselRoot9D * (1 + d)) ^ 2 + (secondBesselRoot9D * (1 + d)) ^ 4) *
          (-besselCubic secondBesselRoot9D / Real.sqrt (besselRadicand secondBesselRoot9D) *
            Real.cos (secondBesselRoot9D * d) +
           besselQuartic secondBesselRoot9D / Real.sqrt (besselRadicand secondBesselRoot9D) *
            Real.sin (secondBesselRoot9D * d)) -
        (105 * (secondBesselRoot9D * (1 + d)) - 10 * (secondBesselRoot9D * (1 + d)) ^ 3) *
          (besselQuartic secondBesselRoot9D / Real.sqrt (besselRadicand secondBesselRoot9D) *
            Real.cos (secondBesselRoot9D * d) -
           -besselCubic secondBesselRoot9D / Real.sqrt (besselRadicand secondBesselRoot9D) *
            Real.sin (secondBesselRoot9D * d)) =
        10000000 * (derivPolyS secondBesselRoot9D d * Real.sin (secondBesselRoot9D * d) -
          derivPolyC secondBesselRoot9D d * Real.cos (secondBesselRoot9D * d)) /
          Real.sqrt (besselRadicand secondBesselRoot9D) := by
      field_simp [hR2]
      linear_combination
        -Real.cos (secondBesselRoot9D * d) * hp.1 - Real.sin (secondBesselRoot9D * d) * hp.2
    rw [hnum, mul_pow]
    unfold w2Atom
    generalize (1 + d) ^ 9 = p9 at hp9 ⊢
    field_simp [hz1, hz2, hR2, hdz, hp9]
    ring
  rw [ht1, ht2, ← mul_add]
  rfl

private def zEvalCS (Z D : ZInt) : ZInt × ZInt :=
  let Z2 := zMul Z Z
  let Z3 := zMul Z2 Z
  let Z4 := zMul Z2 Z2
  let Z5 := zMul Z3 Z2
  let Z6 := zMul Z4 Z2
  let Z7 := zMul Z5 Z2
  let Z8 := zMul Z4 Z4
  let D2 := zMul D D
  let D3 := zMul D2 D
  let D4 := zMul D2 D2
  let c1 := zAdd (zAdd (zMul (zConst 10 1) Z7) (zMul (zConst 135 1) Z5))
    (zAdd (zMul (zConst 1575 1) Z3) (zMul (zConst 11025 1) Z))
  let c2 := zAdd (zAdd (zMul (zConst 30 1) Z7) (zMul (zConst 270 1) Z5)) (zMul (zConst 1575 1) Z3)
  let c3 := zSub (zAdd (zMul (zConst 30 1) Z7) (zMul (zConst 30 1) Z5)) (zMul (zConst 1050 1) Z3)
  let c4 := zSub (zMul (zConst 10 1) Z7) (zMul (zConst 105 1) Z5)
  let Cval := zDivInt (zAdd (zAdd (zMul D c1) (zMul D2 c2)) (zAdd (zMul D3 c3) (zMul D4 c4))) 10000000
  let s0 := zAdd Z8 (zAdd (zMul (zConst 10 1) Z6) (zAdd (zMul (zConst 135 1) Z4)
    (zAdd (zMul (zConst 1575 1) Z2) (zConst 11025 1))))
  let s1 := zAdd (zMul (zConst 4 1) Z8) (zAdd (zMul (zConst 30 1) Z6)
    (zAdd (zMul (zConst 270 1) Z4) (zMul (zConst 1575 1) Z2)))
  let s2 := zSub (zSub (zMul (zConst 6 1) Z8) (zMul (zConst 15 1) Z6))
    (zAdd (zMul (zConst 495 1) Z4) (zMul (zConst 4725 1) Z2))
  let s3 := zSub (zSub (zMul (zConst 4 1) Z8) (zMul (zConst 80 1) Z6)) (zMul (zConst 630 1) Z4)
  let s4 := zAdd (zSub Z8 (zMul (zConst 45 1) Z6)) (zMul (zConst 105 1) Z4)
  let Sval := zDivInt (zAdd s0 (zAdd (zAdd (zMul D s1) (zMul D2 s2)) (zAdd (zMul D3 s3) (zMul D4 s4)))) 10000000
  (Cval, Sval)

private lemma mem_zEvalCS {z d : ℝ} {Z D : ZInt} (hz : zIn z Z) (hd : zIn d D) :
    zIn (derivPolyC z d) (zEvalCS Z D).1 ∧ zIn (derivPolyS z d) (zEvalCS Z D).2 := by
  have hz2 : zIn (z ^ 2) (zMul Z Z) := by simpa [sq] using mem_zMul hz hz
  have hz3 : zIn (z ^ 3) (zMul (zMul Z Z) Z) := by
    rw [show z ^ 3 = z ^ 2 * z by ring]; exact mem_zMul hz2 hz
  have hz4 : zIn (z ^ 4) (zMul (zMul Z Z) (zMul Z Z)) := by
    rw [show z ^ 4 = z ^ 2 * z ^ 2 by ring]; exact mem_zMul hz2 hz2
  have hz5 : zIn (z ^ 5) (zMul (zMul (zMul Z Z) Z) (zMul Z Z)) := by
    rw [show z ^ 5 = z ^ 3 * z ^ 2 by ring]; exact mem_zMul hz3 hz2
  have hz6 : zIn (z ^ 6) (zMul (zMul (zMul Z Z) (zMul Z Z)) (zMul Z Z)) := by
    rw [show z ^ 6 = z ^ 4 * z ^ 2 by ring]; exact mem_zMul hz4 hz2
  have hz7 : zIn (z ^ 7) (zMul (zMul (zMul (zMul Z Z) Z) (zMul Z Z)) (zMul Z Z)) := by
    rw [show z ^ 7 = z ^ 5 * z ^ 2 by ring]; exact mem_zMul hz5 hz2
  have hz8 : zIn (z ^ 8) (zMul (zMul (zMul Z Z) (zMul Z Z)) (zMul (zMul Z Z) (zMul Z Z))) := by
    rw [show z ^ 8 = z ^ 4 * z ^ 4 by ring]; exact mem_zMul hz4 hz4
  have hd2 : zIn (d ^ 2) (zMul D D) := by simpa [sq] using mem_zMul hd hd
  have hd3 : zIn (d ^ 3) (zMul (zMul D D) D) := by
    rw [show d ^ 3 = d ^ 2 * d by ring]; exact mem_zMul hd2 hd
  have hd4 : zIn (d ^ 4) (zMul (zMul D D) (zMul D D)) := by
    rw [show d ^ 4 = d ^ 2 * d ^ 2 by ring]; exact mem_zMul hd2 hd2
  have hc : ∀ n : ℤ, zIn (n : ℝ) (zConst n 1) := fun n => by
    simpa using mem_zConst n (by decide : (0 : ℤ) < 1)
  have hcongr : ∀ {x y : ℝ} {I : ZInt}, x = y → zIn y I → zIn x I := fun h hy => h ▸ hy
  constructor
  · dsimp only [zEvalCS]
    refine hcongr ?_ (mem_zDivInt
      (mem_zAdd
        (mem_zAdd
          (mem_zMul hd (mem_zAdd (mem_zAdd (mem_zMul (hc 10) hz7) (mem_zMul (hc 135) hz5))
            (mem_zAdd (mem_zMul (hc 1575) hz3) (mem_zMul (hc 11025) hz))))
          (mem_zMul hd2 (mem_zAdd (mem_zAdd (mem_zMul (hc 30) hz7) (mem_zMul (hc 270) hz5))
            (mem_zMul (hc 1575) hz3))))
        (mem_zAdd
          (mem_zMul hd3 (mem_zSub (mem_zAdd (mem_zMul (hc 30) hz7) (mem_zMul (hc 30) hz5))
            (mem_zMul (hc 1050) hz3)))
          (mem_zMul hd4 (mem_zSub (mem_zMul (hc 10) hz7) (mem_zMul (hc 105) hz5)))))
      (by decide : (0 : ℤ) < 10000000))
    unfold derivPolyC; push_cast; ring
  · dsimp only [zEvalCS]
    refine hcongr ?_ (mem_zDivInt
      (mem_zAdd
        (mem_zAdd hz8 (mem_zAdd (mem_zMul (hc 10) hz6) (mem_zAdd (mem_zMul (hc 135) hz4)
          (mem_zAdd (mem_zMul (hc 1575) hz2) (hc 11025)))))
        (mem_zAdd
          (mem_zAdd
            (mem_zMul hd (mem_zAdd (mem_zMul (hc 4) hz8) (mem_zAdd (mem_zMul (hc 30) hz6)
              (mem_zAdd (mem_zMul (hc 270) hz4) (mem_zMul (hc 1575) hz2)))))
            (mem_zMul hd2 (mem_zSub (mem_zSub (mem_zMul (hc 6) hz8) (mem_zMul (hc 15) hz6))
              (mem_zAdd (mem_zMul (hc 495) hz4) (mem_zMul (hc 4725) hz2)))))
          (mem_zAdd
            (mem_zMul hd3 (mem_zSub (mem_zSub (mem_zMul (hc 4) hz8) (mem_zMul (hc 80) hz6))
              (mem_zMul (hc 630) hz4)))
            (mem_zMul hd4 (mem_zAdd (mem_zSub hz8 (mem_zMul (hc 45) hz6))
              (mem_zMul (hc 105) hz4))))))
      (by decide : (0 : ℤ) < 10000000))
    unfold derivPolyS; push_cast; ring

private def zDerivScaled (D : ZInt) : ZInt :=
  let U1_9 := zPow (zDivInt zZ1 10) 9
  let U2_9 := zPow (zDivInt zZ2 10) 9
  let cs1 := zEvalCS zZ1 D
  let cs2 := zEvalCS zZ2 D
  let t1 := zMul U2_9 (zSub (zMul cs1.1 (zCos14 (zMul zZ1 D))) (zMul cs1.2 (zSin15 (zMul zZ1 D))))
  let t2 := zMul U1_9 (zSub (zMul cs2.2 (zSin15 (zMul zZ2 D))) (zMul cs2.1 (zCos14 (zMul zZ2 D))))
  zAdd t1 t2

private lemma mem_zDerivScaled {d : ℝ} {D : ZInt} (hd : zIn d D) :
    zIn (derivScaled d) (zDerivScaled D) := by
  unfold derivScaled zDerivScaled
  have hu1 : zIn ((firstBesselRoot9D / 10) ^ 9) (zPow (zDivInt zZ1 10) 9) :=
    mem_zPow (by simpa using mem_zDivInt mem_zZ1 (by decide : (0 : ℤ) < 10)) 9
  have hu2 : zIn ((secondBesselRoot9D / 10) ^ 9) (zPow (zDivInt zZ2 10) 9) :=
    mem_zPow (by simpa using mem_zDivInt mem_zZ2 (by decide : (0 : ℤ) < 10)) 9
  have hcs1 := mem_zEvalCS mem_zZ1 hd
  have hcs2 := mem_zEvalCS mem_zZ2 hd
  exact mem_zAdd
    (mem_zMul hu2 (mem_zSub
      (mem_zMul hcs1.1 (mem_zCos14 (mem_zMul mem_zZ1 hd)))
      (mem_zMul hcs1.2 (mem_zSin15 (mem_zMul mem_zZ1 hd)))))
    (mem_zMul hu1 (mem_zSub
      (mem_zMul hcs2.2 (mem_zSin15 (mem_zMul mem_zZ2 hd)))
      (mem_zMul hcs2.1 (mem_zCos14 (mem_zMul mem_zZ2 hd)))))

private def checkDerivNegGrid : Bool :=
  (List.range 115).all fun i =>
    let k : ℤ := -155 + (i : ℤ)
    let step : ℤ := zScale / 500
    0 < (zDerivScaled (k * step, (k + 1) * step)).1

private theorem checkDerivNegGrid_true : checkDerivNegGrid = true := by decide +kernel

private def checkDerivPosGrid : Bool :=
  (List.range 135).all fun i =>
    let k : ℤ := 40 + (i : ℤ)
    let step : ℤ := zScale / 500
    (zDerivScaled (k * step, (k + 1) * step)).2 < 0

private theorem checkDerivPosGrid_true : checkDerivPosGrid = true := by decide +kernel

theorem dualSmoothKernel_antitoneOn_mid :
    AntitoneOn dualSmoothKernel (Set.Icc ((69 : ℝ) / 100) ((92 : ℝ) / 100)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos
    (f' := fun r : ℝ => -(r / 9) *
      (w1Atom * firstBesselRoot9D ^ 2 * omega11 (firstBesselRoot9D * r) +
        w2Atom * secondBesselRoot9D ^ 2 * omega11 (secondBesselRoot9D * r)))
    (convex_Icc _ _) continuous_dualSmoothKernel.continuousOn ?_ ?_
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((69 : ℝ) / 100) ((92 : ℝ) / 100) := by simpa [interior_Icc] using hr
    have hr_pos : 0 < r := by linarith [hr_mem.1]
    exact (hasDerivAt_dualSmoothKernel hr_pos.ne').hasDerivWithinAt
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((69 : ℝ) / 100) ((92 : ℝ) / 100) := by simpa [interior_Icc] using hr
    let d : ℝ := r - 1
    have hr_eq : r = 1 + d := by dsimp [d]; ring
    have hr_pos : 0 < 1 + d := by linarith [hr_mem.1]
    have hd_lo : -(31 : ℝ) / 100 < d := by dsimp [d]; linarith [hr_mem.1]
    have hd_hi : d < -(8 : ℝ) / 100 := by dsimp [d]; linarith [hr_mem.2]
    let i : ℕ := Nat.floor ((d + 31 / 100) * 500)
    have hi_nn : 0 ≤ (d + 31 / 100) * 500 := by linarith
    have hi_lt : i < 115 := by
      have h1 : (i : ℝ) ≤ (d + 31 / 100) * 500 := Nat.floor_le hi_nn
      have h2 : (i : ℝ) < 115 := by linarith
      exact_mod_cast h2
    have hD_in : zIn d ((-155 + (i : ℤ)) * (zScale / 500), (-155 + (i : ℤ) + 1) * (zScale / 500)) := by
      have hstep : ((zScale / 500 : ℤ) : ℝ) = (zScale : ℝ) / 500 := by
        dsimp [zScale]; norm_num
      have hfl := Nat.floor_le hi_nn
      have hlt := Nat.lt_floor_add_one ((d + 31 / 100) * 500)
      have hS := zScale_real_pos
      refine ⟨?_, ?_⟩
      · push_cast; rw [hstep]; nlinarith
      · push_cast; rw [hstep]; nlinarith
    have hchk := checkDerivNegGrid_true
    unfold checkDerivNegGrid at hchk
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    have hcell := hchk i hi_lt
    have hmem := mem_zDerivScaled hD_in
    have hpos_ds : 0 < derivScaled d := by
      have h0 : (0 : ℝ) < ((zDerivScaled ((-155 + (i : ℤ)) * (zScale / 500),
          (-155 + (i : ℤ) + 1) * (zScale / 500))).1 : ℝ) := by exact_mod_cast hcell
      have hS := zScale_real_pos
      exact pos_of_mul_pos_left (lt_of_lt_of_le h0 hmem.1) hS.le
    rw [hr_eq, dualSmoothKernel_deriv_factor hr_pos]
    have hB := besselDualOpt_pos
    have hdz := secondBesselRoot9D_sq_sub_first_pos
    have hz1 := firstBesselRoot9D_pos
    have hz2 := secondBesselRoot9D_pos
    have hcomb_pos : 0 < (9 * besselDualOpt * 10 ^ 16 /
        ((secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) * (1 + d) ^ 9 *
          firstBesselRoot9D ^ 7 * secondBesselRoot9D ^ 7)) * derivScaled d := by positivity
    nlinarith only [hr_pos, hcomb_pos]

theorem dualSmoothKernel_monotoneOn_post :
    MonotoneOn dualSmoothKernel (Set.Icc ((108 : ℝ) / 100) ((135 : ℝ) / 100)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg
    (f' := fun r : ℝ => -(r / 9) *
      (w1Atom * firstBesselRoot9D ^ 2 * omega11 (firstBesselRoot9D * r) +
        w2Atom * secondBesselRoot9D ^ 2 * omega11 (secondBesselRoot9D * r)))
    (convex_Icc _ _) continuous_dualSmoothKernel.continuousOn ?_ ?_
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((108 : ℝ) / 100) ((135 : ℝ) / 100) := by simpa [interior_Icc] using hr
    have hr_pos : 0 < r := by linarith [hr_mem.1]
    exact (hasDerivAt_dualSmoothKernel hr_pos.ne').hasDerivWithinAt
  · intro r hr
    have hr_mem : r ∈ Set.Ioo ((108 : ℝ) / 100) ((135 : ℝ) / 100) := by simpa [interior_Icc] using hr
    let d : ℝ := r - 1
    have hr_eq : r = 1 + d := by dsimp [d]; ring
    have hr_pos : 0 < 1 + d := by linarith [hr_mem.1]
    have hd_lo : (8 : ℝ) / 100 < d := by dsimp [d]; linarith [hr_mem.1]
    have hd_hi : d < (35 : ℝ) / 100 := by dsimp [d]; linarith [hr_mem.2]
    let i : ℕ := Nat.floor ((d - 8 / 100) * 500)
    have hi_nn : 0 ≤ (d - 8 / 100) * 500 := by linarith
    have hi_lt : i < 135 := by
      have h1 : (i : ℝ) ≤ (d - 8 / 100) * 500 := Nat.floor_le hi_nn
      have h2 : (i : ℝ) < 135 := by linarith
      exact_mod_cast h2
    have hD_in : zIn d ((40 + (i : ℤ)) * (zScale / 500), (40 + (i : ℤ) + 1) * (zScale / 500)) := by
      have hfl : (i : ℝ) ≤ (d - 8 / 100) * 500 := Nat.floor_le hi_nn
      have hlt : (d - 8 / 100) * 500 < (i : ℝ) + 1 := Nat.lt_floor_add_one ((d - 8 / 100) * 500)
      dsimp only [zIn, zScale]
      push_cast
      exact ⟨by linarith only [hfl], by linarith only [hlt]⟩
    have hchk := checkDerivPosGrid_true
    unfold checkDerivPosGrid at hchk
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    have hcell := hchk i hi_lt
    have hmem := mem_zDerivScaled hD_in
    have hneg_ds : derivScaled d < 0 := by
      have h0 : ((zDerivScaled ((40 + (i : ℤ)) * (zScale / 500),
          (40 + (i : ℤ) + 1) * (zScale / 500))).2 : ℝ) < 0 := by exact_mod_cast hcell
      have hS := zScale_real_pos
      have hmul : derivScaled d * (zScale : ℝ) < 0 := lt_of_le_of_lt hmem.2 h0
      exact neg_of_mul_neg_left hmul hS.le
    rw [hr_eq, dualSmoothKernel_deriv_factor hr_pos]
    have hB := besselDualOpt_pos
    have hdz := secondBesselRoot9D_sq_sub_first_pos
    have hz1 := firstBesselRoot9D_pos
    have hz2 := secondBesselRoot9D_pos
    have hpref_pos : 0 < 9 * besselDualOpt * 10 ^ 16 /
        ((secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) * (1 + d) ^ 9 *
          firstBesselRoot9D ^ 7 * secondBesselRoot9D ^ 7) := by positivity
    have hcomb_neg : (9 * besselDualOpt * 10 ^ 16 /
        ((secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2) * (1 + d) ^ 9 *
          firstBesselRoot9D ^ 7 * secondBesselRoot9D ^ 7)) * derivScaled d < 0 :=
      mul_neg_of_pos_of_neg hpref_pos hneg_ds
    nlinarith only [hr_pos, hcomb_neg]

theorem dualSmoothKernel_antitoneOn_zero_to_92 :
    AntitoneOn dualSmoothKernel (Set.Icc 0 ((92 : ℝ) / 100)) := by
  intro a ha b hb hab
  rcases le_or_gt b ((69 : ℝ) / 100) with hb69 | hb69
  · exact dualSmoothKernel_antitoneOn_early ⟨ha.1, hab.trans hb69⟩ ⟨hb.1, hb69⟩ hab
  · rcases le_or_gt ((69 : ℝ) / 100) a with ha69 | ha69
    · exact dualSmoothKernel_antitoneOn_mid ⟨ha69, ha.2⟩ ⟨hb69.le, hb.2⟩ hab
    · exact (dualSmoothKernel_antitoneOn_mid ⟨le_rfl, by norm_num⟩ ⟨hb69.le, hb.2⟩ hb69.le).trans
        (dualSmoothKernel_antitoneOn_early ⟨ha.1, ha69.le⟩ ⟨by norm_num, le_rfl⟩ ha69.le)

/-- **Global Non-Negativity of the Smooth 4-Atom Kernel `G₉*(r)`**. -/
theorem dualSmoothKernel_nonneg (r : ℝ) : 0 ≤ dualSmoothKernel r := by
  wlog hr : 0 ≤ r generalizing r
  · rw [← dualSmoothKernel_neg]
    exact this (-r) (by linarith)
  have h92 : 0 ≤ dualSmoothKernel ((92 : ℝ) / 100) := by
    have := dualSmoothKernel_near_one_small (d := -(8 : ℝ) / 100) (by norm_num)
    convert this using 2; norm_num
  have h108 : 0 ≤ dualSmoothKernel ((108 : ℝ) / 100) := by
    have := dualSmoothKernel_near_one_small (d := (8 : ℝ) / 100) (by norm_num)
    convert this using 2; norm_num
  rcases le_or_gt r ((92 : ℝ) / 100) with h1 | h1
  · exact h92.trans (dualSmoothKernel_antitoneOn_zero_to_92 ⟨hr, h1⟩ ⟨by norm_num, le_rfl⟩ h1)
  · rcases le_or_gt r ((108 : ℝ) / 100) with h2 | h2
    · have := dualSmoothKernel_near_one_small (d := r - 1) (abs_le.mpr ⟨by linarith, by linarith⟩)
      convert this using 2; ring
    · rcases le_or_gt r ((135 : ℝ) / 100) with h3 | h3
      · exact h108.trans (dualSmoothKernel_monotoneOn_post ⟨le_rfl, by norm_num⟩ ⟨h2.le, h3⟩ h2.le)
      · exact dualSmoothKernel_nonneg_tail h3.le

/-- **Global Non-Negativity of the 4-Atom Primal Correlation Kernel `F₉*(r)`**. -/
theorem dualNormCorr_nonneg (r : ℝ) : 0 ≤ dualNormCorr r := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [dualNormCorr_eq_dualSmoothKernel hr]
    exact dualSmoothKernel_nonneg r

/-! ## Section 4: Hypermetric Triangle Bound and All-Arity Pure Integer Hypermetrics -/

private lemma zDualSmooth_point_lt {n d num den : ℤ} (hd : 0 < d) (hden : 0 < den)
    (h : (zDualSmooth (zConst n d)).2 * den < num * zScale) :
    dualSmoothKernel ((n : ℝ) / (d : ℝ)) < (num : ℝ) / (den : ℝ) := by
  have hm := mem_zDualSmooth (mem_zConst n hd)
  have h_r : ((zDualSmooth (zConst n d)).2 : ℝ) * (den : ℝ) < (num : ℝ) * (zScale : ℝ) := by
    exact_mod_cast h
  have hden_r : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hS := zScale_real_pos
  rw [lt_div_iff₀ hden_r]
  have h1 : dualSmoothKernel ((n : ℝ) / (d : ℝ)) * (zScale : ℝ) * (den : ℝ) ≤
      ((zDualSmooth (zConst n d)).2 : ℝ) * (den : ℝ) :=
    mul_le_mul_of_nonneg_right hm.2 hden_r.le
  nlinarith

theorem dualSmoothKernel_lt_wInf {r : ℝ} (hr : (42 : ℝ) / 100 ≤ r) :
    dualSmoothKernel r < wInfAtom := by
  have hwInf := wInfAtom_bounds.1
  rcases le_or_gt r ((69 : ℝ) / 100) with h69 | h69
  · have hmono := dualSmoothKernel_antitoneOn_early ⟨by norm_num, by norm_num⟩ ⟨by linarith, h69⟩ hr
    have h42 : dualSmoothKernel ((42 : ℝ) / 100) < (2447 : ℝ) / 10000 := by
      simpa using zDualSmooth_point_lt (n := 42) (d := 100) (num := 2447) (den := 10000)
        (by decide) (by decide) (by decide +kernel)
    linarith
  · unfold dualSmoothKernel
    have hz1_lo := firstBesselRoot9D_gt
    have hz2_lo := secondBesselRoot9D_gt
    have hx1 : (564 : ℝ) / 100 < firstBesselRoot9D * r := by nlinarith only [hz1_lo, h69]
    have hx2 : (807 : ℝ) / 100 < secondBesselRoot9D * r := by nlinarith only [hz2_lo, h69]
    have ht1 : omega9 (firstBesselRoot9D * r) ≤
        105 * (1 / ((564 / 100 : ℝ) ^ 4) + 3 / ((564 / 100 : ℝ) ^ 6) +
          15 / ((564 / 100 : ℝ) ^ 7)) := by
      let x := firstBesselRoot9D * r
      have h0 : 0 < x := by linarith
      have ht := abs_omega9_le_cs_tail h0
      have h4 : 1 / x ^ 4 ≤ 1 / ((564 / 100 : ℝ) ^ 4) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hx1.le 4)
      have h6 : 3 / x ^ 6 ≤ 3 / ((564 / 100 : ℝ) ^ 6) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx1.le 6)
      have h7 : 15 / x ^ 7 ≤ 15 / ((564 / 100 : ℝ) ^ 7) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx1.le 7)
      linarith [le_abs_self (omega9 x)]
    have ht2 : omega9 (secondBesselRoot9D * r) ≤
        105 * (1 / ((807 / 100 : ℝ) ^ 4) + 3 / ((807 / 100 : ℝ) ^ 6) +
          15 / ((807 / 100 : ℝ) ^ 7)) := by
      let x := secondBesselRoot9D * r
      have h0 : 0 < x := by linarith
      have ht := abs_omega9_le_cs_tail h0
      have h4 : 1 / x ^ 4 ≤ 1 / ((807 / 100 : ℝ) ^ 4) :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hx2.le 4)
      have h6 : 3 / x ^ 6 ≤ 3 / ((807 / 100 : ℝ) ^ 6) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx2.le 6)
      have h7 : 15 / x ^ 7 ≤ 15 / ((807 / 100 : ℝ) ^ 7) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx2.le 7)
      linarith [le_abs_self (omega9 x)]
    have hw0 := besselDualOpt_lt; change w0Atom < (14009341 : ℝ) / 5000000000 at hw0
    have hw1 := w1Atom_bounds.2; have hw1_nn := w1Atom_pos.le
    have hw2 := w2Atom_bounds.2; have hw2_nn := w2Atom_pos.le
    have h1 : w1Atom * omega9 (firstBesselRoot9D * r) ≤
        (2548 / 10000 : ℝ) * (105 * (1 / ((564 / 100 : ℝ) ^ 4) + 3 / ((564 / 100 : ℝ) ^ 6) +
          15 / ((564 / 100 : ℝ) ^ 7))) := by
      have h := mul_le_mul_of_nonneg_left ht1 hw1_nn
      have h' : w1Atom * (105 * (1 / ((564 / 100 : ℝ) ^ 4) + 3 / ((564 / 100 : ℝ) ^ 6) +
          15 / ((564 / 100 : ℝ) ^ 7))) ≤
          (2548 / 10000 : ℝ) * (105 * (1 / ((564 / 100 : ℝ) ^ 4) + 3 / ((564 / 100 : ℝ) ^ 6) +
          15 / ((564 / 100 : ℝ) ^ 7))) :=
        mul_le_mul_of_nonneg_right hw1.le (by positivity)
      linarith
    have h2 : w2Atom * omega9 (secondBesselRoot9D * r) ≤
        (4978 / 10000 : ℝ) * (105 * (1 / ((807 / 100 : ℝ) ^ 4) + 3 / ((807 / 100 : ℝ) ^ 6) +
          15 / ((807 / 100 : ℝ) ^ 7))) := by
      have h := mul_le_mul_of_nonneg_left ht2 hw2_nn
      have h' : w2Atom * (105 * (1 / ((807 / 100 : ℝ) ^ 4) + 3 / ((807 / 100 : ℝ) ^ 6) +
          15 / ((807 / 100 : ℝ) ^ 7))) ≤
          (4978 / 10000 : ℝ) * (105 * (1 / ((807 / 100 : ℝ) ^ 4) + 3 / ((807 / 100 : ℝ) ^ 6) +
          15 / ((807 / 100 : ℝ) ^ 7))) :=
        mul_le_mul_of_nonneg_right hw2.le (by positivity)
      linarith
    linarith

private def zTriNode (k : ℕ) : ZInt :=
  let v : ℤ := 2 * (k : ℤ) * (zScale / 100)
  zDualSmooth (v, v)

private def checkTriGridFast : Bool :=
  let tbl : Array ZInt := (List.range 36).toArray.map zTriNode
  (List.range 21).all fun i =>
    (List.range 14).all fun j =>
      (tbl.getD i (0, 0)).2 + (tbl.getD j (0, 0)).2 - (tbl.getD (i + j + 2) (0, 0)).1 < zScale

private theorem checkTriGridFast_true : checkTriGridFast = true := by decide +kernel

theorem dualSmoothKernel_tri_lt_one {a c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hd0 : |a - c| ≤ d) (hd1 : d ≤ a + c) :
    dualSmoothKernel a + dualSmoothKernel c - dualSmoothKernel d < 1 := by
  have hd_nn : 0 ≤ d := le_trans (abs_nonneg _) hd0
  have hG_le : ∀ r : ℝ, 0 ≤ r → dualSmoothKernel r ≤ 1 - wInfAtom := by
    intro r hr0
    rcases le_or_gt r ((69 : ℝ) / 100) with h69 | h69
    · have := dualSmoothKernel_antitoneOn_early ⟨le_rfl, by norm_num⟩ ⟨hr0, h69⟩ hr0
      linarith [dualSmoothKernel_zero]
    · have := dualSmoothKernel_lt_wInf (by linarith : (42 : ℝ) / 100 ≤ r)
      have hw := wInfAtom_bounds.2
      linarith
  rcases le_or_gt ((42 : ℝ) / 100) a with ha42 | ha42
  · have ha_lt := dualSmoothKernel_lt_wInf ha42
    have hc_le := hG_le c hc
    have hd_ge := dualSmoothKernel_nonneg d
    linarith
  · rcases le_or_gt ((42 : ℝ) / 100) c with hc42 | hc42
    · have hc_lt := dualSmoothKernel_lt_wInf hc42
      have ha_le := hG_le a ha
      have hd_ge := dualSmoothKernel_nonneg d
      linarith
    · wlog hca : c ≤ a generalizing a c
      · have h := this hc ha (by rw [abs_sub_comm]; exact hd0) (by linarith) hc42 ha42 (le_of_not_ge hca)
        linarith
      rcases le_or_gt ((27 : ℝ) / 100) c with hc27 | hc27
      · have ha27 : (27 : ℝ) / 100 ≤ a := le_trans hc27 hca
        have ha_le := dualSmoothKernel_antitoneOn_early ⟨by norm_num, by norm_num⟩ ⟨by linarith, ha42.le.trans (by norm_num)⟩ ha27
        have hc_le := dualSmoothKernel_antitoneOn_early ⟨by norm_num, by norm_num⟩ ⟨by linarith, hc42.le.trans (by norm_num)⟩ hc27
        have h27_r : dualSmoothKernel ((27 : ℝ) / 100) < (48 : ℝ) / 100 := by
          simpa using zDualSmooth_point_lt (n := 27) (d := 100) (num := 48) (den := 100)
            (by decide) (by decide) (by decide +kernel)
        have hd_ge := dualSmoothKernel_nonneg d
        linarith
      · have hac69 : a + c ≤ (69 : ℝ) / 100 := by linarith
        have hd_le : dualSmoothKernel (a + c) ≤ dualSmoothKernel d :=
          dualSmoothKernel_antitoneOn_early ⟨hd_nn, le_trans hd1 hac69⟩ ⟨by linarith, hac69⟩ hd1
        have hidx_a : ∃ i : ℕ, i < 21 ∧ (2 * (i : ℝ)) / 100 ≤ a ∧ a ≤ (2 * (i : ℝ) + 2) / 100 := by
          let k : ℕ := Nat.floor (a * 50)
          have hk_nn : 0 ≤ a * 50 := by linarith
          have hk_lt : k < 21 := by
            have h1 : (k : ℝ) ≤ a * 50 := Nat.floor_le hk_nn
            have h2 : (k : ℝ) < 21 := by linarith
            exact_mod_cast h2
          refine ⟨k, hk_lt, ?_, ?_⟩
          · have := Nat.floor_le hk_nn; linarith
          · have := Nat.lt_floor_add_one (a * 50); linarith
        have hidx_c : ∃ j : ℕ, j < 14 ∧ (2 * (j : ℝ)) / 100 ≤ c ∧ c ≤ (2 * (j : ℝ) + 2) / 100 := by
          let k : ℕ := Nat.floor (c * 50)
          have hk_nn : 0 ≤ c * 50 := by linarith
          have hk_lt : k < 14 := by
            have h1 : (k : ℝ) ≤ c * 50 := Nat.floor_le hk_nn
            have h2 : (k : ℝ) < 14 := by linarith
            exact_mod_cast h2
          refine ⟨k, hk_lt, ?_, ?_⟩
          · have := Nat.floor_le hk_nn; linarith
          · have := Nat.lt_floor_add_one (c * 50); linarith
        rcases hidx_a with ⟨i, hi, ha0, ha1⟩
        rcases hidx_c with ⟨j, hj, hc0, hc1⟩
        have ha_mono : dualSmoothKernel a ≤ dualSmoothKernel ((2 * (i : ℝ)) / 100) :=
          dualSmoothKernel_antitoneOn_early
            ⟨by positivity, ha0.trans (ha42.le.trans (by norm_num))⟩
            ⟨ha, ha42.le.trans (by norm_num)⟩ ha0
        have hc_mono : dualSmoothKernel c ≤ dualSmoothKernel ((2 * (j : ℝ)) / 100) :=
          dualSmoothKernel_antitoneOn_early
            ⟨by positivity, hc0.trans (hc42.le.trans (by norm_num))⟩
            ⟨hc, hc42.le.trans (by norm_num)⟩ hc0
        by_cases hac_hi69 : (2 * (i : ℝ) + 2 + 2 * (j : ℝ) + 2) / 100 ≤ 69 / 100
        · have hs_mono : dualSmoothKernel ((2 * (i : ℝ) + 2 + 2 * (j : ℝ) + 2) / 100) ≤
              dualSmoothKernel (a + c) :=
            dualSmoothKernel_antitoneOn_early ⟨by linarith, hac69⟩
              ⟨by positivity, hac_hi69⟩ (by linarith)
          have hchk := checkTriGridFast_true
          unfold checkTriGridFast at hchk
          simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
          have hcell_raw := hchk i hi j hj
          have hget : ∀ k < 36, ((List.range 36).toArray.map zTriNode).getD k (0, 0) = zTriNode k := by
            intro k hk
            simp [Array.getD, hk]
          rw [hget i (by omega), hget j (by omega), hget (i + j + 2) (by omega)] at hcell_raw
          have hcell : (zDualSmooth (2 * (i : ℤ) * (zScale / 100), 2 * (i : ℤ) * (zScale / 100))).2 +
              (zDualSmooth (2 * (j : ℤ) * (zScale / 100), 2 * (j : ℤ) * (zScale / 100))).2 -
              (zDualSmooth ((2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100),
                (2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100))).1 < zScale := by
            dsimp only [zTriNode] at hcell_raw
            have h12 : (2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) = 2 * ((i + j + 2 : ℕ) : ℤ) := by
              push_cast; ring
            rw [h12]
            exact hcell_raw
          have hstep : ((zScale / 100 : ℤ) : ℝ) = (zScale : ℝ) / 100 := by
            dsimp [zScale]; norm_num
          have hma := mem_zDualSmooth (r := (2 * (i : ℝ)) / 100)
            (R := (2 * (i : ℤ) * (zScale / 100), 2 * (i : ℤ) * (zScale / 100)))
            ⟨by push_cast; rw [hstep]; linarith, by push_cast; rw [hstep]; linarith⟩
          have hmc := mem_zDualSmooth (r := (2 * (j : ℝ)) / 100)
            (R := (2 * (j : ℤ) * (zScale / 100), 2 * (j : ℤ) * (zScale / 100)))
            ⟨by push_cast; rw [hstep]; linarith, by push_cast; rw [hstep]; linarith⟩
          have hms := mem_zDualSmooth (r := (2 * (i : ℝ) + 2 + 2 * (j : ℝ) + 2) / 100)
            (R := ((2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100),
                   (2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100)))
            ⟨by push_cast; rw [hstep]; linarith, by push_cast; rw [hstep]; linarith⟩
          have hcell_r :
              ((zDualSmooth (2 * (i : ℤ) * (zScale / 100), 2 * (i : ℤ) * (zScale / 100))).2 : ℝ) +
              ((zDualSmooth (2 * (j : ℤ) * (zScale / 100), 2 * (j : ℤ) * (zScale / 100))).2 : ℝ) -
              ((zDualSmooth ((2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100),
                (2 * (i : ℤ) + 2 + 2 * (j : ℤ) + 2) * (zScale / 100))).1 : ℝ) < (zScale : ℝ) := by
            exact_mod_cast hcell
          have hS := zScale_real_pos
          have hmul_lt : (dualSmoothKernel a + dualSmoothKernel c - dualSmoothKernel d) * (zScale : ℝ) <
              1 * (zScale : ℝ) := by
            have h1 := mul_le_mul_of_nonneg_right ha_mono hS.le
            have h2 := mul_le_mul_of_nonneg_right hc_mono hS.le
            have h3 := mul_le_mul_of_nonneg_right (hs_mono.trans hd_le) hS.le
            linarith only [hma.2, hmc.2, hms.1, hcell_r, h1, h2, h3]
          exact lt_of_mul_lt_mul_right hmul_lt hS.le
        · have h69 : (69 : ℝ) / 100 < (2 * (i : ℝ) + 2 + 2 * (j : ℝ) + 2) / 100 :=
            lt_of_not_ge hac_hi69
          have hij33 : 33 ≤ i + j := by
            by_contra h
            have hle : (i : ℝ) + (j : ℝ) ≤ 32 := by exact_mod_cast (by omega : i + j ≤ 32)
            linarith only [h69, hle]
          have hi20 : (20 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (by omega : 20 ≤ i)
          have hj13 : (13 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : 13 ≤ j)
          have ha33 : (33 : ℝ) / 100 ≤ a := by linarith only [ha0, hi20]
          have hc19 : (19 : ℝ) / 100 ≤ c := by linarith only [hc0, hj13]
          have ha_le33 := dualSmoothKernel_antitoneOn_early ⟨by norm_num, by norm_num⟩ ⟨ha, ha42.le.trans (by norm_num)⟩ ha33
          have hc_le19 := dualSmoothKernel_antitoneOn_early ⟨by norm_num, by norm_num⟩ ⟨hc, hc42.le.trans (by norm_num)⟩ hc19
          have hr33 : dualSmoothKernel ((33 : ℝ) / 100) < (38 : ℝ) / 100 := by
            simpa using zDualSmooth_point_lt (n := 33) (d := 100) (num := 38) (den := 100)
              (by decide) (by decide) (by decide +kernel)
          have hr19 : dualSmoothKernel ((19 : ℝ) / 100) < (61 : ℝ) / 100 := by
            simpa using zDualSmooth_point_lt (n := 19) (d := 100) (num := 61) (den := 100)
              (by decide) (by decide) (by decide +kernel)
          have hd_ge := dualSmoothKernel_nonneg d
          linarith only [ha_le33, hc_le19, hr33, hr19, hd_ge]

/-- **All-Arity Pure Integer Hypermetric Theorem for `F₉*` (Resolution of Crocker 2026 at `d = 9`)**:
For **every** arity `m : ℕ`, **every** pure integer hypermetric vector `b : Fin m → ℤ` with
`∑ i, b i = 1`, and **every** point configuration `pts : Fin m → Space9`, the 4-atom primal
kernel `dualNormCorr` satisfies
`0 ≤ ∑ i, ∑ j, (if i = j then ((b i : ℝ)^2 - (b i : ℝ))/2 else ((b i : ℝ) * (b j : ℝ))/2) * dualNormCorr (dist (pts i) (pts j))`. -/
theorem allArityHypermetric_dualNormCorr {m : ℕ} (b : Fin m → ℤ) (hb : (∑ i, b i) = 1)
    (pts : Fin m → Space9) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m,
      (if i = j then ((b i : ℝ) ^ 2 - (b i : ℝ)) / 2 else ((b i : ℝ) * (b j : ℝ)) / 2) *
        dualNormCorr (dist (pts i) (pts j)) := by
  -- Express in terms of S = ∑ i, ∑ j, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))
  have hS_eq :
      (∑ i : Fin m, ∑ j : Fin m,
        (if i = j then ((b i : ℝ) ^ 2 - (b i : ℝ)) / 2 else ((b i : ℝ) * (b j : ℝ)) / 2) *
          dualNormCorr (dist (pts i) (pts j))) =
      ((∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) - 1) / 2 := by
    have hsum_b : (∑ i : Fin m, (b i : ℝ)) = 1 := by exact_mod_cast hb
    have h1 : ∀ i : Fin m,
        (if i = i then ((b i : ℝ) ^ 2 - (b i : ℝ)) / 2 else ((b i : ℝ) * (b i : ℝ)) / 2) *
          dualNormCorr (dist (pts i) (pts i)) =
        ((b i : ℝ) * (b i : ℝ) * dualNormCorr (dist (pts i) (pts i)) - (b i : ℝ)) / 2 := by
      intro i; simp [dualNormCorr_zero]; ring
    have hdiff :
        (∑ i : Fin m, ∑ j : Fin m,
          (if i = j then ((b i : ℝ) ^ 2 - (b i : ℝ)) / 2 else ((b i : ℝ) * (b j : ℝ)) / 2) *
            dualNormCorr (dist (pts i) (pts j))) -
        (∑ i : Fin m, ∑ j : Fin m,
          ((b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) / 2) =
        -(∑ i : Fin m, (b i : ℝ)) / 2 := by
      rw [← Finset.sum_sub_distrib]
      have hrow : ∀ i : Fin m,
          (∑ j : Fin m,
            ((if i = j then ((b i : ℝ) ^ 2 - (b i : ℝ)) / 2 else ((b i : ℝ) * (b j : ℝ)) / 2) *
              dualNormCorr (dist (pts i) (pts j)) -
             ((b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) / 2)) =
          -(b i : ℝ) / 2 := by
        intro i
        rw [Finset.sum_eq_single i]
        · simp [dualNormCorr_zero]; ring
        · intro j _ hji; simp [Ne.symm hji]; ring
        · intro hi; exact absurd (Finset.mem_univ i) hi
      simp_rw [← Finset.sum_sub_distrib, hrow]
      rw [← Finset.sum_div, Finset.sum_neg_distrib]
    have hhalf :
        (∑ i : Fin m, ∑ j : Fin m,
          ((b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) / 2) =
        (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) / 2 := by
      simp_rw [← Finset.sum_div]
    linarith
  rw [hS_eq]
  suffices h : 1 ≤ ∑ i : Fin m, ∑ j : Fin m,
      (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j)) by linarith
  -- Decompose dualNormCorr(dist(pts i, pts j)) = dualSmoothKernel(dist) + wInfAtom * 1_{pts i = pts j}
  let U : Finset Space9 := Finset.univ.image pts
  let c : Space9 → ℤ := fun x => ∑ i ∈ Finset.univ.filter (fun i => pts i = x), b i
  have hc_sum : (∑ x ∈ U, c x) = 1 := by
    dsimp only [U, c]
    rw [← hb]
    exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image pts)
      (g := pts) (fun i _ => Finset.mem_image_of_mem pts (Finset.mem_univ i)) b
  have hsmooth_nonneg :
      w0Atom ≤ ∑ i : Fin m, ∑ j : Fin m,
        (b i : ℝ) * (b j : ℝ) * dualSmoothKernel (dist (pts i) (pts j)) := by
    have hdecomp :
        (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualSmoothKernel (dist (pts i) (pts j))) =
        w0Atom * (∑ i : Fin m, (b i : ℝ)) ^ 2 +
        w1Atom * (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * omega9 (firstBesselRoot9D * dist (pts i) (pts j))) +
        w2Atom * (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * omega9 (secondBesselRoot9D * dist (pts i) (pts j))) := by
      simp only [dualSmoothKernel, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · congr 1
        · rw [sq, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hdecomp]
    have hsum_b : (∑ i : Fin m, (b i : ℝ)) = 1 := by exact_mod_cast hb
    have hpsd1 := omega9_matrix_posSemidef firstBesselRoot9D_pos.le pts (fun i => (b i : ℝ))
    have hpsd2 := omega9_matrix_posSemidef secondBesselRoot9D_pos.le pts (fun i => (b i : ℝ))
    have hw1 := w1Atom_pos.le
    have hw2 := w2Atom_pos.le
    rw [hsum_b, one_pow, mul_one]
    nlinarith [mul_nonneg hw1 hpsd1, mul_nonneg hw2 hpsd2]
  have hdiag_eq :
      (∑ i : Fin m, ∑ j : Fin m,
        (b i : ℝ) * (b j : ℝ) * (if dist (pts i) (pts j) = 0 then wInfAtom else 0)) =
      wInfAtom * ∑ x ∈ U, (c x : ℝ) ^ 2 := by
    have h_if : ∀ i j : Fin m, (if dist (pts i) (pts j) = 0 then wInfAtom else 0) =
        if pts i = pts j then wInfAtom else 0 := fun i j => by simp [dist_eq_zero]
    simp_rw [h_if]
    have hfib : ∀ x : Space9, (c x : ℝ) ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
          ∑ j ∈ Finset.univ.filter (fun j => pts j = x), (b i : ℝ) * (b j : ℝ) := by
      intro x
      have hcR : (c x : ℝ) = ∑ i ∈ Finset.univ.filter (fun i => pts i = x), (b i : ℝ) := by
        dsimp [c]; push_cast; rfl
      rw [hcR, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [Finset.mul_sum]
    simp_rw [hfib, Finset.mul_sum]
    -- Reassemble fiberwise sum
    have h_lhs :
        (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * (if pts i = pts j then wInfAtom else 0)) =
        ∑ i : Fin m, ∑ j : Fin m, (if pts i = pts j then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [h_lhs]
    -- Each (i, j) with pts i = pts j belongs to unique fiber x = pts i ∈ U
    symm
    calc ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
          ∑ j ∈ Finset.univ.filter (fun j => pts j = x), wInfAtom * ((b i : ℝ) * (b j : ℝ))
        = ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
            ∑ j : Fin m, (if pts j = x then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter]
      _ = ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
            ∑ j : Fin m, (if pts i = pts j then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
          have hpx : pts i = x := (Finset.mem_filter.mp hi).2
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hpx]
          by_cases hxj : x = pts j
          · simp [hxj]
          · simp [hxj, Ne.symm hxj]
      _ = ∑ i : Fin m, ∑ j : Fin m, (if pts i = pts j then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0) := by
          dsimp only [U]
          exact Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ.image pts)
            (g := pts) (fun i _ => Finset.mem_image_of_mem pts (Finset.mem_univ i))
            (fun i => ∑ j : Fin m, if pts i = pts j then wInfAtom * ((b i : ℝ) * (b j : ℝ)) else 0)
  have hsplit :
      (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) =
      (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualSmoothKernel (dist (pts i) (pts j))) +
      (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * (if dist (pts i) (pts j) = 0 then wInfAtom else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hd : dist (pts i) (pts j) = 0
    · simp only [hd, dualNormCorr_zero, ↓reduceIte]
      rw [dualSmoothKernel_zero]
      ring
    · simp [dualNormCorr_eq_dualSmoothKernel hd, hd]
  have h_rew :
      (∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))) =
      ∑ x ∈ U, ∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y) := by
    have h1 : ∀ y : Space9, (c y : ℝ) = ∑ j ∈ Finset.univ.filter (fun j => pts j = y), (b j : ℝ) := by
      intro y; dsimp [c]; push_cast; rfl
    calc ∑ i : Fin m, ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist (pts i) (pts j))
        = ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
            ∑ j : Fin m, (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist x (pts j)) := by
          rw [← Finset.sum_fiberwise_of_maps_to (fun i _ => Finset.mem_image_of_mem pts (Finset.mem_univ i))]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i hi => ?_
          have hpx : pts i = x := (Finset.mem_filter.mp hi).2
          simp_rw [hpx]
      _ = ∑ x ∈ U, ∑ i ∈ Finset.univ.filter (fun i => pts i = x),
            ∑ y ∈ U, ∑ j ∈ Finset.univ.filter (fun j => pts j = y),
              (b i : ℝ) * (b j : ℝ) * dualNormCorr (dist x y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_fiberwise_of_maps_to (fun j _ => Finset.mem_image_of_mem pts (Finset.mem_univ j))]
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j hj => ?_
          have hpy : pts j = y := (Finset.mem_filter.mp hj).2
          simp_rw [hpy]
      _ = ∑ x ∈ U, ∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [mul_assoc, h1 x, h1 y, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
  -- Now parity of ∑ x ∈ U, (c x)^2
  let S2 : ℤ := ∑ x ∈ U, c x ^ 2
  have hS2_odd : S2 % 2 = 1 := by
    have hmod : (∑ x ∈ U, (c x ^ 2 - c x)) % 2 = 0 := by
      have : ∀ x : Space9, (c x ^ 2 - c x) % 2 = 0 := fun x => by
        have h : c x ^ 2 - c x = c x * (c x - 1) := by ring
        rw [h, Int.mul_emod]
        rcases Int.emod_two_eq_zero_or_one (c x) with h0 | h0 <;> simp [h0, Int.sub_emod]
      rw [Finset.sum_int_mod]
      simp [this]
    have hsub : S2 - 1 = ∑ x ∈ U, (c x ^ 2 - c x) := by
      dsimp [S2]; rw [Finset.sum_sub_distrib, hc_sum]
    omega
  have hS2_pos : 1 ≤ S2 := by
    have hS2_nn : 0 ≤ S2 := Finset.sum_nonneg fun x _ => sq_nonneg (c x)
    omega
  rcases eq_or_lt_of_le hS2_pos with h1 | hgt1
  · -- S2 = 1: unique x0 with c x0 = 1 and all other c x = 0
    have h_exists : ∃ x0 ∈ U, c x0 = 1 ∧ ∀ x ∈ U, x ≠ x0 → c x = 0 := by
      have hsum1 : ∑ x ∈ U, c x ^ 2 = 1 := h1.symm
      have h_ne0 : ∃ x0 ∈ U, c x0 ≠ 0 := by
        by_contra h
        simp only [not_exists, not_and, ne_eq, not_not] at h
        have : ∑ x ∈ U, c x ^ 2 = 0 := Finset.sum_eq_zero fun x hx => by simp [h x hx]
        omega
      rcases h_ne0 with ⟨x0, hx0, hcx0⟩
      have hcx0_sq : c x0 ^ 2 = 1 := by
        have hle : c x0 ^ 2 ≤ ∑ x ∈ U, c x ^ 2 :=
          Finset.single_le_sum (fun x _ => sq_nonneg (c x)) hx0
        have hnz : c x0 ^ 2 ≠ 0 := pow_ne_zero 2 hcx0
        have hnn : 0 ≤ c x0 ^ 2 := sq_nonneg (c x0)
        omega
      have hrest : ∀ x ∈ U, x ≠ x0 → c x = 0 := by
        intro x hx hne
        have hsum_split := Finset.add_sum_erase U (fun y => c y ^ 2) hx0
        rw [hsum1, hcx0_sq] at hsum_split
        have h0 : ∑ y ∈ U.erase x0, c y ^ 2 = 0 := by omega
        have hmem : x ∈ U.erase x0 := Finset.mem_erase.mpr ⟨hne, hx⟩
        have hsq0 : c x ^ 2 = 0 := by
          have := Finset.single_le_sum (fun y _ => sq_nonneg (c y)) hmem
          have := sq_nonneg (c x)
          omega
        exact sq_eq_zero_iff.mp hsq0
      have hcx0_1 : c x0 = 1 := by
        have hsum_c := Finset.add_sum_erase U c hx0
        have h0 : ∑ y ∈ U.erase x0, c y = 0 :=
          Finset.sum_eq_zero fun y hy => hrest y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy)
        rw [hc_sum, h0, add_zero] at hsum_c
        exact hsum_c
      exact ⟨x0, hx0, hcx0_1, hrest⟩
    rcases h_exists with ⟨x0, hx0, hcx0, hrest⟩
    rw [h_rew]
    have houter : (∑ x ∈ U, ∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y)) =
        ∑ y ∈ U, (c x0 : ℝ) * (c y : ℝ) * dualNormCorr (dist x0 y) :=
      Finset.sum_eq_single x0
        (fun x hx hne => Finset.sum_eq_zero fun y _ => by simp [hrest x hx hne])
        (fun hx => absurd hx0 hx)
    rw [houter, Finset.sum_eq_single x0
      (fun y hy hne => by simp [hrest y hy hne])
      (fun hx => absurd hx0 hx)]
    simp [hcx0, dist_self, dualNormCorr_zero]
  · -- S2 >= 3 and S2 is odd, so S2 = 3 or S2 >= 5
    rcases (by omega : S2 = 3 ∨ 5 ≤ S2) with h3 | h5
    · -- S2 = 3: c has values 1, 1, -1 at three distinct points x1, x2, x3
      have hc_bound : ∀ x ∈ U, c x = 0 ∨ c x = 1 ∨ c x = -1 := by
        intro x hx
        have hle : c x ^ 2 ≤ 3 := by
          calc c x ^ 2 ≤ ∑ y ∈ U, c y ^ 2 := Finset.single_le_sum (fun y _ => sq_nonneg (c y)) hx
            _ = 3 := h3
        have hhi : c x ≤ 1 := by
          by_contra h
          have h2 : 2 ≤ c x := by omega
          nlinarith only [hle, h2]
        have hlo : -1 ≤ c x := by
          by_contra h
          have h2 : c x ≤ -2 := by omega
          nlinarith only [hle, h2]
        omega
      let U1 : Finset Space9 := U.filter (fun x => c x = 1)
      let Um1 : Finset Space9 := U.filter (fun x => c x = -1)
      have h_sum_c : (∑ x ∈ U, c x) = (U1.card : ℤ) - (Um1.card : ℤ) := by
        have h1 : (∑ x ∈ U, c x) = (∑ x ∈ U, (if c x = 1 then (1 : ℤ) else 0)) -
            (∑ x ∈ U, (if c x = -1 then (1 : ℤ) else 0)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases hc_bound x hx with h0 | h0 | h0 <;> simp [h0]
        rw [h1]
        simp [U1, Um1, Finset.sum_boole]
      have h_sum_sq : (∑ x ∈ U, c x ^ 2) = (U1.card : ℤ) + (Um1.card : ℤ) := by
        have h1 : (∑ x ∈ U, c x ^ 2) = (∑ x ∈ U, (if c x = 1 then (1 : ℤ) else 0)) +
            (∑ x ∈ U, (if c x = -1 then (1 : ℤ) else 0)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x hx => ?_
          rcases hc_bound x hx with h0 | h0 | h0 <;> simp [h0]
        rw [h1]
        simp [U1, Um1, Finset.sum_boole]
      have hU1_card : U1.card = 2 := by omega
      have hUm1_card : Um1.card = 1 := by omega
      rcases Finset.card_eq_two.mp hU1_card with ⟨x1, x2, hx12, hU1_eq⟩
      rcases Finset.card_eq_one.mp hUm1_card with ⟨x3, hUm1_eq⟩
      have hx1_mem : x1 ∈ U.filter (fun x => c x = 1) := by
        change x1 ∈ U1; rw [hU1_eq]; exact Finset.mem_insert_self x1 {x2}
      have hx2_mem : x2 ∈ U.filter (fun x => c x = 1) := by
        change x2 ∈ U1; rw [hU1_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self x2)
      have hx3_mem : x3 ∈ U.filter (fun x => c x = -1) := by
        change x3 ∈ Um1; rw [hUm1_eq]; exact Finset.mem_singleton_self x3
      have hx1U : x1 ∈ U := (Finset.mem_filter.mp hx1_mem).1
      have hx2U : x2 ∈ U := (Finset.mem_filter.mp hx2_mem).1
      have hx3U : x3 ∈ U := (Finset.mem_filter.mp hx3_mem).1
      have hcx1 : c x1 = 1 := (Finset.mem_filter.mp hx1_mem).2
      have hcx2 : c x2 = 1 := (Finset.mem_filter.mp hx2_mem).2
      have hcx3 : c x3 = -1 := (Finset.mem_filter.mp hx3_mem).2
      have hx13 : x1 ≠ x3 := fun h => by rw [h] at hcx1; omega
      have hx23 : x2 ≠ x3 := fun h => by rw [h] at hcx2; omega
      have hrest : ∀ x ∈ U, x ≠ x1 → x ≠ x2 → x ≠ x3 → c x = 0 := by
        intro x hx hne1 hne2 hne3
        rcases hc_bound x hx with h0 | h0 | h0
        · exact h0
        · have hxU1 : x ∈ U1 := Finset.mem_filter.mpr ⟨hx, h0⟩
          rw [hU1_eq] at hxU1
          rcases Finset.mem_insert.mp hxU1 with rfl | hx2
          · exact absurd rfl hne1
          · exact absurd (Finset.mem_singleton.mp hx2) hne2
        · have hxUm1 : x ∈ Um1 := Finset.mem_filter.mpr ⟨hx, h0⟩
          rw [hUm1_eq] at hxUm1
          exact absurd (Finset.mem_singleton.mp hxUm1) hne3
      have hsub3 : ({x1, x2, x3} : Finset Space9) ⊆ U := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hx1U
        · rcases Finset.mem_insert.mp hx with rfl | hx
          · exact hx2U
          · rw [Finset.mem_singleton.mp hx]; exact hx3U
      have hrow_reduce : ∀ f : Space9 → ℝ, (∀ x ∈ U, x ≠ x1 → x ≠ x2 → x ≠ x3 → f x = 0) →
          ∑ x ∈ U, f x = f x1 + f x2 + f x3 := by
        intro f hf
        rw [← Finset.sum_subset hsub3]
        · rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
          · ring
          · simp [hx23]
          · simp [hx12, hx13]
        · intro x hx hxnot
          apply hf x hx
          · intro h; subst h; exact hxnot (Finset.mem_insert_self _ _)
          · intro h; subst h; exact hxnot (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
          · intro h; subst h; exact hxnot (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      rw [h_rew]
      have houter : (∑ x ∈ U, ∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y)) =
          (∑ y ∈ U, (c x1 : ℝ) * (c y : ℝ) * dualNormCorr (dist x1 y)) +
          (∑ y ∈ U, (c x2 : ℝ) * (c y : ℝ) * dualNormCorr (dist x2 y)) +
          (∑ y ∈ U, (c x3 : ℝ) * (c y : ℝ) * dualNormCorr (dist x3 y)) :=
        hrow_reduce _ fun x hx h1 h2 h3 => Finset.sum_eq_zero fun y _ => by simp [hrest x hx h1 h2 h3]
      have hinner : ∀ x : Space9,
          (∑ y ∈ U, (c x : ℝ) * (c y : ℝ) * dualNormCorr (dist x y)) =
          (c x : ℝ) * (c x1 : ℝ) * dualNormCorr (dist x x1) +
          (c x : ℝ) * (c x2 : ℝ) * dualNormCorr (dist x x2) +
          (c x : ℝ) * (c x3 : ℝ) * dualNormCorr (dist x x3) := fun x =>
        hrow_reduce _ fun y hy h1 h2 h3 => by simp [hrest y hy h1 h2 h3]
      rw [houter, hinner x1, hinner x2, hinner x3]
      simp only [hcx1, hcx2, hcx3, Int.cast_one, Int.cast_neg, dist_self, dualNormCorr_zero]
      have hd12_pos : dist x1 x2 ≠ 0 := dist_ne_zero.mpr hx12
      have hd13_pos : dist x1 x3 ≠ 0 := dist_ne_zero.mpr hx13
      have hd23_pos : dist x2 x3 ≠ 0 := dist_ne_zero.mpr hx23
      rw [dist_comm x2 x1, dist_comm x3 x1, dist_comm x3 x2]
      rw [dualNormCorr_eq_dualSmoothKernel hd12_pos,
          dualNormCorr_eq_dualSmoothKernel hd13_pos,
          dualNormCorr_eq_dualSmoothKernel hd23_pos]
      have htri := dualSmoothKernel_tri_lt_one (a := dist x1 x3) (c := dist x2 x3) (d := dist x1 x2)
        dist_nonneg dist_nonneg
        (abs_le.mpr
          ⟨by have h := dist_triangle x2 x1 x3; rw [dist_comm x2 x1] at h; linarith only [h],
           by have h := dist_triangle x1 x2 x3; linarith only [h]⟩)
        (by have h := dist_triangle x1 x3 x2; rw [dist_comm x3 x2] at h; linarith only [h])
      linarith
    · -- S2 >= 5: w0Atom + 5 * wInfAtom > 1
      rw [hsplit, hdiag_eq]
      have hw0 := besselDualOpt_gt; change (28018681 : ℝ) / 10 ^ 10 < w0Atom at hw0
      have hwInf := wInfAtom_bounds.1
      have hS2_r : (5 : ℝ) ≤ ∑ x ∈ U, (c x : ℝ) ^ 2 := by exact_mod_cast h5
      have hwInf_nn := wInfAtom_pos.le
      nlinarith [hsmooth_nonneg, hS2_r, hwInf, hw0]


/-! ### Planar Embedding and Non-Negativity of All Pure Planar Integer Hypermetric Cuts -/

/-- Canonical isometric embedding `(x, y) ↦ x e₀ + y e₁` of `ℝ × ℝ` into `Space9`. -/
noncomputable def embedPlanar9D (p : ℝ × ℝ) : Space9 :=
  p.1 • e0 + p.2 • e1

theorem dist_embedPlanar9D (p q : ℝ × ℝ) :
    dist (embedPlanar9D p) (embedPlanar9D q) =
      Real.sqrt ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : embedPlanar9D p - embedPlanar9D q = (p.1 - q.1) • e0 + (p.2 - q.2) • e1 := by
    unfold embedPlanar9D
    rw [sub_smul, sub_smul]
    abel
  rw [hsub]
  have he10 : inner ℝ e0 e1 = 0 := by
    rw [real_inner_comm, inner_e1, e0_one]
  have hsq : ‖(p.1 - q.1) • e0 + (p.2 - q.2) • e1‖ ^ 2 = (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, norm_e0, norm_e1,
      real_inner_smul_left, real_inner_smul_right, he10]
    simp only [mul_one, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
    ring
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- **Planar Pure Integer Hypermetric Cut Non-Negativity under `dualNormCorr`**:
Every `PlanarHypermetricCut` `C` of arbitrary arity with `(∑ i, C.b i) = 1` has nonnegative
primal expectation under `dualNormCorr`. -/
theorem planarHypermetricCut_dualNormCorr_nonneg (C : PlanarHypermetricCut)
    (hb : (∑ i : Fin C.arity, C.b i) = 1) :
    0 ≤ ∑ i : Fin C.arity, ∑ j : Fin C.arity,
      C.coeff i j * dualNormCorr (C.pairDist i j) := by
  have h := allArityHypermetric_dualNormCorr C.b hb (fun i => embedPlanar9D (C.pts i))
  refine le_trans h (le_of_eq ?_)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold PlanarHypermetricCut.pairDist
  rw [dist_embedPlanar9D]
  rfl

/-! ## Section 5: Exact Minimax Dual Optimality of `besselDualOpt` -/

theorem w0_add_w1_w2_omega9 :
    w0Atom + w1Atom * omega9 firstBesselRoot9D + w2Atom * omega9 secondBesselRoot9D = 0 := by
  simpa [dualSmoothKernel, mul_one] using dualSmoothKernel_one

theorem w0_add_w1_w2_omega7 :
    w0Atom + w1Atom * omega7 firstBesselRoot9D + w2Atom * omega7 secondBesselRoot9D = 0 := by
  rw [omega7_eq_omega9_sub_omega11 firstBesselRoot9D,
      omega7_eq_omega9_sub_omega11 secondBesselRoot9D,
      omega11_firstBesselRoot9D, omega11_secondBesselRoot9D]
  simp only [mul_zero, sub_zero]
  exact w0_add_w1_w2_omega9

theorem w0_add_w1_w2_omega5 :
    w0Atom + w1Atom * omega5 firstBesselRoot9D + w2Atom * omega5 secondBesselRoot9D = 0 := by
  rw [omega5_eq_omega7_sub_omega9 firstBesselRoot9D,
      omega5_eq_omega7_sub_omega9 secondBesselRoot9D]
  linear_combination w0_add_w1_w2_omega7 - (1 / 35) * w1_sq_omega9_add_w2_sq_omega9

theorem w0_add_w1_w2_sinc :
    w0Atom + w1Atom * Real.sinc firstBesselRoot9D + w2Atom * Real.sinc secondBesselRoot9D = 0 := by
  rw [sinc_eq_omega5_sub_omega7 firstBesselRoot9D,
      sinc_eq_omega5_sub_omega7 secondBesselRoot9D,
      omega7_eq_omega9_sub_omega11 firstBesselRoot9D,
      omega7_eq_omega9_sub_omega11 secondBesselRoot9D,
      omega11_firstBesselRoot9D, omega11_secondBesselRoot9D]
  simp only [mul_zero, sub_zero]
  linear_combination w0_add_w1_w2_omega5 - (1 / 15) * w1_sq_omega9_add_w2_sq_omega9

theorem w0_add_w1_w2_cos :
    w0Atom + w1Atom * Real.cos firstBesselRoot9D + w2Atom * Real.cos secondBesselRoot9D =
      wInfAtom := by
  rw [cos_firstBesselRoot9D, cos_secondBesselRoot9D]
  unfold w0Atom w1Atom w2Atom wInfAtom besselQuartic
  have hR1 : Real.sqrt (besselRadicand firstBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hR2 : Real.sqrt (besselRadicand secondBesselRoot9D) ≠ 0 :=
    (Real.sqrt_pos.mpr (besselRadicand_pos _)).ne'
  have hdz : secondBesselRoot9D ^ 2 - firstBesselRoot9D ^ 2 ≠ 0 :=
    secondBesselRoot9D_sq_sub_first_pos.ne'
  field_simp [hR1, hR2, hdz]
  ring

private lemma abs_omega9_le_inv {x : ℝ} (hx : 0 < x) : |omega9 x| ≤ 1995 / x := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have h1 : |omega9 x| ≤ 1 := abs_omega9_le_one x
    have h2 : (1 : ℝ) ≤ 1995 / x := by rw [le_div_iff₀ hx]; linarith
    exact h1.trans h2
  · have ht := abs_omega9_le_cs_tail hx
    have h4 : 1 / x ^ 4 ≤ 1 / x := by
      refine one_div_le_one_div_of_le hx ?_
      have : 1 ≤ x ^ 3 := one_le_pow₀ hx1.le
      nlinarith
    have h6 : 3 / x ^ 6 ≤ 3 / x := by
      refine div_le_div_of_nonneg_left (by norm_num) hx ?_
      have : 1 ≤ x ^ 5 := one_le_pow₀ hx1.le
      nlinarith
    have h7 : 15 / x ^ 7 ≤ 15 / x := by
      refine div_le_div_of_nonneg_left (by norm_num) hx ?_
      have : 1 ≤ x ^ 6 := one_le_pow₀ hx1.le
      nlinarith
    have heq : 105 * (1 / x + 3 / x + 15 / x) = 1995 / x := by ring
    linarith

private lemma sin_cos_odd_pi (k : ℕ) :
    Real.sin ((2 * (k : ℝ) + 1) * Real.pi) = 0 ∧
      Real.cos ((2 * (k : ℝ) + 1) * Real.pi) = -1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hrew : (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi =
        ((2 * (k : ℝ) + 1) * Real.pi + Real.pi) + Real.pi := by push_cast; ring
    rw [hrew, Real.sin_add_pi, Real.sin_add_pi, ih.1, neg_neg,
        Real.cos_add_pi, Real.cos_add_pi, ih.2, neg_neg]
    exact ⟨rfl, rfl⟩

private lemma sub_cCos_nonneg_of_decaying_tail {L c9 c7 c5 c3 cCos M : ℝ} {R : ℝ → ℝ}
    (hM : 0 ≤ M)
    (hR : ∀ {t : ℝ}, 1 ≤ t → |R t| ≤ M / t)
    (hpos : ∀ t : ℝ, 0 < t →
      0 ≤ L + c9 * omega9 t + c7 * omega7 t + c5 * omega5 t + c3 * Real.sinc t +
        cCos * Real.cos t + R t) :
    0 ≤ L - cCos := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let K : ℝ := 1995 * |c9| + 45 * |c7| + 3 * |c5| + M
  have hK_nn : 0 ≤ K := by positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (K / ε)
  let t : ℝ := (2 * (k : ℝ) + 1) * Real.pi
  have hpi_gt : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have ht1 : 1 ≤ t := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp [t]; nlinarith
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have ht_gt_k : (k : ℝ) < t := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    dsimp [t]; nlinarith
  have hsc : Real.sin t = 0 ∧ Real.cos t = -1 := sin_cos_odd_pi k
  have hsinc : Real.sinc t = 0 := by
    rw [Real.sinc_of_ne_zero ht_pos.ne', hsc.1, zero_div]
  have hom5 : |omega5 t| ≤ 3 / t := by
    rw [omega5_of_ne_zero ht_pos.ne', hsc.1, hsc.2]
    have heq : 3 * (0 - t * (-1)) / t ^ 3 = 3 / t ^ 2 := by
      rw [div_eq_div_iff (pow_ne_zero 3 ht_pos.ne') (pow_ne_zero 2 ht_pos.ne')]
      ring
    rw [heq, abs_of_pos (by positivity)]
    refine div_le_div_of_nonneg_left (by norm_num) ht_pos ?_
    nlinarith only [ht1]
  have hom7 : |omega7 t| ≤ 45 / t := by
    rw [omega7_of_ne_zero ht_pos.ne', hsc.1, hsc.2]
    have heq : 15 * ((3 - t ^ 2) * 0 - 3 * t * (-1)) / t ^ 5 = 45 / t ^ 4 := by
      rw [div_eq_div_iff (pow_ne_zero 5 ht_pos.ne') (pow_ne_zero 4 ht_pos.ne')]
      ring
    rw [heq, abs_of_pos (by positivity)]
    refine div_le_div_of_nonneg_left (by norm_num) ht_pos ?_
    have h3 : 1 ≤ t ^ 3 := one_le_pow₀ ht1
    nlinarith only [ht1, h3]
  have hom9 : |omega9 t| ≤ 1995 / t := abs_omega9_le_inv ht_pos
  have hRt : |R t| ≤ M / t := hR ht1
  have hp := hpos t ht_pos
  rw [hsinc, mul_zero, add_zero] at hp
  have hcos : Real.cos t = -1 := hsc.2
  rw [hcos] at hp
  have hb9 : c9 * omega9 t ≤ |c9| * (1995 / t) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hom9 (abs_nonneg c9)
  have hb7 : c7 * omega7 t ≤ |c7| * (45 / t) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hom7 (abs_nonneg c7)
  have hb5 : c5 * omega5 t ≤ |c5| * (3 / t) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hom5 (abs_nonneg c5)
  have hbR : R t ≤ M / t := (le_abs_self _).trans hRt
  have hKt_le : K / t ≤ ε := by
    rw [div_le_iff₀ ht_pos]
    have h1 : K < (k : ℝ) * ε := (div_lt_iff₀ hε).mp hk
    nlinarith
  have hsum_err : |c9| * (1995 / t) + |c7| * (45 / t) + |c5| * (3 / t) + M / t = K / t := by
    dsimp [K]; ring
  linarith

/-- Primal 4-atom expectation `∑ i, ∑ j, C.coeff i j * F₉*(C.pairDist i j)` of a planar cut `C`. -/
noncomputable def PlanarHypermetricCut.dualExpectation (C : PlanarHypermetricCut) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, C.coeff i j * dualNormCorr (C.pairDist i j)

/-- Zero-distance diagonal weight `∑_{pairDist i j = 0} C.coeff i j` of a planar cut `C`. -/
noncomputable def PlanarHypermetricCut.diagSum (C : PlanarHypermetricCut) : ℝ :=
  ∑ i : Fin C.arity, ∑ j : Fin C.arity, if C.pairDist i j = 0 then C.coeff i j else 0

theorem PlanarHypermetricCut.weighted_response_eq_dualExpectation (C : PlanarHypermetricCut) :
    w0Atom * C.response 0 +
      w1Atom * C.response firstBesselRoot9D +
      w2Atom * C.response secondBesselRoot9D +
      wInfAtom * C.diagSum = C.dualExpectation := by
  unfold PlanarHypermetricCut.response PlanarHypermetricCut.diagSum
    PlanarHypermetricCut.dualExpectation
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hd0 : C.pairDist i j = 0
  · simp only [hd0, zero_mul, omega9_zero, mul_one, ↓reduceIte, dualNormCorr_zero]
    linear_combination C.coeff i j * w0_add_w1_add_w2_add_wInf
  · simp only [mul_zero, omega9_zero, mul_one, hd0, ↓reduceIte,
      dualNormCorr_eq_dualSmoothKernel hd0, dualSmoothKernel,
      mul_comm (C.pairDist i j) firstBesselRoot9D,
      mul_comm (C.pairDist i j) secondBesselRoot9D]
    ring

/-- **Master Planar-Cut 9D Spectral Dual Lower Bound**:
Any 9D dual profile `dualProfile B c9 c7 c5 c3 cCos cuts` whose cuts have nonnegative expectation
under `dualNormCorr` satisfies `besselDualOpt ≤ B`. -/
theorem generalCutDual_ge_besselDualOpt {B c9 c7 c5 c3 cCos : ℝ}
    (cuts : List PlanarHypermetricCut)
    (h_cuts : ∀ C ∈ cuts, 0 ≤ C.dualExpectation)
    (h_zero : 1 ≤ dualProfile B c9 c7 c5 c3 cCos cuts 0)
    (h_pos : ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c9 c7 c5 c3 cCos cuts t) :
    besselDualOpt ≤ B := by
  let M_cut (C : PlanarHypermetricCut) : ℝ :=
    C.weight * ∑ i : Fin C.arity, ∑ j : Fin C.arity,
      if C.pairDist i j = 0 then 0 else |C.coeff i j| * (1995 / C.pairDist i j)
  have hpair_nn : ∀ (C : PlanarHypermetricCut) (i j : Fin C.arity), 0 ≤ C.pairDist i j := by
    intro C i j; unfold PlanarHypermetricCut.pairDist; exact Real.sqrt_nonneg _
  have hC_decay : ∀ (C : PlanarHypermetricCut) {t : ℝ}, 1 ≤ t →
      |C.weight * (C.response t - C.diagSum)| ≤ M_cut C / t := by
    intro C t ht1
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
    have hdiff : C.response t - C.diagSum =
        ∑ i : Fin C.arity, ∑ j : Fin C.arity,
          if C.pairDist i j = 0 then 0 else C.coeff i j * omega9 (C.pairDist i j * t) := by
      unfold PlanarHypermetricCut.response PlanarHypermetricCut.diagSum
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h0 : C.pairDist i j = 0 <;> simp [h0]
    rw [hdiff, abs_mul, abs_of_nonneg C.weight_nonneg]
    dsimp [M_cut]
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ C.weight_nonneg
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [Finset.sum_div]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    by_cases h0 : C.pairDist i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte, abs_mul]
      have hd_pos : 0 < C.pairDist i j := lt_of_le_of_ne (hpair_nn C i j) (Ne.symm h0)
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      have heq : 1995 / C.pairDist i j / t = 1995 / (C.pairDist i j * t) := by rw [div_div]
      rw [heq]
      exact abs_omega9_le_inv (mul_pos hd_pos ht_pos)
  have hM_nn : ∀ C : PlanarHypermetricCut, 0 ≤ M_cut C := by
    intro C; dsimp [M_cut]
    refine mul_nonneg C.weight_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    by_cases h0 : C.pairDist i j = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hd_pos : 0 < C.pairDist i j := lt_of_le_of_ne (hpair_nn C i j) (Ne.symm h0)
      positivity
  have hlist_decay : ∀ (cs : List PlanarHypermetricCut) {t : ℝ}, 1 ≤ t →
      |(cs.map fun C => C.weight * (C.response t - C.diagSum)).sum| ≤ (cs.map M_cut).sum / t := by
    intro cs t ht1
    induction cs with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons, add_div]
      exact (abs_add_le _ _).trans (add_le_add (hC_decay C ht1) ih)
  have hlist_M_nn : ∀ cs : List PlanarHypermetricCut, 0 ≤ (cs.map M_cut).sum := by
    intro cs
    induction cs with
    | nil => simp
    | cons C rest ih => simp only [List.map_cons, List.sum_cons]; exact add_nonneg (hM_nn C) ih
  let D_tot : ℝ := (cuts.map fun C => C.weight * C.diagSum).sum
  let R (t : ℝ) : ℝ := -((cuts.map fun C => C.weight * (C.response t - C.diagSum)).sum)
  have hinf : 0 ≤ (B - D_tot) - cCos := by
    refine sub_cCos_nonneg_of_decaying_tail (L := B - D_tot) (c9 := c9) (c7 := c7) (c5 := c5)
      (c3 := c3) (cCos := cCos) (R := R) (M := (cuts.map M_cut).sum) (hlist_M_nn cuts)
      (fun ht1 => by dsimp [R]; rw [abs_neg]; exact hlist_decay cuts ht1) (fun t ht => ?_)
    have hp := h_pos t ht
    unfold dualProfile at hp
    have hsplit : (cuts.map fun C => C.weight * C.response t).sum =
        D_tot + (cuts.map fun C => C.weight * (C.response t - C.diagSum)).sum := by
      dsimp [D_tot]
      clear hp h_zero h_pos h_cuts R
      induction cuts with
      | nil => simp
      | cons C rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
    dsimp [R]; linarith
  have hz1 := h_pos firstBesselRoot9D firstBesselRoot9D_pos
  have hz2 := h_pos secondBesselRoot9D secondBesselRoot9D_pos
  unfold dualProfile at h_zero hz1 hz2
  simp only [omega9_zero, omega7_zero, omega5_zero, Real.sinc_zero, Real.cos_zero, mul_one] at h_zero
  have hcuts_exp :
      w0Atom * (cuts.map fun C => C.weight * C.response 0).sum +
        w1Atom * (cuts.map fun C => C.weight * C.response firstBesselRoot9D).sum +
        w2Atom * (cuts.map fun C => C.weight * C.response secondBesselRoot9D).sum +
        wInfAtom * D_tot =
      (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    dsimp [D_tot]
    clear hinf hz1 hz2 h_zero h_pos h_cuts R
    induction cuts with
    | nil => simp
    | cons C rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hC := C.weighted_response_eq_dualExpectation
      linear_combination C.weight * hC + ih
  have hcuts_nn : 0 ≤ (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    have haux : ∀ cs : List PlanarHypermetricCut,
        (∀ C ∈ cs, 0 ≤ C.dualExpectation) →
        0 ≤ (cs.map fun C => C.weight * C.dualExpectation).sum := by
      intro cs hcs
      induction cs with
      | nil => simp
      | cons C rest ih =>
        simp only [List.map_cons, List.sum_cons]
        exact add_nonneg (mul_nonneg C.weight_nonneg (hcs C List.mem_cons_self))
          (ih fun D hD => hcs D (List.mem_cons_of_mem C hD))
    exact haux cuts h_cuts
  have hcomb :
      w0Atom * (B + c9 + c7 + c5 + c3 + cCos - (cuts.map fun C => C.weight * C.response 0).sum) +
        w1Atom * (B + c9 * omega9 firstBesselRoot9D + c7 * omega7 firstBesselRoot9D +
          c5 * omega5 firstBesselRoot9D + c3 * Real.sinc firstBesselRoot9D +
          cCos * Real.cos firstBesselRoot9D -
          (cuts.map fun C => C.weight * C.response firstBesselRoot9D).sum) +
        w2Atom * (B + c9 * omega9 secondBesselRoot9D + c7 * omega7 secondBesselRoot9D +
          c5 * omega5 secondBesselRoot9D + c3 * Real.sinc secondBesselRoot9D +
          cCos * Real.cos secondBesselRoot9D -
          (cuts.map fun C => C.weight * C.response secondBesselRoot9D).sum) +
        wInfAtom * ((B - D_tot) - cCos) =
      B - (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    linear_combination
      B * w0_add_w1_add_w2_add_wInf +
      c9 * w0_add_w1_w2_omega9 +
      c7 * w0_add_w1_w2_omega7 +
      c5 * w0_add_w1_w2_omega5 +
      c3 * w0_add_w1_w2_sinc +
      cCos * w0_add_w1_w2_cos -
      hcuts_exp
  have hw0 := w0Atom_pos
  have hw1 := w1Atom_pos
  have hw2 := w2Atom_pos
  have hwInf := wInfAtom_pos
  have hge : w0Atom ≤ B - (cuts.map fun C => C.weight * C.dualExpectation).sum := by
    nlinarith
  unfold w0Atom at hge
  linarith

/-- **Exact Minimax Optimality of `besselDualOpt` over All Radial-Derivative Dual Profiles in `ℝ⁹`**. -/
theorem isLeast_radialDual_besselDualOpt :
    IsLeast
      {B : ℝ | ∃ c9 c7 c5 c3 cCos : ℝ,
        1 ≤ dualProfile B c9 c7 c5 c3 cCos [] 0 ∧
        ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c9 c7 c5 c3 cCos [] t}
      besselDualOpt := by
  refine ⟨⟨c9Opt, c7Opt, c5Opt, c3Opt, besselDualOpt,
    by simpa [extremalProfile] using extremalProfile_zero.ge,
    fun t ht => extremalProfile_nonneg ht.le⟩, ?_⟩
  rintro B ⟨c9, c7, c5, c3, cCos, h0, hpos⟩
  exact generalCutDual_ge_besselDualOpt [] (by simp) h0 hpos

/-- **Exact Minimax Optimality of `besselDualOpt` over All Radial + Pure Planar Hypermetric Duals
of Arbitrary Arity in `ℝ⁹` (Resolution of Crocker 2026 at `d = 9`)**:
No finite combination of pure planar integer hypermetric cuts (`∑ i, C.b i = 1`, of any arity)
can lower the 9D spectral dual objective strictly below `besselDualOpt`. -/
theorem isLeast_pureHypermetricDual_besselDualOpt :
    IsLeast
      {B : ℝ | ∃ (c9 c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut),
        (∀ C ∈ cuts, (∑ i : Fin C.arity, C.b i) = 1) ∧
        1 ≤ dualProfile B c9 c7 c5 c3 cCos cuts 0 ∧
        ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c9 c7 c5 c3 cCos cuts t}
      besselDualOpt := by
  refine ⟨⟨c9Opt, c7Opt, c5Opt, c3Opt, besselDualOpt, [], by simp,
    by simpa [extremalProfile] using extremalProfile_zero.ge,
    fun t ht => extremalProfile_nonneg ht.le⟩, ?_⟩
  rintro B ⟨c9, c7, c5, c3, cCos, cuts, hpure, h0, hpos⟩
  exact generalCutDual_ge_besselDualOpt cuts
    (fun C hC => planarHypermetricCut_dualNormCorr_nonneg C (hpure C hC)) h0 hpos

/-- **Exact Minimax Optimality of `besselDualOpt` over All Cut-Augmented 9D Dual Profiles**:
`besselDualOpt` is the exact minimum objective value over all `dualProfile B c9 c7 c5 c3 cCos cuts`
whose cuts have nonnegative expectation under `dualNormCorr`. -/
theorem isLeast_generalCutDual_besselDualOpt :
    IsLeast
      {B : ℝ | ∃ (c9 c7 c5 c3 cCos : ℝ) (cuts : List PlanarHypermetricCut),
        (∀ C ∈ cuts, 0 ≤ C.dualExpectation) ∧
        1 ≤ dualProfile B c9 c7 c5 c3 cCos cuts 0 ∧
        ∀ t : ℝ, 0 < t → 0 ≤ dualProfile B c9 c7 c5 c3 cCos cuts t}
      besselDualOpt := by
  refine ⟨⟨c9Opt, c7Opt, c5Opt, c3Opt, besselDualOpt, [], by simp,
    by simpa [extremalProfile] using extremalProfile_zero.ge,
    fun t ht => extremalProfile_nonneg ht.le⟩, ?_⟩
  rintro B ⟨c9, c7, c5, c3, cCos, cuts, hcuts, h0, hpos⟩
  exact generalCutDual_ge_besselDualOpt cuts hcuts h0 hpos

/-! ## Section 6: Four Barrier Families — DNN SDP, Hypermetrics, `BQP₃`, and 9D Kissing Shells -/

theorem dualNormCorr_le_one (r : ℝ) : dualNormCorr r ≤ 1 := by
  by_cases hr : r = 0
  · simp [hr]
  · rw [dualNormCorr_eq_dualSmoothKernel hr]
    unfold dualSmoothKernel
    have ho1 : omega9 (firstBesselRoot9D * r) ≤ 1 := (abs_le.mp (abs_omega9_le_one _)).2
    have ho2 : omega9 (secondBesselRoot9D * r) ≤ 1 := (abs_le.mp (abs_omega9_le_one _)).2
    have hw1 := w1Atom_pos
    have hw2 := w2Atom_pos
    have hwInf := wInfAtom_pos
    have hsum := w0_add_w1_add_w2_add_wInf
    nlinarith

/-- Extremal 9D spatial correlation kernel `M₉*(u, v) = B₉* · F₉*(dist u v)` on `Space9 × Space9`. -/
noncomputable def dualCorrKernel (u v : Space9) : ℝ :=
  besselDualOpt * dualNormCorr (dist u v)

@[simp] theorem dualCorrKernel_self (u : Space9) : dualCorrKernel u u = besselDualOpt := by
  simp [dualCorrKernel]

theorem dualCorrKernel_symm (u v : Space9) : dualCorrKernel u v = dualCorrKernel v u := by
  simp [dualCorrKernel, dist_comm]

theorem dualCorrKernel_nonneg (u v : Space9) : 0 ≤ dualCorrKernel u v :=
  mul_nonneg besselDualOpt_pos.le (dualNormCorr_nonneg _)

theorem dualCorrKernel_le_diag (u v : Space9) : dualCorrKernel u v ≤ besselDualOpt :=
  mul_le_of_le_one_right besselDualOpt_pos.le (dualNormCorr_le_one _)

theorem dualCorrKernel_unit_eq_zero {u v : Space9} (h : dist u v = 1) :
    dualCorrKernel u v = 0 := by
  unfold dualCorrKernel
  rw [h, dualNormCorr_one, mul_zero]

private theorem eqKernel_posSemidef9D {m : ℕ} (pts : Fin m → Space9) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * (if pts i = pts j then (1 : ℝ) else 0) := by
  classical
  let S : Finset Space9 := Finset.univ.image pts
  have hfiber :
      (∑ p ∈ S, (∑ i ∈ Finset.univ.filter (fun i : Fin m => pts i = p), z i) ^ 2) =
        ∑ i : Fin m, ∑ j : Fin m, z i * z j * (if pts i = pts j then (1 : ℝ) else 0) := by
    have hsq : ∀ p : Space9,
        (∑ i ∈ Finset.univ.filter (fun i : Fin m => pts i = p), z i) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m,
            if pts i = p ∧ pts j = p then z i * z j else 0 := by
      intro p
      rw [sq, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : pts i = p <;> by_cases hj : pts j = p <;> simp [hi, hj]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : pts i = pts j
    · have hmem : pts i ∈ S := Finset.mem_image_of_mem pts (Finset.mem_univ i)
      rw [Finset.sum_eq_single (pts i)]
      · simp [hij]
      · intro p _ hpne; simp [Ne.symm hpne]
      · intro hnot; exact (hnot hmem).elim
    · have hzero : (∑ p ∈ S, if pts i = p ∧ pts j = p then z i * z j else 0) = 0 := by
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hi : pts i = p
        · have hj : pts j ≠ p := fun h => hij (hi.trans h.symm)
          simp [hi, hj]
        · simp [hi]
      rw [hzero]; simp [hij]
  rw [← hfiber]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Positive Semidefiniteness of `dualNormCorr` on Arbitrary Finite Configurations in `ℝ⁹`**. -/
theorem dualNormCorr_posSemidef {m : ℕ} (pts : Fin m → Space9) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * dualNormCorr (dist (pts i) (pts j)) := by
  classical
  have hdecomp : ∀ i j : Fin m,
      dualNormCorr (dist (pts i) (pts j)) =
        w0Atom + w1Atom * omega9 (firstBesselRoot9D * dist (pts i) (pts j)) +
          w2Atom * omega9 (secondBesselRoot9D * dist (pts i) (pts j)) +
          wInfAtom * (if pts i = pts j then (1 : ℝ) else 0) := by
    intro i j
    by_cases hij : pts i = pts j
    · simp only [hij, dist_self, dualNormCorr_zero, mul_zero, omega9_zero, mul_one, ↓reduceIte]
      exact w0_add_w1_add_w2_add_wInf.symm
    · have hd_ne : dist (pts i) (pts j) ≠ 0 := dist_ne_zero.mpr hij
      rw [dualNormCorr_eq_dualSmoothKernel hd_ne]
      simp only [dualSmoothKernel, hij, ↓reduceIte, mul_zero, add_zero]
  have hexp :
      (∑ i : Fin m, ∑ j : Fin m, z i * z j * dualNormCorr (dist (pts i) (pts j))) =
        w0Atom * (∑ i : Fin m, z i) ^ 2 +
        w1Atom * (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * omega9 (firstBesselRoot9D * dist (pts i) (pts j))) +
        w2Atom * (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * omega9 (secondBesselRoot9D * dist (pts i) (pts j))) +
        wInfAtom * (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * (if pts i = pts j then (1 : ℝ) else 0)) := by
    simp_rw [hdecomp]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hexp]
  have h1 : 0 ≤ (∑ i : Fin m, z i) ^ 2 := sq_nonneg _
  have h2 := omega9_matrix_posSemidef firstBesselRoot9D_pos.le pts z
  have h3 := omega9_matrix_posSemidef secondBesselRoot9D_pos.le pts z
  have h4 := eqKernel_posSemidef9D pts z
  have hw0 := w0Atom_pos.le
  have hw1 := w1Atom_pos.le
  have hw2 := w2Atom_pos.le
  have hwInf := wInfAtom_pos.le
  positivity

/-- **Positive Semidefiniteness of `dualCorrKernel` on Arbitrary Finite Configurations in `ℝ⁹`**. -/
theorem dualCorrKernel_posSemidef {m : ℕ} (pts : Fin m → Space9) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * dualCorrKernel (pts i) (pts j) := by
  unfold dualCorrKernel
  have hrew : (∑ i : Fin m, ∑ j : Fin m, z i * z j * (besselDualOpt * dualNormCorr (dist (pts i) (pts j)))) =
      besselDualOpt * ∑ i : Fin m, ∑ j : Fin m, z i * z j * dualNormCorr (dist (pts i) (pts j)) := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  exact mul_nonneg besselDualOpt_pos.le (dualNormCorr_posSemidef pts z)

/-- **Barrier Family (A) — Arbitrary-Arity Doubly-Nonnegative (`DNN` / Schrijver `ϑ'`) SDP Barrier**:
Any finite-dimensional linear matrix functional `A : Fin m → Fin m → ℝ` on `pts : Fin m → Space9`
that is nonnegative on every symmetric, entrywise-nonnegative, positive-semidefinite matrix
vanishing on unit-distance pairs is automatically nonnegative on `dualNormCorr` (and `dualCorrKernel`). -/
theorem dnn_sdp_barrier_dualNormCorr {m : ℕ} (pts : Fin m → Space9) (A : Fin m → Fin m → ℝ)
    (h_dnn : ∀ M : Fin m → Fin m → ℝ,
      (∀ i j, M i j = M j i) →
      (∀ i j, 0 ≤ M i j) →
      (∀ i j, dist (pts i) (pts j) = 1 → M i j = 0) →
      (∀ z : Fin m → ℝ, 0 ≤ ∑ i, ∑ j, z i * z j * M i j) →
      0 ≤ ∑ i, ∑ j, A i j * M i j) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, A i j * dualNormCorr (dist (pts i) (pts j)) :=
  h_dnn (fun i j => dualNormCorr (dist (pts i) (pts j)))
    (fun i j => by rw [dist_comm])
    (fun i j => dualNormCorr_nonneg _)
    (fun _ _ h => by rw [h, dualNormCorr_one])
    (dualNormCorr_posSemidef pts)

/-! ### Barrier Family (C): Universal 3-Point Avoiding Boolean Quadric Polytope (`BQP₃`) Realization -/

/-- Binary `{0, 1}` real indicator value `(if x i then 1 else 0)` of a Boolean assignment `x`. -/
def boolInd9D {m : ℕ} (x : Fin m → Bool) (i : Fin m) : ℝ :=
  if x i then 1 else 0

private theorem forall_fin3_9D {P : Fin 3 → Prop} : (∀ i : Fin 3, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2⟩

/-- **Universal 3-Point Avoiding Probability Realization of `dualCorrKernel` on `ℝ⁹`**:
For every three-point configuration `pts : Fin 3 → Space9`, there exists a probability distribution
`p : (Fin 3 → Bool) → ℝ` supported strictly on unit-distance-avoiding `{0, 1}` assignments whose
second-moment matrix equals `dualCorrKernel`. -/
theorem exists_threePoint_avoiding_probDist (pts : Fin 3 → Space9) :
    ∃ p : (Fin 3 → Bool) → ℝ,
      (∀ x, 0 ≤ p x) ∧
      (∑ x : Fin 3 → Bool, p x) = 1 ∧
      (∀ (x : Fin 3 → Bool) (i j : Fin 3),
        dist (pts i) (pts j) = 1 → x i = true → x j = true → p x = 0) ∧
      (∀ i j : Fin 3,
        (∑ x : Fin 3 → Bool, p x * (boolInd9D x i * boolInd9D x j)) =
          dualCorrKernel (pts i) (pts j)) := by
  let w0 : ℝ := besselDualOpt
  let m01 : ℝ := dualCorrKernel (pts 0) (pts 1)
  let m02 : ℝ := dualCorrKernel (pts 0) (pts 2)
  let m12 : ℝ := dualCorrKernel (pts 1) (pts 2)
  have htri0 : 0 ≤ w0 - m01 - m02 + m12 := by
    have h := mul_nonneg besselDualOpt_pos.le
      (allArityHypermetric_dualNormCorr ![-1, 1, 1] (by decide) pts)
    simp only [Fin.sum_univ_three, Fin.isValue] at h
    have hs01 : dualNormCorr (dist (pts 1) (pts 0)) = dualNormCorr (dist (pts 0) (pts 1)) := by rw [dist_comm]
    have hs02 : dualNormCorr (dist (pts 2) (pts 0)) = dualNormCorr (dist (pts 0) (pts 2)) := by rw [dist_comm]
    have hs12 : dualNormCorr (dist (pts 2) (pts 1)) = dualNormCorr (dist (pts 1) (pts 2)) := by rw [dist_comm]
    dsimp [w0, m01, m02, m12, dualCorrKernel] at h ⊢
    norm_num [dist_self, dualNormCorr_zero, hs01, hs02, hs12] at h
    linarith
  have htri1 : 0 ≤ w0 - m01 - m12 + m02 := by
    have h := mul_nonneg besselDualOpt_pos.le
      (allArityHypermetric_dualNormCorr ![1, -1, 1] (by decide) pts)
    simp only [Fin.sum_univ_three, Fin.isValue] at h
    have hs01 : dualNormCorr (dist (pts 1) (pts 0)) = dualNormCorr (dist (pts 0) (pts 1)) := by rw [dist_comm]
    have hs02 : dualNormCorr (dist (pts 2) (pts 0)) = dualNormCorr (dist (pts 0) (pts 2)) := by rw [dist_comm]
    have hs12 : dualNormCorr (dist (pts 2) (pts 1)) = dualNormCorr (dist (pts 1) (pts 2)) := by rw [dist_comm]
    dsimp [w0, m01, m02, m12, dualCorrKernel] at h ⊢
    norm_num [dist_self, dualNormCorr_zero, hs01, hs02, hs12] at h
    linarith
  have htri2 : 0 ≤ w0 - m02 - m12 + m01 := by
    have h := mul_nonneg besselDualOpt_pos.le
      (allArityHypermetric_dualNormCorr ![1, 1, -1] (by decide) pts)
    simp only [Fin.sum_univ_three, Fin.isValue] at h
    have hs01 : dualNormCorr (dist (pts 1) (pts 0)) = dualNormCorr (dist (pts 0) (pts 1)) := by rw [dist_comm]
    have hs02 : dualNormCorr (dist (pts 2) (pts 0)) = dualNormCorr (dist (pts 0) (pts 2)) := by rw [dist_comm]
    have hs12 : dualNormCorr (dist (pts 2) (pts 1)) = dualNormCorr (dist (pts 1) (pts 2)) := by rw [dist_comm]
    dsimp [w0, m01, m02, m12, dualCorrKernel] at h ⊢
    norm_num [dist_self, dualNormCorr_zero, hs01, hs02, hs12] at h
    linarith
  have hm01_nn : 0 ≤ m01 := dualCorrKernel_nonneg _ _
  have hm02_nn : 0 ≤ m02 := dualCorrKernel_nonneg _ _
  have hm12_nn : 0 ≤ m12 := dualCorrKernel_nonneg _ _
  have hm01_le : m01 ≤ w0 := dualCorrKernel_le_diag _ _
  have hm02_le : m02 ≤ w0 := dualCorrKernel_le_diag _ _
  have hm12_le : m12 ≤ w0 := dualCorrKernel_le_diag _ _
  have hw0_hi : w0 < (1 / 20 : ℝ) := lt_trans besselDualOpt_lt (by norm_num)
  let t : ℝ := max 0 (max (m01 + m02 - w0) (max (m01 + m12 - w0) (m02 + m12 - w0)))
  have ht_nn : 0 ≤ t := le_max_left _ _
  have ht_ge0 : m01 + m02 - w0 ≤ t := (le_max_left _ _).trans (le_max_right _ _)
  have ht_ge1 : m01 + m12 - w0 ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ht_ge2 : m02 + m12 - w0 ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have ht_le01 : t ≤ m01 := max_le hm01_nn (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have ht_le02 : t ≤ m02 := max_le hm02_nn (max_le (by linarith) (max_le (by linarith) (by linarith)))
  have ht_le12 : t ≤ m12 := max_le hm12_nn (max_le (by linarith) (max_le (by linarith) (by linarith)))
  let p : (Fin 3 → Bool) → ℝ := fun x =>
    match x 0, x 1, x 2 with
    | true, true, true => t
    | true, true, false => m01 - t
    | true, false, true => m02 - t
    | false, true, true => m12 - t
    | true, false, false => w0 - m01 - m02 + t
    | false, true, false => w0 - m01 - m12 + t
    | false, false, true => w0 - m02 - m12 + t
    | false, false, false => 1 - 3 * w0 + m01 + m02 + m12 - t
  have hsum_univ : ∀ f : (Fin 3 → Bool) → ℝ,
      (∑ x : Fin 3 → Bool, f x) =
        f ![false, false, false] + f ![false, false, true] +
        f ![false, true, false] + f ![false, true, true] +
        f ![true, false, false] + f ![true, false, true] +
        f ![true, true, false] + f ![true, true, true] := by
    intro f
    let e3 : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
      { toFun := fun x => (x 0, x 1, x 2)
        invFun := fun b => ![b.1, b.2.1, b.2.2]
        left_inv := fun x => by ext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [← Equiv.sum_comp e3.symm f]
    simp only [e3, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro x; dsimp [p]; cases x 0 <;> cases x 1 <;> cases x 2 <;> dsimp <;> linarith
  · rw [hsum_univ p]; dsimp [p]; ring
  · intro x
    rw [forall_fin3_9D]; simp only [forall_fin3_9D]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · intro hdist; rw [dist_self] at hdist; norm_num at hdist
    · intro hdist hx0 hx1
      have hm : m01 = 0 := dualCorrKernel_unit_eq_zero hdist
      have ht0 : t = 0 := le_antisymm (ht_le01.trans hm.le) ht_nn
      dsimp [p]; rw [hx0, hx1]; cases x 2 <;> dsimp <;> linarith
    · intro hdist hx0 hx2
      have hm : m02 = 0 := dualCorrKernel_unit_eq_zero hdist
      have ht0 : t = 0 := le_antisymm (ht_le02.trans hm.le) ht_nn
      dsimp [p]; rw [hx0, hx2]; cases x 1 <;> dsimp <;> linarith
    · intro hdist hx1 hx0
      have hm : m01 = 0 := (dualCorrKernel_symm _ _).trans (dualCorrKernel_unit_eq_zero hdist)
      have ht0 : t = 0 := le_antisymm (ht_le01.trans hm.le) ht_nn
      dsimp [p]; rw [hx0, hx1]; cases x 2 <;> dsimp <;> linarith
    · intro hdist; rw [dist_self] at hdist; norm_num at hdist
    · intro hdist hx1 hx2
      have hm : m12 = 0 := dualCorrKernel_unit_eq_zero hdist
      have ht0 : t = 0 := le_antisymm (ht_le12.trans hm.le) ht_nn
      dsimp [p]; rw [hx1, hx2]; cases x 0 <;> dsimp <;> linarith
    · intro hdist hx2 hx0
      have hm : m02 = 0 := (dualCorrKernel_symm _ _).trans (dualCorrKernel_unit_eq_zero hdist)
      have ht0 : t = 0 := le_antisymm (ht_le02.trans hm.le) ht_nn
      dsimp [p]; rw [hx0, hx2]; cases x 1 <;> dsimp <;> linarith
    · intro hdist hx2 hx1
      have hm : m12 = 0 := (dualCorrKernel_symm _ _).trans (dualCorrKernel_unit_eq_zero hdist)
      have ht0 : t = 0 := le_antisymm (ht_le12.trans hm.le) ht_nn
      dsimp [p]; rw [hx1, hx2]; cases x 0 <;> dsimp <;> linarith
    · intro hdist; rw [dist_self] at hdist; norm_num at hdist
  · rw [forall_fin3_9D]; simp only [forall_fin3_9D]
    have hs10 : dualCorrKernel (pts 1) (pts 0) = m01 := dualCorrKernel_symm _ _
    have hs20 : dualCorrKernel (pts 2) (pts 0) = m02 := dualCorrKernel_symm _ _
    have hs21 : dualCorrKernel (pts 2) (pts 1) = m12 := dualCorrKernel_symm _ _
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      · rw [hsum_univ]
        dsimp [p, boolInd9D, w0, m01, m02, m12] at hs10 hs20 hs21 ⊢
        try simp only [dualCorrKernel_self, hs10, hs20, hs21]
        ring

/-- **Barrier Family (C) — Universal 3-Point Avoiding `BQP₃` Cut Barrier**:
Every valid homogeneous quadratic inequality on 3-point unit-distance-avoiding `{0, 1}` assignments
in `ℝ⁹` has nonnegative expectation under `dualCorrKernel` (and `dualNormCorr`). -/
theorem bqp3_avoiding_barrier_dualNormCorr (pts : Fin 3 → Space9) (coeff : Fin 3 → Fin 3 → ℝ)
    (h_valid : ∀ x : Fin 3 → Bool,
      (∀ i j : Fin 3, dist (pts i) (pts j) = 1 → ¬ (x i = true ∧ x j = true)) →
      0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, coeff i j * (boolInd9D x i * boolInd9D x j)) :
    0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, coeff i j * dualNormCorr (dist (pts i) (pts j)) := by
  suffices h : 0 ≤ ∑ i : Fin 3, ∑ j : Fin 3, coeff i j * dualCorrKernel (pts i) (pts j) by
    have heq : (∑ i : Fin 3, ∑ j : Fin 3, coeff i j * dualCorrKernel (pts i) (pts j)) =
        besselDualOpt * ∑ i : Fin 3, ∑ j : Fin 3, coeff i j * dualNormCorr (dist (pts i) (pts j)) := by
      unfold dualCorrKernel
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [heq] at h
    exact nonneg_of_mul_nonneg_right h besselDualOpt_pos
  obtain ⟨p, hp_nn, _, hp_avoid, hp_mom⟩ := exists_threePoint_avoiding_probDist pts
  simp_rw [← hp_mom]
  have hrew :
      (∑ i : Fin 3, ∑ j : Fin 3,
        coeff i j * (∑ x : Fin 3 → Bool, p x * (boolInd9D x i * boolInd9D x j))) =
      ∑ x : Fin 3 → Bool, p x *
        (∑ i : Fin 3, ∑ j : Fin 3, coeff i j * (boolInd9D x i * boolInd9D x j)) := by
    calc ∑ i : Fin 3, ∑ j : Fin 3,
          coeff i j * (∑ x : Fin 3 → Bool, p x * (boolInd9D x i * boolInd9D x j))
      _ = ∑ i : Fin 3, ∑ x : Fin 3 → Bool, ∑ j : Fin 3,
            coeff i j * (p x * (boolInd9D x i * boolInd9D x j)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp_rw [Finset.mul_sum]
        exact Finset.sum_comm
      _ = ∑ x : Fin 3 → Bool, ∑ i : Fin 3, ∑ j : Fin 3,
            coeff i j * (p x * (boolInd9D x i * boolInd9D x j)) := Finset.sum_comm
      _ = ∑ x : Fin 3 → Bool, p x *
            (∑ i : Fin 3, ∑ j : Fin 3, coeff i j * (boolInd9D x i * boolInd9D x j)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrew]
  refine Finset.sum_nonneg fun x _ => ?_
  by_cases hpx : p x = 0
  · rw [hpx, zero_mul]
  · refine mul_nonneg (hp_nn x) (h_valid x fun i j hd ⟨hxi, hxj⟩ => hpx (hp_avoid x i j hd hxi hxj))

/-! ### Barrier Family (D): Centered 9D Regular-Polytope, `D₉`, `E₈`, and Johnson Kissing Shells -/

private lemma dualSmoothKernel_lt_2_div_100_of_ge_one {r : ℝ} (hr : 1 ≤ r) :
    dualSmoothKernel r < (2 : ℝ) / 100 := by
  unfold dualSmoothKernel
  have hz1_lo := firstBesselRoot9D_gt
  have hz2_lo := secondBesselRoot9D_gt
  have hx1 : (818 : ℝ) / 100 < firstBesselRoot9D * r := by nlinarith only [hz1_lo, hr]
  have hx2 : (1170 : ℝ) / 100 < secondBesselRoot9D * r := by nlinarith only [hz2_lo, hr]
  have ht1 : omega9 (firstBesselRoot9D * r) ≤
      105 * (1 / ((818 / 100 : ℝ) ^ 4) + 3 / ((818 / 100 : ℝ) ^ 6) +
        15 / ((818 / 100 : ℝ) ^ 7)) := by
    let x := firstBesselRoot9D * r
    have h0 : 0 < x := by linarith
    have ht := abs_omega9_le_cs_tail h0
    have h4 : 1 / x ^ 4 ≤ 1 / ((818 / 100 : ℝ) ^ 4) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hx1.le 4)
    have h6 : 3 / x ^ 6 ≤ 3 / ((818 / 100 : ℝ) ^ 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx1.le 6)
    have h7 : 15 / x ^ 7 ≤ 15 / ((818 / 100 : ℝ) ^ 7) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx1.le 7)
    linarith [le_abs_self (omega9 x)]
  have ht2 : omega9 (secondBesselRoot9D * r) ≤
      105 * (1 / ((1170 / 100 : ℝ) ^ 4) + 3 / ((1170 / 100 : ℝ) ^ 6) +
        15 / ((1170 / 100 : ℝ) ^ 7)) := by
    let x := secondBesselRoot9D * r
    have h0 : 0 < x := by linarith
    have ht := abs_omega9_le_cs_tail h0
    have h4 : 1 / x ^ 4 ≤ 1 / ((1170 / 100 : ℝ) ^ 4) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hx2.le 4)
    have h6 : 3 / x ^ 6 ≤ 3 / ((1170 / 100 : ℝ) ^ 6) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx2.le 6)
    have h7 : 15 / x ^ 7 ≤ 15 / ((1170 / 100 : ℝ) ^ 7) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hx2.le 7)
    linarith [le_abs_self (omega9 x)]
  have hw0 := besselDualOpt_lt; change w0Atom < (14009341 : ℝ) / 5000000000 at hw0
  have hw1 := w1Atom_bounds.2; have hw1_nn := w1Atom_pos.le
  have hw2 := w2Atom_bounds.2; have hw2_nn := w2Atom_pos.le
  have h1 : w1Atom * omega9 (firstBesselRoot9D * r) ≤
      (2548 / 10000 : ℝ) * (105 * (1 / ((818 / 100 : ℝ) ^ 4) + 3 / ((818 / 100 : ℝ) ^ 6) +
        15 / ((818 / 100 : ℝ) ^ 7))) := by
    have h := mul_le_mul_of_nonneg_left ht1 hw1_nn
    have h' : w1Atom * (105 * (1 / ((818 / 100 : ℝ) ^ 4) + 3 / ((818 / 100 : ℝ) ^ 6) +
        15 / ((818 / 100 : ℝ) ^ 7))) ≤
        (2548 / 10000 : ℝ) * (105 * (1 / ((818 / 100 : ℝ) ^ 4) + 3 / ((818 / 100 : ℝ) ^ 6) +
        15 / ((818 / 100 : ℝ) ^ 7))) :=
      mul_le_mul_of_nonneg_right hw1.le (by positivity)
    linarith
  have h2 : w2Atom * omega9 (secondBesselRoot9D * r) ≤
      (4978 / 10000 : ℝ) * (105 * (1 / ((1170 / 100 : ℝ) ^ 4) + 3 / ((1170 / 100 : ℝ) ^ 6) +
        15 / ((1170 / 100 : ℝ) ^ 7))) := by
    have h := mul_le_mul_of_nonneg_left ht2 hw2_nn
    have h' : w2Atom * (105 * (1 / ((1170 / 100 : ℝ) ^ 4) + 3 / ((1170 / 100 : ℝ) ^ 6) +
        15 / ((1170 / 100 : ℝ) ^ 7))) ≤
        (4978 / 10000 : ℝ) * (105 * (1 / ((1170 / 100 : ℝ) ^ 4) + 3 / ((1170 / 100 : ℝ) ^ 6) +
        15 / ((1170 / 100 : ℝ) ^ 7))) :=
      mul_le_mul_of_nonneg_right hw2.le (by positivity)
    linarith
  linarith

/-- **Barrier Family (D) — Centered 9D Regular-Polytope, `D₉`, `E₈`, 600-Cell, and Johnson Shells**:
None of the canonical centered unit-distance spherical-shell inequalities `α x₀² - ∑_{v ∈ U} x₀ x_v ≥ 0`
in `ℝ⁹` can violate `dualNormCorr`:
1. Regular 9-simplex (`|U| = 10, α = 1, r = √(9 / 20)`): `10 * F₉*(√(9 / 20)) < 1`.
2. Regular 9-orthoplex (`|U| = 18, α = 2`) & `D₉` kissing shell (`|U| = 144, α = 18`) at `r = √(1 / 2)`:
   `9 * F₉*(√(1 / 2)) < 1` and `144 * F₉*(√(1 / 2)) < 18`.
3. Equatorial `E₈` kissing shell (`|U| = 240, r = 1`): `240 * F₉*(1) = 0`, and equatorial 600-cell
   (`|U| = 120, α = 26, r = √(1 / 3)`): `120 * F₉*(√(1 / 3)) < 26`.
4. 9-demihypercube `hγ₉` (`|U| = 256, α = 16, r = √(9 / 8)`): `16 * F₉*(√(9 / 8)) < 1`, and 9-cube
   (`|U| = 512, α = 256, r = 3 / 2`): `2 * F₉*(3 / 2) < 1`.
5. Johnson shells `J(10, 2)` (`|U| = 45, α = 5, r = √(4 / 5)`) and `J(10, 5)`
   (`|U| = 252, α = 36, r = √(5 / 4)`): `9 * F₉*(√(4 / 5)) < 1` and `7 * F₉*(√(5 / 4)) < 1`. -/
theorem centered_shell_barrier_dualNormCorr :
    10 * dualNormCorr (Real.sqrt (9 / 20)) < 1 ∧
    9 * dualNormCorr (Real.sqrt (1 / 2)) < 1 ∧
    144 * dualNormCorr (Real.sqrt (1 / 2)) < 18 ∧
    240 * dualNormCorr 1 = 0 ∧
    120 * dualNormCorr (Real.sqrt (1 / 3)) < 26 ∧
    16 * dualNormCorr (Real.sqrt (9 / 8)) < 1 ∧
    2 * dualNormCorr (3 / 2) < 1 ∧
    9 * dualNormCorr (Real.sqrt (4 / 5)) < 1 ∧
    7 * dualNormCorr (Real.sqrt (5 / 4)) < 1 := by
  have h69_lt : dualSmoothKernel ((69 : ℝ) / 100) < (2 : ℝ) / 100 := by
    simpa using zDualSmooth_point_lt (n := 69) (d := 100) (num := 2) (den := 100)
      (by decide) (by decide) (by decide +kernel)
  have h1 : 10 * dualNormCorr (Real.sqrt (9 / 20)) < 1 := by
    have hr0 : (67 / 100 : ℝ) ≤ Real.sqrt (9 / 20) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hr1 : Real.sqrt (9 / 20) ≤ 92 / 100 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hne : Real.sqrt (9 / 20) ≠ 0 := by linarith
    rw [dualNormCorr_eq_dualSmoothKernel hne]
    have hmono := dualSmoothKernel_antitoneOn_zero_to_92 ⟨by norm_num, by norm_num⟩ ⟨by linarith, hr1⟩ hr0
    have h67 : dualSmoothKernel ((67 : ℝ) / 100) < (3 : ℝ) / 100 := by
      simpa using zDualSmooth_point_lt (n := 67) (d := 100) (num := 3) (den := 100)
        (by decide) (by decide) (by decide +kernel)
    linarith
  have h2 : 9 * dualNormCorr (Real.sqrt (1 / 2)) < 1 := by
    have hr0 : (69 / 100 : ℝ) ≤ Real.sqrt (1 / 2) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hr1 : Real.sqrt (1 / 2) ≤ 92 / 100 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hne : Real.sqrt (1 / 2) ≠ 0 := by linarith
    rw [dualNormCorr_eq_dualSmoothKernel hne]
    have hmono := dualSmoothKernel_antitoneOn_zero_to_92 ⟨by norm_num, by norm_num⟩ ⟨by linarith, hr1⟩ hr0
    linarith
  have h3 : 144 * dualNormCorr (Real.sqrt (1 / 2)) < 18 := by
    have hnn := dualNormCorr_nonneg (Real.sqrt (1 / 2))
    linarith
  have h4 : 240 * dualNormCorr 1 = 0 := by simp [dualNormCorr_one]
  have h5 : 120 * dualNormCorr (Real.sqrt (1 / 3)) < 26 := by
    have hr0 : (57 / 100 : ℝ) ≤ Real.sqrt (1 / 3) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hr1 : Real.sqrt (1 / 3) ≤ 92 / 100 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    have hne : Real.sqrt (1 / 3) ≠ 0 := by linarith
    rw [dualNormCorr_eq_dualSmoothKernel hne]
    have hmono := dualSmoothKernel_antitoneOn_zero_to_92 ⟨by norm_num, by norm_num⟩ ⟨by linarith, hr1⟩ hr0
    have h57 : dualSmoothKernel ((57 : ℝ) / 100) < (8 : ℝ) / 100 := by
      simpa using zDualSmooth_point_lt (n := 57) (d := 100) (num := 8) (den := 100)
        (by decide) (by decide) (by decide +kernel)
    linarith
  have h6 : 16 * dualNormCorr (Real.sqrt (9 / 8)) < 1 := by
    have hr : (1 : ℝ) ≤ Real.sqrt (9 / 8) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_2_div_100_of_ge_one hr]
  have h7 : 2 * dualNormCorr (3 / 2) < 1 := by
    rw [dualNormCorr_eq_dualSmoothKernel (by norm_num)]
    linarith [dualSmoothKernel_lt_2_div_100_of_ge_one (r := 3 / 2) (by norm_num)]
  have h8 : 9 * dualNormCorr (Real.sqrt (4 / 5)) < 1 := by
    have hr0 : (69 / 100 : ℝ) ≤ Real.sqrt (4 / 5) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hr1 : Real.sqrt (4 / 5) ≤ 92 / 100 :=
      (Real.sqrt_le_iff).mpr ⟨by norm_num, by norm_num⟩
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    have hmono := dualSmoothKernel_antitoneOn_zero_to_92 ⟨by norm_num, by norm_num⟩ ⟨by linarith, hr1⟩ hr0
    linarith
  have h9 : 7 * dualNormCorr (Real.sqrt (5 / 4)) < 1 := by
    have hr : (1 : ℝ) ≤ Real.sqrt (5 / 4) :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    rw [dualNormCorr_eq_dualSmoothKernel (by linarith)]
    linarith [dualSmoothKernel_lt_2_div_100_of_ge_one hr]
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩


theorem unitDistanceDensity9DBesselOptimumBound_aux :
    Claim.unitDistanceDensity9DBesselOptimumBound :=
  unitDistanceSupremeDensity_le_besselDualOpt

theorem unitDistanceDensity9DBelowRationalRecord_aux :
    Claim.unitDistanceDensity9DBelowRationalRecord :=
  unitDistanceSupremeDensity_lt_rational

theorem measurableChromaticNumber9DAtLeast357_aux :
    Claim.measurableChromaticNumber9DAtLeast357 :=
  measurableChromaticNumber_ge_357

theorem allArityHypermetricInsensitivity9D_aux :
    Claim.allArityHypermetricInsensitivity9D :=
  isLeast_pureHypermetricDual_besselDualOpt

end TruthMines.Results.UnitDistanceDensity9D
