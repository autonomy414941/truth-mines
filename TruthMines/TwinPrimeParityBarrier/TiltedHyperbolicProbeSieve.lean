module

public import TruthMines.TwinPrimeParityBarrier.MultiBandProductCRT

/-!
# Pythagorean Tilted Hyperbolic Two-Square Sieve and Budget-Constrained Universal Separation

In Level-1 probed one-hit sieves (`LorentzProbedOneHitSieve.lean`, cf. `elliotglazer/prime-gaps`
`bounds/158/opening.tex` Eqs. `(1.2)`–`(1.3)`), the untitled ordinary envelope
$$D_{1,0}(F, R, V) = (F - V R)^2 + (V F)^2$$
dominates $\max(0, F^2 - R^2)$ using a degree-1 divisor probe $V$, but suffers from a sharp
universal $\frac{1}{2} F^2$ deadweight floor on the outer-shell complement $U = 0$ ($R = \pm F$)
because its tangency ray $R = 0$ lies where $V$ saves nothing. By contrast, Depth-2 Lorentz probe
trees (`singleProbeTree 2 V`) lower the null floor to $\frac{1}{4} F^2$ at the cost of doubling
the probe modulus from $L_F L_V$ to $L_F L_V^2$.

This module introduces the **Pythagorean Tilted Hyperbolic Two-Square Sieve** parameterized by any
unit-circle pair $(u, w) \in \mathbb{R}^2$ with $u^2 + w^2 = 1$:
$$D_{u, w}(F, R, V) = (F - u V R)^2 + (V F - w V R)^2,$$
and proves four unconditional theorems:

1. **Exact Unit-Circle Two-Square Hyperbolic Identity & Masked Generalization
   (`tiltedTwoSquareCost_sub_lorentz_eq`, `tiltedTwoSquareCost_masked_sub_signedHit_eq`)**:
   Whenever $u^2 + w^2 = 1$,
   $$\bigl((F - u V R)^2 + (V F - w V R)^2\bigr) - (F^2 - R^2)
     = (R - u V F)^2 + (V R - w V F)^2 \ge 0,$$
   rotating the zero-loss tangency ray from $R = 0$ onto the active residual ray $R = w F$ while
   keeping **degree 1** in the divisor probe $V$ (zero extra modulus beyond $L_F L_V$).
2. **Shattering the Level-1 `1/2`-Deadweight Floor at Degree 1 in `V`
   (`tiltedTwoSquareCost_null_min_eq`, `tiltedTwoSquareCost_ge_envelope`,
   `tiltedTwoSquareCost_attains_exact_lorentz_at_ray`)**:
   On the outer-shell complement $U = 0$ ($R = F$), choosing $V = \frac{u}{2(1 - w)}$ reduces the
   degree-1 probed ordinary cost to $\frac{1 - w}{2} F^2 \to 0$ as $w \to 1^-$ (e.g. $\frac{1}{5} F^2$
   at $(4/5, 3/5)$ and $\frac{1}{50} F^2$ at $(7/25, 24/25)$), strictly below the universal
   $\frac{1}{2} F^2$ ceiling of untitled Level-1 probes.
3. **Dimension-Free Total-Modulus `L_F * L_V` CRT Evaluation
   (`totalModulusWellFormed_tiltedBranches`, `abs_sum_wheelWindow_tiltedTwoSquare_sub_main_le`)**:
   Every divisor tuple in the tilted branches has `tupleLcm ≤ L_F * L_V` (degree 1 in `EV`), and
   its `wheelWindow W b₀ N` sum evaluates unconditionally to `N * tiltedOrdinaryForm` up to an
   explicit `ℓ¹` CRT remainder.
4. **Universal `{157, 163}` Four-State Band Separation Over ALL `(F', U', V')` at $k = 34$ ($H_1 \le 156$)
   (`twoBand_product_not_totalModulusWellFormed`,
   `twoBand34_product_not_totalModulusWellFormed_157`,
   `twoBand34_primeReturn_le_depthZero_universal`,
   `twoBand34_primeReturn_le_untitledOne_universal`,
   `twoBand34_tiltedOne_witness_beats_all_untitledOne_and_depthZero`)**:
   Within the two-prime `{157, 163}` four-state band model where `U'` depends on the `157` band state
   (excluding `(1 - S_157)(1 - S_163)` of modulus `25591`) and `F', V'` range over all four
   `(157, 163)` hit/miss states, proves closed-form universal upper bounds for both Depth-0
   (`≤ 46703575 / 46399392 ≈ 1.006556`, cf. Song & Yue `hexagon:2612.01611v1` p. 24 prime residual
   square) and untitled Level-1 (`≤ 10088 / 10000 = 1.008800`), while our explicit Pythagorean
   tilted degree-1 witness `(u, w) = (3 / 5, -4 / 5)` achieves
   `3134897500 / 3098321109 > 10118 / 10000` (`≈ 1.011805`). See `MinimalModulusSeparation79_83.lean`
   for the full admissible modulus comparison including the minimal distinct-shift prime `p = 79`
   (`79 / 78 ≈ 1.012821`) and the direct `DivisorExpr` correspondence across all `6557` CRT states.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Unit-Circle Tilted Hyperbolic Two-Square Identity -/

/-- Pythagorean tilted degree-1 two-square ordinary cost
`D_{u, w}(F, R, V) = (F - u V R)^2 + (V F - w V R)^2` (`u^2 + w^2 = 1`).
At `(u, w) = (1, 0)` this recovers the untitled Level-1 envelope `(F - V R)^2 + (V F)^2`. -/
def tiltedTwoSquareCost (u w F R V : ℝ) : ℝ :=
  (F - u * V * R) ^ 2 + (V * F - w * V * R) ^ 2

lemma tiltedTwoSquareCost_nonneg (u w F R V : ℝ) :
    0 ≤ tiltedTwoSquareCost u w F R V := by
  unfold tiltedTwoSquareCost
  positivity

lemma tiltedTwoSquareCost_one_zero_eq (F R V : ℝ) :
    tiltedTwoSquareCost 1 0 F R V = lorentzTreeCost (singleProbeTree 1 V) F R := by
  unfold tiltedTwoSquareCost
  rw [lorentzTreeCost_singleProbe_one]
  ring

/-- **Exact Pythagorean Tilted Two-Square Hyperbolic Identity**:
For every `(u, w)` on the unit circle `u^2 + w^2 = 1` and all `F, R, V ∈ ℝ`, subtracting the
Lorentz prime score `F^2 - R^2` from `tiltedTwoSquareCost u w F R V` yields the dual two-square sum
`(R - u V F)^2 + (V R - w V F)^2 ≥ 0`. -/
theorem tiltedTwoSquareCost_sub_lorentz_eq {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1) (F R V : ℝ) :
    tiltedTwoSquareCost u w F R V - (F ^ 2 - R ^ 2) =
      (R - u * V * F) ^ 2 + (V * R - w * V * F) ^ 2 := by
  unfold tiltedTwoSquareCost
  have h0 : (F - u * V * R) ^ 2 + (V * F - w * V * R) ^ 2 - (F ^ 2 - R ^ 2) -
      ((R - u * V * F) ^ 2 + (V * R - w * V * F) ^ 2) = 0 := by
    calc
      (F - u * V * R) ^ 2 + (V * F - w * V * R) ^ 2 - (F ^ 2 - R ^ 2) -
          ((R - u * V * F) ^ 2 + (V * R - w * V * F) ^ 2)
          = (u ^ 2 + w ^ 2 - 1) * V ^ 2 * (R ^ 2 - F ^ 2) := by ring
      _ = 0 := by rw [huw]; ring
  linarith

theorem tiltedTwoSquareCost_ge_max_zero_lorentz {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1)
    (F R V : ℝ) :
    max 0 (F ^ 2 - R ^ 2) ≤ tiltedTwoSquareCost u w F R V := by
  refine max_le (tiltedTwoSquareCost_nonneg u w F R V) ?_
  have hid := tiltedTwoSquareCost_sub_lorentz_eq huw F R V
  have hnn : 0 ≤ (R - u * V * F) ^ 2 + (V * R - w * V * F) ^ 2 := by positivity
  linarith

/-- **Masked Five-Variable Tilted Two-Square Identity**:
Applying `tiltedTwoSquareCost u w` to `G = F - B` and `G - Z = (F - B) - (U - C)` dominates the
masked signed prime-hit score `signedPrimeHitScore F U B C = 2 G Z - Z^2` via an exact sum of two
squares for every `(u, w)` with `u^2 + w^2 = 1`. -/
theorem tiltedTwoSquareCost_masked_sub_signedHit_eq {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1)
    (F U B C V : ℝ) :
    tiltedTwoSquareCost u w (F - B) ((F - B) - (U - C)) V - signedPrimeHitScore F U B C =
      (((F - B) - (U - C)) - u * V * (F - B)) ^ 2 +
        (V * ((F - B) - (U - C)) - w * V * (F - B)) ^ 2 := by
  have hscore : signedPrimeHitScore F U B C = (F - B) ^ 2 - ((F - B) - (U - C)) ^ 2 := by
    unfold signedPrimeHitScore; ring
  rw [hscore]
  exact tiltedTwoSquareCost_sub_lorentz_eq huw (F - B) ((F - B) - (U - C)) V

/-- **Exact Ordinary Saving Decomposition of Tilted Probes**:
When `u^2 + w^2 = 1`, `F^2 - tiltedTwoSquareCost u w F R V` subtracts `2 w (V F)(V R)` directly
from the quadratic probe penalty `(V F)^2 + (V R)^2`. -/
theorem sq_sub_tiltedTwoSquareCost_eq {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1) (F R V : ℝ) :
    F ^ 2 - tiltedTwoSquareCost u w F R V =
      2 * u * F * (V * R) - ((V * F) ^ 2 - 2 * w * (V * F) * (V * R) + (V * R) ^ 2) := by
  unfold tiltedTwoSquareCost
  calc
    F ^ 2 - ((F - u * V * R) ^ 2 + (V * F - w * V * R) ^ 2)
        = 2 * u * F * (V * R) - ((V * F) ^ 2 - 2 * w * (V * F) * (V * R) +
            (u ^ 2 + w ^ 2) * (V * R) ^ 2) := by ring
    _ = 2 * u * F * (V * R) - ((V * F) ^ 2 - 2 * w * (V * F) * (V * R) + (V * R) ^ 2) := by
          rw [huw, one_mul]

/-! ### Part 2: Breaking the Level-1 `1/2`-Deadweight Floor at Degree 1 in `V` -/

/-- **Breaking the Level-1 `1/2`-Deadweight Barrier with a Linear Probe (`R = F`, `U = 0`)**:
For any `(u, w)` on `u^2 + w^2 = 1` with `w < 1`, evaluating `tiltedTwoSquareCost` at
`V = u / (2 * (1 - w))` reduces the outer-shell null-complement cost to `((1 - w) / 2) * F^2`,
which tends to `0` as `w → 1⁻` (strictly below the universal `(1 / 2) * F^2` untitled Level-1
ceiling whenever `0 < w < 1`). -/
theorem tiltedTwoSquareCost_null_min_eq {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1) (hw : w < 1)
    (F : ℝ) :
    tiltedTwoSquareCost u w F F (u / (2 * (1 - w))) = ((1 - w) / 2) * F ^ 2 := by
  have h1w : 1 - w ≠ 0 := by linarith
  have h2w : 2 * (1 - w) ≠ 0 := mul_ne_zero two_ne_zero h1w
  have hu2 : u ^ 2 = 1 - w ^ 2 := by linarith
  unfold tiltedTwoSquareCost
  field_simp [h2w]
  rw [hu2]
  ring

/-- **Sharp Pointwise Lower Envelope of `tiltedTwoSquareCost`**:
For `u^2 + w^2 = 1` and `0 < F^2 - 2 w F R + R^2`, the minimum over `V ∈ ℝ` of
`tiltedTwoSquareCost u w F R V` is `F^2 (F - w R)^2 / (F^2 - 2 w F R + R^2)`. -/
theorem tiltedTwoSquareCost_ge_envelope {u w F R : ℝ} (huw : u ^ 2 + w ^ 2 = 1)
    (hden : 0 < F ^ 2 - 2 * w * F * R + R ^ 2) (V : ℝ) :
    F ^ 2 * (F - w * R) ^ 2 / (F ^ 2 - 2 * w * F * R + R ^ 2) ≤
      tiltedTwoSquareCost u w F R V := by
  rw [div_le_iff₀ hden]
  unfold tiltedTwoSquareCost
  have hsq : 0 ≤ ((F ^ 2 - 2 * w * F * R + R ^ 2) * V - u * F * R) ^ 2 := sq_nonneg _
  have hid : ((F - u * V * R) ^ 2 + (V * F - w * V * R) ^ 2) * (F ^ 2 - 2 * w * F * R + R ^ 2) -
      F ^ 2 * (F - w * R) ^ 2 =
      ((F ^ 2 - 2 * w * F * R + R ^ 2) * V - u * F * R) ^ 2 +
        (u ^ 2 + w ^ 2 - 1) * V ^ 2 * R ^ 2 * (F ^ 2 - 2 * w * F * R + R ^ 2) -
        (u ^ 2 + w ^ 2 - 1) * F ^ 2 * R ^ 2 := by ring
  rw [huw] at hid
  linarith

/-- **Zero-Loss Tangency Along the Active Residual Ray `R = w F`**:
Whenever `u^2 + w^2 = 1` and `u ≠ 0`, setting `V = w / u` along `R = w * F` achieves exact zero
excess `tiltedTwoSquareCost u w F (w * F) (w / u) = F^2 - (w * F)^2`. -/
theorem tiltedTwoSquareCost_attains_exact_lorentz_at_ray {u w : ℝ}
    (huw : u ^ 2 + w ^ 2 = 1) (hu : u ≠ 0) (F : ℝ) :
    tiltedTwoSquareCost u w F (w * F) (w / u) = F ^ 2 - (w * F) ^ 2 := by
  have hu2 : u ^ 2 = 1 - w ^ 2 := by linarith
  unfold tiltedTwoSquareCost
  field_simp [hu]
  rw [huw, mul_one, hu2]
  ring

/-! ### Part 3: Degree-1 Total-Modulus `L_F * L_V` CRT Evaluation on `wheelWindow` -/

/-- First linear branch `F - u V (F - U)` of `tiltedTwoSquareCost` (degree `1` in `EV`). -/
def tiltedBranch1 {k : ℕ} (u : ℝ) (EF EU EV : DivisorExpr k) : DivisorExpr k :=
  DivisorExpr.linComb 1 (-u) EF (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU))

/-- Second linear branch `V F - w V (F - U)` of `tiltedTwoSquareCost` (degree `1` in `EV`). -/
def tiltedBranch2 {k : ℕ} (w : ℝ) (EF EU EV : DivisorExpr k) : DivisorExpr k :=
  DivisorExpr.linComb 1 (-w) (DivisorExpr.mul EV EF)
    (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU))

/-- Prime-free ordinary CRT main coefficient of `tiltedTwoSquareCost u w F (F - U) V`. -/
noncomputable def tiltedOrdinaryForm {k : ℕ} (u w : ℝ) (W b₀ : ℕ) (h : Fin k → ℕ)
    (EF EU EV : DivisorExpr k) : ℝ :=
  (tiltedBranch1 u EF EU EV).ordinarySqForm W b₀ h +
    (tiltedBranch2 w EF EU EV).ordinarySqForm W b₀ h

/-- **Degree-1 Total-Modulus Preservation (`tupleLcm ≤ L_F * L_V`)**:
Unlike Depth-2 Lorentz probe trees (which require `L_F * L_V^2`), both branches of
`tiltedTwoSquareCost` have total `tupleLcm ≤ L_F * L_V`. -/
theorem totalModulusWellFormed_tiltedBranches
    {k W L_F L_V : ℕ} (hLV : 1 ≤ L_V) (u w : ℝ) (EF EU EV : DivisorExpr k)
    (hwF : DivisorExpr.TotalModulusWellFormed W L_F EF)
    (hwU : DivisorExpr.TotalModulusWellFormed W L_F EU)
    (hwV : DivisorExpr.TotalModulusWellFormed W L_V EV) :
    DivisorExpr.TotalModulusWellFormed W (L_F * L_V) (tiltedBranch1 u EF EU EV) ∧
      DivisorExpr.TotalModulusWellFormed W (L_F * L_V) (tiltedBranch2 w EF EU EV) := by
  have hLF_le : L_F ≤ L_F * L_V := Nat.le_mul_of_pos_right L_F hLV
  have hwR : DivisorExpr.TotalModulusWellFormed W L_F (DivisorExpr.linComb 1 (-1) EF EU) := by
    simpa [max_self] using DivisorExpr.totalModulusWellFormed_linComb 1 (-1) hwF hwU
  have hwVR : DivisorExpr.TotalModulusWellFormed W (L_F * L_V)
      (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU)) := by
    simpa [Nat.mul_comm] using DivisorExpr.totalModulusWellFormed_mul hwV hwR
  have hwVF : DivisorExpr.TotalModulusWellFormed W (L_F * L_V) (DivisorExpr.mul EV EF) := by
    simpa [Nat.mul_comm] using DivisorExpr.totalModulusWellFormed_mul hwV hwF
  refine ⟨?_, ?_⟩
  · unfold tiltedBranch1
    exact DivisorExpr.totalModulusWellFormed_mono
      (DivisorExpr.totalModulusWellFormed_linComb 1 (-u) hwF hwVR)
      (max_le hLF_le (le_refl _))
  · unfold tiltedBranch2
    simpa [max_self] using DivisorExpr.totalModulusWellFormed_linComb 1 (-w) hwVF hwVR

/-- **Unconditional CRT Evaluation of `tiltedTwoSquareCost` on `wheelWindow W b₀ N`**:
Evaluates `∑_{n ∈ wheelWindow W b₀ N} tiltedTwoSquareCost u w F(n) (F(n) - U(n)) V(n)` to
`N * tiltedOrdinaryForm` with an explicit degree-4 `ℓ¹` CRT remainder and total modulus cap
`L_F * L_V`. -/
theorem abs_sum_wheelWindow_tiltedTwoSquare_sub_main_le
    {k W L_F L_V : ℕ} (hW : 1 ≤ W) (hLV : 1 ≤ L_V)
    (u w : ℝ) (b₀ N : ℕ) (h : Fin k → ℕ) (EF EU EV : DivisorExpr k)
    (hwF : DivisorExpr.TotalModulusWellFormed W L_F EF)
    (hwU : DivisorExpr.TotalModulusWellFormed W L_F EU)
    (hwV : DivisorExpr.TotalModulusWellFormed W L_V EV) :
    |(∑ n ∈ wheelWindow W b₀ N,
        tiltedTwoSquareCost u w (EF.eval h n) (EF.eval h n - EU.eval h n) (EV.eval h n)) -
      (N : ℝ) * tiltedOrdinaryForm u w W b₀ h EF EU EV| ≤
      (EF.l1Norm + |u| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 +
        (EV.l1Norm * EF.l1Norm + |w| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 := by
  rcases totalModulusWellFormed_tiltedBranches hLV u w EF EU EV hwF hwU hwV with ⟨ht1, ht2⟩
  have hpt : ∀ n : ℕ,
      tiltedTwoSquareCost u w (EF.eval h n) (EF.eval h n - EU.eval h n) (EV.eval h n) =
        ((tiltedBranch1 u EF EU EV).eval h n) ^ 2 +
          ((tiltedBranch2 w EF EU EV).eval h n) ^ 2 := by
    intro n
    unfold tiltedTwoSquareCost tiltedBranch1 tiltedBranch2
    simp only [DivisorExpr.eval_linComb, DivisorExpr.eval_mul]
    ring
  simp_rw [hpt]
  rw [Finset.sum_add_distrib]
  unfold tiltedOrdinaryForm
  have he1 := DivisorExpr.abs_sum_wheelWindow_sq_sub_ordinarySqForm_le hW b₀ N h ht1.toWellFormed
  have he2 := DivisorExpr.abs_sum_wheelWindow_sq_sub_ordinarySqForm_le hW b₀ N h ht2.toWellFormed
  have hlR : (DivisorExpr.linComb 1 (-1) EF EU).l1Norm ≤ EF.l1Norm + EU.l1Norm := by
    have := DivisorExpr.l1Norm_linComb_le 1 (-1) EF EU
    norm_num at this; exact this
  have hlVR : (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU)).l1Norm ≤
      EV.l1Norm * (EF.l1Norm + EU.l1Norm) :=
    (DivisorExpr.l1Norm_mul_le EV _).trans (mul_le_mul_of_nonneg_left hlR EV.l1Norm_nonneg)
  have hl1 : (tiltedBranch1 u EF EU EV).l1Norm ≤
      EF.l1Norm + |u| * EV.l1Norm * (EF.l1Norm + EU.l1Norm) := by
    unfold tiltedBranch1
    have h1 := DivisorExpr.l1Norm_linComb_le 1 (-u) EF
      (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU))
    rw [abs_one, one_mul, abs_neg] at h1
    have hm := mul_le_mul_of_nonneg_left hlVR (abs_nonneg u)
    linarith
  have hl2 : (tiltedBranch2 w EF EU EV).l1Norm ≤
      EV.l1Norm * EF.l1Norm + |w| * EV.l1Norm * (EF.l1Norm + EU.l1Norm) := by
    unfold tiltedBranch2
    have h1 := DivisorExpr.l1Norm_linComb_le 1 (-w) (DivisorExpr.mul EV EF)
      (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU))
    rw [abs_one, one_mul, abs_neg] at h1
    have hm1 := DivisorExpr.l1Norm_mul_le EV EF
    have hm2 := mul_le_mul_of_nonneg_left hlVR (abs_nonneg w)
    linarith
  have hsq1 : (tiltedBranch1 u EF EU EV).l1Norm ^ 2 ≤
      (EF.l1Norm + |u| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 :=
    pow_le_pow_left₀ (DivisorExpr.l1Norm_nonneg _) hl1 2
  have hsq2 : (tiltedBranch2 w EF EU EV).l1Norm ^ 2 ≤
      (EV.l1Norm * EF.l1Norm + |w| * EV.l1Norm * (EF.l1Norm + EU.l1Norm)) ^ 2 :=
    pow_le_pow_left₀ (DivisorExpr.l1Norm_nonneg _) hl2 2
  have hsplit : ((∑ x ∈ wheelWindow W b₀ N, (tiltedBranch1 u EF EU EV).eval h x ^ 2) +
        (∑ x ∈ wheelWindow W b₀ N, (tiltedBranch2 w EF EU EV).eval h x ^ 2)) -
      (N : ℝ) * ((tiltedBranch1 u EF EU EV).ordinarySqForm W b₀ h +
        (tiltedBranch2 w EF EU EV).ordinarySqForm W b₀ h) =
      ((∑ x ∈ wheelWindow W b₀ N, (tiltedBranch1 u EF EU EV).eval h x ^ 2) -
          (N : ℝ) * (tiltedBranch1 u EF EU EV).ordinarySqForm W b₀ h) +
        ((∑ x ∈ wheelWindow W b₀ N, (tiltedBranch2 w EF EU EV).eval h x ^ 2) -
          (N : ℝ) * (tiltedBranch2 w EF EU EV).ordinarySqForm W b₀ h) := by ring
  rw [hsplit]
  have htri := abs_add_le
    ((∑ x ∈ wheelWindow W b₀ N, (tiltedBranch1 u EF EU EV).eval h x ^ 2) -
      (N : ℝ) * (tiltedBranch1 u EF EU EV).ordinarySqForm W b₀ h)
    ((∑ x ∈ wheelWindow W b₀ N, (tiltedBranch2 w EF EU EV).eval h x ^ 2) -
      (N : ℝ) * (tiltedBranch2 w EF EU EV).ordinarySqForm W b₀ h)
  linarith

/-! ### Part 4: Universal Budget-Constrained Separation Over ALL `(F', U', V')` at `k = 34` -/

lemma totalModulusWellFormed_bandDivisorExpr {k W p : ℕ} (hp : 1 ≤ p) (hcop : Nat.Coprime W p) :
    DivisorExpr.TotalModulusWellFormed W p (bandDivisorExpr k p) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d hd j
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    by_cases hj : j = i
    · subst hj; simpa [singleCoordTuple] using hp
    · simp [singleCoordTuple, hj]
  · intro d hd j
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    by_cases hj : j = i
    · subst hj; simpa [singleCoordTuple] using hcop
    · simp [singleCoordTuple, hj]
  · intro d hd
    rcases Finset.mem_image.mp hd with ⟨i, _, rfl⟩
    have hlcm : tupleLcm (singleCoordTuple p i) ∣ p := by
      refine tupleLcm_dvd _ fun j => ?_
      by_cases hj : j = i
      · subst hj; simp [singleCoordTuple]
      · simp [singleCoordTuple, hj]
    exact Nat.le_of_dvd hp hlcm

/-- **General 2-Band Total-Modulus Lower Bound**:
Whenever `2 ≤ k`, `Nat.Coprime p₁ p₂`, and `L < p₁ * p₂`, the product
`DivisorExpr.mul (bandDivisorExpr k p₁) (bandDivisorExpr k p₂)` cannot satisfy
`TotalModulusWellFormed W L`. -/
theorem twoBand_product_not_totalModulusWellFormed
    {k W L p₁ p₂ : ℕ} (hk : 2 ≤ k) (hcop : Nat.Coprime p₁ p₂) (hlt : L < p₁ * p₂) :
    ¬ DivisorExpr.TotalModulusWellFormed W L
        (DivisorExpr.mul (bandDivisorExpr k p₁) (bandDivisorExpr k p₂)) := by
  intro hwf
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hne : i₁ ≠ i₀ := by intro heq; exact absurd (congrArg Fin.val heq) (by norm_num)
  let d₁ : Fin k → ℕ := singleCoordTuple p₁ i₀
  let d₂ : Fin k → ℕ := singleCoordTuple p₂ i₁
  have hd₁ : d₁ ∈ (bandDivisorExpr k p₁).supp :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hd₂ : d₂ ∈ (bandDivisorExpr k p₂).supp :=
    Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hm : lcmTuple d₁ d₂ ∈
      (DivisorExpr.mul (bandDivisorExpr k p₁) (bandDivisorExpr k p₂)).supp :=
    Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr ⟨hd₁, hd₂⟩, rfl⟩
  have hle : tupleLcm (lcmTuple d₁ d₂) ≤ L := hwf.2.2 (lcmTuple d₁ d₂) hm
  have hp₁_dvd : p₁ ∣ tupleLcm (lcmTuple d₁ d₂) := by
    have hc0 : (lcmTuple d₁ d₂) i₀ = p₁ := by
      simp [lcmTuple, d₁, d₂, singleCoordTuple, hne.symm]
    rw [← hc0]; exact dvd_tupleLcm (lcmTuple d₁ d₂) i₀
  have hp₂_dvd : p₂ ∣ tupleLcm (lcmTuple d₁ d₂) := by
    have hc1 : (lcmTuple d₁ d₂) i₁ = p₂ := by
      simp [lcmTuple, d₁, d₂, singleCoordTuple, hne]
    rw [← hc1]; exact dvd_tupleLcm (lcmTuple d₁ d₂) i₁
  have hprod_dvd : p₁ * p₂ ∣ tupleLcm (lcmTuple d₁ d₂) :=
    hcop.mul_dvd_of_dvd_of_dvd hp₁_dvd hp₂_dvd
  have hpos : 0 < tupleLcm (lcmTuple d₁ d₂) := tupleLcm_pos _ (hwf.1 _ hm)
  have hge : p₁ * p₂ ≤ tupleLcm (lcmTuple d₁ d₂) := Nat.le_of_dvd hpos hprod_dvd
  exact absurd (hle.trans_lt hlt) (not_lt_of_ge hge)

/-- **Inadmissibility of Full 2-Band Product Under Prime-Side Inner Budget `L_U = 157`**:
The product divisor expression `(bandDivisorExpr 34 157).mul (bandDivisorExpr 34 163)` contains
mixed tuples of `tupleLcm = 157 * 163 = 25591 > 157`, so it violates the prime-side inner modulus
cap `TotalModulusWellFormed 210 157`. -/
theorem twoBand34_product_not_totalModulusWellFormed_157 :
    ¬ DivisorExpr.TotalModulusWellFormed 210 157
        (DivisorExpr.mul (bandDivisorExpr 34 157) (bandDivisorExpr 34 163)) :=
  twoBand_product_not_totalModulusWellFormed (by norm_num) (by decide) (by norm_num)

/-- Prime-erased expected hit return `E_prime[2 F' U' - (U')^2]` on `narrowTuple34Vec` (`k = 34`)
for **arbitrary** 2-band outer values `(f00, f01, f10, f11)` on `(A, B) = (1 - S_157, 1 - S_163) ∈ {0,1}²`
and **arbitrary** `157`-measurable inner values `(u0, u1)` on `A ∈ {0, 1}` (`tupleLcm ≤ 157`). -/
noncomputable def twoBand34PrimeReturn (f00 f01 f10 f11 u0 u1 : ℝ) : ℝ :=
  (33 / 156 : ℝ) * (2 * u0 * ((33 / 162 : ℝ) * f00 + (129 / 162 : ℝ) * f01) - u0 ^ 2) +
    (123 / 156 : ℝ) * (2 * u1 * ((33 / 162 : ℝ) * f10 + (129 / 162 : ℝ) * f11) - u1 ^ 2)

/-- Normalized ordinary CRT cost `E_ord[(F')^2]` at Depth `0` (`V' = 0`) across the 4 CRT states. -/
noncomputable def twoBand34DepthZeroOrd (f00 f01 f10 f11 : ℝ) : ℝ :=
  (34 / 157 : ℝ) * ((34 / 163 : ℝ) * f00 ^ 2 + (129 / 163 : ℝ) * f01 ^ 2) +
    (123 / 157 : ℝ) * ((34 / 163 : ℝ) * f10 ^ 2 + (129 / 163 : ℝ) * f11 ^ 2)

/-- Normalized ordinary CRT cost `E_ord[(F' - V'(F' - U'))^2 + (V' F')^2]` of untitled Level-1
probes (`w = 0`) for **arbitrary** 4-state probes `(v00, v01, v10, v11)`. -/
noncomputable def twoBand34UntitledOneOrd (f00 f01 f10 f11 u0 u1 v00 v01 v10 v11 : ℝ) : ℝ :=
  (34 / 157 : ℝ) *
      ((34 / 163 : ℝ) * tiltedTwoSquareCost 1 0 f00 (f00 - u0) v00 +
        (129 / 163 : ℝ) * tiltedTwoSquareCost 1 0 f01 (f01 - u0) v01) +
    (123 / 157 : ℝ) *
      ((34 / 163 : ℝ) * tiltedTwoSquareCost 1 0 f10 (f10 - u1) v10 +
        (129 / 163 : ℝ) * tiltedTwoSquareCost 1 0 f11 (f11 - u1) v11)

/-- Normalized ordinary CRT cost `E_ord[D_{u, w}(F', F' - U', V')]` of tilted degree-1 probes. -/
noncomputable def twoBand34TiltedOneOrd (u w f00 f01 f10 f11 u0 u1 v00 v01 v10 v11 : ℝ) : ℝ :=
  (34 / 157 : ℝ) *
      ((34 / 163 : ℝ) * tiltedTwoSquareCost u w f00 (f00 - u0) v00 +
        (129 / 163 : ℝ) * tiltedTwoSquareCost u w f01 (f01 - u0) v01) +
    (123 / 157 : ℝ) *
      ((34 / 163 : ℝ) * tiltedTwoSquareCost u w f10 (f10 - u1) v10 +
        (129 / 163 : ℝ) * tiltedTwoSquareCost u w f11 (f11 - u1) v11)

/-- **Exact Universal Supremum Over ALL Depth-0 Pairs `(F', U')` (`V' = 0`)**:
For **every** `(f00, f01, f10, f11) ∈ ℝ⁴` and **every** `157`-measurable `(u0, u1) ∈ ℝ²`,
`twoBand34PrimeReturn ≤ (46703575 / 46399392) * twoBand34DepthZeroOrd` (`≈ 1.006556`), and equality
is attained at `(0, 0, (33/162)/(34/163), (129/162)/(129/163), 0, 297475/297432)`. -/
theorem twoBand34_primeReturn_le_depthZero_universal
    (f00 f01 f10 f11 u0 u1 : ℝ) :
    twoBand34PrimeReturn f00 f01 f10 f11 u0 u1 ≤
      (46703575 / 46399392 : ℝ) * twoBand34DepthZeroOrd f00 f01 f10 f11 := by
  have hslice : ∀ f0 f1 u : ℝ,
      2 * u * ((33 / 162 : ℝ) * f0 + (129 / 162 : ℝ) * f1) - u ^ 2 ≤
        (297475 / 297432 : ℝ) * ((34 / 163 : ℝ) * f0 ^ 2 + (129 / 163 : ℝ) * f1 ^ 2) := by
    intro f0 f1 u
    have hsos : (297475 / 297432 : ℝ) * ((34 / 163 : ℝ) * f0 ^ 2 + (129 / 163 : ℝ) * f1 ^ 2) -
        (2 * u * ((33 / 162 : ℝ) * f0 + (129 / 162 : ℝ) * f1) - u ^ 2) =
        ((33 / 162 : ℝ) * f0 + (129 / 162 : ℝ) * f1 - u) ^ 2 +
          (43 / 297432 : ℝ) * (34 * f0 - 33 * f1) ^ 2 := by ring
    have hnn : 0 ≤ ((33 / 162 : ℝ) * f0 + (129 / 162 : ℝ) * f1 - u) ^ 2 +
        (43 / 297432 : ℝ) * (34 * f0 - 33 * f1) ^ 2 := by positivity
    linarith
  have hs0 := mul_le_mul_of_nonneg_left (hslice f00 f01 u0) (by norm_num : (0 : ℝ) ≤ 33 / 156)
  have hs1 := mul_le_mul_of_nonneg_left (hslice f10 f11 u1) (by norm_num : (0 : ℝ) ≤ 123 / 156)
  have hnn0 : 0 ≤ (34 / 163 : ℝ) * f00 ^ 2 + (129 / 163 : ℝ) * f01 ^ 2 := by positivity
  unfold twoBand34PrimeReturn twoBand34DepthZeroOrd
  linarith

private lemma untitledOne_slice_sos_0 (t u v : ℝ) :
    2 * u * (33 / 162 : ℝ) * t - (1 / 5 : ℝ) * u ^ 2 ≤
      (156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (34 / 163 : ℝ) *
        tiltedTwoSquareCost 1 0 t (t - u) v := by
  by_cases h0 : t ^ 2 + (t - u) ^ 2 = 0
  · have ht : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg (t - u)]
    have hu : u = 0 := by subst ht; nlinarith [sq_nonneg u]
    subst ht; subst hu
    unfold tiltedTwoSquareCost; norm_num
  · have hpos : 0 < t ^ 2 + (t - u) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hq : t ^ 4 / (t ^ 2 + (t - u) ^ 2) ≤ tiltedTwoSquareCost 1 0 t (t - u) v := by
      unfold tiltedTwoSquareCost
      simpa [one_mul, zero_mul, sub_zero] using levelOne_ge_quartic_ratio hpos v
    have hmul := mul_le_mul_of_nonneg_left hq
      (show (0 : ℝ) ≤ (156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (34 / 163 : ℝ) by positivity)
    refine le_trans ?_ hmul
    have hdiv : (156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (34 / 163 : ℝ) *
        (t ^ 4 / (t ^ 2 + (t - u) ^ 2)) =
        ((156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (34 / 163 : ℝ) * t ^ 4) /
          (t ^ 2 + (t - u) ^ 2) := by ring
    rw [hdiv, le_div_iff₀ hpos]
    have hsos : (156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (34 / 163 : ℝ) * t ^ 4 -
        (2 * u * (33 / 162 : ℝ) * t - (1 / 5 : ℝ) * u ^ 2) * (t ^ 2 + (t - u) ^ 2) =
        (3344172 / 15994375 : ℝ) *
            (t ^ 2 - (175938125 / 90292644 : ℝ) * t * u +
              (518520049 / 564329025 : ℝ) * u ^ 2) ^ 2 +
          (35819049216902927 / 974817725317312500 : ℝ) *
            (t - (28627745362746250 / 35819049216902927 : ℝ) * u) ^ 2 * u ^ 2 +
          (108859313454980325820322 / 9667743277251404582476171875 : ℝ) * u ^ 4 := by ring
    have hnn : 0 ≤ (3344172 / 15994375 : ℝ) *
          (t ^ 2 - (175938125 / 90292644 : ℝ) * t * u +
            (518520049 / 564329025 : ℝ) * u ^ 2) ^ 2 +
        (35819049216902927 / 974817725317312500 : ℝ) *
          (t - (28627745362746250 / 35819049216902927 : ℝ) * u) ^ 2 * u ^ 2 +
        (108859313454980325820322 / 9667743277251404582476171875 : ℝ) * u ^ 4 := by positivity
    linarith

private lemma untitledOne_slice_sos_1 (t u v : ℝ) :
    2 * u * (129 / 162 : ℝ) * t - (4 / 5 : ℝ) * u ^ 2 ≤
      (156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (129 / 163 : ℝ) *
        tiltedTwoSquareCost 1 0 t (t - u) v := by
  by_cases h0 : t ^ 2 + (t - u) ^ 2 = 0
  · have ht : t = 0 := by nlinarith [sq_nonneg t, sq_nonneg (t - u)]
    have hu : u = 0 := by subst ht; nlinarith [sq_nonneg u]
    subst ht; subst hu
    unfold tiltedTwoSquareCost; norm_num
  · have hpos : 0 < t ^ 2 + (t - u) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm h0)
    have hq : t ^ 4 / (t ^ 2 + (t - u) ^ 2) ≤ tiltedTwoSquareCost 1 0 t (t - u) v := by
      unfold tiltedTwoSquareCost
      simpa [one_mul, zero_mul, sub_zero] using levelOne_ge_quartic_ratio hpos v
    have hmul := mul_le_mul_of_nonneg_left hq
      (show (0 : ℝ) ≤ (156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (129 / 163 : ℝ) by positivity)
    refine le_trans ?_ hmul
    have hdiv : (156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (129 / 163 : ℝ) *
        (t ^ 4 / (t ^ 2 + (t - u) ^ 2)) =
        ((156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (129 / 163 : ℝ) * t ^ 4) /
          (t ^ 2 + (t - u) ^ 2) := by ring
    rw [hdiv, le_div_iff₀ hpos]
    have hsos : (156 / 157 : ℝ) * (10088 / 10000 : ℝ) * (129 / 163 : ℝ) * t ^ 4 -
        (2 * u * (129 / 162 : ℝ) * t - (4 / 5 : ℝ) * u ^ 2) * (t ^ 2 + (t - u) ^ 2) =
        (12688182 / 15994375 : ℝ) *
            (t ^ 2 - (15994375 / 7966998 : ℝ) * t * u +
              (820799677 / 829895625 : ℝ) * u ^ 2) ^ 2 +
          (40295663094613289 / 2150333217611718750 : ℝ) *
            (t - (45499069951730625 / 40295663094613289 : ℝ) * u) ^ 2 * u ^ 2 +
          (510048310546259711161690171 / 4531668373187616264253417968750 : ℝ) * u ^ 4 := by ring
    have hnn : 0 ≤ (12688182 / 15994375 : ℝ) *
          (t ^ 2 - (15994375 / 7966998 : ℝ) * t * u +
            (820799677 / 829895625 : ℝ) * u ^ 2) ^ 2 +
        (40295663094613289 / 2150333217611718750 : ℝ) *
          (t - (45499069951730625 / 40295663094613289 : ℝ) * u) ^ 2 * u ^ 2 +
        (510048310546259711161690171 / 4531668373187616264253417968750 : ℝ) * u ^ 4 := by positivity
    linarith

/-- **Universal Upper Bound Over ALL Untitled Level-1 Configurations `(F', U', V')` (`w = 0`)**:
For **every** `(f00, f01, f10, f11) ∈ ℝ⁴`, **every** `157`-measurable `(u0, u1) ∈ ℝ²`, and
**every** 4-state probe `(v00, v01, v10, v11) ∈ ℝ⁴` (even an unconstrained oracle probe seeing both
bands!), the untitled Level-1 prime-to-ordinary ratio is strictly bounded above by
`10088 / 10000 = 1.0088`. -/
theorem twoBand34_primeReturn_le_untitledOne_universal
    (f00 f01 f10 f11 u0 u1 v00 v01 v10 v11 : ℝ) :
    twoBand34PrimeReturn f00 f01 f10 f11 u0 u1 ≤
      (10088 / 10000 : ℝ) *
        twoBand34UntitledOneOrd f00 f01 f10 f11 u0 u1 v00 v01 v10 v11 := by
  have ha0 := add_le_add (untitledOne_slice_sos_0 f00 u0 v00) (untitledOne_slice_sos_1 f01 u0 v01)
  have ha1 := add_le_add (untitledOne_slice_sos_0 f10 u1 v10) (untitledOne_slice_sos_1 f11 u1 v11)
  have hnn0 : 0 ≤ (34 / 163 : ℝ) * tiltedTwoSquareCost 1 0 f00 (f00 - u0) v00 +
      (129 / 163 : ℝ) * tiltedTwoSquareCost 1 0 f01 (f01 - u0) v01 := by
    have := tiltedTwoSquareCost_nonneg 1 0 f00 (f00 - u0) v00
    have := tiltedTwoSquareCost_nonneg 1 0 f01 (f01 - u0) v01
    positivity
  unfold twoBand34PrimeReturn twoBand34UntitledOneOrd
  linarith

/-- Concrete admissible `TotalModulusWellFormed` outer weight
`F = (11/20)(1 - S_157) + (9/20)(1 - S_157)(1 - S_163)` (`tupleLcm ≤ 157 * 163 = 25591`). -/
noncomputable def tiltedWitness34Outer : DivisorExpr 34 :=
  let EA := DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (bandDivisorExpr 34 157)
  let EB := DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (bandDivisorExpr 34 163)
  DivisorExpr.linComb (11 / 20) (9 / 20) EA (DivisorExpr.mul EA EB)

/-- Concrete admissible `TotalModulusWellFormed` inner weight `U = 1 - S_157` (`tupleLcm ≤ 157`). -/
def tiltedWitness34Inner : DivisorExpr 34 :=
  DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (bandDivisorExpr 34 157)

/-- Concrete admissible `TotalModulusWellFormed` short probe `V = (-27/20) S_163` (`tupleLcm ≤ 163`). -/
noncomputable def tiltedWitness34Probe : DivisorExpr 34 :=
  DivisorExpr.linComb 0 (-27 / 20) (DivisorExpr.const 0) (bandDivisorExpr 34 163)

/-- **`{157, 163}` Four-State Band Model Budget Certification & Separation**:
1. `tiltedWitness34Inner` satisfies prime-side inner cap `TotalModulusWellFormed 210 157` (`L_U = 157`),
   `tiltedWitness34Outer` satisfies `TotalModulusWellFormed 210 25591` (`L_F = 157 * 163`), and
   `tiltedWitness34Probe` satisfies `TotalModulusWellFormed 210 163` (`L_V = 163`).
2. Within the `{157, 163}` four-state band model (`U'` `157`-state measurable), at Pythagorean tilt
   `(u, w) = (3 / 5, -4 / 5)` (`(3/5)^2 + (-4/5)^2 = 1`), the witness achieves prime-to-ordinary
   ratio `3134897500 / 3098321109 > 10118 / 10000`, strictly exceeding the four-state Depth-0
   supremum (`46703575 / 46399392 ≈ 1.006556`) and four-state untitled Level-1 ceiling
   (`≤ 10088 / 10000 = 1.008800`). -/
theorem twoBand34_tiltedOne_witness_beats_all_untitledOne_and_depthZero :
    DivisorExpr.TotalModulusWellFormed 210 157 tiltedWitness34Inner ∧
    DivisorExpr.TotalModulusWellFormed 210 25591 tiltedWitness34Outer ∧
    DivisorExpr.TotalModulusWellFormed 210 163 tiltedWitness34Probe ∧
    ((3 / 5 : ℝ) ^ 2 + (-4 / 5 : ℝ) ^ 2 = 1) ∧
    (46703575 / 46399392 : ℝ) < 10088 / 10000 ∧
    (10088 / 10000 : ℝ) < 10118 / 10000 ∧
    (10118 / 10000 : ℝ) *
        twoBand34TiltedOneOrd (3 / 5) (-4 / 5) 0 0 (11 / 20) 1 0 1 (-27 / 20) 0 (-27 / 20) 0 <
      twoBand34PrimeReturn 0 0 (11 / 20) 1 0 1 := by
  have hw157 : DivisorExpr.TotalModulusWellFormed 210 157 (bandDivisorExpr 34 157) :=
    totalModulusWellFormed_bandDivisorExpr (by norm_num) (by decide)
  have hw163 : DivisorExpr.TotalModulusWellFormed 210 163 (bandDivisorExpr 34 163) :=
    totalModulusWellFormed_bandDivisorExpr (by norm_num) (by decide)
  have hwA : DivisorExpr.TotalModulusWellFormed 210 157 tiltedWitness34Inner := by
    unfold tiltedWitness34Inner
    exact DivisorExpr.totalModulusWellFormed_mono
      (DivisorExpr.totalModulusWellFormed_linComb 1 (-1)
        (DivisorExpr.totalModulusWellFormed_const 210 1) hw157)
      (by norm_num)
  have hwB : DivisorExpr.TotalModulusWellFormed 210 163
      (DivisorExpr.linComb 1 (-1) (DivisorExpr.const 1) (bandDivisorExpr 34 163)) :=
    DivisorExpr.totalModulusWellFormed_mono
      (DivisorExpr.totalModulusWellFormed_linComb 1 (-1)
        (DivisorExpr.totalModulusWellFormed_const 210 1) hw163)
      (by norm_num)
  have hwF : DivisorExpr.TotalModulusWellFormed 210 25591 tiltedWitness34Outer := by
    unfold tiltedWitness34Outer
    exact DivisorExpr.totalModulusWellFormed_mono
      (DivisorExpr.totalModulusWellFormed_linComb (11 / 20) (9 / 20)
        hwA (DivisorExpr.totalModulusWellFormed_mul hwA hwB))
      (by norm_num)
  have hwV : DivisorExpr.TotalModulusWellFormed 210 163 tiltedWitness34Probe := by
    unfold tiltedWitness34Probe
    exact DivisorExpr.totalModulusWellFormed_mono
      (DivisorExpr.totalModulusWellFormed_linComb 0 (-27 / 20)
        (DivisorExpr.totalModulusWellFormed_const 210 0) hw163)
      (by norm_num)
  refine ⟨hwA, hwF, hwV, by norm_num, by norm_num, by norm_num, ?_⟩
  unfold twoBand34TiltedOneOrd twoBand34PrimeReturn tiltedTwoSquareCost
  norm_num

end TruthMines.TwinPrimeParityBarrier
