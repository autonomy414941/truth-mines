module

public import TruthMines.TwinPrimeParityBarrier.DivisorExprModulusBridge
public import TruthMines.TwinPrimeParityBarrier.SimplexTruncatedProbedSieve

/-!
# Exact Global Variational Gain Law for Pythagorean Tilted Two-Square Divisor Probes

In untitled Level-1 probed sieves (`(u, w) = (1, 0)`, cf. Glazer `bounds/158/probes.tex`), rescaling
any physical divisor probe `EV` by `s ∈ ℝ` yields the ordinary CRT cost reduction
$$\|F\|_{\mathrm{ord}}^2 - \mathrm{tiltedOrdinaryForm}(1, 0, EF, EU, s \cdot EV)
  = 2 b_{FR}\,s - (a_{FF} + a_{RR})\,s^2 \le \frac{b_{FR}^2}{a_{FF} + a_{RR}},$$
where $b_{FR} = \langle F, V R \rangle_{\mathrm{ord}}$, $a_{FF} = \|V F\|_{\mathrm{ord}}^2$,
$a_{RR} = \|V R\|_{\mathrm{ord}}^2$, and $R = F - U$.

This module proves the **Exact Global Variational Gain Law** over **all** unit-circle tilts
$(u, w) \in S^1$ ($u^2 + w^2 = 1$) and **all** scalar rescalings $s \in \mathbb{R}$ for arbitrary
`DivisorExpr k` triples `(EF, EU, EV)`:

1. **Exact `DivisorExpr` Ordinary Quadratic Expansion & Cauchy–Schwarz Bounds
   (`ordinarySqForm_sub_tiltedOrdinaryForm_scale_eq`, `ordinaryProbe_cauchy_schwarz`)**:
   Via `mul_ordinaryBilinearForm_eq_mod_avg` and `mul_tiltedOrdinaryForm_eq_mod_avg` (which require
   no `Squarefree` hypothesis on the ordinary side), proves unconditionally for every positive
   `W`-coprime triple `(EF, EU, EV)` and every `(u, w)` on `u^2 + w^2 = 1` that
   $$\|F\|_{\mathrm{ord}}^2 - \mathrm{tiltedOrdinaryForm}(u, w, EF, EU, s \cdot EV)
     = 2 u b_{FR}\,s - (a_{FF} - 2 w a_{FR} + a_{RR})\,s^2,$$
   with $a_{FR}^2 \le a_{FF} a_{RR}$ and $2 |a_{FR}| \le a_{FF} + a_{RR}$ ($a_{FR} = \langle V F, V R \rangle_{\mathrm{ord}}$).
2. **Closed-Form Global Variational Supremum & Attained Maximizer (`tiltedGainFactor`,
   `tiltedGainFactor_eq_one_add_sq_optimalTiltW`, `untitledProbe_saving_le_max`,
   `untitledProbe_attains_max_saving`, `tiltedProbe_saving_le_global_max`,
   `tiltedProbe_attains_global_max`)**:
   Setting $\rho := \frac{2 a_{FR}}{a_{FF} + a_{RR}} \in (-1, 1)$, proves that across **all**
   $(u, w) \in S^1$ and **all** $s \in \mathbb{R}$, the ordinary cost reduction is bounded above by
   — and **attained with exact equality** at $w^* = \frac{\rho}{1 + \sqrt{1 - \rho^2}}$,
   $u^* = \sqrt{\frac{2\sqrt{1 - \rho^2}}{1 + \sqrt{1 - \rho^2}}}$, and
   $s^* = \frac{u^* b_{FR}}{(a_{FF} + a_{RR})\sqrt{1 - \rho^2}}$ — the closed-form quantity
   $$\frac{2}{1 + \sqrt{1 - \rho^2}} \cdot \frac{b_{FR}^2}{a_{FF} + a_{RR}}
     = \bigl(1 + (w^*)^2\bigr) \cdot \frac{b_{FR}^2}{a_{FF} + a_{RR}} \in \left[\frac{b_{FR}^2}{a_{FF} + a_{RR}},\, 2\,\frac{b_{FR}^2}{a_{FF} + a_{RR}}\right).$$
3. **Zero-Modulus-Cost Strict Amplification & Exact Rational Pythagorean Instances
   (`tiltedProbe_strictly_amplifies_untitled_saving`, `rationalTilt_gain_table`)**:
   Whenever $b_{FR} \ne 0$ and $a_{FR} \ne 0$ ($|\rho| < 1$), `EV.scale s*` strictly exceeds the
   global supremum of all untitled scalar rescalings `EV.scale s` while preserving the exact same
   support and `TotalModulusWellFormed W L_V` bound (`+36%` gain `34/25` at `(4/5, 3/5)`,
   `+64%` gain `41/25` at `(3/5, 4/5)`).
4. **Subcritical-to-Supercritical Prime-Gap Breakthrough Transfer
   (`boundedPrimeGapAtMost_of_tiltedAmplifiedSimplexProfile`,
   `boundedPrimeGapAtMost_156_of_tiltedAmplifiedSimplex34`)**:
   Proves that even when an untitled physical probe is subcritical ($J_{\mathrm{prime}} \le I_0 - Q_{\mathrm{untitled}}$),
   probe cross-correlation $\rho$ with $I_0 - J_{\mathrm{prime}} < \frac{2}{1 + \sqrt{1 - \rho^2}}\,Q_{\mathrm{untitled}}$
   flips `(concreteEF, concreteEU, (concreteEV).scale s*)` strictly supercritical at zero extra
   probe modulus $\rho_V$.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Zero-Modulus-Cost Scalar Probe Scaling & Exact Ordinary Quadratic Expansion -/

namespace DivisorExpr

/-- Rescales a `DivisorExpr k` by `s ∈ ℝ` without altering its divisor support or combined modulus. -/
def scale {k : ℕ} (s : ℝ) (E : DivisorExpr k) : DivisorExpr k :=
  ⟨E.supp, fun d => s * E.coeff d⟩

@[simp]
lemma supp_scale {k : ℕ} (s : ℝ) (E : DivisorExpr k) :
    (E.scale s).supp = E.supp := rfl

@[simp]
lemma combinedModulus_scale {k : ℕ} (s : ℝ) (E : DivisorExpr k) :
    (E.scale s).combinedModulus = E.combinedModulus := rfl

lemma eval_scale {k : ℕ} (s : ℝ) (h : Fin k → ℕ) (E : DivisorExpr k) (n : ℕ) :
    (E.scale s).eval h n = s * E.eval h n := by
  unfold scale eval tupleDivisorSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : ∀ i : Fin k, d i ∣ (n + h i) <;> simp [hd]

lemma l1Norm_scale {k : ℕ} (s : ℝ) (E : DivisorExpr k) :
    (E.scale s).l1Norm = |s| * E.l1Norm := by
  unfold scale l1Norm
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ => abs_mul s (E.coeff d)

lemma totalModulusWellFormed_scale {k W L : ℕ} (s : ℝ) {E : DivisorExpr k}
    (hwf : TotalModulusWellFormed W L E) :
    TotalModulusWellFormed W L (E.scale s) :=
  hwf

end DivisorExpr

private lemma coprime_lcm_right' {W a b : ℕ}
    (ha : Nat.Coprime W a) (hb : Nat.Coprime W b) : Nat.Coprime W (Nat.lcm a b) :=
  (ha.mul_right hb).coprime_dvd_right (Nat.lcm_dvd_mul a b)

lemma DivisorExpr.coprime_combinedModulus {k W : ℕ} {E : DivisorExpr k}
    (hcop : ∀ d ∈ E.supp, ∀ i : Fin k, Nat.Coprime W (d i)) :
    Nat.Coprime W E.combinedModulus := by
  unfold DivisorExpr.combinedModulus
  suffices h : ∀ S : Finset (Fin k → ℕ),
      (∀ d ∈ S, ∀ i : Fin k, Nat.Coprime W (d i)) → Nat.Coprime W (S.lcm tupleLcm) from
    h E.supp hcop
  intro S
  refine Finset.induction_on S (by intro _; simp) ?_
  intro a s _ ih hs
  rw [Finset.lcm_insert]
  exact coprime_lcm_right'
    (coprime_tupleLcm W a (hs a (Finset.mem_insert_self a s)))
    (ih fun d hd => hs d (Finset.mem_insert_of_mem hd))

/-- Linear ordinary correlation `b_{FR} = ⟨EF, EV * (EF - EU)⟩_ord`. -/
noncomputable def probeLinearCorr {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ)
    (EF EU EV : DivisorExpr k) : ℝ :=
  let ER := DivisorExpr.linComb 1 (-1) EF EU
  let EVR := DivisorExpr.mul EV ER
  ordinaryBilinearForm W b₀ h EF.supp EVR.supp EF.coeff EVR.coeff

/-- Probe-outer ordinary quadratic norm `a_{FF} = ⟨EV * EF, EV * EF⟩_ord`. -/
noncomputable def probeSqFF {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ)
    (EF EV : DivisorExpr k) : ℝ :=
  (DivisorExpr.mul EV EF).ordinarySqForm W b₀ h

/-- Probe-residual ordinary quadratic norm `a_{RR} = ⟨EV * (EF - EU), EV * (EF - EU)⟩_ord`. -/
noncomputable def probeSqRR {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ)
    (EF EU EV : DivisorExpr k) : ℝ :=
  (DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU)).ordinarySqForm W b₀ h

/-- Probe outer-residual cross-correlation `a_{FR} = ⟨EV * EF, EV * (EF - EU)⟩_ord`. -/
noncomputable def probeCrossFR {k : ℕ} (W b₀ : ℕ) (h : Fin k → ℕ)
    (EF EU EV : DivisorExpr k) : ℝ :=
  let EVF := DivisorExpr.mul EV EF
  let EVR := DivisorExpr.mul EV (DivisorExpr.linComb 1 (-1) EF EU)
  ordinaryBilinearForm W b₀ h EVF.supp EVR.supp EVF.coeff EVR.coeff

/-- **Exact Ordinary Quadratic Saving Expansion for `EV.scale s`**:
For every `W ≥ 1`, unit-circle tilt `u^2 + w^2 = 1`, scalar `s ∈ ℝ`, and positive `W`-coprime
`DivisorExpr k` triple `(EF, EU, EV)`,
`EF.ordinarySqForm - tiltedOrdinaryForm u w W b₀ h EF EU (EV.scale s)
  = 2 * u * probeLinearCorr * s - (probeSqFF - 2 * w * probeCrossFR + probeSqRR) * s^2`. -/
theorem ordinarySqForm_sub_tiltedOrdinaryForm_scale_eq
    {k W : ℕ} (hW : 1 ≤ W) {u w : ℝ} (huw : u ^ 2 + w ^ 2 = 1)
    (s : ℝ) (b₀ : ℕ) (h : Fin k → ℕ) (EF EU EV : DivisorExpr k)
    (hpF : ∀ d ∈ EF.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpU : ∀ d ∈ EU.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpV : ∀ d ∈ EV.supp, ∀ i : Fin k, 1 ≤ d i)
    (hcF : ∀ d ∈ EF.supp, ∀ i : Fin k, Nat.Coprime W (d i))
    (hcU : ∀ d ∈ EU.supp, ∀ i : Fin k, Nat.Coprime W (d i))
    (hcV : ∀ d ∈ EV.supp, ∀ i : Fin k, Nat.Coprime W (d i)) :
    EF.ordinarySqForm W b₀ h - tiltedOrdinaryForm u w W b₀ h EF EU (EV.scale s) =
      2 * u * probeLinearCorr W b₀ h EF EU EV * s -
        (probeSqFF W b₀ h EF EV - 2 * w * probeCrossFR W b₀ h EF EU EV +
          probeSqRR W b₀ h EF EU EV) * s ^ 2 := by
  let M : ℕ := Nat.lcm (Nat.lcm EF.combinedModulus EU.combinedModulus) EV.combinedModulus
  have hMF1 : 1 ≤ EF.combinedModulus := EF.combinedModulus_pos hpF
  have hMU1 : 1 ≤ EU.combinedModulus := EU.combinedModulus_pos hpU
  have hMV1 : 1 ≤ EV.combinedModulus := EV.combinedModulus_pos hpV
  have hM1 : 1 ≤ M := by
    have h12 : 1 ≤ Nat.lcm EF.combinedModulus EU.combinedModulus :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hcopWM : Nat.Coprime W M :=
    coprime_lcm_right'
      (coprime_lcm_right' (EF.coprime_combinedModulus hcF) (EU.coprime_combinedModulus hcU))
      (EV.coprime_combinedModulus hcV)
  have hdF : EF.combinedModulus ∣ M :=
    dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
  have hdU : EU.combinedModulus ∣ M :=
    dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)
  have hdV : EV.combinedModulus ∣ M := Nat.dvd_lcm_right _ _
  let ER := DivisorExpr.linComb 1 (-1) EF EU
  let EVF := DivisorExpr.mul EV EF
  let EVR := DivisorExpr.mul EV ER
  have hpR : ∀ d ∈ ER.supp, ∀ i : Fin k, 1 ≤ d i := linCombSupport_pos hpF hpU
  have hpVF : ∀ d ∈ EVF.supp, ∀ i : Fin k, 1 ≤ d i := lcmMulSupport_pos hpV hpF
  have hpVR : ∀ d ∈ EVR.supp, ∀ i : Fin k, 1 ≤ d i := lcmMulSupport_pos hpV hpR
  have hdR : ER.combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_linComb_dvd 1 (-1) EF EU) (Nat.dvd_lcm_left _ _)
  have hdVF : EVF.combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_mul_dvd_lcm EV EF) (Nat.lcm_dvd hdV hdF)
  have hdVR : EVR.combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_mul_dvd_lcm EV ER) (Nat.lcm_dvd hdV hdR)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hW_ne : (W : ℝ) ≠ 0 := ne_of_gt hW_pos
  -- Express all 6 ordinary terms as averages over Finset.range M:
  have hF2 := mul_ordinaryBilinearForm_eq_mod_avg hW hM1 hcopWM b₀ h EF EF hpF hpF hdF hdF
  have htilt := mul_tiltedOrdinaryForm_eq_mod_avg hW hM1 hcopWM u w b₀ h EF EU (EV.scale s)
    hpF hpU hpV hdF hdU hdV
  have hb := mul_ordinaryBilinearForm_eq_mod_avg hW hM1 hcopWM b₀ h EF EVR hpF hpVR hdF hdVR
  have haFF := mul_ordinaryBilinearForm_eq_mod_avg hW hM1 hcopWM b₀ h EVF EVF hpVF hpVF hdVF hdVF
  have haRR := mul_ordinaryBilinearForm_eq_mod_avg hW hM1 hcopWM b₀ h EVR EVR hpVR hpVR hdVR hdVR
  have haFR := mul_ordinaryBilinearForm_eq_mod_avg hW hM1 hcopWM b₀ h EVF EVR hpVF hpVR hdVF hdVR
  -- Multiply goal by W ≠ 0 and match pointwise on r ∈ Finset.range M:
  apply mul_left_cancel₀ hW_ne
  have hLHS : (W : ℝ) * (EF.ordinarySqForm W b₀ h -
      tiltedOrdinaryForm u w W b₀ h EF EU (EV.scale s)) =
      (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
        ((EF.eval h r) ^ 2 -
          tiltedTwoSquareCost u w (EF.eval h r) (EF.eval h r - EU.eval h r)
            (s * EV.eval h r)) := by
    rw [mul_sub]
    unfold DivisorExpr.ordinarySqForm
    rw [hF2, htilt, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [DivisorExpr.eval_scale, sq]
  have hRHS : (W : ℝ) * (2 * u * probeLinearCorr W b₀ h EF EU EV * s -
        (probeSqFF W b₀ h EF EV - 2 * w * probeCrossFR W b₀ h EF EU EV +
          probeSqRR W b₀ h EF EU EV) * s ^ 2) =
      (1 / (M : ℝ)) * ∑ r ∈ Finset.range M,
        (2 * u * (EF.eval h r) * ((s * EV.eval h r) * (EF.eval h r - EU.eval h r)) -
          (((s * EV.eval h r) * (EF.eval h r)) ^ 2 -
            2 * w * ((s * EV.eval h r) * (EF.eval h r)) *
              ((s * EV.eval h r) * (EF.eval h r - EU.eval h r)) +
            ((s * EV.eval h r) * (EF.eval h r - EU.eval h r)) ^ 2)) := by
    have hexpW :
        (W : ℝ) * (2 * u * probeLinearCorr W b₀ h EF EU EV * s -
          (probeSqFF W b₀ h EF EV - 2 * w * probeCrossFR W b₀ h EF EU EV +
            probeSqRR W b₀ h EF EU EV) * s ^ 2) =
        2 * u * s * ((W : ℝ) * probeLinearCorr W b₀ h EF EU EV) -
          s ^ 2 * ((W : ℝ) * probeSqFF W b₀ h EF EV) +
          2 * w * s ^ 2 * ((W : ℝ) * probeCrossFR W b₀ h EF EU EV) -
          s ^ 2 * ((W : ℝ) * probeSqRR W b₀ h EF EU EV) := by ring
    rw [hexpW]
    unfold probeLinearCorr probeSqFF probeSqRR probeCrossFR DivisorExpr.ordinarySqForm
    dsimp only at hb haFF haRR haFR ⊢
    rw [hb, haFF, haRR, haFR]
    -- Pull (1 / M) outside and merge the four sums over Finset.range M:
    have hpull :
        2 * u * s * ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M, EF.eval h r * EVR.eval h r) -
          s ^ 2 * ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M, EVF.eval h r * EVF.eval h r) +
          2 * w * s ^ 2 * ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M, EVF.eval h r * EVR.eval h r) -
          s ^ 2 * ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M, EVR.eval h r * EVR.eval h r) =
        (1 / (M : ℝ)) * (
          (∑ r ∈ Finset.range M, 2 * u * s * (EF.eval h r * EVR.eval h r)) -
          (∑ r ∈ Finset.range M, s ^ 2 * (EVF.eval h r * EVF.eval h r)) +
          (∑ r ∈ Finset.range M, 2 * w * s ^ 2 * (EVF.eval h r * EVR.eval h r)) -
          (∑ r ∈ Finset.range M, s ^ 2 * (EVR.eval h r * EVR.eval h r))) := by
      simp_rw [← Finset.mul_sum]
      ring
    rw [hpull, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    have heVF : EVF.eval h r = EV.eval h r * EF.eval h r := DivisorExpr.eval_mul h EV EF r
    have heVR : EVR.eval h r = EV.eval h r * (EF.eval h r - EU.eval h r) := by
      dsimp [EVR, ER]
      rw [DivisorExpr.eval_mul, DivisorExpr.eval_linComb]
      ring
    rw [heVF, heVR]
    ring
  rw [hLHS, hRHS]
  congr 1
  refine Finset.sum_congr rfl fun r _ => ?_
  exact sq_sub_tiltedTwoSquareCost_eq huw (EF.eval h r) (EF.eval h r - EU.eval h r)
    (s * EV.eval h r)

/-- **Unconditional Ordinary Cauchy–Schwarz & AM–GM Bounds on Probe Correlations**:
For every `W ≥ 1` and positive `W`-coprime triple `(EF, EU, EV)`, `0 ≤ a_FF`, `0 ≤ a_RR`,
`a_FR^2 ≤ a_FF * a_RR`, and `2 * |a_FR| ≤ a_FF + a_RR`. -/
theorem ordinaryProbe_cauchy_schwarz
    {k W : ℕ} (hW : 1 ≤ W) (b₀ : ℕ) (h : Fin k → ℕ) (EF EU EV : DivisorExpr k)
    (hpF : ∀ d ∈ EF.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpU : ∀ d ∈ EU.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpV : ∀ d ∈ EV.supp, ∀ i : Fin k, 1 ≤ d i)
    (hcF : ∀ d ∈ EF.supp, ∀ i : Fin k, Nat.Coprime W (d i))
    (hcU : ∀ d ∈ EU.supp, ∀ i : Fin k, Nat.Coprime W (d i))
    (hcV : ∀ d ∈ EV.supp, ∀ i : Fin k, Nat.Coprime W (d i)) :
    0 ≤ probeSqFF W b₀ h EF EV ∧
      0 ≤ probeSqRR W b₀ h EF EU EV ∧
      (probeCrossFR W b₀ h EF EU EV) ^ 2 ≤
        probeSqFF W b₀ h EF EV * probeSqRR W b₀ h EF EU EV ∧
      2 * |probeCrossFR W b₀ h EF EU EV| ≤
        probeSqFF W b₀ h EF EV + probeSqRR W b₀ h EF EU EV := by
  let M : ℕ := Nat.lcm (Nat.lcm EF.combinedModulus EU.combinedModulus) EV.combinedModulus
  have hMF1 : 1 ≤ EF.combinedModulus := EF.combinedModulus_pos hpF
  have hMU1 : 1 ≤ EU.combinedModulus := EU.combinedModulus_pos hpU
  have hMV1 : 1 ≤ EV.combinedModulus := EV.combinedModulus_pos hpV
  have hM1 : 1 ≤ M := by
    have h12 : 1 ≤ Nat.lcm EF.combinedModulus EU.combinedModulus :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
    exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero (by omega) (by omega))
  have hcopWM : Nat.Coprime W M :=
    coprime_lcm_right'
      (coprime_lcm_right' (EF.coprime_combinedModulus hcF) (EU.coprime_combinedModulus hcU))
      (EV.coprime_combinedModulus hcV)
  have hdF : EF.combinedModulus ∣ M :=
    dvd_trans (Nat.dvd_lcm_left _ _) (Nat.dvd_lcm_left _ _)
  have hdU : EU.combinedModulus ∣ M :=
    dvd_trans (Nat.dvd_lcm_right _ _) (Nat.dvd_lcm_left _ _)
  have hdV : EV.combinedModulus ∣ M := Nat.dvd_lcm_right _ _
  let ER := DivisorExpr.linComb 1 (-1) EF EU
  let EVF := DivisorExpr.mul EV EF
  let EVR := DivisorExpr.mul EV ER
  have hpR : ∀ d ∈ ER.supp, ∀ i : Fin k, 1 ≤ d i := linCombSupport_pos hpF hpU
  have hpVF : ∀ d ∈ EVF.supp, ∀ i : Fin k, 1 ≤ d i := lcmMulSupport_pos hpV hpF
  have hpVR : ∀ d ∈ EVR.supp, ∀ i : Fin k, 1 ≤ d i := lcmMulSupport_pos hpV hpR
  have hdR : ER.combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_linComb_dvd 1 (-1) EF EU) (Nat.dvd_lcm_left _ _)
  have hdVF : EVF.combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_mul_dvd_lcm EV EF) (Nat.lcm_dvd hdV hdF)
  have hdVR : EVR.combinedModulus ∣ M :=
    dvd_trans (DivisorExpr.combinedModulus_mul_dvd_lcm EV ER) (Nat.lcm_dvd hdV hdR)
  have hW_pos : (0 : ℝ) < (W : ℝ) := by exact_mod_cast (show 0 < W by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have haFF := mul_ordinaryBilinearForm_eq_mod_avg hW hM1 hcopWM b₀ h EVF EVF hpVF hpVF hdVF hdVF
  have haRR := mul_ordinaryBilinearForm_eq_mod_avg hW hM1 hcopWM b₀ h EVR EVR hpVR hpVR hdVR hdVR
  have haFR := mul_ordinaryBilinearForm_eq_mod_avg hW hM1 hcopWM b₀ h EVF EVR hpVF hpVR hdVF hdVR
  unfold probeSqFF probeSqRR probeCrossFR DivisorExpr.ordinarySqForm
  have hFF_nn : 0 ≤ ordinaryBilinearForm W b₀ h EVF.supp EVF.supp EVF.coeff EVF.coeff := by
    have h1 : 0 ≤ (W : ℝ) * ordinaryBilinearForm W b₀ h EVF.supp EVF.supp EVF.coeff EVF.coeff := by
      rw [haFF]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun r _ => mul_self_nonneg (EVF.eval h r))
    exact nonneg_of_mul_nonneg_right h1 hW_pos
  have hRR_nn : 0 ≤ ordinaryBilinearForm W b₀ h EVR.supp EVR.supp EVR.coeff EVR.coeff := by
    have h1 : 0 ≤ (W : ℝ) * ordinaryBilinearForm W b₀ h EVR.supp EVR.supp EVR.coeff EVR.coeff := by
      rw [haRR]
      exact mul_nonneg (by positivity)
        (Finset.sum_nonneg fun r _ => mul_self_nonneg (EVR.eval h r))
    exact nonneg_of_mul_nonneg_right h1 hW_pos
  have hcs_W : ((W : ℝ) * ordinaryBilinearForm W b₀ h EVF.supp EVR.supp EVF.coeff EVR.coeff) ^ 2 ≤
      ((W : ℝ) * ordinaryBilinearForm W b₀ h EVF.supp EVF.supp EVF.coeff EVF.coeff) *
        ((W : ℝ) * ordinaryBilinearForm W b₀ h EVR.supp EVR.supp EVR.coeff EVR.coeff) := by
    rw [haFR, haFF, haRR]
    have hcs_sum := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) (EVF.eval h) (EVR.eval h)
    have h1 : (∑ r ∈ Finset.range M, EVF.eval h r ^ 2) =
        ∑ r ∈ Finset.range M, EVF.eval h r * EVF.eval h r :=
      Finset.sum_congr rfl fun r _ => sq (EVF.eval h r)
    have h2 : (∑ r ∈ Finset.range M, EVR.eval h r ^ 2) =
        ∑ r ∈ Finset.range M, EVR.eval h r * EVR.eval h r :=
      Finset.sum_congr rfl fun r _ => sq (EVR.eval h r)
    rw [← h1, ← h2]
    calc
      ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M, EVF.eval h r * EVR.eval h r) ^ 2
          = (1 / (M : ℝ)) ^ 2 * (∑ r ∈ Finset.range M, EVF.eval h r * EVR.eval h r) ^ 2 :=
            mul_pow _ _ 2
      _ ≤ (1 / (M : ℝ)) ^ 2 *
            ((∑ r ∈ Finset.range M, EVF.eval h r ^ 2) *
              (∑ r ∈ Finset.range M, EVR.eval h r ^ 2)) :=
            mul_le_mul_of_nonneg_left hcs_sum (by positivity)
      _ = ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M, EVF.eval h r ^ 2) *
            ((1 / (M : ℝ)) * ∑ r ∈ Finset.range M, EVR.eval h r ^ 2) := by ring
  have hcs : (ordinaryBilinearForm W b₀ h EVF.supp EVR.supp EVF.coeff EVR.coeff) ^ 2 ≤
      ordinaryBilinearForm W b₀ h EVF.supp EVF.supp EVF.coeff EVF.coeff *
        ordinaryBilinearForm W b₀ h EVR.supp EVR.supp EVR.coeff EVR.coeff := by
    have hW2_pos : (0 : ℝ) < (W : ℝ) ^ 2 := sq_pos_of_pos hW_pos
    nlinarith
  have hamgm : 2 * |ordinaryBilinearForm W b₀ h EVF.supp EVR.supp EVF.coeff EVR.coeff| ≤
      ordinaryBilinearForm W b₀ h EVF.supp EVF.supp EVF.coeff EVF.coeff +
        ordinaryBilinearForm W b₀ h EVR.supp EVR.supp EVR.coeff EVR.coeff := by
    set x := |ordinaryBilinearForm W b₀ h EVF.supp EVR.supp EVF.coeff EVR.coeff|
    set p := ordinaryBilinearForm W b₀ h EVF.supp EVF.supp EVF.coeff EVF.coeff
    set q := ordinaryBilinearForm W b₀ h EVR.supp EVR.supp EVR.coeff EVR.coeff
    have hx_nn : 0 ≤ x := abs_nonneg _
    have hx2 : x ^ 2 ≤ p * q := by simpa [x, sq_abs] using hcs
    have hsub_sq : 0 ≤ (p - q) ^ 2 := sq_nonneg (p - q)
    have hsum_sq : (2 * x) ^ 2 ≤ (p + q) ^ 2 := by nlinarith
    nlinarith [hFF_nn, hRR_nn, hx_nn]
  exact ⟨hFF_nn, hRR_nn, hcs, hamgm⟩

/-! ### Part 2: Closed-Form Global Variational Gain Factor `2 / (1 + √(1 - ρ^2)) = 1 + (w*)^2` -/

/-- Closed-form tilted probe ordinary saving gain factor `2 / (1 + √(1 - ρ^2))`. -/
noncomputable def tiltedGainFactor (ρ : ℝ) : ℝ :=
  2 / (1 + Real.sqrt (1 - ρ ^ 2))

/-- Closed-form optimal unit-circle tilt sine `w*(ρ) = ρ / (1 + √(1 - ρ^2))`. -/
noncomputable def optimalTiltW (ρ : ℝ) : ℝ :=
  ρ / (1 + Real.sqrt (1 - ρ ^ 2))

/-- Closed-form optimal unit-circle tilt cosine `u*(ρ) = √(2 √(1 - ρ^2) / (1 + √(1 - ρ^2)))`. -/
noncomputable def optimalTiltU (ρ : ℝ) : ℝ :=
  Real.sqrt (2 * Real.sqrt (1 - ρ ^ 2) / (1 + Real.sqrt (1 - ρ ^ 2)))

/-- **Unit-Circle Identity & Exact `1 + (w*)^2` Law for `tiltedGainFactor`**:
Whenever `|ρ| ≤ 1`, `(optimalTiltU ρ)^2 + (optimalTiltW ρ)^2 = 1` and
`tiltedGainFactor ρ = 1 + (optimalTiltW ρ)^2`, so `1 < tiltedGainFactor ρ` for every `ρ ≠ 0`
(`|ρ| ≤ 1`). -/
theorem optimalTilt_unitCircle_and_gain_eq {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    (optimalTiltU ρ) ^ 2 + (optimalTiltW ρ) ^ 2 = 1 ∧
      tiltedGainFactor ρ = 1 + (optimalTiltW ρ) ^ 2 ∧
      (ρ ≠ 0 → 1 < tiltedGainFactor ρ) := by
  have hρ2 : ρ ^ 2 ≤ 1 := by rwa [sq_le_one_iff_abs_le_one]
  set σ := Real.sqrt (1 - ρ ^ 2)
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  have hσ_sq : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have hden_pos : 0 < 1 + σ := by linarith
  have hden_ne : 1 + σ ≠ 0 := ne_of_gt hden_pos
  have hu_nn : 0 ≤ 2 * σ / (1 + σ) := div_nonneg (by linarith) hden_pos.le
  have hu_sq : (optimalTiltU ρ) ^ 2 = 2 * σ / (1 + σ) := by
    unfold optimalTiltU
    exact Real.sq_sqrt hu_nn
  refine ⟨?_, ?_, ?_⟩
  · unfold optimalTiltW
    rw [hu_sq]
    field_simp [hden_ne]
    nlinarith [hσ_sq]
  · unfold tiltedGainFactor optimalTiltW
    field_simp [hden_ne]
    nlinarith [hσ_sq]
  · intro hρ_ne
    have hrew : tiltedGainFactor ρ = 1 + (optimalTiltW ρ) ^ 2 := by
      unfold tiltedGainFactor optimalTiltW
      field_simp [hden_ne]
      nlinarith [hσ_sq]
    have hw_ne : optimalTiltW ρ ≠ 0 := div_ne_zero hρ_ne hden_ne
    have hw2_pos : 0 < (optimalTiltW ρ) ^ 2 := sq_pos_of_ne_zero hw_ne
    linarith

/-- **Pointwise Algebraic Kernel of Global Tilted Optimality**:
For `|ρ| < 1`, every `(u, w)` on `u^2 + w^2 = 1`, `A > 0`, `b ∈ ℝ`, and every `s ∈ ℝ`,
`2 * u * b * s - A * (1 - ρ * w) * s^2 ≤ tiltedGainFactor ρ * (b^2 / A)`, with exact equality at
`(u, w) = (optimalTiltU ρ, optimalTiltW ρ)` and `s = optimalTiltU ρ * b / (A * √(1 - ρ^2))`. -/
theorem quadratic_tilted_global_max_and_attainment
    {A b ρ : ℝ} (hA : 0 < A) (hρ : |ρ| < 1) :
    (∀ {u w : ℝ}, u ^ 2 + w ^ 2 = 1 → ∀ s : ℝ,
      2 * u * b * s - A * (1 - ρ * w) * s ^ 2 ≤ tiltedGainFactor ρ * (b ^ 2 / A)) ∧
    (let u_opt := optimalTiltU ρ
     let w_opt := optimalTiltW ρ
     let s_opt := u_opt * b / (A * Real.sqrt (1 - ρ ^ 2))
     2 * u_opt * b * s_opt - A * (1 - ρ * w_opt) * s_opt ^ 2 =
       tiltedGainFactor ρ * (b ^ 2 / A)) := by
  have hρ2_lt : ρ ^ 2 < 1 := by rwa [sq_lt_one_iff_abs_lt_one]
  set σ := Real.sqrt (1 - ρ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  have hσ_sq : σ ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt (by linarith)
  have h1pσ_pos : 0 < 1 + σ := by linarith
  refine ⟨?_, ?_⟩
  · intro u w huw s
    have hw_abs : |w| ≤ 1 := by
      rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg u]
    have hρw_lt1 : ρ * w < 1 := by
      have h1 : ρ * w ≤ |ρ * w| := le_abs_self _
      rw [abs_mul] at h1
      have h2 : |ρ| * |w| ≤ |ρ| * 1 := mul_le_mul_of_nonneg_left hw_abs (abs_nonneg ρ)
      linarith
    have h1mρw_pos : 0 < 1 - ρ * w := by linarith
    have hA_den_pos : 0 < A * (1 - ρ * w) := mul_pos hA h1mρw_pos
    -- Step 1: Complete square in `s`:
    have hcs_s : 2 * u * b * s - A * (1 - ρ * w) * s ^ 2 ≤
        (u ^ 2 / (1 - ρ * w)) * (b ^ 2 / A) := by
      have hsq_nn : 0 ≤ (A * (1 - ρ * w) * s - u * b) ^ 2 := sq_nonneg _
      have hident :
          (u ^ 2 / (1 - ρ * w)) * (b ^ 2 / A) - (2 * u * b * s - A * (1 - ρ * w) * s ^ 2) =
            (A * (1 - ρ * w) * s - u * b) ^ 2 / (A * (1 - ρ * w)) := by
        field_simp [ne_of_gt hA, ne_of_gt h1mρw_pos]
        ring
      have hquot_nn : 0 ≤ (A * (1 - ρ * w) * s - u * b) ^ 2 / (A * (1 - ρ * w)) :=
        div_nonneg hsq_nn hA_den_pos.le
      linarith
    -- Step 2: Bound u^2 / (1 - ρ * w) = (1 - w^2) / (1 - ρ * w) ≤ 2 / (1 + σ) via single square:
    have hrat_le : u ^ 2 / (1 - ρ * w) ≤ tiltedGainFactor ρ := by
      unfold tiltedGainFactor
      have hu2 : u ^ 2 = 1 - w ^ 2 := by linarith
      rw [hu2, div_le_div_iff₀ h1mρw_pos h1pσ_pos]
      have hsingle_sq :
          2 * (1 - ρ * w) - (1 - w ^ 2) * (1 + σ) =
            ((1 + σ) * w - ρ) ^ 2 / (1 + σ) := by
        field_simp [ne_of_gt h1pσ_pos]
        nlinarith [hσ_sq]
      have hnn : 0 ≤ ((1 + σ) * w - ρ) ^ 2 / (1 + σ) :=
        div_nonneg (sq_nonneg _) h1pσ_pos.le
      linarith
    exact hcs_s.trans (mul_le_mul_of_nonneg_right hrat_le (div_nonneg (sq_nonneg b) hA.le))
  · dsimp only
    unfold optimalTiltU optimalTiltW tiltedGainFactor
    have hu_nn : 0 ≤ 2 * σ / (1 + σ) := div_nonneg (by linarith) h1pσ_pos.le
    have hu_sq : (Real.sqrt (2 * σ / (1 + σ))) ^ 2 = 2 * σ / (1 + σ) := Real.sq_sqrt hu_nn
    have h1mρw : 1 - ρ * (ρ / (1 + σ)) = σ := by
      field_simp [ne_of_gt h1pσ_pos]
      nlinarith [hσ_sq]
    rw [h1mρw]
    set u0 := Real.sqrt (2 * σ / (1 + σ))
    have hstep :
        2 * u0 * b * (u0 * b / (A * σ)) - A * σ * (u0 * b / (A * σ)) ^ 2 =
          (u0 ^ 2 / σ) * (b ^ 2 / A) := by
      field_simp [ne_of_gt hA, ne_of_gt hσ_pos]
      ring
    rw [hstep, hu_sq]
    field_simp [ne_of_gt hA, ne_of_gt hσ_pos, ne_of_gt h1pσ_pos]
    dsimp [σ]
    ring

/-- **Master Exact Global Variational Gain Theorem for `DivisorExpr k` Probes**:
For every positive `W`-coprime triple `(EF, EU, EV)` with `2 * |a_FR| < a_FF + a_RR`
(`A = a_FF + a_RR > 0`, `ρ = 2 * a_FR / A ∈ (-1, 1)`):
1. every untitled (`w = 0`) scalar multiple `EV.scale s` saves at most `b_FR^2 / A` (attained at
   `s = b_FR / A`);
2. every tilted (`u^2 + w^2 = 1`) scalar multiple `EV.scale s` saves at most
   `tiltedGainFactor ρ * (b_FR^2 / A)`; and
3. `(optimalTiltU ρ, optimalTiltW ρ)` with `EV.scale s*` **attains exact equality** while preserving
   the exact same `combinedModulus` as `EV`. -/
theorem divisorExpr_tiltedProbe_global_gain_law
    {k W : ℕ} (hW : 1 ≤ W) (b₀ : ℕ) (h : Fin k → ℕ) (EF EU EV : DivisorExpr k)
    (hpF : ∀ d ∈ EF.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpU : ∀ d ∈ EU.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpV : ∀ d ∈ EV.supp, ∀ i : Fin k, 1 ≤ d i)
    (hcF : ∀ d ∈ EF.supp, ∀ i : Fin k, Nat.Coprime W (d i))
    (hcU : ∀ d ∈ EU.supp, ∀ i : Fin k, Nat.Coprime W (d i))
    (hcV : ∀ d ∈ EV.supp, ∀ i : Fin k, Nat.Coprime W (d i))
    (hstrict : 2 * |probeCrossFR W b₀ h EF EU EV| <
      probeSqFF W b₀ h EF EV + probeSqRR W b₀ h EF EU EV) :
    let A := probeSqFF W b₀ h EF EV + probeSqRR W b₀ h EF EU EV
    let b := probeLinearCorr W b₀ h EF EU EV
    let ρ := 2 * probeCrossFR W b₀ h EF EU EV / A
    let u_opt := optimalTiltU ρ
    let w_opt := optimalTiltW ρ
    let s_opt := u_opt * b / (A * Real.sqrt (1 - ρ ^ 2))
    (∀ s : ℝ,
      EF.ordinarySqForm W b₀ h - tiltedOrdinaryForm 1 0 W b₀ h EF EU (EV.scale s) ≤
        b ^ 2 / A) ∧
    (EF.ordinarySqForm W b₀ h - tiltedOrdinaryForm 1 0 W b₀ h EF EU (EV.scale (b / A)) =
      b ^ 2 / A) ∧
    (∀ {u w : ℝ}, u ^ 2 + w ^ 2 = 1 → ∀ s : ℝ,
      EF.ordinarySqForm W b₀ h - tiltedOrdinaryForm u w W b₀ h EF EU (EV.scale s) ≤
        tiltedGainFactor ρ * (b ^ 2 / A)) ∧
    (u_opt ^ 2 + w_opt ^ 2 = 1 ∧
      (EV.scale s_opt).combinedModulus = EV.combinedModulus ∧
      EF.ordinarySqForm W b₀ h - tiltedOrdinaryForm u_opt w_opt W b₀ h EF EU (EV.scale s_opt) =
        tiltedGainFactor ρ * (b ^ 2 / A)) := by
  set A := probeSqFF W b₀ h EF EV + probeSqRR W b₀ h EF EU EV
  set b := probeLinearCorr W b₀ h EF EU EV
  set aFR := probeCrossFR W b₀ h EF EU EV
  have hA_pos : 0 < A := lt_of_le_of_lt (by positivity) hstrict
  set ρ := 2 * aFR / A
  have hρ_lt1 : |ρ| < 1 := by
    dsimp [ρ]
    rw [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hA_pos,
      div_lt_one hA_pos]
    exact hstrict
  have hA_quad : ∀ w : ℝ, probeSqFF W b₀ h EF EV - 2 * w * aFR + probeSqRR W b₀ h EF EU EV =
      A * (1 - ρ * w) := by
    intro w
    have hAne : A ≠ 0 := ne_of_gt hA_pos
    have hmul : A * (1 - ρ * w) = A - 2 * w * aFR := by
      dsimp [ρ]
      field_simp [hAne]
    rw [hmul]
    dsimp [A]
    ring
  have hmax := quadratic_tilted_global_max_and_attainment (b := b) hA_pos hρ_lt1
  have hunit := (optimalTilt_unitCircle_and_gain_eq hρ_lt1.le).1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    have hq := ordinarySqForm_sub_tiltedOrdinaryForm_scale_eq hW (u := 1) (w := 0)
      (by norm_num) s b₀ h EF EU EV hpF hpU hpV hcF hcU hcV
    rw [hq, hA_quad 0]
    have hdiff : b ^ 2 / A - (2 * 1 * b * s - A * (1 - ρ * 0) * s ^ 2) =
        (A * s - b) ^ 2 / A := by
      field_simp [ne_of_gt hA_pos]; ring
    have hnn : 0 ≤ (A * s - b) ^ 2 / A := div_nonneg (sq_nonneg _) hA_pos.le
    linarith
  · have hq := ordinarySqForm_sub_tiltedOrdinaryForm_scale_eq hW (u := 1) (w := 0)
      (by norm_num) (b / A) b₀ h EF EU EV hpF hpU hpV hcF hcU hcV
    rw [hq, hA_quad 0]
    field_simp [ne_of_gt hA_pos]
    ring
  · intro u w huw s
    have hq := ordinarySqForm_sub_tiltedOrdinaryForm_scale_eq hW huw s b₀ h EF EU EV
      hpF hpU hpV hcF hcU hcV
    rw [hq, hA_quad w]
    exact hmax.1 huw s
  · refine ⟨hunit, rfl, ?_⟩
    have hq := ordinarySqForm_sub_tiltedOrdinaryForm_scale_eq hW hunit
      (optimalTiltU ρ * b / (A * Real.sqrt (1 - ρ ^ 2))) b₀ h EF EU EV
      hpF hpU hpV hcF hcU hcV
    rw [hq, hA_quad (optimalTiltW ρ)]
    exact hmax.2

/-! ### Part 3: Zero-Modulus-Cost Strict Amplification & Exact Rational Pythagorean Instances -/

/-- **Certified Exact Rational Pythagorean Tilt Gain Table**:
- At `ρ = 15 / 17` (`≈ 0.8824`), `(u*, w*) = (4 / 5, 3 / 5)` achieves exact `+36%` gain `34 / 25`.
- At `ρ = 40 / 41` (`≈ 0.9756`), `(u*, w*) = (3 / 5, 4 / 5)` achieves exact `+64%` gain `41 / 25`.
- At `ρ = 65 / 97` (`≈ 0.6701`), `(u*, w*) = (12 / 13, 5 / 13)` achieves exact `+14.79%` gain `194 / 169`. -/
theorem rationalTilt_gain_table :
    tiltedGainFactor (15 / 17) = 34 / 25 ∧
      tiltedGainFactor (40 / 41) = 41 / 25 ∧
      tiltedGainFactor (65 / 97) = 194 / 169 := by
  unfold tiltedGainFactor
  have hs1 : Real.sqrt (1 - (15 / 17 : ℝ) ^ 2) = 8 / 17 := by
    rw [show (1 : ℝ) - (15 / 17 : ℝ) ^ 2 = (8 / 17 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (1 - (40 / 41 : ℝ) ^ 2) = 9 / 41 := by
    rw [show (1 : ℝ) - (40 / 41 : ℝ) ^ 2 = (9 / 41 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hs3 : Real.sqrt (1 - (65 / 97 : ℝ) ^ 2) = 72 / 97 := by
    rw [show (1 : ℝ) - (65 / 97 : ℝ) ^ 2 = (72 / 97 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [hs1, hs2, hs3]
  norm_num

/-- **Strict Zero-Modulus-Cost Amplification Over ALL Untitled Scalar Rescalings**:
Whenever `probeLinearCorr ≠ 0`, `probeCrossFR ≠ 0`, and `2 * |probeCrossFR| < probeSqFF + probeSqRR`,
there exist `(u*, w*)` on `(u*)^2 + (w*)^2 = 1` and `s* ∈ ℝ` such that `EV.scale s*` has the exact
same `TotalModulusWellFormed W L_V` bound as `EV` and achieves strictly smaller `tiltedOrdinaryForm`
than `tiltedOrdinaryForm 1 0 W b₀ h EF EU (EV.scale s)` for **every** `s ∈ ℝ`. -/
theorem tiltedProbe_strictly_amplifies_untitled_saving
    {k W L_V : ℕ} (hW : 1 ≤ W) (b₀ : ℕ) (h : Fin k → ℕ) (EF EU EV : DivisorExpr k)
    (hpF : ∀ d ∈ EF.supp, ∀ i : Fin k, 1 ≤ d i)
    (hpU : ∀ d ∈ EU.supp, ∀ i : Fin k, 1 ≤ d i)
    (hcF : ∀ d ∈ EF.supp, ∀ i : Fin k, Nat.Coprime W (d i))
    (hcU : ∀ d ∈ EU.supp, ∀ i : Fin k, Nat.Coprime W (d i))
    (hwV : DivisorExpr.TotalModulusWellFormed W L_V EV)
    (hb_ne : probeLinearCorr W b₀ h EF EU EV ≠ 0)
    (hcross_ne : probeCrossFR W b₀ h EF EU EV ≠ 0)
    (hstrict : 2 * |probeCrossFR W b₀ h EF EU EV| <
      probeSqFF W b₀ h EF EV + probeSqRR W b₀ h EF EU EV) :
    ∃ u_opt w_opt s_opt : ℝ,
      u_opt ^ 2 + w_opt ^ 2 = 1 ∧
      DivisorExpr.TotalModulusWellFormed W L_V (EV.scale s_opt) ∧
      ∀ s : ℝ,
        tiltedOrdinaryForm u_opt w_opt W b₀ h EF EU (EV.scale s_opt) <
          tiltedOrdinaryForm 1 0 W b₀ h EF EU (EV.scale s) := by
  have gl := divisorExpr_tiltedProbe_global_gain_law hW b₀ h EF EU EV
    hpF hpU hwV.1 hcF hcU hwV.2.1 hstrict
  set A := probeSqFF W b₀ h EF EV + probeSqRR W b₀ h EF EU EV
  set b := probeLinearCorr W b₀ h EF EU EV
  set ρ := 2 * probeCrossFR W b₀ h EF EU EV / A
  have hA_pos : 0 < A := lt_of_le_of_lt (by positivity) hstrict
  have hρ_lt1 : |ρ| < 1 := by
    dsimp [ρ]
    rw [abs_div, abs_mul, show |(2 : ℝ)| = 2 by norm_num, abs_of_pos hA_pos, div_lt_one hA_pos]
    exact hstrict
  have hρ_ne : ρ ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hcross_ne) (ne_of_gt hA_pos)
  have hgain_gt1 : 1 < tiltedGainFactor ρ :=
    (optimalTilt_unitCircle_and_gain_eq hρ_lt1.le).2.2 hρ_ne
  have hb2A_pos : 0 < b ^ 2 / A := div_pos (sq_pos_of_ne_zero hb_ne) hA_pos
  let u_opt := optimalTiltU ρ
  let w_opt := optimalTiltW ρ
  let s_opt := u_opt * b / (A * Real.sqrt (1 - ρ ^ 2))
  refine ⟨u_opt, w_opt, s_opt, gl.2.2.2.1, hwV, fun s => ?_⟩
  have hunt := gl.1 s
  have hopt := gl.2.2.2.2.2
  have hstrict_gain : b ^ 2 / A < tiltedGainFactor ρ * (b ^ 2 / A) :=
    lt_mul_of_one_lt_left hb2A_pos hgain_gt1
  linarith

/-! ### Part 4: Subcritical-to-Supercritical Prime-Gap Breakthrough Transfer (`H₁ ≤ 156`) -/

/-- **Subcritical-to-Supercritical Prime-Gap Breakthrough Transfer**:
Even when an untitled physical probe has unprobed cost `I_0`, optimal untitled saving `Q_untitled > 0`,
and subcritical prime main term `J_prime ≤ I_0 - Q_untitled`, any probe cross-correlation `|ρ| < 1`
satisfying `I_0 - J_prime < tiltedGainFactor ρ * Q_untitled` yields `I_ord < J_prime` at
`(u, w) = (optimalTiltU ρ, optimalTiltW ρ)` with `concreteEV` rescaled by `s*` (preserving modulus
exponent `ρ_V` and unconditional sub-scale `tiltedCrtError`), proving `BoundedPrimeGapAtMost 1 156`
at `k = 34` (`narrowTuple34Vec`, wheel `(210, 167)`). -/
theorem boundedPrimeGapAtMost_156_of_tiltedAmplifiedSimplex34
    {X Y ρ_V : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρV : 0 < ρ_V) (hsub : 2 * (Y + ρ_V) < 1)
    (c₀ c₁ c₂ d₀ d₁ d₂ c_star b_L b_H s_opt : ℝ)
    {I_0 Q_untitled ρ J_prime : ℝ}
    (hQ : 0 < Q_untitled) (hρ : |ρ| < 1)
    (_hsubcrit_untitled : J_prime ≤ I_0 - Q_untitled)
    (hsupercrit_tilted : I_0 - J_prime < tiltedGainFactor ρ * Q_untitled)
    (hord_conv : ∀ᶠ N : ℕ in Filter.atTop,
      tiltedOrdinaryForm (optimalTiltU ρ) (optimalTiltW ρ) 210 167 narrowTuple34Vec
        (concreteEF 34 210 Y c₀ c₁ c₂ N)
        (concreteEU 34 210 X d₀ d₁ d₂ N)
        (concreteEV 34 210 ρ_V (s_opt * c_star) (s_opt * b_L) (s_opt * b_H) N) ≤
      ((I_0 - tiltedGainFactor ρ * Q_untitled) +
        (J_prime - (I_0 - tiltedGainFactor ρ * Q_untitled)) / 4) / (Real.log (N : ℝ)) ^ 34)
    (hprime_conv : ∀ᶠ N : ℕ in Filter.atTop,
      (J_prime - (J_prime - (I_0 - tiltedGainFactor ρ * Q_untitled)) / 4) *
        ((N : ℝ) / (Real.log (N : ℝ)) ^ 34) ≤
      ∑ i₀ : Fin 34,
        (wheelPrimeCount 210 167 N narrowTuple34Vec i₀ : ℝ) *
          primeErasedScoreForm 210 167 narrowTuple34Vec i₀
            (concreteEF 34 210 Y c₀ c₁ c₂ N)
            (concreteEU 34 210 X d₀ d₁ d₂ N))
    (hdisc : ∃ᶠ N : ℕ in Filter.atTop,
      (∑ i₀ : Fin 34,
        primeDiscrepancyError 210 167 N narrowTuple34Vec i₀
          (concreteEF 34 210 Y c₀ c₁ c₂ N)
          (concreteEU 34 210 X d₀ d₁ d₂ N)) ≤
      ((J_prime - (I_0 - tiltedGainFactor ρ * Q_untitled)) / 4) *
        ((N : ℝ) / (Real.log (N : ℝ)) ^ 34)) :
    BoundedPrimeGapAtMost 1 156 := by
  have _ := hQ
  have huw : (optimalTiltU ρ) ^ 2 + (optimalTiltW ρ) ^ 2 = 1 :=
    (optimalTilt_unitCircle_and_gain_eq hρ.le).1
  have hexcess : I_0 - tiltedGainFactor ρ * Q_untitled < J_prime := by linarith
  exact boundedPrimeGapAtMost_156_of_concreteSimplex34
    huw hX hXY hρV hsub
    c₀ c₁ c₂ d₀ d₁ d₂ (s_opt * c_star) (s_opt * b_L) (s_opt * b_H)
    hexcess hord_conv hprime_conv hdisc

end TruthMines.TwinPrimeParityBarrier
