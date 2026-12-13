import Lean
import TruthMines.RealGrothendieckConstant.InnerWaveHermiteBounds
import TruthMines.RealGrothendieckConstant.OuterHermiteFourierCertificate
import TruthMines.RealGrothendieckConstant.InnerWaveHighFreqChecker

/-!
# Soundness of the Inner Wave Hermite–Fourier Engine and 4D Box Approximation

Connects `OuterHermiteFourierCertificate` (`exists_outerProfile_err_sq_le`),
`OuterHermiteFactorSoundness` (`outerMatrixColSq_le`), `InnerWaveCarrierNormChecker`,
`InnerWaveGaussLowChecker`, `InnerWaveGaussModeChecker`, and the 14 `InnerWave*Checker`
certificates through `InnerWaveStageFastEngine` to prove
`sum_sq_hermiteSignCoeff_sub_tableHermiteApprox_le`:

`(∑ jb ∈ headOddIndexSet, (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2)`
`  ≤ (39 / 100000000 : ℝ) ^ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 20000

open scoped BigOperators Real
open MeasureTheory ProbabilityTheory

namespace TruthMines.RealGrothendieckConstant

open Lean Meta Elab Tactic in
private partial def evalSmallClosedNatOpt (e : Expr) : Option Nat :=
  if e.hasFVar || e.hasMVar then none
  else match (e.rawNatLit? <|> e.nat?) with
  | some n => some n
  | none =>
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``Nat.zero && args.isEmpty then some 0
    else if fn.isConstOf ``Nat.succ && args.size == 1 then
      (· + 1) <$> evalSmallClosedNatOpt args[0]!
    else if (fn.isConstOf ``HAdd.hAdd && args.size == 6) then do
      let a ← evalSmallClosedNatOpt args[4]!
      let b ← evalSmallClosedNatOpt args[5]!
      some (a + b)
    else if (fn.isConstOf ``Nat.add && args.size == 2) then do
      let a ← evalSmallClosedNatOpt args[0]!
      let b ← evalSmallClosedNatOpt args[1]!
      some (a + b)
    else if (fn.isConstOf ``HSub.hSub && args.size == 6) then do
      let a ← evalSmallClosedNatOpt args[4]!
      let b ← evalSmallClosedNatOpt args[5]!
      some (a - b)
    else if (fn.isConstOf ``Nat.sub && args.size == 2) then do
      let a ← evalSmallClosedNatOpt args[0]!
      let b ← evalSmallClosedNatOpt args[1]!
      some (a - b)
    else if (fn.isConstOf ``HMul.hMul && args.size == 6) then do
      let a ← evalSmallClosedNatOpt args[4]!
      let b ← evalSmallClosedNatOpt args[5]!
      some (a * b)
    else if (fn.isConstOf ``Nat.mul && args.size == 2) then do
      let a ← evalSmallClosedNatOpt args[0]!
      let b ← evalSmallClosedNatOpt args[1]!
      some (a * b)
    else none

open Lean Meta Elab Tactic in
private def isBigClosedExpExpr (exp : Expr) : Bool :=
  if exp.hasFVar || exp.hasMVar then false
  else match evalSmallClosedNatOpt exp with
  | some n => decide (512 ≤ n)
  | none => true

open Lean Meta Elab Tactic in
private partial def exprHasBigPowOrShift (e : Expr) : Bool :=
  let hit : Bool :=
    let fn := e.getAppFn
    let args := e.getAppArgs
    if fn.isConstOf ``HPow.hPow && args.size == 6 then isBigClosedExpExpr args[5]!
    else if fn.isConstOf ``Nat.pow && args.size == 2 then isBigClosedExpExpr args[1]!
    else if fn.isConstOf ``HShiftLeft.hShiftLeft && args.size == 6 then isBigClosedExpExpr args[5]!
    else if fn.isConstOf ``Nat.shiftLeft && args.size == 2 then isBigClosedExpExpr args[1]!
    else false
  if hit then true
  else match e with
  | .app f a => exprHasBigPowOrShift f || exprHasBigPowOrShift a
  | .lam _ t b _ => exprHasBigPowOrShift t || exprHasBigPowOrShift b
  | .forallE _ t b _ => exprHasBigPowOrShift t || exprHasBigPowOrShift b
  | .letE _ t v b _ => exprHasBigPowOrShift t || exprHasBigPowOrShift v || exprHasBigPowOrShift b
  | .mdata _ b => exprHasBigPowOrShift b
  | .proj _ _ b => exprHasBigPowOrShift b
  | _ => false

open Lean Meta Elab Tactic in
elab "omega_safe" : tactic => withMainContext do
  let mut goal ← getMainGoal
  let mdeclInit ← goal.getDecl
  for ldeclOpt in mdeclInit.lctx.decls.toList.reverse do
    if let some ldecl := ldeclOpt then
      if !ldecl.isImplementationDetail && ldecl.isLet then
        if let some v := ldecl.value? then
          if exprHasBigPowOrShift v then
            let gBefore := goal
            goal ← goal.tryClear ldecl.fvarId
            if goal == gBefore then
              try
                goal ← goal.clearValue ldecl.fvarId
              catch _ => pure ()
  let mdeclCur ← goal.getDecl
  for ldeclOpt in mdeclCur.lctx.decls.toList.reverse do
    if let some ldecl := ldeclOpt then
      if !ldecl.isImplementationDetail && !ldecl.isLet then
        if exprHasBigPowOrShift ldecl.type then
          goal ← goal.tryClear ldecl.fvarId
  replaceMainGoal [goal]
  evalTactic (← `(tactic| omega))


noncomputable section

/-! ## 1. Quantized Inner Hermite Table, Odd-Parity Box, and Parity Vanishing -/

/-- Quantized 1D even-degree Hermite coefficient `H_ev(n, r) = packed36Coeff(row_n, r) / 2^32`. -/
def innerQuantEven (n r : ℕ) : ℝ :=
  (packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32

/-- Quantized 1D odd-degree Hermite coefficient `H_od(n, r) = packed36Coeff(row_n, r) / 2^32`. -/
def innerQuantOdd (n r : ℕ) : ℝ :=
  (packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32

/-- Complex 1D quantized Hermite coefficient of `exp(i (n / 4) B(y))` at degree `k`. -/
def innerQuantComplex (n k : ℕ) : ℂ :=
  if k % 2 = 0 then (innerQuantEven n (k / 2) : ℂ)
  else Complex.I * (innerQuantOdd n (k / 2) : ℂ)

/-- Real signed companion `(-1)^(k/2) * H_{k%2}(n, k/2)` satisfying `innerQuantComplex n k = I^k * r`. -/
def innerQuantSignedReal (n k : ℕ) : ℝ :=
  (-1 : ℝ) ^ (k / 2) *
    (if k % 2 = 0 then innerQuantEven n (k / 2) else innerQuantOdd n (k / 2))

lemma innerQuantComplex_eq_I_pow (n k : ℕ) :
    innerQuantComplex n k = Complex.I ^ k * (innerQuantSignedReal n k : ℂ) := by
  unfold innerQuantComplex innerQuantSignedReal
  have hdiv : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
  rcases Nat.mod_two_eq_zero_or_one k with hm | hm
  · conv_rhs => rw [hdiv, hm, add_zero, pow_mul, Complex.I_sq]
    simp only [hm, ↓reduceIte]
    push_cast
    rw [← mul_assoc, ← mul_pow]
    norm_num
  · conv_rhs => rw [hdiv, hm, pow_add, pow_one, pow_mul, Complex.I_sq]
    have hne : k % 2 ≠ 0 := by omega_safe
    simp only [hne, ↓reduceIte]
    push_cast
    have h1 :
        ((-1 : ℂ) ^ (k / 2) * Complex.I) *
          ((-1 : ℂ) ^ (k / 2) * (innerQuantOdd n (k / 2) : ℂ)) =
        ((-1 : ℂ) * (-1 : ℂ)) ^ (k / 2) * (Complex.I * (innerQuantOdd n (k / 2) : ℂ)) := by
      rw [mul_pow]; ring
    rw [h1]
    norm_num

lemma prod_innerQuantComplex_eq (n : ℕ) (β : Fin 4 → ℕ) :
    (∏ r : Fin 4, innerQuantComplex n (β r)) =
      Complex.I ^ (∑ r : Fin 4, β r) *
        ((∏ r : Fin 4, innerQuantSignedReal n (β r) : ℝ) : ℂ) := by
  simp_rw [innerQuantComplex_eq_I_pow]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Complex.ofReal_prod]

/-- 4D auxiliary Hermite degree box `[0, 2944)⁴`. -/
def auxDegreeBox : Finset (Fin 4 → ℕ) :=
  Fintype.piFinset fun _ : Fin 4 => Finset.range 2944

/-- Full 5D Cartesian Hermite degree box `[0, 2944) × [0, 2944)⁴`. -/
def headFullBox : Finset (ℕ × (Fin 4 → ℕ)) :=
  (Finset.range 2944) ×ˢ auxDegreeBox

/-- Odd-total-degree subset of `headFullBox` covering all odd multi-indices of degree `≤ 2944`. -/
def headOddIndexSet : Finset (ℕ × (Fin 4 → ℕ)) :=
  headFullBox.filter fun jb => Odd (jb.1 + ∑ r : Fin 4, jb.2 r)

theorem mem_headOddIndexSet (jb : ℕ × (Fin 4 → ℕ))
    (hodd : Odd (jb.1 + ∑ r : Fin 4, jb.2 r))
    (hle : jb.1 + (∑ r : Fin 4, jb.2 r) ≤ 2943 + 1) :
    jb ∈ headOddIndexSet := by
  rw [headOddIndexSet, Finset.mem_filter]
  refine ⟨?_, hodd⟩
  rcases hodd with ⟨m, hm⟩
  have hlt : jb.1 + ∑ r : Fin 4, jb.2 r < 2944 := by omega_safe
  rw [headFullBox, Finset.mem_product, Finset.mem_range]
  refine ⟨by omega_safe, ?_⟩
  rw [auxDegreeBox, Fintype.mem_piFinset]
  intro r
  rw [Finset.mem_range]
  have hr : jb.2 r ≤ ∑ r' : Fin 4, jb.2 r' :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r)
  omega_safe

/-- Reconstructed 5D Hermite–Fourier table approximation to `hermiteSignCoeff doublyPeriodicShift`. -/
def tableHermiteApprox (jb : ℕ × (Fin 4 → ℕ)) : ℝ :=
  if jb.1 % 2 = 0 then
    ∑ n ∈ Finset.range 633,
      outerEvenMatrix (jb.1 / 2) n * (∏ r : Fin 4, innerQuantComplex n (jb.2 r)).im
  else
    ∑ n ∈ Finset.range 633,
      outerOddMatrix (jb.1 / 2) n * (∏ r : Fin 4, innerQuantComplex n (jb.2 r)).re

/-- `tableHermiteApprox` vanishes identically whenever `jb.1 + ∑ r, jb.2 r` is even. -/
theorem tableHermiteApprox_eq_zero_of_even {jb : ℕ × (Fin 4 → ℕ)}
    (hev : Even (jb.1 + ∑ r : Fin 4, jb.2 r)) :
    tableHermiteApprox jb = 0 := by
  rcases hev with ⟨m, hm⟩
  unfold tableHermiteApprox
  split_ifs with hj
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [prod_innerQuantComplex_eq]
    have hsum_ev : ∑ r : Fin 4, jb.2 r = 2 * (m - jb.1 / 2) := by omega_safe
    rw [hsum_ev, pow_mul, Complex.I_sq]
    have hreal :
        ((-1 : ℂ) ^ (m - jb.1 / 2) *
          ((∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ) : ℂ)).im = 0 := by
      have hc : (-1 : ℂ) ^ (m - jb.1 / 2) *
          ((∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ) : ℂ) =
          ((((-1 : ℝ) ^ (m - jb.1 / 2) *
            ∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ)) : ℂ) := by
        push_cast; rfl
      rw [hc, Complex.ofReal_im]
    rw [hreal, mul_zero]
  · refine Finset.sum_eq_zero fun n _ => ?_
    rw [prod_innerQuantComplex_eq]
    have hsum_od : ∑ r : Fin 4, jb.2 r = 2 * (m - jb.1 / 2 - 1) + 1 := by omega_safe
    rw [hsum_od, pow_add, pow_one, pow_mul, Complex.I_sq]
    have him :
        (((-1 : ℂ) ^ (m - jb.1 / 2 - 1) * Complex.I) *
          ((∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ) : ℂ)).re = 0 := by
      have hc : ((-1 : ℂ) ^ (m - jb.1 / 2 - 1) * Complex.I) *
          ((∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ) : ℂ) =
          ((((-1 : ℝ) ^ (m - jb.1 / 2 - 1) *
            ∏ r : Fin 4, innerQuantSignedReal n (jb.2 r) : ℝ)) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_self]
    rw [him, mul_zero]

/-- Exact 1D complex Hermite coefficient of `exp(i (n / 4) innerPeriodicWave(y))`. -/
def innerExactComplex (n k : ℕ) : ℂ :=
  hermiteComplexCoeff
    (fun y : ℝ => Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)) k

/-- Intermediate Hermite projection replacing `condHermiteProfile j ∘ outerPeriodicShift` by `outerApproxProfile j`. -/
def midHermiteApprox (jb : ℕ × (Fin 4 → ℕ)) : ℝ :=
  ∫ x, outerApproxProfile jb.1 (∑ r : Fin 4, innerPeriodicWave (x r)) *
    auxHermiteProd jb.2 x ∂(auxStdGaussian 4)

lemma measurable_innerPeriodicWave : Measurable innerPeriodicWave :=
  (continuous_sinePolyDeriv 10 innerHarmonicAmp innerHarmonicFreq 0).measurable

lemma sum_sq_norm_innerExactComplex_le_one (n : ℕ) :
    (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k‖ ^ 2) ≤ 1 := by
  let F : ℝ → ℂ := fun y =>
    Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)
  have hF_meas : Measurable F := by
    refine Complex.continuous_exp.measurable.comp ?_
    exact (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul measurable_innerPeriodicWave)).mul_const Complex.I
  have hb := sum_sq_normHermite_complex_sub_le hF_meas measurable_const
    (M := 1) (η := 1)
    (fun y => by dsimp only [F]; rw [Complex.norm_exp_ofReal_mul_I])
    (fun y => by dsimp only [F]; rw [sub_zero, Complex.norm_exp_ofReal_mul_I])
    (Finset.range 2944)
  simpa [innerExactComplex, hermiteComplexCoeff, F] using hb

/-! ## 2. Outer Profile Bessel Transfer, Row-`0` Exactness, and Carrier `ℓ²` Norm Bounds -/

lemma midHermiteApprox_eq_sum (jb : ℕ × (Fin 4 → ℕ)) :
    midHermiteApprox jb =
      if jb.1 % 2 = 0 then
        ∑ n ∈ Finset.range 633,
          outerEvenMatrix (jb.1 / 2) n * (∏ r : Fin 4, innerExactComplex n (jb.2 r)).im
      else
        ∑ n ∈ Finset.range 633,
          outerOddMatrix (jb.1 / 2) n * (∏ r : Fin 4, innerExactComplex n (jb.2 r)).re := by
  have haux_int : Integrable (auxHermiteProd jb.2) (auxStdGaussian 4) :=
    (memLp_auxHermiteProd jb.2).integrable one_le_two
  have hsum_meas : Measurable (fun x : Fin 4 → ℝ => ∑ r : Fin 4, innerPeriodicWave (x r)) :=
    Finset.measurable_sum _ fun r _ => measurable_innerPeriodicWave.comp (measurable_pi_apply r)
  unfold midHermiteApprox outerApproxProfile
  split_ifs with hj
  · unfold evalSin8Pi
    have hfun :
        (fun x : Fin 4 → ℝ =>
          (∑ n ∈ Finset.Icc 1 632,
            outerEvenMatrix (jb.1 / 2) n *
              Real.sin ((n : ℝ) * ((∑ r : Fin 4, innerPeriodicWave (x r)) / 4))) *
            auxHermiteProd jb.2 x) =
        fun x : Fin 4 → ℝ =>
          ∑ n ∈ Finset.Icc 1 632,
            outerEvenMatrix (jb.1 / 2) n *
              (auxHermiteProd jb.2 x *
                Real.sin (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))) := by
      ext x
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg : (n : ℝ) * ((∑ r : Fin 4, innerPeriodicWave (x r)) / 4) =
          ((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r) := by ring
      rw [harg]; ring
    have hint_n : ∀ n ∈ Finset.Icc 1 632,
        Integrable (fun x : Fin 4 → ℝ =>
          outerEvenMatrix (jb.1 / 2) n *
            (auxHermiteProd jb.2 x *
              Real.sin (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))))
          (auxStdGaussian 4) := by
      intro n _
      refine Integrable.const_mul ?_ _
      refine haux_int.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact ((measurable_auxHermiteProd jb.2).mul
          (Real.continuous_sin.measurable.comp
            (measurable_const.mul hsum_meas))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    rw [hfun, integral_finsetSum _ hint_n]
    have hsplit : Finset.range 633 = insert 0 (Finset.Icc 1 632) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega_safe
    rw [hsplit, Finset.sum_insert (by simp)]
    rw [outerEvenMatrix_zero, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul,
      integral_auxHermiteProd_mul_sin_sum innerPeriodicWave measurable_innerPeriodicWave]
    rfl
  · unfold evalCos8Pi
    have hcos_sum : ∀ s : ℝ,
        outerOddMatrix (jb.1 / 2) 0 +
          (∑ n ∈ Finset.Icc 1 632, outerOddMatrix (jb.1 / 2) n * Real.cos ((n : ℝ) * (s / 4))) =
        ∑ n ∈ Finset.range 633,
          outerOddMatrix (jb.1 / 2) n * Real.cos (((n : ℝ) / 4) * s) := by
      intro s
      have hsplit : Finset.range 633 = insert 0 (Finset.Icc 1 632) := by
        ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega_safe
      rw [hsplit, Finset.sum_insert (by simp)]
      simp only [Nat.cast_zero, zero_div, zero_mul, Real.cos_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun n _ => ?_
      have harg : (n : ℝ) * (s / 4) = ((n : ℝ) / 4) * s := by ring
      rw [harg]
    simp_rw [hcos_sum]
    have hfun :
        (fun x : Fin 4 → ℝ =>
          (∑ n ∈ Finset.range 633,
            outerOddMatrix (jb.1 / 2) n *
              Real.cos (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))) *
            auxHermiteProd jb.2 x) =
        fun x : Fin 4 → ℝ =>
          ∑ n ∈ Finset.range 633,
            outerOddMatrix (jb.1 / 2) n *
              (auxHermiteProd jb.2 x *
                Real.cos (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))) := by
      ext x; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
    have hint_n : ∀ n ∈ Finset.range 633,
        Integrable (fun x : Fin 4 → ℝ =>
          outerOddMatrix (jb.1 / 2) n *
            (auxHermiteProd jb.2 x *
              Real.cos (((n : ℝ) / 4) * ∑ r : Fin 4, innerPeriodicWave (x r))))
          (auxStdGaussian 4) := by
      intro n _
      refine Integrable.const_mul ?_ _
      refine haux_int.norm.mono' ?_ (Filter.Eventually.of_forall fun x => ?_)
      · exact ((measurable_auxHermiteProd jb.2).mul
          (Real.continuous_cos.measurable.comp
            (measurable_const.mul hsum_meas))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    rw [hfun, integral_finsetSum _ hint_n]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [integral_const_mul,
      integral_auxHermiteProd_mul_cos_sum innerPeriodicWave measurable_innerPeriodicWave]
    rfl

lemma sum_sq_hermiteSignCoeff_sub_midHermiteApprox_le :
    (∑ jb ∈ headFullBox,
      (hermiteSignCoeff doublyPeriodicShift jb - midHermiteApprox jb) ^ 2) ≤
      (28 / 100000000 : ℝ) ^ 2 := by
  obtain ⟨err, _, herr_bd, herr_sq⟩ := exists_outerProfile_err_sq_le
  have hsum_meas : Measurable (fun x : Fin 4 → ℝ => ∑ r : Fin 4, innerPeriodicWave (x r)) :=
    Finset.measurable_sum _ fun r _ => measurable_innerPeriodicWave.comp (measurable_pi_apply r)
  rw [headFullBox, Finset.sum_product]
  refine (Finset.sum_le_sum fun j hj => ?_).trans herr_sq
  rw [Finset.mem_range] at hj
  have hQ_meas : Measurable (fun x : Fin 4 → ℝ =>
      outerApproxProfile j (∑ r : Fin 4, innerPeriodicWave (x r))) :=
    (measurable_outerApproxProfile j).comp hsum_meas
  exact sum_sq_hermiteSignCoeff_sub_le measurable_doublyPeriodicShift hQ_meas j
    (fun x => herr_bd j hj (∑ r : Fin 4, innerPeriodicWave (x r))) auxDegreeBox

lemma packedCoeff_eq_natLimb_inner (u idx : ℕ) :
    packed36Coeff u idx = (natLimb 36 u idx : ℤ) - (2 ^ 35 : ℤ) := by
  unfold packed36Coeff natLimb
  have h36 : (1 <<< 36) - 1 = 2 ^ 36 - 1 := by decide
  have h35 : (1 <<< 35 : ℕ) = 2 ^ 35 := by decide
  rw [h36, h35, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow, mul_comm 36 idx]
  push_cast; rfl

lemma innerStaticHeader_facts :
    2 ^ 62 ≤ innerExpNeg128Lo63 ∧
    innerExpNeg128Hi63 < 2 ^ 63 ∧
    innerInv8SqrtNorm.length = 2943 ∧
    (∀ k < 2943,
      let (lo, hi, sh) := innerInv8SqrtNorm.getD k (0, 0, 0)
      2 ^ 62 ≤ lo ∧ hi = lo + 1 ∧ hi < 2 ^ 63 ∧
      lo * lo * (64 * (k + 1)) ≤ 2 ^ (2 * sh) ∧
      2 ^ (2 * sh) ≤ hi * hi * (64 * (k + 1))) ∧
    allInnerEvenRows36.length = 633 ∧
    allInnerOddRows36.length = 633 ∧
    allInnerEvenRows36.headD 0 = repLimbMask 1472 36 (2 ^ 35) + 2 ^ 32 ∧
    allInnerOddRows36.headD 0 = repLimbMask 1472 36 (2 ^ 35) ∧
    innerGaussWindowSpecs.length = 511 := by
  have h := innerStaticHeader_ok
  unfold verifyInnerStaticHeader at h
  simp only [withStrictNat_eq, repLimbMaskStrict_eq, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨hlo62, _⟩, hhi63⟩, _⟩, _⟩, ⟨hinv_len, hinv_chk⟩,
    ⟨⟨⟨hev_len, hod_len⟩, hev0⟩, hod0⟩, hwin_len⟩
  have hm62 : (1 <<< 62 : ℕ) = 2 ^ 62 := by decide
  have hm63 : (1 <<< 63 : ℕ) = 2 ^ 63 := by decide
  have hm35 : (1 <<< 35 : ℕ) = 2 ^ 35 := by decide
  have hm32 : (1 <<< 32 : ℕ) = 2 ^ 32 := by decide
  refine ⟨hm62 ▸ hlo62, hm63 ▸ hhi63, hinv_len, ?_, hev_len, hod_len,
    by simpa [hm35, hm32] using hev0, by simpa [hm35] using hod0, hwin_len⟩
  have hwalk : ∀ (xs : List (ℕ × ℕ × ℕ)) (base : ℕ),
      verifyInnerStaticHeader.checkInv (1 <<< 62) (1 <<< 63) base xs = true →
      ∀ idx < xs.length,
        let (lo, hi, sh) := xs.getD idx (0, 0, 0)
        2 ^ 62 ≤ lo ∧ hi = lo + 1 ∧ hi < 2 ^ 63 ∧
        lo * lo * (64 * (base + idx + 1)) ≤ 2 ^ (2 * sh) ∧
        2 ^ (2 * sh) ≤ hi * hi * (64 * (base + idx + 1)) := by
    intro xs
    induction xs with
    | nil => intro _ _ idx hidx; simp at hidx
    | cons x rest ih =>
        rcases x with ⟨lo, hi, sh⟩
        intro base hchk idx hidx
        simp only [verifyInnerStaticHeader.checkInv, Bool.and_eq_true,
          beq_iff_eq, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hrest⟩
        have hsh : (1 <<< (2 * sh) : ℕ) = 2 ^ (2 * sh) := by
          rw [Nat.shiftLeft_eq, one_mul]
        rcases idx with _ | idx
        · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
          exact ⟨hm62 ▸ h1, h2, hm63 ▸ h3, hsh ▸ h4, hsh ▸ h5⟩
        · simp only [List.getD, List.getElem?_cons_succ]
          have hsub := ih (base + 1) hrest idx (Nat.lt_of_succ_lt_succ hidx)
          simp only [List.getD] at hsub
          have hadd : base + 1 + idx + 1 = base + (idx + 1) + 1 := by omega_safe
          rwa [hadd] at hsub
  intro k hk
  have hsub := hwalk innerInv8SqrtNorm 0 hinv_chk k (hinv_len ▸ hk)
  simpa using hsub

lemma innerQuantComplex_zero_eq {k : ℕ} (hk : k < 2944) :
    innerQuantComplex 0 k = innerExactComplex 0 k := by
  rcases innerStaticHeader_facts with ⟨_, _, _, _, hev_len, hod_len, hev0, hod0, _⟩
  have hget_ev : allInnerEvenRows36.getD 0 0 = repLimbMask 1472 36 (2 ^ 35) + 2 ^ 32 := by
    rcases allInnerEvenRows36 with _ | ⟨x, xs⟩
    · simp at hev_len
    · simpa [List.getD, List.headD] using hev0
  have hget_od : allInnerOddRows36.getD 0 0 = repLimbMask 1472 36 (2 ^ 35) := by
    rcases allInnerOddRows36 with _ | ⟨x, xs⟩
    · simp at hod_len
    · simpa [List.getD, List.headD] using hod0
  have hexact0 : innerExactComplex 0 k = if k = 0 then 1 else 0 := by
    unfold innerExactComplex hermiteComplexCoeff
    have hfun : (fun y : ℝ =>
        (normHermite k y : ℂ) *
          Complex.exp (((((0 : ℕ) : ℝ) / 4 * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)) =
        fun y : ℝ => ((normHermite k y * normHermite 0 y : ℝ) : ℂ) := by
      ext y
      have h0 : normHermite 0 y = 1 := by simp [normHermite]
      rw [h0]; simp
    rw [hfun, integral_ofReal, integral_normHermite_mul_normHermite]
    by_cases hk0 : k = 0 <;> simp [hk0]
  rw [hexact0]
  unfold innerQuantComplex innerQuantEven innerQuantOdd
  rw [hget_ev, hget_od, packedCoeff_eq_natLimb_inner, packedCoeff_eq_natLimb_inner]
  have hrep_od : repLimbMask 1472 36 (2 ^ 35) =
      ∑ i ∈ Finset.range 1472, (2 ^ 35) * (2 ^ 36) ^ i :=
    repLimbMask_eq_sum 1472 36 (2 ^ 35) (by decide) (by decide)
  have hrep_ev : repLimbMask 1472 36 (2 ^ 35) + 2 ^ 32 =
      ∑ i ∈ Finset.range 1472,
        (if i = 0 then 2 ^ 35 + 2 ^ 32 else 2 ^ 35) * (2 ^ 36) ^ i := by
    rw [hrep_od]
    have hsplit : (1472 : ℕ) = 1 + 1471 := rfl
    rw [hsplit, Finset.sum_range_add, Finset.sum_range_one]
    simp only [↓reduceIte, pow_zero, mul_one, Nat.add_eq_zero_iff, one_ne_zero, false_and]
    ring
  have hr_lt : k / 2 < 1472 := by omega_safe
  rw [hrep_ev, hrep_od,
    natLimb_sum_pow_eq 36 1472 (by decide) _ (fun i _ => by split_ifs <;> decide) (k / 2) hr_lt,
    natLimb_sum_pow_eq 36 1472 (by decide) _ (fun _ _ => by decide) (k / 2) hr_lt]
  by_cases hk0 : k = 0
  · subst hk0; norm_num
  · by_cases hmod : k % 2 = 0
    · have hr_ne : k / 2 ≠ 0 := by omega_safe
      simp [hk0, hmod, hr_ne]
    · simp [hk0, hmod]

private lemma swarSumSqRowInnerCPS_sound (u36 : ℕ) :
    let absSpec := mkSwarSumSpecStrict 1472 36 35 0
    let cap33Mask := repLimbMaskStrict 1472 36 ((1 <<< 33) - 1)
    let exp36To80 := mkExpandStrideSteps 11 36 80
    let one80 := repLimbMaskStrict 1472 80 1
    let limbMask80 := (1 <<< 80) - 1
    let foldSpec80 := mkSwarSumSpecStrict 1472 80 78 11
    ∀ {g : Bool} {sq : ℕ},
      swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 foldSpec80.folds u36
        (fun gOut sqOut => gOut = g ∧ sqOut = sq) →
      g = true →
      sq = ∑ r ∈ Finset.range 1472, (packed36Coeff u36 r).natAbs ^ 2 := by
  intro absSpec cap33Mask exp36To80 one80 limbMask80 foldSpec80 g sq hrun hg_true
  subst hg_true
  dsimp only [swarSumSqRow36CPS] at hrun
  simp only [withStrictNat_eq, withStrictBool_eq] at hrun
  rcases hrun with ⟨hg, hsq_eq⟩
  subst hsq_eq
  simp only [absSpec, cap33Mask, mkSwarSumSpecStrict_eq, repLimbMaskStrict_eq,
    swarAbsPackedStrict_eq, Bool.and_eq_true, beq_iff_eq] at hg
  rcases hg with ⟨hlow, hcap⟩
  have hlow_eq : (mkSwarSumSpec 1472 36 35 0).lowMaskK = repLimbMask 1472 36 (2 ^ 36 - 1) := by
    simp [mkSwarSumSpec, Nat.shiftLeft_eq]
  rw [hlow_eq] at hlow
  obtain ⟨hu_lt, hlimbs⟩ := and_repLimbMask_eq_self_imp 1472 36 36 u36 (by decide) (by decide)
    (by decide) hlow
  set absP := swarAbsPacked (mkSwarSumSpec 1472 36 35 0) u36
  have habs_eq := swarAbsPacked_eq_sum 1472 36 35 0 u36 (by decide) (by decide) (by decide)
    hu_lt hlimbs
  have hm33 : (1 <<< 33) - 1 = 2 ^ 33 - 1 := by decide
  rw [hm33] at hcap
  obtain ⟨_, hcap_limbs⟩ := and_repLimbMask_eq_self_imp 1472 36 33 absP (by decide) (by decide)
    (by decide) hcap
  let a : ℕ → ℕ := fun i => if i < 1472 then (packed36Coeff u36 i).natAbs else 0
  have ha_coeff : ∀ i < 1472,
      (((natLimb 36 u36 i : ℤ) - ((2 ^ 35 : ℕ) : ℤ)).natAbs) = a i := by
    intro i hi
    dsimp only [a]; rw [if_pos hi, packedCoeff_eq_natLimb_inner]; rfl
  have habs_a : absP = ∑ i ∈ Finset.range 1472, a i * (2 ^ 36) ^ i := by
    rw [habs_eq]
    exact Finset.sum_congr rfl fun i hi => by rw [ha_coeff i (Finset.mem_range.mp hi)]
  have ha_lt36 : ∀ i < 1472, a i < 2 ^ 36 := by
    intro i hi
    rw [← ha_coeff i hi]
    have h1 := hlimbs i hi
    omega_safe
  have ha_lt33 : ∀ i < 1472, a i < 2 ^ 33 := by
    intro i hi
    have hlimb := natLimb_sum_pow_eq 36 1472 (by decide) a ha_lt36 i hi
    rw [← habs_a] at hlimb
    rw [← hlimb]
    exact hcap_limbs i hi
  have ha_lt33_all : ∀ i, a i < 2 ^ 33 := by
    intro i; by_cases hi : i < 1472
    · exact ha_lt33 i hi
    · dsimp only [a]; rw [if_neg hi]; decide
  have habs_2048 : absP = ∑ i ∈ Finset.range (2 ^ 11), a i * (2 ^ 36) ^ i := by
    rw [habs_a]
    have h2048 : (2 ^ 11 : ℕ) = 1472 + 576 := by decide
    rw [h2048, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range 576, a (1472 + x) * (2 ^ 36) ^ (1472 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by dsimp only [a]; rw [if_neg (by omega_safe), zero_mul]
    rw [htail, add_zero]
  set u80 := applyStrideSteps exp36To80 absP
  have hu80_eq : u80 = ∑ i ∈ Finset.range 1472, a i * (2 ^ 80) ^ i := by
    dsimp only [u80, exp36To80]
    rw [habs_2048, applyStrideSteps_mkExpandStrideSteps_eq 11 36 80 (by decide) (by decide)
      (by decide) a (fun i _ => lt_trans (ha_lt33_all i) (by decide))]
    have h2048 : (2 ^ 11 : ℕ) = 1472 + 576 := by decide
    rw [h2048, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range 576, a (1472 + x) * (2 ^ 80) ^ (1472 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by dsimp only [a]; rw [if_neg (by omega_safe), zero_mul]
    rw [htail, add_zero]
  have hplane : ∀ b < 33,
      u80 &&& ((((u80 >>> b) &&& one80) * limbMask80)) =
        ∑ i ∈ Finset.range 1472, (((a i / 2 ^ b) % 2) * a i) * (2 ^ 80) ^ i := by
    intro b hb
    have hone_eq : one80 = ∑ i ∈ Finset.range 1472, 1 * (2 ^ 80) ^ i := by
      dsimp only [one80]; rw [repLimbMaskStrict_eq]
      exact repLimbMask_eq_sum 1472 80 1 (by decide) (by decide)
    have hshr_one : ((u80 >>> b) &&& one80) =
        ∑ i ∈ Finset.range 1472, ((a i / 2 ^ b) % 2) * (2 ^ 80) ^ i := by
      rcases Nat.eq_zero_or_pos b with rfl | hb_pos
      · have hs0 : u80 >>> 0 = u80 := rfl
        rw [hs0, hu80_eq, hone_eq,
          radix_and_eq 80 (by decide) 1472 a (fun _ => 1)
            (fun i _ => lt_trans (ha_lt33_all i) (by decide)) (fun _ _ => by decide)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Nat.div_one, Nat.and_one_is_mod]
      · have hshr := swarParallelShr_eq_sum 1472 80 b (by decide) (by omega_safe) a
          (fun i _ => lt_trans (ha_lt33_all i) (by decide))
        dsimp only at hshr
        have hmask_and : one80 = repLimbMask 1472 80 (2 ^ (80 - b) - 1) &&& one80 := by
          have hrep2 := repLimbMask_eq_sum 1472 80 (2 ^ (80 - b) - 1) (by decide)
            (lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
              (Nat.pow_le_pow_right (by decide) (Nat.sub_le 80 b)))
          rw [hrep2, hone_eq,
            radix_and_eq 80 (by decide) 1472 (fun _ => 2 ^ (80 - b) - 1) (fun _ => 1)
              (fun _ _ => lt_of_lt_of_le (Nat.sub_lt (by positivity) (by decide))
                (Nat.pow_le_pow_right (by decide) (Nat.sub_le 80 b)))
              (fun _ _ => by decide)]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hge1 : 1 ≤ 80 - b := by omega_safe
          have heven : 2 ∣ 2 ^ (80 - b) := dvd_pow_self 2 (by omega_safe)
          rcases heven with ⟨q, hq⟩
          have hodd : (2 ^ (80 - b) - 1) % 2 = 1 := by omega_safe
          rw [Nat.and_one_is_mod, hodd]
        rw [hmask_and, ← Nat.and_assoc, ← hu80_eq] at hshr ⊢
        rw [hshr, hone_eq,
          radix_and_eq 80 (by decide) 1472 (fun i => a i / 2 ^ b) (fun _ => 1)
            (fun i _ => lt_of_le_of_lt (Nat.div_le_self _ _)
              (lt_trans (ha_lt33_all i) (by decide)))
            (fun _ _ => by decide)]
        refine Finset.sum_congr rfl fun i _ => by rw [Nat.and_one_is_mod]
    have hmul_mask : (((u80 >>> b) &&& one80) * limbMask80) =
        ∑ i ∈ Finset.range 1472, (((a i / 2 ^ b) % 2) * (2 ^ 80 - 1)) * (2 ^ 80) ^ i := by
      have hlm : limbMask80 = 2 ^ 80 - 1 := by decide
      rw [hshr_one, hlm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul_mask]
    conv_lhs => rw [hu80_eq]
    rw [radix_and_eq 80 (by decide) 1472 a
      (fun i => ((a i / 2 ^ b) % 2) * (2 ^ 80 - 1))
      (fun i _ => lt_trans (ha_lt33_all i) (by decide))
      (fun i _ => by
        have hmod2 : (a i / 2 ^ b) % 2 = 0 ∨ (a i / 2 ^ b) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
        rcases hmod2 with h0 | h1 <;> simp [h0, h1] <;> decide)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmod2 : (a i / 2 ^ b) % 2 = 0 ∨ (a i / 2 ^ b) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
    rcases hmod2 with h0 | h1
    · simp [h0]
    · rw [h1, one_mul, one_mul, ← nat_and_two_pow_sub_one (a i) 80, nat_and_two_pow_sub_one,
        Nat.mod_eq_of_lt (lt_trans (ha_lt33_all i) (by decide))]
  let mkPlane : ℕ → ℕ := fun b => (((u80 >>> b) &&& one80) * limbMask80)
  have hnibble : ∀ (sh : ℕ) (c : ℕ → ℕ), sh + 3 < 33 →
      ((∑ i ∈ Finset.range 1472, (c i * a i) * (2 ^ 80) ^ i) <<< 4) +
        ((u80 &&& mkPlane (sh + 3)) <<< 3) +
        ((u80 &&& mkPlane (sh + 2)) <<< 2) +
        ((u80 &&& mkPlane (sh + 1)) <<< 1) +
        (u80 &&& mkPlane sh) =
      ∑ i ∈ Finset.range 1472,
        ((16 * c i + 8 * ((a i / 2 ^ (sh + 3)) % 2) + 4 * ((a i / 2 ^ (sh + 2)) % 2) +
          2 * ((a i / 2 ^ (sh + 1)) % 2) + ((a i / 2 ^ sh) % 2)) * a i) * (2 ^ 80) ^ i := by
    intro sh c hsh
    dsimp only [mkPlane]
    rw [hplane (sh + 3) (by omega_safe), hplane (sh + 2) (by omega_safe),
        hplane (sh + 1) (by omega_safe), hplane sh (by omega_safe)]
    simp only [Nat.shiftLeft_eq]
    simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hstep_div : ∀ (x sh : ℕ),
      16 * (x / 2 ^ (sh + 4)) + 8 * ((x / 2 ^ (sh + 3)) % 2) +
        4 * ((x / 2 ^ (sh + 2)) % 2) + 2 * ((x / 2 ^ (sh + 1)) % 2) + ((x / 2 ^ sh) % 2) =
      x / 2 ^ sh := by
    intro x sh
    have h1 : x / 2 ^ (sh + 1) = (x / 2 ^ sh) / 2 := by rw [pow_add, Nat.div_div_eq_div_mul]; rfl
    have h2 : x / 2 ^ (sh + 2) = (x / 2 ^ sh) / 4 := by rw [pow_add, Nat.div_div_eq_div_mul]; rfl
    have h3 : x / 2 ^ (sh + 3) = (x / 2 ^ sh) / 8 := by rw [pow_add, Nat.div_div_eq_div_mul]; rfl
    have h4 : x / 2 ^ (sh + 4) = (x / 2 ^ sh) / 16 := by rw [pow_add, Nat.div_div_eq_div_mul]; rfl
    rw [h1, h2, h3, h4]
    omega_safe
  have hinit32 : u80 &&& mkPlane 32 =
      ∑ i ∈ Finset.range 1472, ((a i / 2 ^ 32) * a i) * (2 ^ 80) ^ i := by
    dsimp only [mkPlane]
    rw [hplane 32 (by decide)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlt2 : a i / 2 ^ 32 < 2 := by
      have := ha_lt33_all i
      omega_safe
    rw [Nat.mod_eq_of_lt hlt2]
  have hquads_eq :
      swarSumSqRow36CPS.buildQuads one80 limbMask80 u80 8 [] (fun quads =>
        swarBitSlice4Sq quads u80 (u80 &&& mkPlane 32)) =
      ∑ i ∈ Finset.range 1472, (a i ^ 2) * (2 ^ 80) ^ i := by
    dsimp only [swarSumSqRow36CPS.buildQuads, swarBitSlice4Sq]
    simp only [withStrictNat_eq]
    change swarBitSlice4Sq
      [(mkPlane 31, mkPlane 30, mkPlane 29, mkPlane 28),
       (mkPlane 27, mkPlane 26, mkPlane 25, mkPlane 24),
       (mkPlane 23, mkPlane 22, mkPlane 21, mkPlane 20),
       (mkPlane 19, mkPlane 18, mkPlane 17, mkPlane 16),
       (mkPlane 15, mkPlane 14, mkPlane 13, mkPlane 12),
       (mkPlane 11, mkPlane 10, mkPlane 9, mkPlane 8),
       (mkPlane 7, mkPlane 6, mkPlane 5, mkPlane 4),
       (mkPlane 3, mkPlane 2, mkPlane 1, mkPlane 0)] u80 (u80 &&& mkPlane 32) = _
    dsimp only [swarBitSlice4Sq]
    simp only [withStrictNat_eq]
    rw [hinit32]
    rw [hnibble 28 (fun i => a i / 2 ^ 32) (by decide)]; simp_rw [hstep_div _ 28]
    rw [hnibble 24 (fun i => a i / 2 ^ 28) (by decide)]; simp_rw [hstep_div _ 24]
    rw [hnibble 20 (fun i => a i / 2 ^ 24) (by decide)]; simp_rw [hstep_div _ 20]
    rw [hnibble 16 (fun i => a i / 2 ^ 20) (by decide)]; simp_rw [hstep_div _ 16]
    rw [hnibble 12 (fun i => a i / 2 ^ 16) (by decide)]; simp_rw [hstep_div _ 12]
    rw [hnibble 8 (fun i => a i / 2 ^ 12) (by decide)]; simp_rw [hstep_div _ 8]
    rw [hnibble 4 (fun i => a i / 2 ^ 8) (by decide)]; simp_rw [hstep_div _ 4]
    rw [hnibble 0 (fun i => a i / 2 ^ 4) (by decide)]; simp_rw [hstep_div _ 0]
    refine Finset.sum_congr rfl fun i _ => by rw [Nat.div_one, sq]
  change swarFoldDownStrict foldSpec80.folds
    (swarSumSqRow36CPS.buildQuads one80 limbMask80 u80 8 [] (fun quads =>
      swarBitSlice4Sq quads u80 (u80 &&& mkPlane 32))) = _
  rw [hquads_eq, swarFoldDownStrict_eq]
  have hfolds_eq : foldSpec80.folds = (mkSwarSumSpec 1472 80 78 11).folds := by
    simp [foldSpec80]
  rw [hfolds_eq]
  let sqPad : ℕ → ℕ := fun i => a i ^ 2
  have hsq_2048 : (∑ i ∈ Finset.range 1472, (a i ^ 2) * (2 ^ 80) ^ i) =
      ∑ i ∈ Finset.range (2 ^ 11), sqPad i * (2 ^ 80) ^ i := by
    have h2048 : (2 ^ 11 : ℕ) = 1472 + 576 := by decide
    rw [h2048, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range 576, sqPad (1472 + x) * (2 ^ 80) ^ (1472 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by dsimp only [sqPad, a]; rw [if_neg (by omega_safe)]; simp
    rw [htail, add_zero]
  rw [hsq_2048]
  have hfold_11 : ∀ (d : ℕ), d ≤ 11 → ∀ (f : ℕ → ℕ),
      (∀ i < 2 ^ d, f i < 2 ^ (66 + (11 - d))) →
      swarFoldDown ((mkSwarSumSpec.buildFolds 80 d []).reverse)
        (∑ i ∈ Finset.range (2 ^ d), f i * (2 ^ 80) ^ i) =
      ∑ i ∈ Finset.range (2 ^ d), f i := by
    intro d
    induction d with
    | zero =>
        intro _ f _
        simp [mkSwarSumSpec.buildFolds, swarFoldDown]
    | succ d ih =>
        intro hd f hf
        have haux : ∀ (m : ℕ) (acc : List (ℕ × ℕ)),
            (mkSwarSumSpec.buildFolds 80 m acc).reverse =
              (mkSwarSumSpec.buildFolds 80 m []).reverse ++ acc.reverse := by
          intro m
          induction m with
          | zero => intro acc; simp [mkSwarSumSpec.buildFolds]
          | succ m ihm =>
              intro acc
              unfold mkSwarSumSpec.buildFolds
              rw [ihm, ihm [((1 <<< ((1 <<< m) * 80)) - 1, (1 <<< m) * 80)]]
              simp [List.append_assoc]
        have hrev : (mkSwarSumSpec.buildFolds 80 (d + 1) []).reverse =
            ((1 <<< ((1 <<< d) * 80)) - 1, (1 <<< d) * 80) ::
              (mkSwarSumSpec.buildFolds 80 d []).reverse := by
          unfold mkSwarSumSpec.buildFolds; rw [haux]; simp
        rw [hrev, swarFoldDown]
        have hsh : (1 <<< d : ℕ) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
        rw [hsh]
        have h2d : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        rw [h2d]
        have hf_w : ∀ i < 2 * 2 ^ d, f i < 2 ^ 80 := fun i hi =>
          lt_of_lt_of_le (hf i (h2d.symm ▸ hi))
            (Nat.pow_le_pow_right (by decide) (by omega_safe))
        rw [swarFoldStep_eq 80 (2 ^ d) f hf_w]
        rw [ih (by omega_safe) (fun i => f i + f (2 ^ d + i))]
        · rw [Finset.sum_add_distrib, ← Finset.sum_range_add, ← two_mul]
        · intro i hi
          have h1 := hf i (by omega_safe)
          have h2 := hf (2 ^ d + i) (by omega_safe)
          have hexp : 66 + (11 - d) = (66 + (11 - (d + 1))) + 1 := by omega_safe
          rw [hexp, pow_succ]
          omega_safe
  dsimp only [mkSwarSumSpec]
  rw [hfold_11 11 (le_refl 11) sqPad]
  · have h2048 : (2 ^ 11 : ℕ) = 1472 + 576 := by decide
    rw [h2048, Finset.sum_range_add]
    have htail : ∑ x ∈ Finset.range 576, sqPad (1472 + x) = 0 :=
      Finset.sum_eq_zero fun x _ => by dsimp only [sqPad, a]; rw [if_neg (by omega_safe)]; simp
    rw [htail, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    dsimp only [sqPad, a]; rw [if_pos (Finset.mem_range.mp hr)]
  · intro i _
    dsimp only [sqPad]
    have h33 := ha_lt33_all i
    have h66 : (2 ^ 33 : ℕ) ^ 2 = 2 ^ (66 + (11 - 11)) := by decide
    rw [← h66]
    exact Nat.pow_lt_pow_left h33 (by decide)

private lemma swarSumSqRowInnerCPS_eta {α : Type}
    (absSpec : SwarSumSpec) (cap33Mask : ℕ) (exp36To80 : List (ℕ × ℕ × ℕ))
    (one80 limbMask80 : ℕ) (folds80 : List (ℕ × ℕ)) (u36 : ℕ)
    (f : Bool → ℕ → α) :
    swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 folds80 u36 f =
      f (swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 folds80 u36 (fun g _ => g))
        (swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 folds80 u36 (fun _ s => s)) := by
  dsimp only [swarSumSqRow36CPS]
  simp only [withStrictNat_eq, withStrictBool_eq]
  have hbq : ∀ {β : Type} (j : ℕ) (acc : List (ℕ × ℕ × ℕ × ℕ))
      (kf : List (ℕ × ℕ × ℕ × ℕ) → β),
      swarSumSqRow36CPS.buildQuads one80 limbMask80 (applyStrideSteps exp36To80 (swarAbsPackedStrict absSpec u36))
        j acc kf =
      kf (swarSumSqRow36CPS.buildQuads one80 limbMask80
        (applyStrideSteps exp36To80 (swarAbsPackedStrict absSpec u36)) j acc id) := by
    intro β j
    induction j with
    | zero => intro acc kf; rfl
    | succ j ih =>
        intro acc kf
        unfold swarSumSqRow36CPS.buildQuads
        simp only [withStrictNat_eq]
        exact ih _ kf
  rw [hbq, hbq]

private lemma checkInnerCarrierNorms_imp {evRows odRows : List ℕ}
    (hok : checkInnerCarrierNorms evRows odRows = true) :
    evRows.length = odRows.length ∧
      ∀ idx < evRows.length,
        (∑ r ∈ Finset.range 1472, (packed36Coeff (evRows.getD idx 0) r).natAbs ^ 2) +
          (∑ r ∈ Finset.range 1472, (packed36Coeff (odRows.getD idx 0) r).natAbs ^ 2) ≤
          2 ^ 64 := by
  unfold checkInnerCarrierNorms at hok
  dsimp only at hok
  simp only [withStrictNat_eq, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨hlen, hgo⟩
  refine ⟨hlen, ?_⟩
  set absSpec := mkSwarSumSpecStrict 1472 36 35 0
  set cap33Mask := repLimbMaskStrict 1472 36 ((1 <<< 33) - 1)
  set exp36To80 := mkExpandStrideSteps 11 36 80
  set one80 := repLimbMaskStrict 1472 80 1
  set limbMask80 := (1 <<< 80) - 1
  set foldSpec80 := mkSwarSumSpecStrict 1472 80 78 11
  have hwalk : ∀ (es os : List ℕ), es.length = os.length →
      checkInnerCarrierNorms.go (1 <<< 64) absSpec cap33Mask exp36To80 one80 limbMask80
        foldSpec80 es os = true →
      ∀ idx < es.length,
        (∑ r ∈ Finset.range 1472, (packed36Coeff (es.getD idx 0) r).natAbs ^ 2) +
          (∑ r ∈ Finset.range 1472, (packed36Coeff (os.getD idx 0) r).natAbs ^ 2) ≤
          2 ^ 64 := by
    intro es
    induction es with
    | nil => intro os _ _ idx hidx; simp at hidx
    | cons he hes ih =>
        intro os hlo hchk idx hidx
        rcases os with _ | ⟨ho, hos⟩
        · simp at hlo
        · unfold checkInnerCarrierNorms.go at hchk
          rw [swarSumSqRowInnerCPS_eta] at hchk
          set gE := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
            foldSpec80.folds he (fun g _ => g)
          set sqE := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
            foldSpec80.folds he (fun _ s => s)
          rw [swarSumSqRowInnerCPS_eta] at hchk
          set gO := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
            foldSpec80.folds ho (fun g _ => g)
          set sqO := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
            foldSpec80.folds ho (fun _ s => s)
          by_cases hcond : (gE && gO && decide (sqE + sqO ≤ 1 <<< 64)) = true
          · simp only [hcond, ↓reduceIte] at hchk
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            rcases hcond with ⟨⟨hgE, hgO⟩, hle64⟩
            rcases idx with _ | idx
            · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
              have he_eq := swarSumSqRowInnerCPS_sound he (g := gE) (sq := sqE)
                (by rw [swarSumSqRowInnerCPS_eta]; exact ⟨rfl, rfl⟩) hgE
              have ho_eq := swarSumSqRowInnerCPS_sound ho (g := gO) (sq := sqO)
                (by rw [swarSumSqRowInnerCPS_eta]; exact ⟨rfl, rfl⟩) hgO
              rw [← he_eq, ← ho_eq]
              have h64 : (1 <<< 64 : ℕ) = 2 ^ 64 := by decide
              rwa [h64] at hle64
            · simp only [List.getD, List.getElem?_cons_succ]
              exact ih hos (Nat.succ.inj hlo) hchk idx (Nat.lt_of_succ_lt_succ hidx)
          · simp [hcond] at hchk
  exact hwalk evRows odRows hlen hgo

private lemma pair_list_bound_append {P : ℕ → ℕ → Prop} {e1 o1 e2 o2 : List ℕ}
    (h1 : e1.length = o1.length ∧ ∀ i < e1.length, P (e1.getD i 0) (o1.getD i 0))
    (h2 : e2.length = o2.length ∧ ∀ i < e2.length, P (e2.getD i 0) (o2.getD i 0)) :
    (e1 ++ e2).length = (o1 ++ o2).length ∧
      ∀ i < (e1 ++ e2).length, P ((e1 ++ e2).getD i 0) ((o1 ++ o2).getD i 0) := by
  refine ⟨by simp [h1.1, h2.1], fun i hi => ?_⟩
  rw [List.length_append] at hi
  by_cases hlt : i < e1.length
  · have hlt_o : i < o1.length := h1.1 ▸ hlt
    simp only [List.getD, List.getElem?_append_left hlt, List.getElem?_append_left hlt_o]
    exact h1.2 i hlt
  · have hge : e1.length ≤ i := not_lt.mp hlt
    have hge_o : o1.length ≤ i := h1.1 ▸ hge
    simp only [List.getD, List.getElem?_append_right hge, List.getElem?_append_right hge_o, ← h1.1]
    exact h2.2 (i - e1.length) (by omega_safe)

lemma sum_sq_norm_innerQuantComplex_le_one {n : ℕ} (hn : n < 633) :
    (∑ k ∈ Finset.range 2944, ‖innerQuantComplex n k‖ ^ 2) ≤ 1 := by
  have hb1 := checkInnerCarrierNorms_imp innerFundamentalNorms_ok
  have hb2 := checkInnerCarrierNorms_imp innerLowerCarrierNorms_ok
  have hb3 := checkInnerCarrierNorms_imp innerCentralCarrierNorms_ok
  have hb4 := checkInnerCarrierNorms_imp innerUpperCarrierNorms_ok
  have hb5 := checkInnerCarrierNorms_imp innerEvanescentNorms_ok
  have hall := pair_list_bound_append
    (pair_list_bound_append (pair_list_bound_append (pair_list_bound_append hb1 hb2) hb3) hb4) hb5
  change allInnerEvenRows36.length = allInnerOddRows36.length ∧ _ at hall
  have hlen_ev : allInnerEvenRows36.length = 633 := innerStaticHeader_facts.2.2.2.2.1
  have hnat_bd := hall.2 n (hlen_ev.symm ▸ hn)
  have hsplit_2944 :
      (∑ k ∈ Finset.range 2944, ‖innerQuantComplex n k‖ ^ 2) =
        (∑ r ∈ Finset.range 1472,
          ((innerQuantEven n r) ^ 2 + (innerQuantOdd n r) ^ 2)) := by
    have hbij : Finset.range 2944 =
        (Finset.range 1472).image (fun r => 2 * r) ∪
          (Finset.range 1472).image (fun r => 2 * r + 1) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
      constructor
      · intro hk
        rcases Nat.mod_two_eq_zero_or_one k with hm | hm
        · left; exact ⟨k / 2, by omega_safe, by omega_safe⟩
        · right; exact ⟨k / 2, by omega_safe, by omega_safe⟩
      · rintro (⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩) <;> omega_safe
    have hdisj : Disjoint ((Finset.range 1472).image (fun r => 2 * r))
        ((Finset.range 1472).image (fun r => 2 * r + 1)) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨r1, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨r2, _, heq⟩
      omega_safe
    rw [hbij, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega_safe),
      Finset.sum_image (fun a _ b _ h => by omega_safe),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold innerQuantComplex
    have hev_mod : (2 * r) % 2 = 0 := by omega_safe
    have hod_mod : (2 * r + 1) % 2 ≠ 0 := by omega_safe
    have hd1 : (2 * r) / 2 = r := by omega_safe
    have hd2 : (2 * r + 1) / 2 = r := by omega_safe
    simp only [hev_mod, hod_mod, ↓reduceIte, hd1, hd2, Complex.norm_real,
      norm_mul, Complex.norm_I, one_mul, Real.norm_eq_abs, sq_abs]
  rw [hsplit_2944]
  have hreal_bd :
      (∑ r ∈ Finset.range 1472, ((innerQuantEven n r) ^ 2 + (innerQuantOdd n r) ^ 2)) =
        (((∑ r ∈ Finset.range 1472, (packed36Coeff (allInnerEvenRows36.getD n 0) r).natAbs ^ 2) +
          (∑ r ∈ Finset.range 1472, (packed36Coeff (allInnerOddRows36.getD n 0) r).natAbs ^ 2) : ℕ) : ℝ) /
          (2 : ℝ) ^ 64 := by
    unfold innerQuantEven innerQuantOdd
    push_cast
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => ?_
    have h1 : ((packed36Coeff (allInnerEvenRows36.getD n 0) r).natAbs : ℝ) ^ 2 =
        (packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    have h2 : ((packed36Coeff (allInnerOddRows36.getD n 0) r).natAbs : ℝ) ^ 2 =
        (packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) ^ 2 := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, sq_abs]
    rw [h1, h2]
    ring
  rw [hreal_bd, div_le_one (by positivity)]
  have hcast :
      (((∑ r ∈ Finset.range 1472, (packed36Coeff (allInnerEvenRows36.getD n 0) r).natAbs ^ 2) +
        (∑ r ∈ Finset.range 1472, (packed36Coeff (allInnerOddRows36.getD n 0) r).natAbs ^ 2) : ℕ) : ℝ) ≤
        ((2 ^ 64 : ℕ) : ℝ) := by
    exact_mod_cast hnat_bd
  simpa using hcast

/-! ## 3. `63`-Bit Normalized Interval Arithmetic and Active-Window Gaussian Table Soundness -/

def valMant (m : ℕ) (s : ℤ) : ℝ :=
  (m : ℝ) * (2 : ℝ) ^ (-s)

lemma valMant_nonneg (m : ℕ) (s : ℤ) : 0 ≤ valMant m s :=
  mul_nonneg (Nat.cast_nonneg m) (zpow_nonneg (by norm_num) (-s))

lemma mulMantLoStrict_le (m1 : ℕ) (s1 : ℤ) (m2 : ℕ) (s2 : ℤ) :
    valMant (mul63LoStrict m1 s1 m2 s2).mant (mul63LoStrict m1 s1 m2 s2).exp ≤
      valMant m1 s1 * valMant m2 s2 := by
  rw [mul63LoStrict_eq]
  unfold mul63Lo valMant
  dsimp only
  have hmul_val : ((m1 : ℝ) * (2 : ℝ) ^ (-s1)) * ((m2 : ℝ) * (2 : ℝ) ^ (-s2)) =
      ((m1 * m2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(s1 + s2)) := by
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [hmul_val]
  split_ifs with hp
  · dsimp only
    rw [nat_shiftRight_eq_div_pow]
    have hdiv : (((m1 * m2) / 2 ^ 63 : ℕ) : ℝ) * (2 : ℝ) ^ (63 : ℕ) ≤ ((m1 * m2 : ℕ) : ℝ) := by
      have hn : ((m1 * m2) / 2 ^ 63) * 2 ^ 63 ≤ m1 * m2 := Nat.div_mul_le_self _ _
      exact_mod_cast hn
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 63)) = (2 : ℝ) ^ (63 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 63) = (63 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv (zpow_nonneg (by norm_num) _)
  · dsimp only
    rw [nat_shiftRight_eq_div_pow]
    have hdiv : (((m1 * m2) / 2 ^ 62 : ℕ) : ℝ) * (2 : ℝ) ^ (62 : ℕ) ≤ ((m1 * m2 : ℕ) : ℝ) := by
      have hn : ((m1 * m2) / 2 ^ 62) * 2 ^ 62 ≤ m1 * m2 := Nat.div_mul_le_self _ _
      exact_mod_cast hn
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 62)) = (2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 62) = (62 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hdiv (zpow_nonneg (by norm_num) _)

lemma le_mulMantHiStrict (m1 : ℕ) (s1 : ℤ) (m2 : ℕ) (s2 : ℤ)
    (hm1 : m1 ≤ 2 ^ 63) (hm2 : m2 ≤ 2 ^ 63) :
    valMant m1 s1 * valMant m2 s2 ≤
      valMant (mul63HiStrict m1 s1 m2 s2).mant (mul63HiStrict m1 s1 m2 s2).exp ∧
    (mul63HiStrict m1 s1 m2 s2).mant ≤ 2 ^ 63 := by
  rw [mul63HiStrict_eq]
  unfold mul63Hi valMant
  dsimp only
  have hm63 : (1 <<< 63 : ℕ) = 2 ^ 63 := by decide
  have hm62 : (1 <<< 62 : ℕ) = 2 ^ 62 := by decide
  have hm125 : (1 <<< 125 : ℕ) = 2 ^ 125 := by decide
  have hprod_le : m1 * m2 ≤ 2 ^ 126 := by
    calc m1 * m2 ≤ 2 ^ 63 * 2 ^ 63 := Nat.mul_le_mul hm1 hm2
      _ = 2 ^ 126 := by decide
  have hmul_val : ((m1 : ℝ) * (2 : ℝ) ^ (-s1)) * ((m2 : ℝ) * (2 : ℝ) ^ (-s2)) =
      ((m1 * m2 : ℕ) : ℝ) * (2 : ℝ) ^ (-(s1 + s2)) := by
    push_cast
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [hmul_val]
  split_ifs with hp hq1 hq2
  · dsimp only
    rw [nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow, hm63] at hq1 ⊢
    set q := (m1 * m2 + 2 ^ 63 - 1) / 2 ^ 63
    have hceil : m1 * m2 ≤ ((q + 1) / 2) * 2 ^ 64 := by
      have h1 : m1 * m2 ≤ q * 2 ^ 63 := by dsimp only [q]; omega_safe
      have h2 : q ≤ ((q + 1) / 2) * 2 := by omega_safe
      calc m1 * m2 ≤ q * 2 ^ 63 := h1
        _ ≤ (((q + 1) / 2) * 2) * 2 ^ 63 := Nat.mul_le_mul_right _ h2
        _ = ((q + 1) / 2) * 2 ^ 64 := by ring
    have hq_bd : (q + 1) / 2 ≤ 2 ^ 63 := by dsimp only [q]; omega_safe
    refine ⟨?_, hq_bd⟩
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 64)) = (2 : ℝ) ^ (64 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 64) = (64 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) (zpow_nonneg (by norm_num) _)
  · dsimp only
    rw [nat_shiftRight_eq_div_pow, hm63] at hq1 ⊢
    set q := (m1 * m2 + 2 ^ 63 - 1) / 2 ^ 63
    have hceil : m1 * m2 ≤ q * 2 ^ 63 := by dsimp only [q]; omega_safe
    refine ⟨?_, by omega_safe⟩
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 63)) = (2 : ℝ) ^ (63 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 63) = (63 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) (zpow_nonneg (by norm_num) _)
  · dsimp only
    rw [hm125] at hp
    rw [nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow, hm62, hm63] at hq2 ⊢
    set q := (m1 * m2 + 2 ^ 62 - 1) / 2 ^ 62
    have hceil : m1 * m2 ≤ ((q + 1) / 2) * 2 ^ 63 := by
      have h1 : m1 * m2 ≤ q * 2 ^ 62 := by dsimp only [q]; omega_safe
      have h2 : q ≤ ((q + 1) / 2) * 2 := by omega_safe
      calc m1 * m2 ≤ q * 2 ^ 62 := h1
        _ ≤ (((q + 1) / 2) * 2) * 2 ^ 62 := Nat.mul_le_mul_right _ h2
        _ = ((q + 1) / 2) * 2 ^ 63 := by ring
    have hq_bd : (q + 1) / 2 ≤ 2 ^ 63 := by dsimp only [q]; omega_safe
    refine ⟨?_, hq_bd⟩
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 63)) = (2 : ℝ) ^ (63 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 63) = (63 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) (zpow_nonneg (by norm_num) _)
  · dsimp only
    rw [nat_shiftRight_eq_div_pow, hm62, hm63] at hq2 ⊢
    set q := (m1 * m2 + 2 ^ 62 - 1) / 2 ^ 62
    have hceil : m1 * m2 ≤ q * 2 ^ 62 := by dsimp only [q]; omega_safe
    refine ⟨?_, by omega_safe⟩
    have hz : (2 : ℝ) ^ (-(s1 + s2 - 62)) = (2 : ℝ) ^ (62 : ℕ) * (2 : ℝ) ^ (-(s1 + s2)) := by
      have hexp : -(s1 + s2 - 62) = (62 : ℤ) + -(s1 + s2) := by ring
      rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    rw [hz, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hceil) (zpow_nonneg (by norm_num) _)

lemma powMantLoStrict_le :
    ∀ (fuel bm : ℕ) (bs : ℤ) (e rm : ℕ) (rs : ℤ) {b r : ℝ},
      0 ≤ b → 0 ≤ r →
      valMant bm bs ≤ b → valMant rm rs ≤ r → e < 2 ^ fuel →
      valMant (pow63LoStrict fuel bm bs e rm rs).mant (pow63LoStrict fuel bm bs e rm rs).exp ≤
        r * b ^ e
  | 0, _, _, e, rm, rs, _, r, _, _, _, hr, he => by
      have he0 : e = 0 := by simpa using he
      subst he0; simpa [pow63LoStrict] using hr
  | fuel + 1, bm, bs, e, rm, rs, b, r, hb_nn, hr_nn, hb, hr, he => by
      unfold pow63LoStrict
      by_cases he0 : (e == 0) = true
      · simp only [he0, ↓reduceIte]
        have : e = 0 := beq_iff_eq.mp he0
        subst this; simpa using hr
      · simp only [he0, Bool.false_eq_true, ↓reduceIte]
        have he_shr : e >>> 1 < 2 ^ fuel := by
          rw [nat_shiftRight_eq_div_pow, pow_one]
          rw [pow_succ] at he; omega_safe
        by_cases hodd : ((e &&& 1) == 1) = true
        · simp only [hodd, ↓reduceIte]
          have hmod : e % 2 = 1 := by
            have := beq_iff_eq.mp hodd
            rwa [Nat.and_one_is_mod] at this
          have hdecomp : e = 2 * (e >>> 1) + 1 := by
            rw [nat_shiftRight_eq_div_pow, pow_one]; omega_safe
          have hrm' : valMant (mul63LoStrict rm rs bm bs).mant (mul63LoStrict rm rs bm bs).exp ≤
              r * b :=
            (mulMantLoStrict_le rm rs bm bs).trans
              (mul_le_mul hr hb (valMant_nonneg _ _) hr_nn)
          have hbm' : valMant (mul63LoStrict bm bs bm bs).mant (mul63LoStrict bm bs bm bs).exp ≤
              b ^ 2 := by
            rw [sq]
            exact (mulMantLoStrict_le bm bs bm bs).trans
              (mul_le_mul hb hb (valMant_nonneg _ _) hb_nn)
          have ih := powMantLoStrict_le fuel
            (mul63LoStrict bm bs bm bs).mant (mul63LoStrict bm bs bm bs).exp
            (e >>> 1)
            (mul63LoStrict rm rs bm bs).mant (mul63LoStrict rm rs bm bs).exp
            (sq_nonneg b) (mul_nonneg hr_nn hb_nn) hbm' hrm' he_shr
          have hpow : (r * b) * (b ^ 2) ^ (e >>> 1) = r * b ^ e := by
            conv_rhs => rw [hdecomp, pow_add, pow_one, pow_mul]
            ring
          exact ih.trans_eq hpow
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          have hmod : e % 2 = 0 := by
            have : (e &&& 1) ≠ 1 := by intro hc; exact Bool.false_ne_true (hodd.symm.trans (beq_iff_eq.mpr hc))
            rw [Nat.and_one_is_mod] at this; omega_safe
          have hdecomp : e = 2 * (e >>> 1) := by
            rw [nat_shiftRight_eq_div_pow, pow_one]; omega_safe
          have hbm' : valMant (mul63LoStrict bm bs bm bs).mant (mul63LoStrict bm bs bm bs).exp ≤
              b ^ 2 := by
            rw [sq]
            exact (mulMantLoStrict_le bm bs bm bs).trans
              (mul_le_mul hb hb (valMant_nonneg _ _) hb_nn)
          have ih := powMantLoStrict_le fuel
            (mul63LoStrict bm bs bm bs).mant (mul63LoStrict bm bs bm bs).exp
            (e >>> 1) rm rs
            (sq_nonneg b) hr_nn hbm' hr he_shr
          have hpow : r * (b ^ 2) ^ (e >>> 1) = r * b ^ e := by
            conv_rhs => rw [hdecomp, pow_mul]
          exact ih.trans_eq hpow

lemma le_powMantHiStrict :
    ∀ (fuel bm : ℕ) (bs : ℤ) (e rm : ℕ) (rs : ℤ) {b r : ℝ},
      0 ≤ b → 0 ≤ r →
      b ≤ valMant bm bs → r ≤ valMant rm rs →
      bm ≤ 2 ^ 63 → rm ≤ 2 ^ 63 → e < 2 ^ fuel →
      r * b ^ e ≤
        valMant (pow63HiStrict fuel bm bs e rm rs).mant (pow63HiStrict fuel bm bs e rm rs).exp ∧
      (pow63HiStrict fuel bm bs e rm rs).mant ≤ 2 ^ 63
  | 0, _, _, e, rm, rs, _, _, _, _, _, hr, _, hrm, he => by
      have he0 : e = 0 := by simpa using he
      subst he0; simpa [pow63HiStrict] using ⟨hr, hrm⟩
  | fuel + 1, bm, bs, e, rm, rs, b, r, hb_nn, hr_nn, hb, hr, hbm, hrm, he => by
      unfold pow63HiStrict
      by_cases he0 : (e == 0) = true
      · simp only [he0, ↓reduceIte]
        have : e = 0 := beq_iff_eq.mp he0
        subst this; simpa using ⟨hr, hrm⟩
      · simp only [he0, Bool.false_eq_true, ↓reduceIte]
        have he_shr : e >>> 1 < 2 ^ fuel := by
          rw [nat_shiftRight_eq_div_pow, pow_one]; rw [pow_succ] at he; omega_safe
        obtain ⟨hbm_sq, hbm_cap⟩ := le_mulMantHiStrict bm bs bm bs hbm hbm
        have hbm' : b ^ 2 ≤ valMant (mul63HiStrict bm bs bm bs).mant (mul63HiStrict bm bs bm bs).exp := by
          rw [sq]; exact (mul_le_mul hb hb hb_nn (valMant_nonneg _ _)).trans hbm_sq
        by_cases hodd : ((e &&& 1) == 1) = true
        · simp only [hodd, ↓reduceIte]
          have hmod : e % 2 = 1 := by
            have := beq_iff_eq.mp hodd; rwa [Nat.and_one_is_mod] at this
          have hdecomp : e = 2 * (e >>> 1) + 1 := by
            rw [nat_shiftRight_eq_div_pow, pow_one]; omega_safe
          obtain ⟨hrm_mul, hrm_cap⟩ := le_mulMantHiStrict rm rs bm bs hrm hbm
          have hrm' : r * b ≤ valMant (mul63HiStrict rm rs bm bs).mant (mul63HiStrict rm rs bm bs).exp :=
            (mul_le_mul hr hb hb_nn (valMant_nonneg _ _)).trans hrm_mul
          obtain ⟨ih_le, ih_cap⟩ := le_powMantHiStrict fuel
            (mul63HiStrict bm bs bm bs).mant (mul63HiStrict bm bs bm bs).exp
            (e >>> 1)
            (mul63HiStrict rm rs bm bs).mant (mul63HiStrict rm rs bm bs).exp
            (sq_nonneg b) (mul_nonneg hr_nn hb_nn) hbm' hrm' hbm_cap hrm_cap he_shr
          have hpow : r * b ^ e = (r * b) * (b ^ 2) ^ (e >>> 1) := by
            conv_lhs => rw [hdecomp, pow_add, pow_one, pow_mul]
            ring
          exact ⟨hpow ▸ ih_le, ih_cap⟩
        · simp only [hodd, Bool.false_eq_true, ↓reduceIte]
          have hmod : e % 2 = 0 := by
            have : (e &&& 1) ≠ 1 := by intro hc; exact Bool.false_ne_true (hodd.symm.trans (beq_iff_eq.mpr hc))
            rw [Nat.and_one_is_mod] at this; omega_safe
          have hdecomp : e = 2 * (e >>> 1) := by
            rw [nat_shiftRight_eq_div_pow, pow_one]; omega_safe
          obtain ⟨ih_le, ih_cap⟩ := le_powMantHiStrict fuel
            (mul63HiStrict bm bs bm bs).mant (mul63HiStrict bm bs bm bs).exp
            (e >>> 1) rm rs (sq_nonneg b) hr_nn hbm' hr hbm_cap hrm he_shr
          have hpow : r * b ^ e = r * (b ^ 2) ^ (e >>> 1) := by
            conv_lhs => rw [hdecomp, pow_mul]
          exact ⟨hpow ▸ ih_le, ih_cap⟩

lemma toScaleLo_le (m : ℕ) (s : ℤ) :
    (toSf64Lo m s : ℝ) / (2 : ℝ) ^ 64 ≤ valMant m s := by
  unfold toSf64Lo valMant
  split_ifs with hs hsh
  · simp only [Nat.cast_zero, zero_div]
    exact mul_nonneg (Nat.cast_nonneg m) (zpow_nonneg (by norm_num) _)
  · rw [nat_shiftRight_eq_div_pow]
    set sh := (s - 64).toNat
    have hsh_eq : (sh : ℤ) = s - 64 := Int.toNat_of_nonneg (by omega_safe)
    have hdiv : ((m / 2 ^ sh : ℕ) : ℝ) * (2 : ℝ) ^ sh ≤ (m : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self m (2 ^ sh)
    rw [div_le_iff₀ (by positivity)]
    have hz : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (64 : ℕ) = ((2 : ℝ) ^ sh)⁻¹ := by
      rw [← zpow_natCast (2 : ℝ) 64, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -s + (64 : ℤ) = -(sh : ℤ) := by omega_safe
      rw [hexp, zpow_neg, zpow_natCast]
    rw [mul_assoc, hz]
    exact (le_div_iff₀ (by positivity)).mpr hdiv
  · rw [Nat.shiftLeft_eq]
    set sh := (64 - s).toNat
    have hsh_eq : (sh : ℤ) = 64 - s := Int.toNat_of_nonneg (by omega_safe)
    push_cast
    rw [div_le_iff₀ (by positivity), mul_assoc, ← zpow_natCast (2 : ℝ) 64,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : -s + (64 : ℤ) = (sh : ℤ) := by omega_safe
    rw [hexp, zpow_natCast]

lemma le_toScaleHi (m : ℕ) (s : ℤ) (hm : m ≤ 2 ^ 63) :
    valMant m s ≤ (toSf64Hi m s : ℝ) / (2 : ℝ) ^ 64 := by
  unfold toSf64Hi valMant
  split_ifs with hs hsh
  · rw [Nat.cast_one, le_div_iff₀ (by positivity), mul_assoc]
    have h64 : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (64 : ℕ) = (2 : ℝ) ^ (64 - s) := by
      rw [← zpow_natCast (2 : ℝ) 64, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      congr 1; ring
    rw [h64]
    have hs128 : 128 ≤ s := by omega_safe
    have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (64 : ℤ) := by
      have : m ≤ 2 ^ 64 := le_trans hm (by decide)
      simpa using (by exact_mod_cast this : (m : ℝ) ≤ ((2 ^ 64 : ℕ) : ℝ))
    have hz_le : (2 : ℝ) ^ (64 - s) ≤ (2 : ℝ) ^ (-64 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega_safe)
    calc (m : ℝ) * (2 : ℝ) ^ (64 - s)
        ≤ (2 : ℝ) ^ (64 : ℤ) * (2 : ℝ) ^ (-64 : ℤ) :=
          mul_le_mul hm_le hz_le (zpow_nonneg (by norm_num) _) (by positivity)
      _ = 1 := by rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; norm_num
  · rw [nat_shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    set sh := (s - 64).toNat
    have hsh_eq : (sh : ℤ) = s - 64 := Int.toNat_of_nonneg (by omega_safe)
    have hceil : (m : ℝ) ≤ (((m + 2 ^ sh - 1) / 2 ^ sh : ℕ) : ℝ) * (2 : ℝ) ^ sh := by
      have hn : m ≤ ((m + 2 ^ sh - 1) / 2 ^ sh) * 2 ^ sh := by
        have hpos : 0 < 2 ^ sh := by positivity
        omega_safe
      exact_mod_cast hn
    rw [le_div_iff₀ (by positivity), mul_assoc]
    have hz : (2 : ℝ) ^ (-s) * (2 : ℝ) ^ (64 : ℕ) = ((2 : ℝ) ^ sh)⁻¹ := by
      rw [← zpow_natCast (2 : ℝ) 64, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have hexp : -s + (64 : ℤ) = -(sh : ℤ) := by omega_safe
      rw [hexp, zpow_neg, zpow_natCast]
    rw [hz]
    exact (div_le_iff₀ (by positivity)).mpr hceil
  · rw [Nat.shiftLeft_eq]
    set sh := (64 - s).toNat
    have hsh_eq : (sh : ℤ) = 64 - s := Int.toNat_of_nonneg (by omega_safe)
    push_cast
    rw [le_div_iff₀ (by positivity), mul_assoc, ← zpow_natCast (2 : ℝ) 64,
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    have hexp : -s + (64 : ℤ) = (sh : ℤ) := by omega_safe
    rw [hexp, zpow_natCast]

lemma normSmallModeMant_sound (m : ℕ) (hm : m ≤ 511) :
    valMant (normSmallMode63 m).1 (normSmallMode63 m).2 = (m : ℝ) ∧
    (normSmallMode63 m).1 ≤ 2 ^ 63 := by
  have hval : ∀ (fuel sh : ℕ),
      valMant (normSmallMode63.findSh m fuel sh).1 (normSmallMode63.findSh m fuel sh).2 = (m : ℝ) := by
    intro fuel
    induction fuel with
    | zero =>
        intro sh
        unfold normSmallMode63.findSh valMant
        rw [Nat.shiftLeft_eq]; push_cast
        rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    | succ fuel ih =>
        intro sh
        unfold normSmallMode63.findSh
        split_ifs
        · unfold valMant; rw [Nat.shiftLeft_eq]; push_cast
          rw [zpow_neg, zpow_natCast, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
        · exact ih (sh + 1)
  have hcap : ∀ (fuel sh : ℕ), m * 2 ^ sh ≤ 2 ^ 63 →
      (normSmallMode63.findSh m fuel sh).1 ≤ 2 ^ 63 := by
    intro fuel
    induction fuel with
    | zero =>
        intro sh hle
        simpa [normSmallMode63.findSh, Nat.shiftLeft_eq] using hle
    | succ fuel ih =>
        intro sh hle
        unfold normSmallMode63.findSh
        split_ifs with hge
        · simpa [Nat.shiftLeft_eq] using hle
        · refine ih (sh + 1) ?_
          have hlt : m * 2 ^ sh < 2 ^ 62 := by
            have hm62 : (1 <<< 62 : ℕ) = 2 ^ 62 := by decide
            rw [Nat.shiftLeft_eq, hm62] at hge
            omega_safe
          rw [pow_succ]; omega_safe
  refine ⟨hval 12 53, hcap 12 53 ?_⟩
  omega_safe

lemma exp_neg_step_bounds :
    valMant innerExpNeg128Lo63 63 ≤ Real.exp (-1 / 128) ∧
    Real.exp (-1 / 128) ≤ valMant innerExpNeg128Hi63 63 ∧
    innerExpNeg128Hi63 ≤ 2 ^ 63 := by
  have habs := abs_exp_sub_taylor_eleven_le (w := (-1 / 128 : ℝ)) (by norm_num)
  rw [abs_le] at habs
  set S : ℝ := ∑ j ∈ Finset.range 11, (-1 / 128 : ℝ) ^ j / (j.factorial : ℝ)
  have hlo : valMant innerExpNeg128Lo63 63 ≤ S - 1 / 10 ^ 25 := by
    dsimp only [valMant, S, innerExpNeg128Lo63]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  have hhi : S + 1 / 10 ^ 25 ≤ valMant innerExpNeg128Hi63 63 := by
    dsimp only [valMant, S, innerExpNeg128Hi63]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact ⟨by linarith [habs.1], by linarith [habs.2], by decide⟩


/-! ### 3b. Active-Window `68`-Bit Gaussian Mode Table Soundness (`1 ≤ m ≤ 511`) -/

def allInnerGaussEvenRows : List (ℕ × ℕ) :=
  innerGaussEvenSubharmonic68 ++ innerGaussEvenLowerCarrier68 ++
    innerGaussEvenMidCarrier68 ++ innerGaussEvenUpperCarrier68

def allInnerGaussOddRows : List (ℕ × ℕ) :=
  innerGaussOddSubharmonic68 ++ innerGaussOddLowerCarrier68 ++
    innerGaussOddMidCarrier68 ++ innerGaussOddUpperCarrier68

def lookupGaussRowPacked (row : ℕ × ℕ) (r : ℕ) : ℕ :=
  if r < row.1 then 0 else natLimb 68 row.2 (r - row.1)

lemma hermiteGaussMode_nonneg_of_nonneg {α : ℝ} (hα : 0 ≤ α) :
    ∀ k : ℕ, 0 ≤ hermiteGaussMode α k
  | 0 => by rw [hermiteGaussMode_zero]; exact (Real.exp_pos _).le
  | k + 1 => by
      rw [hermiteGaussMode_succ]
      exact mul_nonneg (div_nonneg hα (Real.sqrt_nonneg _)) (hermiteGaussMode_nonneg_of_nonneg hα k)

lemma hermiteGaussMode_sq_eq (α : ℝ) :
    ∀ k : ℕ, (hermiteGaussMode α k) ^ 2 =
      ((α ^ 2) ^ k / (k.factorial : ℝ)) * Real.exp (-α ^ 2)
  | 0 => by
      rw [hermiteGaussMode_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul,
        sq, ← Real.exp_add]
      congr 1; ring
  | k + 1 => by
      rw [hermiteGaussMode_succ, mul_pow, hermiteGaussMode_sq_eq α k, div_pow,
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ)),
        Nat.factorial_succ, Nat.cast_mul]
      ring

lemma hermiteGaussMode_le_one {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    hermiteGaussMode α k ≤ 1 := by
  have hnn := hermiteGaussMode_nonneg_of_nonneg hα k
  have hsq : (hermiteGaussMode α k) ^ 2 ≤ 1 := by
    rw [hermiteGaussMode_sq_eq]
    have hterm : (α ^ 2) ^ k / (k.factorial : ℝ) ≤ Real.exp (α ^ 2) := by
      have hsingle : (α ^ 2) ^ k / (k.factorial : ℝ) ≤
          ∑ j ∈ Finset.range (k + 1), (α ^ 2) ^ j / (j.factorial : ℝ) :=
        Finset.single_le_sum
          (fun j _ => div_nonneg (pow_nonneg (sq_nonneg α) j) (Nat.cast_nonneg _))
          (Finset.mem_range.mpr (Nat.lt_succ_self k))
      exact hsingle.trans (Real.sum_le_exp_of_nonneg (sq_nonneg α) (k + 1))
    calc ((α ^ 2) ^ k / (k.factorial : ℝ)) * Real.exp (-α ^ 2)
        ≤ Real.exp (α ^ 2) * Real.exp (-α ^ 2) :=
          mul_le_mul_of_nonneg_right hterm (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

lemma invEightSqrtNorm_bounds {k : ℕ} (hk : k < 2943) :
    let (lo, hi, sh) := innerInv8SqrtNorm.getD k (0, 0, 0)
    valMant lo (sh : ℤ) ≤ 1 / (8 * √((k + 1 : ℕ) : ℝ)) ∧
    1 / (8 * √((k + 1 : ℕ) : ℝ)) ≤ valMant hi (sh : ℤ) ∧
    hi ≤ 2 ^ 63 := by
  have h := innerStaticHeader_facts.2.2.2.1 k hk
  rcases h_eq : innerInv8SqrtNorm.getD k (0, 0, 0) with ⟨lo, hi, sh⟩
  rw [h_eq] at h
  dsimp only at h ⊢
  rcases h with ⟨_, _, hhi63, hlo_sq, hhi_sq⟩
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < 64 * ((k + 1 : ℕ) : ℝ) := by positivity
  have h2sh_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * sh) := by positivity
  have hlo_r : ((lo : ℝ) * (2 : ℝ) ^ (-(sh : ℤ))) ^ 2 ≤ (1 / (8 * √((k + 1 : ℕ) : ℝ))) ^ 2 := by
    have hcast : (lo : ℝ) ^ 2 * (64 * ((k + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (2 * sh) := by
      have hc : ((lo * lo * (64 * (k + 1)) : ℕ) : ℝ) ≤ ((2 ^ (2 * sh) : ℕ) : ℝ) :=
        by exact_mod_cast hlo_sq
      push_cast at hc; nlinarith
    have hval_sq : ((lo : ℝ) * (2 : ℝ) ^ (-(sh : ℤ))) ^ 2 = (lo : ℝ) ^ 2 / (2 : ℝ) ^ (2 * sh) := by
      rw [mul_pow, zpow_neg, ← inv_pow, ← div_eq_mul_inv, zpow_natCast, ← pow_mul, mul_comm sh 2]
    have hrhs_sq : (1 / (8 * √((k + 1 : ℕ) : ℝ))) ^ 2 = 1 / (64 * ((k + 1 : ℕ) : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le]; norm_num
    rw [hval_sq, hrhs_sq, div_le_div_iff₀ h2sh_pos hden_pos, one_mul]
    exact hcast
  have hhi_r : (1 / (8 * √((k + 1 : ℕ) : ℝ))) ^ 2 ≤ ((hi : ℝ) * (2 : ℝ) ^ (-(sh : ℤ))) ^ 2 := by
    have hcast : (2 : ℝ) ^ (2 * sh) ≤ (hi : ℝ) ^ 2 * (64 * ((k + 1 : ℕ) : ℝ)) := by
      have hc : ((2 ^ (2 * sh) : ℕ) : ℝ) ≤ ((hi * hi * (64 * (k + 1)) : ℕ) : ℝ) :=
        by exact_mod_cast hhi_sq
      push_cast at hc; nlinarith
    have hval_sq : ((hi : ℝ) * (2 : ℝ) ^ (-(sh : ℤ))) ^ 2 = (hi : ℝ) ^ 2 / (2 : ℝ) ^ (2 * sh) := by
      rw [mul_pow, zpow_neg, ← inv_pow, ← div_eq_mul_inv, zpow_natCast, ← pow_mul, mul_comm sh 2]
    have hrhs_sq : (1 / (8 * √((k + 1 : ℕ) : ℝ))) ^ 2 = 1 / (64 * ((k + 1 : ℕ) : ℝ)) := by
      rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hk_pos.le]; norm_num
    rw [hval_sq, hrhs_sq, div_le_div_iff₀ hden_pos h2sh_pos, one_mul]
    exact hcast
  have hv_lo_nn : 0 ≤ valMant lo (sh : ℤ) := valMant_nonneg _ _
  have hv_hi_nn : 0 ≤ valMant hi (sh : ℤ) := valMant_nonneg _ _
  have ht_nn : (0 : ℝ) ≤ 1 / (8 * √((k + 1 : ℕ) : ℝ)) := by positivity
  refine ⟨?_, ?_, le_of_lt hhi63⟩
  · rw [← Real.sqrt_sq hv_lo_nn, ← Real.sqrt_sq ht_nn]; exact Real.sqrt_le_sqrt hlo_r
  · rw [← Real.sqrt_sq ht_nn, ← Real.sqrt_sq hv_hi_nn]; exact Real.sqrt_le_sqrt hhi_r

private lemma buildBlockFactors_fold_sound :
    ∀ (xs : List (ℕ × ℕ × ℕ)) (base : ℕ) (mlo : ℕ) (slo : ℤ) (mhi : ℕ) (shi : ℤ) (acc : ℝ),
      0 ≤ acc →
      valMant mlo slo ≤ acc → acc ≤ valMant mhi shi → mhi ≤ 2 ^ 63 →
      (∀ i < xs.length,
        let (ilo, ihi, ish) := xs.getD i (0, 0, 0)
        valMant ilo (ish : ℤ) ≤ 1 / (8 * √((base + i + 1 : ℕ) : ℝ)) ∧
        1 / (8 * √((base + i + 1 : ℕ) : ℝ)) ≤ valMant ihi (ish : ℤ) ∧
        ihi ≤ 2 ^ 63) →
      let res := buildBlock16Factors.fold16 xs mlo slo mhi shi
      valMant res.1.1 res.1.2 ≤
        acc * (∏ i ∈ Finset.range xs.length, (1 / (8 * √((base + i + 1 : ℕ) : ℝ)))) ∧
      acc * (∏ i ∈ Finset.range xs.length, (1 / (8 * √((base + i + 1 : ℕ) : ℝ)))) ≤
        valMant res.2.1 res.2.2 ∧
      res.2.1 ≤ 2 ^ 63 := by
  intro xs
  induction xs with
  | nil =>
      intro base mlo slo mhi shi acc _ hlo hhi hcap _
      simpa [buildBlock16Factors.fold16] using ⟨hlo, hhi, hcap⟩
  | cons x rest ih =>
      rcases x with ⟨ilo, ihi, ish⟩
      intro base mlo slo mhi shi acc hacc_nn hlo hhi hcap hxs
      have hx0 := hxs 0 (by simp)
      simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero] at hx0
      rcases hx0 with ⟨hilo, hihi, hihi_cap⟩
      set nlo := mul63LoStrict mlo slo ilo (ish : ℤ)
      set nhi := mul63HiStrict mhi shi ihi (ish : ℤ)
      have hnlo_le : valMant nlo.mant nlo.exp ≤ acc * (1 / (8 * √((base + 1 : ℕ) : ℝ))) :=
        (mulMantLoStrict_le mlo slo ilo (ish : ℤ)).trans
          (mul_le_mul hlo hilo (valMant_nonneg _ _) hacc_nn)
      obtain ⟨hnhi_mul, hnhi_cap⟩ := le_mulMantHiStrict mhi shi ihi (ish : ℤ) hcap hihi_cap
      have hnhi_ge : acc * (1 / (8 * √((base + 1 : ℕ) : ℝ))) ≤ valMant nhi.mant nhi.exp :=
        (mul_le_mul hhi hihi (by positivity) (valMant_nonneg _ _)).trans hnhi_mul
      have hrest : ∀ i < rest.length,
          let (ilo', ihi', ish') := rest.getD i (0, 0, 0)
          valMant ilo' (ish' : ℤ) ≤ 1 / (8 * √((base + 1 + i + 1 : ℕ) : ℝ)) ∧
          1 / (8 * √((base + 1 + i + 1 : ℕ) : ℝ)) ≤ valMant ihi' (ish' : ℤ) ∧
          ihi' ≤ 2 ^ 63 := by
        intro i hi
        have hs := hxs (i + 1) (Nat.succ_lt_succ hi)
        simp only [List.getD, List.getElem?_cons_succ] at hs
        have hadd : base + (i + 1) + 1 = base + 1 + i + 1 := by omega_safe
        rwa [← hadd]
      have hsub := ih (base + 1) nlo.mant nlo.exp nhi.mant nhi.exp
        (acc * (1 / (8 * √((base + 1 : ℕ) : ℝ))))
        (mul_nonneg hacc_nn (by positivity)) hnlo_le hnhi_ge hnhi_cap hrest
      have hprod :
          acc * (1 / (8 * √((base + 1 : ℕ) : ℝ))) *
            (∏ i ∈ Finset.range rest.length, (1 / (8 * √((base + 1 + i + 1 : ℕ) : ℝ)))) =
          acc * (∏ i ∈ Finset.range (rest.length + 1), (1 / (8 * √((base + i + 1 : ℕ) : ℝ)))) := by
        rw [Finset.prod_range_succ', Nat.add_zero, mul_comm (∏ _ ∈ _, _), ← mul_assoc]
        congr 2; refine Finset.prod_congr rfl fun i _ => by congr 3; omega_safe
      unfold buildBlock16Factors.fold16
      dsimp only
      rwa [hprod] at hsub

private lemma buildBlockFactors_sound :
    buildBlock16Factors.length = 183 ∧
    ∀ b < 183,
      let ((bloM, bloS), (bhiM, bhiS)) := buildBlock16Factors.getD b ((0, 0), (0, 0))
      valMant bloM bloS ≤ ∏ j ∈ Finset.range 16, (1 / (8 * √((16 * b + j + 1 : ℕ) : ℝ))) ∧
      (∏ j ∈ Finset.range 16, (1 / (8 * √((16 * b + j + 1 : ℕ) : ℝ)))) ≤ valMant bhiM bhiS ∧
      bhiM ≤ 2 ^ 63 := by
  have hinv_len : innerInv8SqrtNorm.length = 2943 := innerStaticHeader_facts.2.2.1
  have hval_one : valMant (1 <<< 62) 62 = 1 := by
    unfold valMant; rw [Nat.shiftLeft_eq, one_mul]; push_cast
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have hcap_one : (1 <<< 62 : ℕ) ≤ 2 ^ 63 := by decide
  have hgo : ∀ (rem baseBlk : ℕ) (xs : List (ℕ × ℕ × ℕ)),
      xs = innerInv8SqrtNorm.drop (16 * baseBlk) →
      baseBlk + rem ≤ 183 →
      (buildBlock16Factors.go rem xs).length = rem ∧
      ∀ j < rem,
        let ((bloM, bloS), (bhiM, bhiS)) := (buildBlock16Factors.go rem xs).getD j ((0, 0), (0, 0))
        valMant bloM bloS ≤
          ∏ i ∈ Finset.range 16, (1 / (8 * √((16 * (baseBlk + j) + i + 1 : ℕ) : ℝ))) ∧
        (∏ i ∈ Finset.range 16, (1 / (8 * √((16 * (baseBlk + j) + i + 1 : ℕ) : ℝ)))) ≤
          valMant bhiM bhiS ∧
        bhiM ≤ 2 ^ 63 := by
    intro rem
    induction rem with
    | zero =>
        intro _ _ _ _
        exact ⟨rfl, fun j hj => by omega_safe⟩
    | succ rem ih =>
        intro baseBlk xs hxs hle
        unfold buildBlock16Factors.go
        have hxs_len : 16 ≤ xs.length := by
          rw [hxs, List.length_drop, hinv_len]; omega_safe
        have htake_len : (xs.take 16).length = 16 := List.length_take_of_le hxs_len
        obtain ⟨sub_len, sub_bd⟩ := ih (baseBlk + 1) (xs.drop 16)
          (by rw [hxs, List.drop_drop]; congr 1; omega_safe) (by omega_safe)
        refine ⟨by simp [sub_len], fun j hj => ?_⟩
        rcases j with _ | j
        · simp only [List.getD, List.getElem?_cons_zero, Option.getD_some, Nat.add_zero]
          have hchunk := buildBlockFactors_fold_sound (xs.take 16) (16 * baseBlk)
            (1 <<< 62) 62 (1 <<< 62) 62 1 zero_le_one hval_one.le hval_one.ge hcap_one
            (fun i hi => by
              rw [htake_len] at hi
              have hget : (xs.take 16).getD i (0, 0, 0) =
                  innerInv8SqrtNorm.getD (16 * baseBlk + i) (0, 0, 0) := by
                rw [hxs]
                simp [List.getD, List.getElem?_take_of_lt hi, List.getElem?_drop]
              rw [hget]
              exact invEightSqrtNorm_bounds (by omega_safe))
          rw [htake_len, one_mul] at hchunk
          exact hchunk
        · simp only [List.getD, List.getElem?_cons_succ]
          have hs := sub_bd j (Nat.lt_of_succ_lt_succ hj)
          have hadd : baseBlk + 1 + j = baseBlk + (j + 1) := by omega_safe
          rwa [hadd] at hs
  have hmain := hgo 183 0 innerInv8SqrtNorm (by simp) (by omega_safe)
  simpa [buildBlock16Factors] using hmain

private lemma hermiteGaussMode_blockStep (m b : ℕ) :
    hermiteGaussMode ((m : ℝ) / 8) (16 * (b + 1)) =
      hermiteGaussMode ((m : ℝ) / 8) (16 * b) * ((m : ℝ) ^ 16) *
        ∏ j ∈ Finset.range 16, (1 / (8 * √((16 * b + j + 1 : ℕ) : ℝ))) := by
  have hstep : ∀ n : ℕ,
      hermiteGaussMode ((m : ℝ) / 8) (16 * b + n) =
        hermiteGaussMode ((m : ℝ) / 8) (16 * b) * ((m : ℝ) ^ n) *
          ∏ j ∈ Finset.range n, (1 / (8 * √((16 * b + j + 1 : ℕ) : ℝ))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [show 16 * b + (n + 1) = (16 * b + n) + 1 by omega_safe,
          hermiteGaussMode_succ, ih, pow_succ, Finset.prod_range_succ]
        ring
  simpa [Nat.mul_succ] using hstep 16

private lemma pairInv_drop_cons :
    ∀ (r : ℕ) (xs : List (ℕ × ℕ × ℕ)),
      2 * r < xs.length →
      ∃ rest,
        (buildCertifiedGaussSlice64CPS.pairInv xs).drop r =
          (xs.getD (2 * r) (0, 0, 0),
            if 2 * r + 1 < xs.length then xs.getD (2 * r + 1) (0, 0, 0)
            else (1 <<< 62, 1 <<< 62, 62)) :: rest := by
  intro r
  induction r with
  | zero =>
      intro xs hlen
      rcases xs with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hlen
      · refine ⟨[], ?_⟩
        simp [buildCertifiedGaussSlice64CPS.pairInv, List.getD]
      · refine ⟨buildCertifiedGaussSlice64CPS.pairInv tl, ?_⟩
        simp [buildCertifiedGaussSlice64CPS.pairInv, List.getD]
  | succ r ih =>
      intro xs hlen
      rcases xs with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hlen
      · simp at hlen; omega_safe
      · obtain ⟨rest, hrest⟩ := ih tl (by simp at hlen; omega_safe)
        refine ⟨rest, ?_⟩
        simp only [buildCertifiedGaussSlice64CPS.pairInv, List.drop_succ_cons]
        rw [hrest]
        congr 1
        have h1 : tl.getD (2 * r) (0, 0, 0) = (a :: b :: tl).getD (2 * (r + 1)) (0, 0, 0) := by
          rw [show 2 * (r + 1) = 2 * r + 2 by omega_safe]
          simp [List.getD]
        have h2 : (2 * r + 1 < tl.length) ↔ (2 * (r + 1) + 1 < (a :: b :: tl).length) := by
          simp; omega_safe
        have h3 : tl.getD (2 * r + 1) (0, 0, 0) = (a :: b :: tl).getD (2 * (r + 1) + 1) (0, 0, 0) := by
          rw [show 2 * (r + 1) + 1 = (2 * r + 1) + 2 by omega_safe]
          simp [List.getD]
        rw [h1, h3]
        by_cases hc : 2 * r + 1 < tl.length
        · rw [if_pos hc, if_pos (h2.mp hc)]
        · rw [if_neg hc, if_neg (h2.not.mp hc)]

@[simp] lemma strictRevPairs_eq {α : Type} :
    ∀ (xs acc : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α),
      strictRevPairs xs acc f = f (xs.reverse ++ acc)
  | [], acc, f => by simp [strictRevPairs]
  | (a, b) :: xs, acc, f => by
      simp [strictRevPairs, strictRevPairs_eq xs ((a, b) :: acc) f, List.append_assoc]

@[simp] lemma withStrictPairList_eq {α : Type} (xs : List (ℕ × ℕ)) (f : List (ℕ × ℕ) → α) :
    withStrictPairList xs f = f xs := by
  simp [withStrictPairList]

def gaussRowValid (m : ℕ) (evRow odRow : ℕ × ℕ) : Prop :=
  evRow.1 = odRow.1 ∧
  evRow.1 ≤ 1472 ∧
  (∀ j, natLimb 68 evRow.2 j < 2 ^ 65) ∧
  (∀ j, natLimb 68 odRow.2 j < 2 ^ 65) ∧
  evRow.2 < (2 ^ 68) ^ (1472 - evRow.1) ∧
  odRow.2 < (2 ^ 68) ^ (1472 - odRow.1) ∧
  (∀ r < 1472,
    |(lookupGaussRowPacked evRow r : ℝ) / (2 : ℝ) ^ 64 -
      hermiteGaussMode ((m : ℝ) / 8) (2 * r)| ≤ 65535 / (2 : ℝ) ^ 64) ∧
  (∀ r < 1472,
    |(lookupGaussRowPacked odRow r : ℝ) / (2 : ℝ) ^ 64 -
      hermiteGaussMode ((m : ℝ) / 8) (2 * r + 1)| ≤ 65535 / (2 : ℝ) ^ 64)

private lemma stepBlocks_sound (m : ℕ) :
    ∀ (rem bBase : ℕ) (bs : List ((ℕ × ℤ) × (ℕ × ℤ)))
      (m16Lo : ℕ) (s16Lo : ℤ) (m16Hi : ℕ) (s16Hi : ℤ)
      (mlo : ℕ) (slo : ℤ) (mhi : ℕ) (shi : ℤ),
      bs = buildBlock16Factors.drop bBase →
      bBase + rem ≤ 183 →
      valMant m16Lo s16Lo ≤ (m : ℝ) ^ 16 →
      (m : ℝ) ^ 16 ≤ valMant m16Hi s16Hi →
      m16Hi ≤ 2 ^ 63 →
      valMant mlo slo ≤ hermiteGaussMode ((m : ℝ) / 8) (16 * bBase) →
      hermiteGaussMode ((m : ℝ) / 8) (16 * bBase) ≤ valMant mhi shi →
      mhi ≤ 2 ^ 63 →
      let res := buildCertifiedGaussSlice64CPS.stepBlocks rem bs m16Lo s16Lo m16Hi s16Hi mlo slo mhi shi
      valMant res.mlo res.slo ≤ hermiteGaussMode ((m : ℝ) / 8) (16 * (bBase + rem)) ∧
      hermiteGaussMode ((m : ℝ) / 8) (16 * (bBase + rem)) ≤ valMant res.mhi res.shi ∧
      res.mhi ≤ 2 ^ 63 := by
  intro rem
  induction rem with
  | zero =>
      intro bBase bs _ _ _ _ mlo slo mhi shi _ _ _ _ _ hlo hhi hcap
      simpa [buildCertifiedGaussSlice64CPS.stepBlocks] using ⟨hlo, hhi, hcap⟩
  | succ rem ih =>
      intro bBase bs m16Lo s16Lo m16Hi s16Hi mlo slo mhi shi hbs hle hm16_lo hm16_hi hm16_cap
        hlo hhi hcap
      obtain ⟨hblk_len, hblk_bd⟩ := buildBlockFactors_sound
      have hb_lt : bBase < buildBlock16Factors.length := by omega_safe
      have hbs_cons : bs = buildBlock16Factors.getD bBase ((0, 0), (0, 0)) ::
          buildBlock16Factors.drop (bBase + 1) := by
        rw [hbs, List.drop_eq_getElem_cons hb_lt]
        simp [List.getD, hb_lt]
      rcases hget : buildBlock16Factors.getD bBase ((0, 0), (0, 0)) with ⟨⟨bloM, bloS⟩, ⟨bhiM, bhiS⟩⟩
      have hbbd := hblk_bd bBase (by omega_safe)
      rw [hget] at hbs_cons hbbd
      dsimp only at hbbd
      rcases hbbd with ⟨hblo, hbhi, hbhi_cap⟩
      rw [hbs_cons]
      unfold buildCertifiedGaussSlice64CPS.stepBlocks
      dsimp only
      set nlo1 := mul63LoStrict mlo slo m16Lo s16Lo
      set nlo2 := mul63LoStrict nlo1.mant nlo1.exp bloM bloS
      set nhi1 := mul63HiStrict mhi shi m16Hi s16Hi
      set nhi2 := mul63HiStrict nhi1.mant nhi1.exp bhiM bhiS
      have hg_nn := hermiteGaussMode_nonneg_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 8) (16 * bBase)
      have hp_nn : (0 : ℝ) ≤ ∏ j ∈ Finset.range 16, (1 / (8 * √((16 * bBase + j + 1 : ℕ) : ℝ))) :=
        Finset.prod_nonneg fun _ _ => by positivity
      have hnlo1 : valMant nlo1.mant nlo1.exp ≤
          hermiteGaussMode ((m : ℝ) / 8) (16 * bBase) * (m : ℝ) ^ 16 :=
        (mulMantLoStrict_le _ _ _ _).trans (mul_le_mul hlo hm16_lo (valMant_nonneg _ _) hg_nn)
      have hnlo2 : valMant nlo2.mant nlo2.exp ≤ hermiteGaussMode ((m : ℝ) / 8) (16 * (bBase + 1)) := by
        rw [hermiteGaussMode_blockStep]
        exact (mulMantLoStrict_le _ _ _ _).trans
          (mul_le_mul hnlo1 hblo (valMant_nonneg _ _) (mul_nonneg hg_nn (by positivity)))
      obtain ⟨hnhi1_m, hnhi1_c⟩ := le_mulMantHiStrict mhi shi m16Hi s16Hi hcap hm16_cap
      have hnhi1 : hermiteGaussMode ((m : ℝ) / 8) (16 * bBase) * (m : ℝ) ^ 16 ≤
          valMant nhi1.mant nhi1.exp :=
        (mul_le_mul hhi hm16_hi (by positivity) (valMant_nonneg _ _)).trans hnhi1_m
      obtain ⟨hnhi2_m, hnhi2_c⟩ := le_mulMantHiStrict nhi1.mant nhi1.exp bhiM bhiS hnhi1_c hbhi_cap
      have hnhi2 : hermiteGaussMode ((m : ℝ) / 8) (16 * (bBase + 1)) ≤ valMant nhi2.mant nhi2.exp := by
        rw [hermiteGaussMode_blockStep]
        exact (mul_le_mul hnhi1 hbhi hp_nn (valMant_nonneg _ _)).trans hnhi2_m
      have hsub := ih (bBase + 1) (buildBlock16Factors.drop (bBase + 1))
        m16Lo s16Lo m16Hi s16Hi nlo2.mant nlo2.exp nhi2.mant nhi2.exp
        rfl (by omega_safe) hm16_lo hm16_hi hm16_cap hnlo2 hnhi2 hnhi2_c
      have hadd : bBase + 1 + rem = bBase + (rem + 1) := by omega_safe
      rwa [hadd] at hsub

private lemma midpointScale_sound {glo ghi : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hlo : (glo : ℝ) / (2 : ℝ) ^ 64 ≤ x)
    (hhi : x ≤ (ghi : ℝ) / (2 : ℝ) ^ 64)
    (hrad : (if ghi - ((glo + ghi) >>> 1) ≥ ((glo + ghi) >>> 1) - glo
             then ghi - ((glo + ghi) >>> 1) else ((glo + ghi) >>> 1) - glo) ≤ 65535) :
    let mid := (glo + ghi) >>> 1
    mid < 2 ^ 65 ∧ |((mid : ℝ) / (2 : ℝ) ^ 64) - x| ≤ 65535 / (2 : ℝ) ^ 64 := by
  intro mid
  have hmid_div : mid = (glo + ghi) / 2 := by
    dsimp only [mid]; rw [nat_shiftRight_eq_div_pow, pow_one]
  have hglo_le_ghi : glo ≤ ghi := by
    have h1 : (glo : ℝ) ≤ (ghi : ℝ) := by
      have := hlo.trans hhi
      rwa [div_le_div_iff_of_pos_right (by positivity)] at this
    exact_mod_cast h1
  have hglo_le_sf : glo ≤ 2 ^ 64 := by
    have h1 : (glo : ℝ) ≤ ((2 ^ 64 : ℕ) : ℝ) := by
      have := hlo.trans hx1
      rw [div_le_one (by positivity)] at this
      simpa using this
    exact_mod_cast h1
  have hr1 : ghi - mid ≤ 65535 := by
    split_ifs at hrad with hge
    · exact hrad
    · omega_safe
  have hr2 : mid - glo ≤ 65535 := by
    split_ifs at hrad with hge
    · omega_safe
    · exact hrad
  have hmid_ge : glo ≤ mid := by omega_safe
  have hmid_le : mid ≤ ghi := by omega_safe
  refine ⟨by omega_safe, ?_⟩
  rw [abs_le]
  have hd1 : (mid : ℝ) - (glo : ℝ) ≤ 65535 := by
    have : ((mid - glo : ℕ) : ℝ) ≤ 65535 := by exact_mod_cast hr2
    rw [Nat.cast_sub hmid_ge] at this; exact this
  have hd2 : (ghi : ℝ) - (mid : ℝ) ≤ 65535 := by
    have : ((ghi - mid : ℕ) : ℝ) ≤ 65535 := by exact_mod_cast hr1
    rw [Nat.cast_sub hmid_le] at this; exact this
  constructor
  · have : (mid : ℝ) / (2 : ℝ) ^ 64 - x ≤ ((mid : ℝ) - (glo : ℝ)) / (2 : ℝ) ^ 64 := by
      rw [sub_div]; linarith
    have : ((mid : ℝ) - (glo : ℝ)) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 :=
      div_le_div_of_nonneg_right hd1 (by positivity)
    linarith
  · have : x - (mid : ℝ) / (2 : ℝ) ^ 64 ≤ ((ghi : ℝ) - (mid : ℝ)) / (2 : ℝ) ^ 64 := by
      rw [sub_div]; linarith
    have : ((ghi : ℝ) - (mid : ℝ)) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 :=
      div_le_div_of_nonneg_right hd2 (by positivity)
    linarith

private lemma runActiveWindow_okAcc :
    ∀ (rem rCur mn : ℕ) (ms : ℤ) (ps : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (mlo : ℕ) (slo : ℤ) (mhi : ℕ) (shi : ℤ) (evRev odRev : List ℕ) (okAcc : Bool),
      (buildCertifiedGaussSlice64CPS.runActiveWindow rem rCur mn ms ps mlo slo mhi shi
        evRev odRev okAcc).ok = true → okAcc = true := by
  intro rem
  induction rem with
  | zero =>
      intro _ _ _ _ _ _ _ _ _ _ okAcc h; simpa [buildCertifiedGaussSlice64CPS.runActiveWindow] using h
  | succ rem ih =>
      intro rCur mn ms ps mlo slo mhi shi evRev odRev okAcc h
      rcases ps with _ | ⟨⟨⟨ilo0, ihi0, ish0⟩, ⟨ilo1, ihi1, ish1⟩⟩, pRest⟩
      · simpa [buildCertifiedGaussSlice64CPS.runActiveWindow] using h
      · unfold buildCertifiedGaussSlice64CPS.runActiveWindow at h
        dsimp only at h
        simp only [withStrictNat_eq] at h
        split_ifs at h with hlt
        · have h1 := ih _ _ _ _ _ _ _ _ _ _ _ h
          simp only [Bool.and_eq_true] at h1
          exact h1.1.1
        · simp only [Bool.and_eq_true] at h
          exact h.1.1

private lemma runActiveWindow_sound (m : ℕ) (hm : m ≤ 511) :
    let (mn, ms) := normSmallMode63 m
    ∀ (rem rCur : ℕ) (ps : List ((ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)))
      (mlo : ℕ) (slo : ℤ) (mhi : ℕ) (shi : ℤ) (evRev odRev : List ℕ) (okAcc : Bool),
      ps = (buildCertifiedGaussSlice64CPS.pairInv innerInv8SqrtNorm).drop rCur →
      rCur + rem ≤ 1472 →
      valMant mlo slo ≤ hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) →
      hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) ≤ valMant mhi shi →
      mhi ≤ 2 ^ 63 →
      let res := buildCertifiedGaussSlice64CPS.runActiveWindow rem rCur mn ms ps
        mlo slo mhi shi evRev odRev okAcc
      res.ok = true →
      ∃ evTail odTail : List ℕ,
        res.evOut = evRev.reverse ++ evTail ∧
        res.odOut = odRev.reverse ++ odTail ∧
        evTail.length = rem ∧
        odTail.length = rem ∧
        (∀ j < rem,
          evTail.getD j 0 < 2 ^ 65 ∧
          |((evTail.getD j 0 : ℝ) / (2 : ℝ) ^ 64) -
            hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + j))| ≤ 65535 / (2 : ℝ) ^ 64) ∧
        (∀ j < rem,
          odTail.getD j 0 < 2 ^ 65 ∧
          |((odTail.getD j 0 : ℝ) / (2 : ℝ) ^ 64) -
            hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + j) + 1)| ≤ 65535 / (2 : ℝ) ^ 64) ∧
        (0 < rem → rCur + rem < 1472 →
          hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + rem)) ≤ valMant res.endM res.endS ∧
          res.endM ≤ 2 ^ 63) := by
  obtain ⟨hmn_val, hmn_cap⟩ := normSmallModeMant_sound m hm
  set mn := (normSmallMode63 m).1
  set ms := (normSmallMode63 m).2
  have hinv_len : innerInv8SqrtNorm.length = 2943 := innerStaticHeader_facts.2.2.1
  have hα_nn : (0 : ℝ) ≤ (m : ℝ) / 8 := by positivity
  intro rem
  induction rem with
  | zero =>
      intro rCur ps mlo slo mhi shi evRev odRev okAcc _ _ _ _ _ _
      refine ⟨[], [], ?_, ?_, rfl, rfl, fun _ h => by omega_safe, fun _ h => by omega_safe,
        fun h => by omega_safe⟩ <;> simp [buildCertifiedGaussSlice64CPS.runActiveWindow]
  | succ rem ih =>
      intro rCur ps mlo slo mhi shi evRev odRev okAcc hps hle hlo hhi hcap hok
      have hr_lt : rCur < 1472 := by omega_safe
      have h2r_lt : 2 * rCur < innerInv8SqrtNorm.length := by omega_safe
      obtain ⟨rest0, hcons0⟩ := pairInv_drop_cons rCur innerInv8SqrtNorm h2r_lt
      have hrest_eq : rest0 = (buildCertifiedGaussSlice64CPS.pairInv innerInv8SqrtNorm).drop (rCur + 1) := by
        have hd := congrArg (List.drop 1) hcons0
        rw [List.drop_drop, Nat.add_comm 1 rCur] at hd
        simpa using hd.symm
      rw [hrest_eq] at hcons0
      set p0 := innerInv8SqrtNorm.getD (2 * rCur) (0, 0, 0)
      set p1 := if 2 * rCur + 1 < innerInv8SqrtNorm.length
                then innerInv8SqrtNorm.getD (2 * rCur + 1) (0, 0, 0)
                else (1 <<< 62, 1 <<< 62, 62)
      rcases hp0 : p0 with ⟨ilo0, ihi0, ish0⟩
      rcases hp1 : p1 with ⟨ilo1, ihi1, ish1⟩
      change _ = ((ilo0, ihi0, ish0), (ilo1, ihi1, ish1)) :: _ at hcons0
      have hps_cons : ps = ((ilo0, ihi0, ish0), (ilo1, ihi1, ish1)) ::
          (buildCertifiedGaussSlice64CPS.pairInv innerInv8SqrtNorm).drop (rCur + 1) :=
        hps.trans hcons0
      -- Bounds for step `2 * rCur -> 2 * rCur + 1`
      have hinv0 := invEightSqrtNorm_bounds (k := 2 * rCur) (by omega_safe)
      have hp0_def : innerInv8SqrtNorm.getD (2 * rCur) (0, 0, 0) = (ilo0, ihi0, ish0) := hp0
      rw [hp0_def] at hinv0
      dsimp only at hinv0
      rcases hinv0 with ⟨hilo0, hihi0, hihi0_cap⟩
      have hg_2r_succ : hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) =
          hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) * (m : ℝ) *
            (1 / (8 * √((2 * rCur + 1 : ℕ) : ℝ))) := by
        rw [hermiteGaussMode_succ]; ring
      set mloA := mul63LoStrict mlo slo mn ms
      set mlo1 := mul63LoStrict mloA.mant mloA.exp ilo0 (ish0 : ℤ)
      set mhiA := mul63HiStrict mhi shi mn ms
      set mhi1 := mul63HiStrict mhiA.mant mhiA.exp ihi0 (ish0 : ℤ)
      have hmloA : valMant mloA.mant mloA.exp ≤ hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) * (m : ℝ) := by
        have := mulMantLoStrict_le mlo slo mn ms
        rw [hmn_val] at this
        exact this.trans (mul_le_mul_of_nonneg_right hlo (Nat.cast_nonneg m))
      have hmlo1 : valMant mlo1.mant mlo1.exp ≤ hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) := by
        rw [hg_2r_succ]
        exact (mulMantLoStrict_le _ _ _ _).trans (mul_le_mul hmloA hilo0 (valMant_nonneg _ _)
          (mul_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _) (Nat.cast_nonneg m)))
      obtain ⟨hmhiA_m, hmhiA_c⟩ := le_mulMantHiStrict mhi shi mn ms hcap hmn_cap
      have hmhiA : hermiteGaussMode ((m : ℝ) / 8) (2 * rCur) * (m : ℝ) ≤ valMant mhiA.mant mhiA.exp := by
        rw [← hmn_val]
        exact (mul_le_mul_of_nonneg_right hhi (valMant_nonneg _ _)).trans hmhiA_m
      obtain ⟨hmhi1_m, hmhi1_c⟩ := le_mulMantHiStrict mhiA.mant mhiA.exp ihi0 (ish0 : ℤ) hmhiA_c hihi0_cap
      have hmhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) ≤ valMant mhi1.mant mhi1.exp := by
        rw [hg_2r_succ]
        exact (mul_le_mul hmhiA hihi0 (by positivity) (valMant_nonneg _ _)).trans hmhi1_m
      -- Midpoints `mid0` and `mid1`
      set glo0 := toSf64Lo mlo slo
      set ghi0 := toSf64Hi mhi shi
      set mid0 := (glo0 + ghi0) >>> 1
      set glo1 := toSf64Lo mlo1.mant mlo1.exp
      set ghi1 := toSf64Hi mhi1.mant mhi1.exp
      set mid1 := (glo1 + ghi1) >>> 1
      rw [hps_cons] at hok ⊢
      unfold buildCertifiedGaussSlice64CPS.runActiveWindow at hok ⊢
      dsimp only at hok ⊢
      simp only [withStrictNat_eq] at hok ⊢
      by_cases hlt1472 : rCur + 1 < 1472
      · simp only [hlt1472, ↓reduceIte] at hok ⊢
        have hok_here := runActiveWindow_okAcc rem (rCur + 1) mn ms _ _ _ _ _ _ _ _ hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_here
        rcases hok_here with ⟨⟨_, hrad0⟩, hrad1⟩
        have hmid0 := midpointScale_sound (hermiteGaussMode_nonneg_of_nonneg hα_nn _)
          (hermiteGaussMode_le_one hα_nn _)
          ((toScaleLo_le mlo slo).trans hlo) (hhi.trans (le_toScaleHi mhi shi hcap)) hrad0
        have hmid1 := midpointScale_sound (hermiteGaussMode_nonneg_of_nonneg hα_nn _)
          (hermiteGaussMode_le_one hα_nn _)
          ((toScaleLo_le _ _).trans hmlo1) (hmhi1.trans (le_toScaleHi _ _ hmhi1_c)) hrad1
        -- Bounds for step `2 * rCur + 1 -> 2 * (rCur + 1)`
        have h2r1_lt : 2 * rCur + 1 < innerInv8SqrtNorm.length := by omega_safe
        have hp1_def : innerInv8SqrtNorm.getD (2 * rCur + 1) (0, 0, 0) = (ilo1, ihi1, ish1) := by
          dsimp only [p1] at hp1; rwa [if_pos h2r1_lt] at hp1
        have hinv1 := invEightSqrtNorm_bounds (k := 2 * rCur + 1) (by omega_safe)
        rw [hp1_def] at hinv1; dsimp only at hinv1
        rcases hinv1 with ⟨hilo1, hihi1, hihi1_cap⟩
        have hg_2r1_succ : hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + 1)) =
            hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) * (m : ℝ) *
              (1 / (8 * √((2 * rCur + 1 + 1 : ℕ) : ℝ))) := by
          rw [show 2 * (rCur + 1) = (2 * rCur + 1) + 1 by omega_safe, hermiteGaussMode_succ]; ring
        set mloB := mul63LoStrict mlo1.mant mlo1.exp mn ms
        set nlo2 := mul63LoStrict mloB.mant mloB.exp ilo1 (ish1 : ℤ)
        set mhiB := mul63HiStrict mhi1.mant mhi1.exp mn ms
        set nhi2 := mul63HiStrict mhiB.mant mhiB.exp ihi1 (ish1 : ℤ)
        have hmloB : valMant mloB.mant mloB.exp ≤
            hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) * (m : ℝ) := by
          have := mulMantLoStrict_le mlo1.mant mlo1.exp mn ms
          rw [hmn_val] at this
          exact this.trans (mul_le_mul_of_nonneg_right hmlo1 (Nat.cast_nonneg m))
        have hnlo2 : valMant nlo2.mant nlo2.exp ≤
            hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + 1)) := by
          rw [hg_2r1_succ]
          exact (mulMantLoStrict_le _ _ _ _).trans (mul_le_mul hmloB hilo1 (valMant_nonneg _ _)
            (mul_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _) (Nat.cast_nonneg m)))
        obtain ⟨hmhiB_m, hmhiB_c⟩ := le_mulMantHiStrict mhi1.mant mhi1.exp mn ms hmhi1_c hmn_cap
        have hmhiB : hermiteGaussMode ((m : ℝ) / 8) (2 * rCur + 1) * (m : ℝ) ≤
            valMant mhiB.mant mhiB.exp := by
          rw [← hmn_val]
          exact (mul_le_mul_of_nonneg_right hmhi1 (valMant_nonneg _ _)).trans hmhiB_m
        obtain ⟨hnhi2_m, hnhi2_c⟩ := le_mulMantHiStrict mhiB.mant mhiB.exp ihi1 (ish1 : ℤ) hmhiB_c hihi1_cap
        have hnhi2 : hermiteGaussMode ((m : ℝ) / 8) (2 * (rCur + 1)) ≤
            valMant nhi2.mant nhi2.exp := by
          rw [hg_2r1_succ]
          exact (mul_le_mul hmhiB hihi1 (by positivity) (valMant_nonneg _ _)).trans hnhi2_m
        obtain ⟨evT, odT, hev_out, hod_out, hev_len, hod_len, hev_bd, hod_bd, hend_bd⟩ :=
          ih (rCur + 1) _ nlo2.mant nlo2.exp nhi2.mant nhi2.exp
            (mid0 :: evRev) (mid1 :: odRev) _ rfl (by omega_safe) hnlo2 hnhi2 hnhi2_c hok
        refine ⟨mid0 :: evT, mid1 :: odT, ?_, ?_, by simp [hev_len], by simp [hod_len], ?_, ?_, ?_⟩
        · simpa [List.append_assoc] using hev_out
        · simpa [List.append_assoc] using hod_out
        · intro j hj
          rcases j with _ | j
          · simpa [List.getD] using hmid0
          · have hs := hev_bd j (Nat.lt_of_succ_lt_succ hj)
            have hadd : rCur + 1 + j = rCur + (j + 1) := by omega_safe
            simpa [List.getD, hadd] using hs
        · intro j hj
          rcases j with _ | j
          · simpa [List.getD] using hmid1
          · have hs := hod_bd j (Nat.lt_of_succ_lt_succ hj)
            have hadd : rCur + 1 + j = rCur + (j + 1) := by omega_safe
            simpa [List.getD, hadd] using hs
        · intro _ hlt_end
          rcases rem with _ | rem'
          · simp only [buildCertifiedGaussSlice64CPS.runActiveWindow, Nat.add_one]
            exact ⟨hnhi2, hnhi2_c⟩
          · have hs := hend_bd (Nat.succ_pos _) (by omega_safe)
            have hadd : rCur + 1 + (rem' + 1) = rCur + (rem' + 1 + 1) := by omega_safe
            rwa [hadd] at hs
      · have hrem0 : rem = 0 := by omega_safe
        subst hrem0
        simp only [hlt1472, ↓reduceIte] at hok ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
        rcases hok with ⟨⟨_, hrad0⟩, hrad1⟩
        have hmid0 := midpointScale_sound (hermiteGaussMode_nonneg_of_nonneg hα_nn _)
          (hermiteGaussMode_le_one hα_nn _)
          ((toScaleLo_le mlo slo).trans hlo) (hhi.trans (le_toScaleHi mhi shi hcap)) hrad0
        have hmid1 := midpointScale_sound (hermiteGaussMode_nonneg_of_nonneg hα_nn _)
          (hermiteGaussMode_le_one hα_nn _)
          ((toScaleLo_le _ _).trans hmlo1) (hmhi1.trans (le_toScaleHi _ _ hmhi1_c)) hrad1
        refine ⟨[mid0], [mid1], by simp, by simp, rfl, rfl, ?_, ?_, fun _ h => (hlt1472 h).elim⟩
        · intro j hj; have hj0 : j = 0 := by omega_safe
          subst hj0; simpa [List.getD] using hmid0
        · intro j hj; have hj0 : j = 0 := by omega_safe
          subst hj0; simpa [List.getD] using hmid1

private lemma hermiteGaussMode_mono_left {m K : ℕ} (hK : 64 * K ≤ m * m) :
    ∀ k ≤ K, hermiteGaussMode ((m : ℝ) / 8) k ≤ hermiteGaussMode ((m : ℝ) / 8) K := by
  induction K with
  | zero =>
      intro k hk; have : k = 0 := by omega_safe
      subst this; exact le_rfl
  | succ K ih =>
      intro k hk
      by_cases hkeq : k = K + 1
      · subst hkeq; exact le_rfl
      · have hle : k ≤ K := by omega_safe
        refine (ih (by omega_safe) k hle).trans ?_
        rw [hermiteGaussMode_succ]
        have hg_nn := hermiteGaussMode_nonneg_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / 8) K
        have hge1 : 1 ≤ ((m : ℝ) / 8) / √((K + 1 : ℕ) : ℝ) := by
          rw [le_div_iff₀ (by positivity), one_mul, le_div_iff₀ (by norm_num)]
          have hsq : (√((K + 1 : ℕ) : ℝ) * 8) ^ 2 ≤ (m : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
            have hc : ((64 * (K + 1) : ℕ) : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast hK
            push_cast at hc; linarith
          rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √((K + 1 : ℕ) : ℝ) * 8),
              ← Real.sqrt_sq (Nat.cast_nonneg m)]
          exact Real.sqrt_le_sqrt hsq
        exact le_mul_of_one_le_left hg_nn hge1

private lemma hermiteGaussMode_antitone_right {m K : ℕ} (hK : m * m ≤ 64 * (K + 1)) :
    ∀ d : ℕ, hermiteGaussMode ((m : ℝ) / 8) (K + d) ≤ hermiteGaussMode ((m : ℝ) / 8) K
  | 0 => le_rfl
  | d + 1 => by
      refine (le_of_le_of_eq ?_ (by ring : 1 * hermiteGaussMode ((m : ℝ) / 8) (K + d) = _)).trans
        (hermiteGaussMode_antitone_right hK d)
      rw [show K + (d + 1) = (K + d) + 1 by omega_safe, hermiteGaussMode_succ]
      refine mul_le_mul_of_nonneg_right ?_
        (hermiteGaussMode_nonneg_of_nonneg (by positivity) _)
      rw [div_le_one (by positivity), div_le_iff₀ (by norm_num)]
      have hsq : (m : ℝ) ^ 2 ≤ (√((K + d + 1 : ℕ) : ℝ) * 8) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hnat : m * m ≤ 64 * (K + d + 1) := le_trans hK (by omega_safe)
        have hc : ((m * m : ℕ) : ℝ) ≤ ((64 * (K + d + 1) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hc; linarith
      rw [← Real.sqrt_sq (Nat.cast_nonneg m),
          ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ √((K + d + 1 : ℕ) : ℝ) * 8)]
      exact Real.sqrt_le_sqrt hsq

private lemma packSlotsTreeGauss_limbs {vals : List ℕ}
    (hlen : vals.length ≤ 1472) (hbd : ∀ j < vals.length, vals.getD j 0 < 2 ^ 65) :
    let packed := packSlotsTree 68 12 vals
    packed < (2 ^ 68) ^ vals.length ∧
    (∀ j, natLimb 68 packed j < 2 ^ 65) ∧
    (∀ j, natLimb 68 packed j = if j < vals.length then vals.getD j 0 else 0) := by
  intro packed
  have hbd68 : ∀ x ∈ vals, x < 2 ^ 68 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have h1 := hbd i hi
    simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some] at h1
    exact lt_trans h1 (by decide)
  have hsum := packSlotsTree_eq_sum 68 12 vals (by omega_safe) hbd68
  change packed = _ at hsum
  have hlt : packed < (2 ^ 68) ^ vals.length := by
    rw [hsum, ← pow_mul, mul_comm 68 vals.length]
    exact sum_lt_pow_mul 68 vals.length (fun i => vals.getD i 0)
      (fun i hi => lt_trans (hbd i hi) (by decide))
  have hlimb : ∀ j, natLimb 68 packed j = if j < vals.length then vals.getD j 0 else 0 := by
    intro j
    by_cases hj : j < vals.length
    · rw [if_pos hj, hsum]
      exact natLimb_sum_pow_eq 68 vals.length (by decide) (fun i => vals.getD i 0)
        (fun i hi => lt_trans (hbd i hi) (by decide)) j hj
    · rw [if_neg hj]
      have hge : (2 ^ 68) ^ vals.length ≤ (2 ^ 68) ^ j :=
        Nat.pow_le_pow_right (by positivity) (by omega_safe)
      unfold natLimb
      rw [mul_comm 68 j, pow_mul, Nat.div_eq_of_lt (lt_of_lt_of_le hlt hge), Nat.zero_mod]
  refine ⟨hlt, fun j => ?_, hlimb⟩
  rw [hlimb j]
  split_ifs with hj
  · exact hbd j hj
  · decide

lemma buildCertifiedGaussSliceCPS_sound {mStart count : ℕ} {targetEv targetOd : List (ℕ × ℕ)}
    (hm_pos : 1 ≤ mStart) (hm_end : mStart + count ≤ 512)
    (hok : (buildCertifiedGaussSlice64CPS mStart count fun ok e o =>
      ok && (e == targetEv) && (o == targetOd)) = true) :
    targetEv.length = count ∧
    targetOd.length = count ∧
    ∀ i < count, gaussRowValid (mStart + i) (targetEv.getD i (0, 0)) (targetOd.getD i (0, 0)) := by
  unfold buildCertifiedGaussSlice64CPS at hok
  dsimp only at hok
  set blocks := buildBlock16Factors
  set invPairs := buildCertifiedGaussSlice64CPS.pairInv innerInv8SqrtNorm
  set slice := (innerGaussWindowSpecs.drop (mStart - 1)).take count
  -- First show `loopModes` propagates `okAll = true`
  have hloop_ok : ∀ (m : ℕ) (ws : List (ℕ × ℕ)) (okA : Bool) (evR odR : List (ℕ × ℕ)),
      buildCertifiedGaussSlice64CPS.loopModes (fun ok e o =>
        ok && (e == targetEv) && (o == targetOd)) blocks invPairs m ws okA evR odR = true →
      okA = true := by
    intro m ws
    induction ws generalizing m with
    | nil =>
        intro okA evR odR h
        simp only [buildCertifiedGaussSlice64CPS.loopModes, withStrictPairList_eq,
          Bool.and_eq_true] at h
        exact h.1.1
    | cons w rest ih =>
        rcases w with ⟨bLo, rHi⟩
        intro okA evR odR h
        unfold buildCertifiedGaussSlice64CPS.loopModes at h
        dsimp only at h
        simp only [withStrictNat_eq, withStrictBool_eq] at h
        have h1 := ih (m + 1) _ _ _ h
        simp only [Bool.and_eq_true] at h1
        exact h1.1.1.1
  have hslice_len : slice.length = count :=
    beq_iff_eq.mp (hloop_ok mStart slice (slice.length == count) [] [] hok)
  -- Walk `loopModes` maintaining `evAccRev.reverse` and `odAccRev.reverse` invariants
  have hval_one : valMant (1 <<< 62) 62 = 1 := by
    unfold valMant; rw [Nat.shiftLeft_eq, one_mul]; push_cast
    rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
  have hcap_one : (1 <<< 62 : ℕ) ≤ 2 ^ 63 := by decide
  obtain ⟨hexp_lo, hexp_hi, hexp_cap⟩ := exp_neg_step_bounds
  have hwalk : ∀ (ws : List (ℕ × ℕ)) (m : ℕ) (okA : Bool) (evR odR : List (ℕ × ℕ)),
      m = mStart + evR.length → m + ws.length ≤ 512 →
      evR.length = odR.length →
      (∀ i < evR.length,
        gaussRowValid (mStart + i) (evR.reverse.getD i (0, 0)) (odR.reverse.getD i (0, 0))) →
      buildCertifiedGaussSlice64CPS.loopModes (fun ok e o =>
        ok && (e == targetEv) && (o == targetOd)) blocks invPairs m ws okA evR odR = true →
      targetEv.length = evR.length + ws.length ∧
      targetOd.length = odR.length + ws.length ∧
      ∀ i < evR.length + ws.length,
        gaussRowValid (mStart + i) (targetEv.getD i (0, 0)) (targetOd.getD i (0, 0)) := by
    intro ws
    induction ws with
    | nil =>
        intro m okA evR odR _ _ _ hprev h
        simp only [buildCertifiedGaussSlice64CPS.loopModes, withStrictPairList_eq,
          Bool.and_eq_true, beq_iff_eq] at h
        rcases h with ⟨⟨_, he_eq⟩, ho_eq⟩
        subst he_eq; subst ho_eq
        simpa using ⟨rfl, rfl, hprev⟩
    | cons w rest ih =>
        rcases w with ⟨bLo, rHi⟩
        intro m okA evR odR hm_eq hm_end hlen_eo hprev h
        have hm511 : m ≤ 511 := by simp at hm_end; omega_safe
        unfold buildCertifiedGaussSlice64CPS.loopModes at h
        dsimp only at h
        simp only [withStrictNat_eq, withStrictBool_eq] at h
        have hok_next := hloop_ok (m + 1) rest _ _ _ h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hok_next
        rcases hok_next with ⟨⟨⟨_, hleft⟩, hmid⟩, hright⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hleft
        rcases hleft with ⟨⟨⟨hbLo183, hrLo_lt⟩, hrHi_le⟩, hleft_tail⟩
        -- Prove `gaussRowValid m (8 * bLo, evPack68) (8 * bLo, odPack68)`
        obtain ⟨hmn_val, hmn_cap⟩ := normSmallModeMant_sound m hm511
        set mn := (normSmallMode63 m).1
        set ms := (normSmallMode63 m).2
        have hm16_lo : valMant (pow63LoStrict 24 mn ms 16 (1 <<< 62) 62).mant
            (pow63LoStrict 24 mn ms 16 (1 <<< 62) 62).exp ≤ (m : ℝ) ^ 16 := by
          have := powMantLoStrict_le 24 mn ms 16 (1 <<< 62) 62 (m : ℝ) 1
            (Nat.cast_nonneg m) (by positivity) hmn_val.le hval_one.le (by decide)
          simpa using this
        obtain ⟨hm16_hi0, hm16_cap⟩ := le_powMantHiStrict 24 mn ms 16 (1 <<< 62) 62 (m : ℝ) 1
          (Nat.cast_nonneg m) zero_le_one hmn_val.ge hval_one.ge hmn_cap hcap_one (by decide)
        have hm16_hi : (m : ℝ) ^ 16 ≤
            valMant (pow63HiStrict 24 mn ms 16 (1 <<< 62) 62).mant
              (pow63HiStrict 24 mn ms 16 (1 <<< 62) 62).exp := by simpa using hm16_hi0
        have hexp_m_eq : (Real.exp (-1 / 128)) ^ (m * m) = hermiteGaussMode ((m : ℝ) / 8) 0 := by
          rw [hermiteGaussMode_zero, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
        have hm2_lt : m * m < 2 ^ 24 := by nlinarith
        have hi0_lo : valMant (pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62).mant
            (pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62).exp ≤
            hermiteGaussMode ((m : ℝ) / 8) 0 := by
          rw [← hexp_m_eq]
          have := powMantLoStrict_le 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62
            (Real.exp (-1 / 128)) 1 (valMant_nonneg _ _) (by positivity) hexp_lo hval_one.le hm2_lt
          simpa using this
        obtain ⟨hi0_hi0, hi0_cap⟩ := le_powMantHiStrict 24 innerExpNeg128Hi63 63 (m * m)
          (1 <<< 62) 62 (Real.exp (-1 / 128)) 1 (Real.exp_pos _).le zero_le_one
          hexp_hi hval_one.ge hexp_cap hcap_one hm2_lt
        have hi0_hi : hermiteGaussMode ((m : ℝ) / 8) 0 ≤
            valMant (pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62).mant
              (pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62).exp := by
          rw [← hexp_m_eq]; simpa using hi0_hi0
        set stepRes := buildCertifiedGaussSlice64CPS.stepBlocks bLo blocks
          (pow63LoStrict 24 mn ms 16 (1 <<< 62) 62).mant
          (pow63LoStrict 24 mn ms 16 (1 <<< 62) 62).exp
          (pow63HiStrict 24 mn ms 16 (1 <<< 62) 62).mant
          (pow63HiStrict 24 mn ms 16 (1 <<< 62) 62).exp
          (pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62).mant
          (pow63LoStrict 24 innerExpNeg128Lo63 63 (m * m) (1 <<< 62) 62).exp
          (pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62).mant
          (pow63HiStrict 24 innerExpNeg128Hi63 63 (m * m) (1 <<< 62) 62).exp
        have hstep_bd := stepBlocks_sound m bLo 0 blocks _ _ _ _ _ _ _ _
          (by simp [blocks]) (by omega_safe) hm16_lo hm16_hi hm16_cap
          (by simpa using hi0_lo) (by simpa using hi0_hi) hi0_cap
        simp only [Nat.zero_add] at hstep_bd
        rcases hstep_bd with ⟨hw_lo, hw_hi, hw_cap⟩
        have h16b : 16 * bLo = 2 * (8 * bLo) := by omega_safe
        rw [h16b] at hw_lo hw_hi
        set winRes := buildCertifiedGaussSlice64CPS.runActiveWindow (rHi - 8 * bLo) (8 * bLo)
          mn ms (invPairs.drop (8 * bLo)) stepRes.mlo stepRes.slo stepRes.mhi stepRes.shi [] [] true
        obtain ⟨evVals, odVals, hev_eq, hod_eq, hev_len, hod_len, hev_bd, hod_bd, hend_bd⟩ :=
          runActiveWindow_sound m hm511 (rHi - 8 * bLo) (8 * bLo) _
            stepRes.mlo stepRes.slo stepRes.mhi stepRes.shi [] [] true
            rfl (by omega_safe) hw_lo hw_hi hw_cap hmid
        simp only [List.reverse_nil, List.nil_append] at hev_eq hod_eq
        rw [← hev_eq] at hev_len hev_bd
        rw [← hod_eq] at hod_len hod_bd
        obtain ⟨hev_pack_lt, hev_limbs, hev_limb_eq⟩ :=
          packSlotsTreeGauss_limbs (vals := winRes.evOut) (by omega_safe) (fun j hj => (hev_bd j (hev_len ▸ hj)).1)
        obtain ⟨hod_pack_lt, hod_limbs, hod_limb_eq⟩ :=
          packSlotsTreeGauss_limbs (vals := winRes.odOut) (by omega_safe) (fun j hj => (hod_bd j (hod_len ▸ hj)).1)
        set evPack := packSlotsTree 68 12 winRes.evOut
        set odPack := packSlotsTree 68 12 winRes.odOut
        have hvalid_m : gaussRowValid m (8 * bLo, evPack) (8 * bLo, odPack) := by
          have hpow_le : (2 ^ 68) ^ (rHi - 8 * bLo) ≤ (2 ^ 68) ^ (1472 - 8 * bLo) :=
            Nat.pow_le_pow_right (by positivity) (by omega_safe)
          have hα_nn : (0 : ℝ) ≤ (m : ℝ) / 8 := by positivity
          refine ⟨rfl, by omega_safe, hev_limbs, hod_limbs,
            lt_of_lt_of_le (hev_len ▸ hev_pack_lt) hpow_le,
            lt_of_lt_of_le (hod_len ▸ hod_pack_lt) hpow_le, ?_, ?_⟩
          · intro r hr
            unfold lookupGaussRowPacked; dsimp only
            by_cases hlt_lo : r < 8 * bLo
            · rw [if_pos hlt_lo, Nat.cast_zero, zero_div, zero_sub, abs_neg,
                abs_of_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _)]
              have hb_ne : (bLo == 0) = false := by
                apply Bool.eq_false_iff.mpr; intro hc
                have := beq_iff_eq.mp hc; omega_safe
              rw [hb_ne] at hleft_tail
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hleft_tail
              have hmono := hermiteGaussMode_mono_left (K := 16 * bLo) hleft_tail.1 (2 * r) (by omega_safe)
              rw [h16b] at hmono
              have hhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * (8 * bLo)) ≤ 1 / (2 : ℝ) ^ 64 := by
                refine hw_hi.trans ((le_toScaleHi _ _ hw_cap).trans ?_)
                exact div_le_div_of_nonneg_right (by exact_mod_cast hleft_tail.2) (by positivity)
              linarith [show (1 : ℝ) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 by norm_num]
            · rw [if_neg hlt_lo, hev_limb_eq, hev_len]
              by_cases hlt_hi : r - 8 * bLo < rHi - 8 * bLo
              · rw [if_pos hlt_hi]
                have h2 := (hev_bd (r - 8 * bLo) hlt_hi).2
                have hadd : 8 * bLo + (r - 8 * bLo) = r := by omega_safe
                rwa [hadd] at h2
              · rw [if_neg hlt_hi, Nat.cast_zero, zero_div, zero_sub, abs_neg,
                  abs_of_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _)]
                have hrHi_lt : rHi < 1472 := by omega_safe
                have hr_ne : (rHi == 1472) = false := by
                  apply Bool.eq_false_iff.mpr; intro hc
                  have := beq_iff_eq.mp hc; omega_safe
                rw [hr_ne] at hright
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hright
                obtain ⟨hend_ge, hend_cap⟩ := hend_bd (by omega_safe) (by omega_safe)
                have hadd_hi : 8 * bLo + (rHi - 8 * bLo) = rHi := by omega_safe
                rw [hadd_hi] at hend_ge
                have hanti := hermiteGaussMode_antitone_right (K := 2 * rHi) hright.1 (2 * (r - rHi))
                have h2r : 2 * rHi + 2 * (r - rHi) = 2 * r := by omega_safe
                rw [h2r] at hanti
                have hhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * rHi) ≤ 1 / (2 : ℝ) ^ 64 := by
                  refine hend_ge.trans ((le_toScaleHi _ _ hend_cap).trans ?_)
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hright.2) (by positivity)
                linarith [show (1 : ℝ) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 by norm_num]
          · intro r hr
            unfold lookupGaussRowPacked; dsimp only
            by_cases hlt_lo : r < 8 * bLo
            · rw [if_pos hlt_lo, Nat.cast_zero, zero_div, zero_sub, abs_neg,
                abs_of_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _)]
              have hb_ne : (bLo == 0) = false := by
                apply Bool.eq_false_iff.mpr; intro hc
                have := beq_iff_eq.mp hc; omega_safe
              rw [hb_ne] at hleft_tail
              simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hleft_tail
              have hmono := hermiteGaussMode_mono_left (K := 16 * bLo) hleft_tail.1 (2 * r + 1) (by omega_safe)
              rw [h16b] at hmono
              have hhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * (8 * bLo)) ≤ 1 / (2 : ℝ) ^ 64 := by
                refine hw_hi.trans ((le_toScaleHi _ _ hw_cap).trans ?_)
                exact div_le_div_of_nonneg_right (by exact_mod_cast hleft_tail.2) (by positivity)
              linarith [show (1 : ℝ) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 by norm_num]
            · rw [if_neg hlt_lo, hod_limb_eq, hod_len]
              by_cases hlt_hi : r - 8 * bLo < rHi - 8 * bLo
              · rw [if_pos hlt_hi]
                have h2 := (hod_bd (r - 8 * bLo) hlt_hi).2
                have hadd : 8 * bLo + (r - 8 * bLo) = r := by omega_safe
                rwa [hadd] at h2
              · rw [if_neg hlt_hi, Nat.cast_zero, zero_div, zero_sub, abs_neg,
                  abs_of_nonneg (hermiteGaussMode_nonneg_of_nonneg hα_nn _)]
                have hrHi_lt : rHi < 1472 := by omega_safe
                have hr_ne : (rHi == 1472) = false := by
                  apply Bool.eq_false_iff.mpr; intro hc
                  have := beq_iff_eq.mp hc; omega_safe
                rw [hr_ne] at hright
                simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hright
                obtain ⟨hend_ge, hend_cap⟩ := hend_bd (by omega_safe) (by omega_safe)
                have hadd_hi : 8 * bLo + (rHi - 8 * bLo) = rHi := by omega_safe
                rw [hadd_hi] at hend_ge
                have hanti := hermiteGaussMode_antitone_right (K := 2 * rHi) hright.1
                  (2 * (r - rHi) + 1)
                have h2r : 2 * rHi + (2 * (r - rHi) + 1) = 2 * r + 1 := by omega_safe
                rw [h2r] at hanti
                have hhi1 : hermiteGaussMode ((m : ℝ) / 8) (2 * rHi) ≤ 1 / (2 : ℝ) ^ 64 := by
                  refine hend_ge.trans ((le_toScaleHi _ _ hend_cap).trans ?_)
                  exact div_le_div_of_nonneg_right (by exact_mod_cast hright.2) (by positivity)
                linarith [show (1 : ℝ) / (2 : ℝ) ^ 64 ≤ 65535 / (2 : ℝ) ^ 64 by norm_num]
        -- Invoke IH on `rest`
        have hprev_next : ∀ i < ((8 * bLo, evPack) :: evR).length,
            gaussRowValid (mStart + i) (((8 * bLo, evPack) :: evR).reverse.getD i (0, 0))
              (((8 * bLo, odPack) :: odR).reverse.getD i (0, 0)) := by
          intro i hi
          simp only [List.length_cons, List.reverse_cons] at hi ⊢
          by_cases hlt : i < evR.length
          · have hlt_e : i < evR.reverse.length := by simpa using hlt
            have hlt_o : i < odR.reverse.length := by simpa [← hlen_eo] using hlt
            simp only [List.getD, List.getElem?_append_left hlt_e, List.getElem?_append_left hlt_o]
            exact hprev i hlt
          · have hi_eq : i = evR.length := by omega_safe
            subst hi_eq
            have he_len : evR.reverse.length = evR.length := List.length_reverse
            have ho_len : odR.reverse.length = evR.length := by simp [hlen_eo]
            simp only [List.getD, List.getElem?_append_right (le_of_eq he_len.symm),
              List.getElem?_append_right (le_of_eq ho_len.symm), he_len, ho_len, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, ← hm_eq]
            exact hvalid_m
        have hsub := ih (m + 1) _ ((8 * bLo, evPack) :: evR) ((8 * bLo, odPack) :: odR)
          (by simp [hm_eq]; omega_safe) (by simp at hm_end ⊢; omega_safe) (by simp [hlen_eo]) hprev_next h
        simp only [List.length_cons] at hsub ⊢
        have hlen1 : evR.length + 1 + rest.length = evR.length + (rest.length + 1) := by omega_safe
        have hlen2 : odR.length + 1 + rest.length = odR.length + (rest.length + 1) := by omega_safe
        rw [hlen1, hlen2] at hsub
        exact hsub
  have hres := hwalk slice mStart (slice.length == count) [] []
    (by simp) (by rw [hslice_len]; exact hm_end) rfl (fun _ h => by simp at h) hok
  simpa [hslice_len] using hres

private lemma stitch_gauss_slice {eL oL : List (ℕ × ℕ)} {mBase off cnt : ℕ}
    (hprev : ∀ i < off, gaussRowValid (mBase + i) (eL.getD i (0, 0)) (oL.getD i (0, 0)))
    (hcur : ((eL.drop off).take cnt).length = cnt ∧
            ((oL.drop off).take cnt).length = cnt ∧
            ∀ j < cnt, gaussRowValid (mBase + off + j)
              (((eL.drop off).take cnt).getD j (0, 0))
              (((oL.drop off).take cnt).getD j (0, 0))) :
    off + cnt ≤ eL.length ∧ off + cnt ≤ oL.length ∧
    ∀ i < off + cnt, gaussRowValid (mBase + i) (eL.getD i (0, 0)) (oL.getD i (0, 0)) := by
  rcases hcur with ⟨hle_t, hlo_t, hbd⟩
  have he_le : off + cnt ≤ eL.length := by
    rw [List.length_take, List.length_drop] at hle_t; omega_safe
  have ho_le : off + cnt ≤ oL.length := by
    rw [List.length_take, List.length_drop] at hlo_t; omega_safe
  refine ⟨he_le, ho_le, fun i hi => ?_⟩
  by_cases hlt : i < off
  · exact hprev i hlt
  · have hj : i - off < cnt := by omega_safe
    have h1 := hbd (i - off) hj
    have hadd : mBase + off + (i - off) = mBase + i := by omega_safe
    rw [hadd] at h1
    have hge_e : ((eL.drop off).take cnt).getD (i - off) (0, 0) = eL.getD i (0, 0) := by
      simp only [List.getD, List.getElem?_take_of_lt hj, List.getElem?_drop,
        show off + (i - off) = i by omega_safe]
    have hge_o : ((oL.drop off).take cnt).getD (i - off) (0, 0) = oL.getD i (0, 0) := by
      simp only [List.getD, List.getElem?_take_of_lt hj, List.getElem?_drop,
        show off + (i - off) = i by omega_safe]
    rwa [hge_e, hge_o] at h1

private lemma innerGaussSubharmonic_certified :
    128 ≤ innerGaussEvenSubharmonic68.length ∧
    128 ≤ innerGaussOddSubharmonic68.length ∧
    ∀ i < 128, gaussRowValid (1 + i)
      (innerGaussEvenSubharmonic68.getD i (0, 0))
      (innerGaussOddSubharmonic68.getD i (0, 0)) := by
  have s0 : ∀ i < 0, gaussRowValid (1 + i)
      (innerGaussEvenSubharmonic68.getD i (0, 0))
      (innerGaussOddSubharmonic68.getD i (0, 0)) := fun _ h => by omega_safe
  have s1 := stitch_gauss_slice (off := 0) (cnt := 32) s0
    (by simpa using buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussSubharmonicLowest_ok)
  have s2 := stitch_gauss_slice (off := 32) (cnt := 32) s1.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussSubharmonicLowerBase_ok)
  have s3 := stitch_gauss_slice (off := 64) (cnt := 32) s2.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussSubharmonicMidBase_ok)
  exact stitch_gauss_slice (off := 96) (cnt := 32) s3.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussSubharmonicUpperBase_ok)

private lemma innerGaussLowerCarrier_certified :
    128 ≤ innerGaussEvenLowerCarrier68.length ∧
    128 ≤ innerGaussOddLowerCarrier68.length ∧
    ∀ i < 128, gaussRowValid (129 + i)
      (innerGaussEvenLowerCarrier68.getD i (0, 0))
      (innerGaussOddLowerCarrier68.getD i (0, 0)) := by
  have s0 : ∀ i < 0, gaussRowValid (129 + i)
      (innerGaussEvenLowerCarrier68.getD i (0, 0))
      (innerGaussOddLowerCarrier68.getD i (0, 0)) := fun _ h => by omega_safe
  have s1 := stitch_gauss_slice (off := 0) (cnt := 31) s0
    (by simpa using buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierLowest_ok)
  have s2 := stitch_gauss_slice (off := 31) (cnt := 23) s1.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierLowerBase_ok)
  have s3 := stitch_gauss_slice (off := 54) (cnt := 18) s2.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierMidBase_ok)
  have s4 := stitch_gauss_slice (off := 72) (cnt := 16) s3.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierUpperBase_ok)
  have s5 := stitch_gauss_slice (off := 88) (cnt := 14) s4.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierSubLow_ok)
  have s6 := stitch_gauss_slice (off := 102) (cnt := 12) s5.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierLow_ok)
  have s7 := stitch_gauss_slice (off := 114) (cnt := 11) s6.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierUpperLow_ok)
  exact stitch_gauss_slice (off := 125) (cnt := 3) s7.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussLowerCarrierPreCentral_ok)

private lemma innerGaussMidCarrier_certified :
    128 ≤ innerGaussEvenMidCarrier68.length ∧
    128 ≤ innerGaussOddMidCarrier68.length ∧
    ∀ i < 128, gaussRowValid (257 + i)
      (innerGaussEvenMidCarrier68.getD i (0, 0))
      (innerGaussOddMidCarrier68.getD i (0, 0)) := by
  have s0 : ∀ i < 0, gaussRowValid (257 + i)
      (innerGaussEvenMidCarrier68.getD i (0, 0))
      (innerGaussOddMidCarrier68.getD i (0, 0)) := fun _ h => by omega_safe
  have s1 := stitch_gauss_slice (off := 0) (cnt := 10) s0
    (by simpa using buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLowest_ok)
  have s2 := stitch_gauss_slice (off := 10) (cnt := 10) s1.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLowerBase_ok)
  have s3 := stitch_gauss_slice (off := 20) (cnt := 9) s2.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierMidBase_ok)
  have s4 := stitch_gauss_slice (off := 29) (cnt := 8) s3.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierUpperBase_ok)
  have s5 := stitch_gauss_slice (off := 37) (cnt := 8) s4.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierSubLow_ok)
  have s6 := stitch_gauss_slice (off := 45) (cnt := 8) s5.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLow_ok)
  have s7 := stitch_gauss_slice (off := 53) (cnt := 7) s6.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierUpperLow_ok)
  have s8 := stitch_gauss_slice (off := 60) (cnt := 7) s7.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierPreCentral_ok)
  have s9 := stitch_gauss_slice (off := 67) (cnt := 7) s8.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierCentral_ok)
  have s10 := stitch_gauss_slice (off := 74) (cnt := 6) s9.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierPostCentral_ok)
  have s11 := stitch_gauss_slice (off := 80) (cnt := 6) s10.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLowerMid_ok)
  have s12 := stitch_gauss_slice (off := 86) (cnt := 6) s11.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierMid_ok)
  have s13 := stitch_gauss_slice (off := 92) (cnt := 6) s12.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierUpperMid_ok)
  have s14 := stitch_gauss_slice (off := 98) (cnt := 6) s13.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierLowerHigh_ok)
  have s15 := stitch_gauss_slice (off := 104) (cnt := 5) s14.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierMidHigh_ok)
  have s16 := stitch_gauss_slice (off := 109) (cnt := 5) s15.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierUpperHigh_ok)
  have s17 := stitch_gauss_slice (off := 114) (cnt := 5) s16.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierNearTop_ok)
  have s18 := stitch_gauss_slice (off := 119) (cnt := 5) s17.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierSubTop_ok)
  exact stitch_gauss_slice (off := 124) (cnt := 4) s18.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussMidCarrierTop_ok)

private lemma innerGaussUpperCarrier_certified :
    127 ≤ innerGaussEvenUpperCarrier68.length ∧
    127 ≤ innerGaussOddUpperCarrier68.length ∧
    ∀ i < 127, gaussRowValid (385 + i)
      (innerGaussEvenUpperCarrier68.getD i (0, 0))
      (innerGaussOddUpperCarrier68.getD i (0, 0)) := by
  have s0 : ∀ i < 0, gaussRowValid (385 + i)
      (innerGaussEvenUpperCarrier68.getD i (0, 0))
      (innerGaussOddUpperCarrier68.getD i (0, 0)) := fun _ h => by omega_safe
  have s1 := stitch_gauss_slice (off := 0) (cnt := 5) s0
    (by simpa using buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLowest_ok)
  have s2 := stitch_gauss_slice (off := 5) (cnt := 5) s1.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLowerBase_ok)
  have s3 := stitch_gauss_slice (off := 10) (cnt := 5) s2.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierMidBase_ok)
  have s4 := stitch_gauss_slice (off := 15) (cnt := 5) s3.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierUpperBase_ok)
  have s5 := stitch_gauss_slice (off := 20) (cnt := 5) s4.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierSubLow_ok)
  have s6 := stitch_gauss_slice (off := 25) (cnt := 5) s5.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLow_ok)
  have s7 := stitch_gauss_slice (off := 30) (cnt := 5) s6.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierUpperLow_ok)
  have s8 := stitch_gauss_slice (off := 35) (cnt := 4) s7.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierPreCentral_ok)
  have s9 := stitch_gauss_slice (off := 39) (cnt := 4) s8.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierCentral_ok)
  have s10 := stitch_gauss_slice (off := 43) (cnt := 4) s9.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierPostCentral_ok)
  have s11 := stitch_gauss_slice (off := 47) (cnt := 4) s10.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLowerMid_ok)
  have s12 := stitch_gauss_slice (off := 51) (cnt := 4) s11.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierMid_ok)
  have s13 := stitch_gauss_slice (off := 55) (cnt := 4) s12.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierUpperMid_ok)
  have s14 := stitch_gauss_slice (off := 59) (cnt := 4) s13.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierLowerHigh_ok)
  have s15 := stitch_gauss_slice (off := 63) (cnt := 4) s14.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierMidHigh_ok)
  have s16 := stitch_gauss_slice (off := 67) (cnt := 4) s15.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierUpperHigh_ok)
  have s17 := stitch_gauss_slice (off := 71) (cnt := 4) s16.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierNearTop_ok)
  have s18 := stitch_gauss_slice (off := 75) (cnt := 4) s17.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierSubTop_ok)
  have s19 := stitch_gauss_slice (off := 79) (cnt := 4) s18.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierTop_ok)
  have s20 := stitch_gauss_slice (off := 83) (cnt := 4) s19.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierApex_ok)
  have s21 := stitch_gauss_slice (off := 87) (cnt := 4) s20.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierCrown_ok)
  have s22 := stitch_gauss_slice (off := 91) (cnt := 4) s21.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierZenith_ok)
  have s23 := stitch_gauss_slice (off := 95) (cnt := 4) s22.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierCrest_ok)
  have s24 := stitch_gauss_slice (off := 99) (cnt := 4) s23.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierPeak_ok)
  have s25 := stitch_gauss_slice (off := 103) (cnt := 4) s24.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierAlpha_ok)
  have s26 := stitch_gauss_slice (off := 107) (cnt := 4) s25.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierBeta_ok)
  have s27 := stitch_gauss_slice (off := 111) (cnt := 4) s26.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierGamma_ok)
  have s28 := stitch_gauss_slice (off := 115) (cnt := 4) s27.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierDelta_ok)
  have s29 := stitch_gauss_slice (off := 119) (cnt := 4) s28.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierEpsilon_ok)
  exact stitch_gauss_slice (off := 123) (cnt := 4) s29.2.2
    (buildCertifiedGaussSliceCPS_sound (by decide) (by decide) innerGaussUpperCarrierZeta_ok)

private lemma nat_div_mod_eq_mod_mul_div (a b c : ℕ) : (a / b) % c = (a % (b * c)) / b := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  · rcases Nat.eq_zero_or_pos c with rfl | hc
    · simp
    · have hdiv := (Nat.div_add_mod a (b * c)).symm
      have hrew : b * c * (a / (b * c)) + a % (b * c) =
          a % (b * c) + b * (c * (a / (b * c))) := by ring
      have ha_div : a / b = (a % (b * c)) / b + c * (a / (b * c)) := by
        conv_lhs => rw [hdiv, hrew]
        exact Nat.add_mul_div_left _ _ hb
      rw [ha_div, Nat.add_mul_mod_self_left]
      have hlt : (a % (b * c)) / b < c := by
        rw [Nat.div_lt_iff_lt_mul hb, mul_comm]
        exact Nat.mod_lt a (Nat.mul_pos hb hc)
      exact Nat.mod_eq_of_lt hlt


/-! ## 4. Biased Periodic Laurent Polynomials and Inner Wave Seed Soundness -/

/-- Signed integer coefficient at limb `idx` of a `+ 2^158`-biased `160`-bit word `u`. -/
def biasedLimbInner (u idx : ℕ) : ℤ :=
  (natLimb 160 u idx : ℤ) - (2 ^ 158 : ℤ)

/-- Complex `16π`-periodic Laurent evaluation of a `(2*m + 1)`-limb `+ 2^158`-biased `160`-bit
polynomial `u` scaled by `2^64`. -/
def evalLaurentInnerC (m u : ℕ) (y : ℝ) : ℂ :=
  ∑ idx ∈ Finset.range (2 * m + 1),
    ((biasedLimbInner u idx : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
      Complex.exp (((((idx : ℤ) - (m : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)

/-- Unbiased `160`-bit two's-complement conversion: `u = (polyTwos + bias) &&& mask`. -/
def unbiasTwosInner (m polyTwos : ℕ) : ℕ :=
  (polyTwos + repLimbMaskStrict (2 * m + 1) 160 (1 <<< 158)) &&& ((1 <<< ((2 * m + 1) * 160)) - 1)

lemma norm_evalLaurentInnerC_le (m u : ℕ) (y : ℝ) :
    ‖evalLaurentInnerC m u y‖ ≤
      ∑ idx ∈ Finset.range (2 * m + 1), |(biasedLimbInner u idx : ℝ)| / (2 : ℝ) ^ 64 := by
  unfold evalLaurentInnerC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
    Real.norm_eq_abs, norm_pow, Complex.norm_ofNat]

lemma evalLaurentInnerC_eq_evalExp (m u : ℕ) (y : ℝ) :
    evalLaurentInnerC m u y =
      evalExp16Pi
        (fun k : ℤ =>
          if -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then
            (biasedLimbInner u (k + (m : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 64
          else 0)
        m y := by
  unfold evalLaurentInnerC evalExp16Pi
  refine Finset.sum_bij (fun (idx : ℕ) _ => (idx : ℤ) - (m : ℤ))
    (fun idx hidx => by
      rw [Finset.mem_range] at hidx
      rw [Finset.mem_Icc]; omega_safe)
    (fun a _ b _ hab => by omega_safe)
    (fun k hk => by
      rw [Finset.mem_Icc] at hk
      refine ⟨(k + (m : ℤ)).toNat, ?_, ?_⟩
      · rw [Finset.mem_range]; omega_safe
      · omega_safe)
    (fun idx hidx => by
      rw [Finset.mem_range] at hidx
      have hcond : -(m : ℤ) ≤ (idx : ℤ) - (m : ℤ) ∧ (idx : ℤ) - (m : ℤ) ≤ (m : ℤ) := by omega_safe
      have hnat : ((idx : ℤ) - (m : ℤ) + (m : ℤ)).toNat = idx := by omega_safe
      simp only [hcond, and_self, ↓reduceIte, hnat]
      congr 2; push_cast; ring)

lemma measurable_evalLaurentInnerC (m u : ℕ) : Measurable (evalLaurentInnerC m u) := by
  have heq : evalLaurentInnerC m u =
      evalExp16Pi
        (fun k : ℤ =>
          if -(m : ℤ) ≤ k ∧ k ≤ (m : ℤ) then
            (biasedLimbInner u (k + (m : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 64
          else 0) m := by
    ext y; exact evalLaurentInnerC_eq_evalExp m u y
  rw [heq]
  exact measurable_evalExp16Pi _ m

lemma hermiteComplexCoeff_evalLaurentInnerC (m u k : ℕ) :
    hermiteComplexCoeff (evalLaurentInnerC m u) k =
      (Complex.I ^ k) *
        ((∑ idx ∈ Finset.range (2 * m + 1),
          ((biasedLimbInner u idx : ℝ) / (2 : ℝ) ^ 64) *
            hermiteGaussMode ((((idx : ℤ) - (m : ℤ) : ℤ) : ℝ) / 8) k : ℝ) : ℂ) := by
  have heq : evalLaurentInnerC m u =
      evalExp16Pi
        (fun q : ℤ =>
          if -(m : ℤ) ≤ q ∧ q ≤ (m : ℤ) then
            (biasedLimbInner u (q + (m : ℤ)).toNat : ℝ) / (2 : ℝ) ^ 64
          else 0) m := by
    ext y; exact evalLaurentInnerC_eq_evalExp m u y
  rw [heq, hermiteComplexCoeff_evalExp16Pi]
  congr 2
  refine Finset.sum_bij (fun (q : ℤ) _ => (q + (m : ℤ)).toNat)
    (fun q hq => by rw [Finset.mem_Icc] at hq; rw [Finset.mem_range]; omega_safe)
    (fun a ha b hb hab => by rw [Finset.mem_Icc] at ha hb; omega_safe)
    (fun idx hidx => by
      rw [Finset.mem_range] at hidx
      refine ⟨(idx : ℤ) - (m : ℤ), ?_, by omega_safe⟩
      rw [Finset.mem_Icc]; omega_safe)
    (fun q hq => by
      rw [Finset.mem_Icc] at hq
      have hcond : -(m : ℤ) ≤ q ∧ q ≤ (m : ℤ) := hq
      have hsub : (((q + (m : ℤ)).toNat : ℤ) - (m : ℤ)) = q := by omega_safe
      simp only [hcond, and_self, ↓reduceIte, hsub])

lemma evalLaurentInnerC_sym_odd {m u : ℕ}
    (hsym : ∀ n ≤ m, biasedLimbInner u (m - n) = -biasedLimbInner u (m + n)) (y : ℝ) :
    evalLaurentInnerC m u y =
      Complex.I *
        ((∑ n ∈ Finset.Icc 1 m,
          (2 * (biasedLimbInner u (m + n) : ℝ) / (2 : ℝ) ^ 64) *
            Real.sin ((n : ℝ) * (y / 8)) : ℝ) : ℂ) := by
  unfold evalLaurentInnerC
  have hmid : biasedLimbInner u m = 0 := by
    have h := hsym 0 (Nat.zero_le m)
    simp only [Nat.sub_zero, Nat.add_zero] at h
    omega_safe
  have hsplit : Finset.range (2 * m + 1) =
      insert m ((Finset.Icc 1 m).image (fun n => m - n) ∪
        (Finset.Icc 1 m).image (fun n => m + n)) := by
    ext idx
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_Icc]
    constructor
    · intro hidx
      rcases lt_trichotomy idx m with hlt | rfl | hgt
      · exact Or.inr (Or.inl ⟨m - idx, ⟨by omega_safe, by omega_safe⟩, by omega_safe⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨idx - m, ⟨by omega_safe, by omega_safe⟩, by omega_safe⟩)
    · rintro (rfl | ⟨n, ⟨_, _⟩, rfl⟩ | ⟨n, ⟨_, _⟩, rfl⟩) <;> omega_safe
  rw [hsplit, Finset.sum_insert]
  · have hdisj : Disjoint ((Finset.Icc 1 m).image (fun n => m - n))
        ((Finset.Icc 1 m).image (fun n => m + n)) := by
      rw [Finset.disjoint_left]
      rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨n1, hn1, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨n2, hn2, heq⟩
      rw [Finset.mem_Icc] at hn1 hn2
      omega_safe
    rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
    · rw [hmid]; push_cast; rw [zero_div, zero_mul, zero_add,
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Icc] at hn
      rw [hsym n hn.2]
      have hm_sub : (((((m - n : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) / 8 * y) = -((n : ℝ) * (y / 8)) := by
        rw [Nat.cast_sub hn.2]; push_cast; ring
      have hm_add : (((((m + n : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) / 8 * y) = (n : ℝ) * (y / 8) := by
        push_cast; ring
      rw [hm_sub, hm_add]
      have hsin : Complex.exp (((n : ℝ) * (y / 8) : ℝ) * Complex.I) -
          Complex.exp ((-((n : ℝ) * (y / 8)) : ℝ) * Complex.I) =
          Complex.I * ((2 * Real.sin ((n : ℝ) * (y / 8)) : ℝ) : ℂ) := by
        rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
        push_cast; ring
      have hmul := congrArg (((biasedLimbInner u (m + n) : ℝ) / (2 : ℝ) ^ 64 : ℂ) * ·) hsin
      push_cast at hmul ⊢
      linear_combination hmul
    · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega_safe
    · intro a ha b hb hab; rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega_safe
  · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩) <;> omega_safe

lemma roundDivBiasedInner_sound (uLimb denom : ℕ) (hdenom : 0 < denom) (hu : uLimb < 2 ^ 159) :
    let res := roundDivBiased160 uLimb denom
    res.1 < 2 ^ 159 ∧
      ((res.1 : ℤ) - (2 ^ 158 : ℤ)) * (denom : ℤ) - ((uLimb : ℤ) - (2 ^ 158 : ℤ)) ≤ (res.2 : ℤ) ∧
      ((uLimb : ℤ) - (2 ^ 158 : ℤ)) - ((res.1 : ℤ) - (2 ^ 158 : ℤ)) * (denom : ℤ) ≤ (res.2 : ℤ) ∧
      res.2 ≤ denom / 2 := by
  have hhalf_lt : denom / 2 < denom := Nat.div_lt_self hdenom (by decide)
  have hq_le_helper : ∀ m : ℕ, (m + denom / 2) / denom ≤ m := by
    intro m
    have hlt_mul : m + denom / 2 < (m + 1) * denom := by
      rw [Nat.add_one_mul]
      have hm_le : m ≤ m * denom := Nat.le_mul_of_pos_right m hdenom
      omega_safe
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdenom).mpr hlt_mul)
  dsimp only
  unfold roundDivBiased160
  simp only [Nat.shiftLeft_eq, one_mul, withStrictNat_eq]
  by_cases hge : uLimb ≥ 2 ^ 158
  · rw [if_pos hge]
    dsimp only
    set mag := uLimb - 2 ^ 158
    set qMag := (mag + denom / 2) / denom
    have hq_le : qMag ≤ mag := hq_le_helper mag
    have h1 : 2 ^ 158 + qMag < 2 ^ 159 := by
      have h159 : (2 : ℕ) ^ 159 = 2 ^ 158 + 2 ^ 158 := by norm_num
      omega_safe
    have hdiv : qMag * denom ≤ mag + denom / 2 := Nat.div_mul_le_self _ denom
    have hlt : mag + denom / 2 < qMag * denom + denom := by
      have hdm := Nat.div_add_mod (mag + denom / 2) denom
      have hml := Nat.mod_lt (mag + denom / 2) hdenom
      have hmc : qMag * denom = denom * qMag := mul_comm _ _
      rw [hmc]
      omega_safe
    have hcast : ((2 ^ 158 + qMag : ℕ) : ℤ) - (2 ^ 158 : ℤ) = (qMag : ℤ) := by push_cast; ring
    have hmcast : ((uLimb : ℤ) - (2 ^ 158 : ℤ)) = (mag : ℤ) := by
      dsimp only [mag]; rw [Nat.cast_sub hge]; push_cast; rfl
    by_cases hqm : mag ≥ qMag * denom
    · rw [if_pos hqm]; dsimp only
      refine ⟨h1, ?_, ?_, by omega_safe⟩
      · rw [hcast, hmcast]
        have : (qMag : ℤ) * (denom : ℤ) ≤ (mag : ℤ) := by exact_mod_cast hqm
        have : (0 : ℤ) ≤ ((mag - qMag * denom : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
      · rw [hcast, hmcast, Nat.cast_sub hqm]; push_cast; exact le_rfl
    · rw [if_neg hqm]; dsimp only
      have hqm_le : mag ≤ qMag * denom := Nat.le_of_not_ge hqm
      refine ⟨h1, ?_, ?_, by omega_safe⟩
      · rw [hcast, hmcast, Nat.cast_sub hqm_le]; push_cast; exact le_rfl
      · rw [hcast, hmcast]
        have : (mag : ℤ) ≤ (qMag : ℤ) * (denom : ℤ) := by exact_mod_cast hqm_le
        have : (0 : ℤ) ≤ ((qMag * denom - mag : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
  · rw [if_neg hge]
    dsimp only
    have hle158 : uLimb ≤ 2 ^ 158 := Nat.le_of_not_ge hge
    set mag := 2 ^ 158 - uLimb
    set qMag := (mag + denom / 2) / denom
    have hq_le : qMag ≤ mag := hq_le_helper mag
    have hq_le158 : qMag ≤ 2 ^ 158 := le_trans hq_le (Nat.sub_le _ _)
    have h1 : 2 ^ 158 - qMag < 2 ^ 159 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
    have hdiv : qMag * denom ≤ mag + denom / 2 := Nat.div_mul_le_self _ denom
    have hlt : mag + denom / 2 < qMag * denom + denom := by
      have hdm := Nat.div_add_mod (mag + denom / 2) denom
      have hml := Nat.mod_lt (mag + denom / 2) hdenom
      have hmc : qMag * denom = denom * qMag := mul_comm _ _
      rw [hmc]
      omega_safe
    have hcast : ((2 ^ 158 - qMag : ℕ) : ℤ) - (2 ^ 158 : ℤ) = -(qMag : ℤ) := by
      rw [Nat.cast_sub hq_le158]; push_cast; ring
    have hmcast : ((uLimb : ℤ) - (2 ^ 158 : ℤ)) = -(mag : ℤ) := by
      have : (mag : ℤ) = (2 ^ 158 : ℤ) - (uLimb : ℤ) := by
        dsimp only [mag]; rw [Nat.cast_sub hle158]; push_cast; rfl
      linarith
    by_cases hqm : mag ≥ qMag * denom
    · rw [if_pos hqm]; dsimp only
      refine ⟨h1, ?_, ?_, by omega_safe⟩
      · rw [hcast, hmcast, Nat.cast_sub hqm]; push_cast; linarith
      · rw [hcast, hmcast]
        have : (qMag : ℤ) * (denom : ℤ) ≤ (mag : ℤ) := by exact_mod_cast hqm
        have : (0 : ℤ) ≤ ((mag - qMag * denom : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
    · rw [if_neg hqm]; dsimp only
      have hqm_le : mag ≤ qMag * denom := Nat.le_of_not_ge hqm
      refine ⟨h1, ?_, ?_, by omega_safe⟩
      · rw [hcast, hmcast]
        have : (mag : ℤ) ≤ (qMag : ℤ) * (denom : ℤ) := by exact_mod_cast hqm_le
        have : (0 : ℤ) ≤ ((qMag * denom - mag : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
      · rw [hcast, hmcast, Nat.cast_sub hqm_le]; push_cast; linarith

lemma roundWindowInner_sound (denom : ℕ) (hdenom : 0 < denom) :
    ∀ (d count u : ℕ), count ≤ 2 ^ d →
      (∀ i < count, natLimb 160 u i < 2 ^ 159) →
      let res := roundWindow160 denom ((1 <<< 160) - 1) d count u
      res.1 < 2 ^ (count * 160) ∧
      (∀ i < count, natLimb 160 res.1 i < 2 ^ 159) ∧
      (∀ i < count,
        (roundDivBiased160 (natLimb 160 u i) denom).1 = natLimb 160 res.1 i) ∧
      res.2 = ∑ i ∈ Finset.range count, (roundDivBiased160 (natLimb 160 u i) denom).2 := by
  have hm160 : (1 <<< 160) - 1 = 2 ^ 160 - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  intro d
  induction d with
  | zero =>
      intro count u hcnt hlimbs
      dsimp only
      rcases count with _ | _ | count
      · rw [roundWindow160]; simp
      · rw [roundWindow160]
        dsimp only
        have hu0 : u &&& ((1 <<< 160) - 1) = natLimb 160 u 0 := by
          rw [hm160, nat_and_two_pow_sub_one]; simp [natLimb]
        rw [hu0]
        have hrb := roundDivBiasedInner_sound (natLimb 160 u 0) denom hdenom (hlimbs 0 (by decide))
        dsimp only at hrb
        have hlt160 : (roundDivBiased160 (natLimb 160 u 0) denom).1 < 2 ^ (1 * 160) := by
          rw [one_mul]; exact lt_trans hrb.1 (by norm_num)
        refine ⟨hlt160, ?_, ?_, by simp⟩
        · intro i hi
          rcases Nat.lt_one_iff.mp hi with rfl
          rw [natLimb, Nat.mul_zero, pow_zero, Nat.div_one,
              Nat.mod_eq_of_lt (by simpa [one_mul] using hlt160)]
          exact hrb.1
        · intro i hi
          rcases Nat.lt_one_iff.mp hi with rfl
          rw [natLimb, Nat.mul_zero, pow_zero, Nat.div_one,
              Nat.mod_eq_of_lt (by simpa [one_mul] using hlt160)]
      · omega_safe
  | succ d ih =>
      intro count u hcnt hlimbs
      dsimp only
      have hsh : (1 <<< d) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
      by_cases hle : count ≤ 2 ^ d
      · rw [roundWindow160]
        dsimp only
        rw [hsh, if_pos hle]
        exact ih count u hle hlimbs
      · have hgt : 2 ^ d < count := Nat.lt_of_not_le hle
        rw [roundWindow160]
        dsimp only
        rw [hsh, if_neg hle]
        simp only [withStrictNat_eq]
        set half := 2 ^ d
        set halfBits := half * 160
        have hhb_mask : (1 <<< halfBits) - 1 = 2 ^ halfBits - 1 := by
          rw [Nat.shiftLeft_eq, one_mul]
        set uLo := u &&& ((1 <<< halfBits) - 1)
        set uHi := u >>> halfBits
        have huLo_eq : ∀ i < half, natLimb 160 uLo i = natLimb 160 u i := by
          intro i hi
          dsimp only [uLo, natLimb]
          rw [hhb_mask, nat_and_two_pow_sub_one]
          have hdvd : 2 ^ (i * 160 + 160) ∣ 2 ^ halfBits := by
            refine Nat.pow_dvd_pow 2 ?_; dsimp only [halfBits]; omega_safe
          rw [nat_div_mod_eq_mod_mul_div, ← pow_add, Nat.mod_mod_of_dvd _ hdvd,
            pow_add, ← nat_div_mod_eq_mod_mul_div]
        have huHi_eq : ∀ i, natLimb 160 uHi i = natLimb 160 u (half + i) := by
          intro i
          dsimp only [uHi, natLimb, halfBits]
          rw [nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
          congr 2; ring
        have hlo_limbs : ∀ i < half, natLimb 160 uLo i < 2 ^ 159 := by
          intro i hi; rw [huLo_eq i hi]; exact hlimbs i (lt_trans hi hgt)
        have hhi_limbs : ∀ i < count - half, natLimb 160 uHi i < 2 ^ 159 := by
          intro i hi; rw [huHi_eq i]; exact hlimbs (half + i) (by omega_safe)
        have ihLo := ih half uLo le_rfl hlo_limbs
        dsimp only at ihLo
        rcases ihLo with ⟨hlo_lt, hlo_l, hlo_eq, hlo_rem⟩
        have ihHi := ih (count - half) uHi (by rw [pow_succ] at hcnt; omega_safe) hhi_limbs
        dsimp only at ihHi
        rcases ihHi with ⟨hhi_lt, hhi_l, hhi_eq, hhi_rem⟩
        set resLo := roundWindow160 denom ((1 <<< 160) - 1) d half uLo
        set resHi := roundWindow160 denom ((1 <<< 160) - 1) d (count - half) uHi
        rcases hresLo : resLo with ⟨outLo, errLo⟩
        rcases hresHi : resHi with ⟨outHi, errHi⟩
        rw [hresLo] at hlo_lt hlo_l hlo_eq hlo_rem
        rw [hresHi] at hhi_lt hhi_l hhi_eq hhi_rem
        dsimp only at hlo_lt hlo_l hlo_eq hlo_rem hhi_lt hhi_l hhi_eq hhi_rem ⊢
        have hmerged_lt : outLo + (outHi <<< halfBits) < 2 ^ (count * 160) := by
          rw [Nat.shiftLeft_eq]
          have hc : count * 160 = halfBits + (count - half) * 160 := by
            dsimp only [halfBits]; rw [← Nat.add_mul]; congr 1; omega_safe
          rw [hc, pow_add]
          nlinarith [hlo_lt, hhi_lt]
        have hmerged_limb : ∀ i < count,
            natLimb 160 (outLo + (outHi <<< halfBits)) i =
              if i < half then natLimb 160 outLo i else natLimb 160 outHi (i - half) := by
          intro i hi
          rw [Nat.shiftLeft_eq]
          by_cases hih : i < half
          · simp only [hih, ↓reduceIte]
            dsimp only [natLimb]
            have hhb : 2 ^ halfBits = 2 ^ (i * 160) * (2 ^ 160 * 2 ^ (halfBits - (i * 160 + 160))) := by
              rw [← pow_add, ← pow_add, Nat.add_sub_of_le (by dsimp only [halfBits]; omega_safe)]
            rw [hhb, show outHi * (2 ^ (i * 160) * (2 ^ 160 * 2 ^ (halfBits - (i * 160 + 160)))) =
                2 ^ (i * 160) * ((outHi * 2 ^ (halfBits - (i * 160 + 160))) * 2 ^ 160) by ring,
              Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_right]
          · simp only [hih, ↓reduceIte]
            dsimp only [natLimb]
            have hi_eq : i * 160 = halfBits + (i - half) * 160 := by
              dsimp only [halfBits]; rw [← Nat.add_mul]; congr 1; omega_safe
            rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul,
              Nat.add_mul_div_right _ _ (by positivity),
              Nat.div_eq_of_lt hlo_lt, zero_add]
        refine ⟨hmerged_lt, ?_, ?_, ?_⟩
        · intro i hi
          rw [hmerged_limb i hi]
          split_ifs with hih
          · exact hlo_l i hih
          · exact hhi_l (i - half) (by omega_safe)
        · intro i hi
          rw [hmerged_limb i hi]
          split_ifs with hih
          · rw [← hlo_eq i hih, huLo_eq i hih]
          · rw [← hhi_eq (i - half) (by omega_safe), huHi_eq (i - half),
                Nat.add_sub_of_le (Nat.le_of_not_lt hih)]
        · rw [hlo_rem, hhi_rem]
          have hrange : count = half + (count - half) := by omega_safe
          conv_rhs => rw [hrange, Finset.sum_range_add]
          congr 1
          · refine Finset.sum_congr rfl fun j hj => ?_
            rw [huLo_eq j (Finset.mem_range.mp hj)]
          · refine Finset.sum_congr rfl fun j _ => ?_
            rw [huHi_eq j]

lemma sumAbsTwosInner_sound {α : Type} (m polyTwos : ℕ) (k : Bool → ℕ → α) :
    sumAbsTwos160CPS m polyTwos k =
      k (swarGuardOk (mkSwarSumSpec (2 * m + 1) 160 158 10) (unbiasTwosInner m polyTwos))
        (swarSumAbs (mkSwarSumSpec (2 * m + 1) 160 158 10) (unbiasTwosInner m polyTwos)) := by
  unfold sumAbsTwos160CPS swarSumAbsCPS swarGuardOk swarSumAbs unbiasTwosInner
  simp only [withStrictNat_eq, withStrictBool_eq, mkSwarSumSpecStrict_eq,
    swarAbsPackedStrict_eq, swarFoldDownStrict_eq]

lemma sumAbsTwosInner_norm_le {m polyTwos : ℕ} (hm : 2 * m + 1 < 65536) (hm_pow : 2 * m + 1 ≤ 2 ^ 10)
    (hguard : swarGuardOk (mkSwarSumSpec (2 * m + 1) 160 158 10) (unbiasTwosInner m polyTwos) = true) :
    ∀ y : ℝ,
      ‖evalLaurentInnerC m (unbiasTwosInner m polyTwos) y‖ ≤
        (swarSumAbs (mkSwarSumSpec (2 * m + 1) 160 158 10) (unbiasTwosInner m polyTwos) : ℝ) / (2 : ℝ) ^ 64 := by
  intro y
  obtain ⟨_, hsum⟩ := swarSumAbs_sound (2 * m + 1) 160 158 10 (unbiasTwosInner m polyTwos)
    (by decide) hm hm_pow (by decide) (by decide) hguard
  refine (norm_evalLaurentInnerC_le m (unbiasTwosInner m polyTwos) y).trans ?_
  rw [← Finset.sum_div, hsum]
  gcongr
  push_cast
  refine Finset.sum_le_sum fun idx _ => ?_
  dsimp only [biasedLimbInner]
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact le_rfl

lemma unbiasTwosInner_sub_bias_dvd (m lc xTwos : ℕ) (hle : 2 * m + 1 ≤ lc) (hl : 2 * m + 1 < 65536) :
    let l := 2 * m + 1
    let modC := 1 <<< (lc * 160)
    let maskC := modC - 1
    let bias := repLimbMaskStrict l 160 (1 <<< 158)
    let pOut := (unbiasTwosInner m xTwos + modC - bias) &&& maskC
    (((2 ^ (lc * 160) : ℕ) : ℤ)) ∣
      ((pOut : ℤ) - ∑ i ∈ Finset.range l, biasedLimbInner (unbiasTwosInner m xTwos) i * ((2 ^ 160 : ℕ) : ℤ) ^ i) := by
  intro l modC maskC bias pOut
  have hu_lt : unbiasTwosInner m xTwos < 2 ^ (l * 160) := by
    dsimp only [unbiasTwosInner, l]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hpow_le : 2 ^ (l * 160) ≤ 2 ^ (lc * 160) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right 160 hle)
  have hu_eq : (unbiasTwosInner m xTwos : ℤ) =
      ∑ i ∈ Finset.range l, (natLimb 160 (unbiasTwosInner m xTwos) i : ℤ) * ((2 ^ 160 : ℕ) : ℤ) ^ i := by
    exact_mod_cast nat_eq_sum_natLimb 160 l (unbiasTwosInner m xTwos) hu_lt
  have hbias_eq : bias = ∑ i ∈ Finset.range l, (2 ^ 158) * (2 ^ 160) ^ i := by
    dsimp only [bias]
    rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 from by decide]
    exact repLimbMask_eq_sum l 160 (2 ^ 158) hl (by decide)
  have hbias_lt : bias < 2 ^ (l * 160) := by
    rw [hbias_eq]
    exact sum_lt_pow_mul 160 l (fun _ => 2 ^ 158) (fun _ _ => by decide)
  have hsub_le : bias ≤ unbiasTwosInner m xTwos + 2 ^ (lc * 160) := by omega_safe
  have hp_eq : pOut = (unbiasTwosInner m xTwos + 2 ^ (lc * 160) - bias) % 2 ^ (lc * 160) := by
    dsimp only [pOut, maskC, modC]
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
  rw [hp_eq, Int.natCast_emod]
  have hcast_sub :
      ((unbiasTwosInner m xTwos + 2 ^ (lc * 160) - bias : ℕ) : ℤ) =
      (unbiasTwosInner m xTwos : ℤ) + ((2 ^ (lc * 160) : ℕ) : ℤ) - (bias : ℤ) := by omega_safe
  rw [hcast_sub]
  have hdiff_eq :
      (unbiasTwosInner m xTwos : ℤ) - (bias : ℤ) =
        ∑ i ∈ Finset.range l, biasedLimbInner (unbiasTwosInner m xTwos) i * ((2 ^ 160 : ℕ) : ℤ) ^ i := by
    rw [hu_eq, hbias_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [biasedLimbInner]; push_cast; ring
  rw [← hdiff_eq]
  have hmod_eq :
      (((unbiasTwosInner m xTwos : ℤ) + ((2 ^ (lc * 160) : ℕ) : ℤ) - (bias : ℤ)) %
        ((2 ^ (lc * 160) : ℕ) : ℤ)) =
      (((unbiasTwosInner m xTwos : ℤ) - (bias : ℤ)) % ((2 ^ (lc * 160) : ℕ) : ℤ)) := by
    rw [show (unbiasTwosInner m xTwos : ℤ) + ((2 ^ (lc * 160) : ℕ) : ℤ) - (bias : ℤ) =
        ((unbiasTwosInner m xTwos : ℤ) - (bias : ℤ)) + ((2 ^ (lc * 160) : ℕ) : ℤ) by ring,
      Int.add_emod_right]
  exact Int.modEq_iff_dvd.mp (show _ ≡ _ [ZMOD _] from hmod_eq.symm)

lemma convInnerSeed_eval_bound (aTwos ma bTwos mb mkeep extraDiv : ℕ)
    (hma : 2 * ma + 1 < 32768) (hmb : 2 * mb + 1 < 32768) (hdiv : 0 < extraDiv)
    (hmc_pow : 2 * (if ma + mb ≤ mkeep then ma + mb else mkeep) + 1 ≤ 2 ^ 10)
    (hlo_pow : (ma + mb - (if ma + mb ≤ mkeep then ma + mb else mkeep)) ≤ 2 ^ 9)
    (hca_bd : ∀ k < (2 * ma + 1) + (2 * mb + 1) - 1,
      |∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
        biasedLimbInner (unbiasTwosInner mb bTwos) ij.2| < ((2 ^ 158 : ℕ) : ℤ)) :
    let res := convInnerSeedCPS aTwos ma bTwos mb mkeep extraDiv (fun g out _ err => (g, out, err))
    let mout := if ma + mb ≤ mkeep then ma + mb else mkeep
    res.1 = true →
    ∀ y : ℝ,
      ‖evalLaurentInnerC mout (unbiasTwosInner mout res.2.1) y -
        (evalLaurentInnerC ma (unbiasTwosInner ma aTwos) y *
          evalLaurentInnerC mb (unbiasTwosInner mb bTwos) y) / (extraDiv : ℂ)‖ ≤
        (res.2.2 : ℝ) / (2 : ℝ) ^ 64 := by
  intro res mout hg y
  set sf : ℕ := 1 <<< 64
  set la := 2 * ma + 1
  set lb := 2 * mb + 1
  set lc := la + lb - 1
  set mc := ma + mb
  set loIdx := mc - mout
  set winLen := 2 * mout + 1
  have hlc_eq : lc = 2 * mc + 1 := by dsimp only [lc, la, lb, mc]; omega_safe
  have hlc_lt : lc < 65536 := by dsimp only [lc, la, lb]; omega_safe
  have hla_pos : 0 < la := by dsimp only [la]; omega_safe
  have hlb_pos : 0 < lb := by dsimp only [lb]; omega_safe
  have hsf_pos : 0 < sf := by dsimp only [sf]; decide
  have hdenom_pos : 0 < extraDiv * sf := Nat.mul_pos hdiv hsf_pos
  set modC := 1 <<< (lc * 160)
  set maskC := modC - 1
  set pa := (unbiasTwosInner ma aTwos + modC - repLimbMaskStrict la 160 (1 <<< 158)) &&& maskC
  set pb := (unbiasTwosInner mb bTwos + modC - repLimbMaskStrict lb 160 (1 <<< 158)) &&& maskC
  set uProd := (((pa * pb) &&& maskC) + repLimbMaskStrict lc 160 (1 <<< 158)) &&& maskC
  have hpa_dvd : (((2 ^ (lc * 160) : ℕ) : ℤ)) ∣
      ((pa : ℤ) - ∑ i ∈ Finset.range la,
        biasedLimbInner (unbiasTwosInner ma aTwos) i * ((2 ^ 160 : ℕ) : ℤ) ^ i) :=
    unbiasTwosInner_sub_bias_dvd ma lc aTwos (by dsimp only [lc, lb]; omega_safe) (by omega_safe)
  have hpb_dvd : (((2 ^ (lc * 160) : ℕ) : ℤ)) ∣
      ((pb : ℤ) - ∑ j ∈ Finset.range lb,
        biasedLimbInner (unbiasTwosInner mb bTwos) j * ((2 ^ 160 : ℕ) : ℤ) ^ j) :=
    unbiasTwosInner_sub_bias_dvd mb lc bTwos (by dsimp only [lc, la]; omega_safe) (by omega_safe)
  have huProd_limb : ∀ k < lc,
      biasedLimbInner uProd k =
        ∑ ij ∈ (Finset.range la ×ˢ Finset.range lb).filter (fun ij => ij.1 + ij.2 = k),
          biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
          biasedLimbInner (unbiasTwosInner mb bTwos) ij.2 := by
    intro k hk
    have hmul := biasedRadixMul_limb_eq 160 158 la lb (by decide) hla_pos hlb_pos hlc_lt
      (by decide) pa pb
      (fun i => biasedLimbInner (unbiasTwosInner ma aTwos) i)
      (fun j => biasedLimbInner (unbiasTwosInner mb bTwos) j)
      hpa_dvd hpb_dvd hca_bd k hk
    dsimp only [uProd, maskC, modC]
    simp only [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul] at hmul ⊢
    exact hmul
  have hprod_eq :
      evalLaurentInnerC mc uProd y =
        (evalLaurentInnerC ma (unbiasTwosInner ma aTwos) y *
          evalLaurentInnerC mb (unbiasTwosInner mb bTwos) y) * ((2 : ℂ) ^ 64) := by
    unfold evalLaurentInnerC
    rw [Finset.sum_mul, Finset.sum_mul]
    have hprod_sum :
        (∑ i ∈ Finset.range la,
          (((biasedLimbInner (unbiasTwosInner ma aTwos) i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp (((((i : ℤ) - (ma : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) *
          (∑ j ∈ Finset.range lb,
            ((biasedLimbInner (unbiasTwosInner mb bTwos) j : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
              Complex.exp (((((j : ℤ) - (mb : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) *
          (2 : ℂ) ^ 64) =
        ∑ ij ∈ Finset.range la ×ˢ Finset.range lb,
          (((biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
              biasedLimbInner (unbiasTwosInner mb bTwos) ij.2 : ℤ) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp ((((((ij.1 + ij.2 : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp :
          Complex.exp (((((i : ℤ) - (ma : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) *
            Complex.exp (((((j : ℤ) - (mb : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) =
          Complex.exp ((((((i + j : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        have hmc_z : (mc : ℤ) = (ma : ℤ) + (mb : ℤ) := by dsimp only [mc]; push_cast; ring
        push_cast [hmc_z]; ring
      have h2p : (2 : ℂ) ^ 64 ≠ 0 := by positivity
      push_cast; field_simp [h2p]
      linear_combination
        (biasedLimbInner (unbiasTwosInner ma aTwos) i : ℂ) *
          (biasedLimbInner (unbiasTwosInner mb bTwos) j : ℂ) * hexp
    rw [hprod_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range lc)
      (f := fun ij : ℕ × ℕ => ij.1 + ij.2) (fun ij hij => by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
        rw [Finset.mem_range]; dsimp only [lc]; omega_safe)]
    rw [← hlc_eq]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [huProd_limb k hk, Finset.sum_mul]
    push_cast; rw [← Finset.sum_div]; congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_filter] at hij; rw [hij.2]
  have hdiv_ne : (extraDiv : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv.ne'
  have h2_64 : ((2 : ℂ) ^ 64) ≠ 0 := by positivity
  rw [show (evalLaurentInnerC ma (unbiasTwosInner ma aTwos) y *
      evalLaurentInnerC mb (unbiasTwosInner mb bTwos) y) / (extraDiv : ℂ) =
      evalLaurentInnerC mc uProd y / ((extraDiv : ℂ) * (2 : ℂ) ^ 64) by
    rw [hprod_eq]; field_simp [hdiv_ne, h2_64]]
  have huProd_limbs_lt : ∀ k < lc, natLimb 160 uProd k < 2 ^ 159 := by
    intro k hk
    have hk_bd := huProd_limb k hk
    have hlt := hca_bd k hk
    rw [← hk_bd, abs_lt] at hlt
    dsimp only [biasedLimbInner] at hlt
    omega_safe
  set uWin := (uProd >>> (loIdx * 160)) &&& ((1 <<< (winLen * 160)) - 1)
  have huWin_limbs : ∀ i < winLen, natLimb 160 uWin i < 2 ^ 159 := by
    intro i hi
    have heq : natLimb 160 uWin i = natLimb 160 uProd (loIdx + i) := by
      dsimp only [uWin, natLimb]
      rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, nat_div_mod_eq_mod_mul_div,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_safe : i * 160 + 160 ≤ winLen * 160)),
        ← nat_div_mod_eq_mod_mul_div, nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← pow_add]
      congr 2; ring
    rw [heq]; exact huProd_limbs_lt (loIdx + i) (by dsimp only [loIdx, winLen, lc]; omega_safe)
  obtain ⟨hwin_lt, hwin_limbs, hwin_eq, hwin_rem⟩ :=
    roundWindowInner_sound (extraDiv * sf) hdenom_pos 10 winLen uWin hmc_pow huWin_limbs
  set rWin := roundWindow160 (extraDiv * sf) ((1 <<< 160) - 1) 10 winLen uWin
  have hunbias_rWin : unbiasTwosInner mout
      (((rWin.1 + (1 <<< (winLen * 160)) - repLimbMaskStrict winLen 160 (1 <<< 158)) &&&
        ((1 <<< (winLen * 160)) - 1))) = rWin.1 := by
    dsimp only [unbiasTwosInner]
    rw [show 2 * mout + 1 = winLen from rfl]
    simp only [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    have hbias_lt : repLimbMask winLen 160 (2 ^ 158) < 2 ^ (winLen * 160) := by
      rw [repLimbMask_eq_sum winLen 160 (2 ^ 158) (by dsimp only [winLen]; omega_safe) (by decide)]
      exact sum_lt_pow_mul 160 winLen (fun _ => 2 ^ 158) (fun _ _ => by decide)
    have hmod : (rWin.1 + 2 ^ (winLen * 160) - repLimbMask winLen 160 (2 ^ 158)) % 2 ^ (winLen * 160) +
        repLimbMask winLen 160 (2 ^ 158) ≡ rWin.1 [MOD 2 ^ (winLen * 160)] := by
      have hle : repLimbMask winLen 160 (2 ^ 158) ≤ rWin.1 + 2 ^ (winLen * 160) := by omega_safe
      rw [Nat.ModEq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hle,
        Nat.add_mod_right, Nat.mod_eq_of_lt hwin_lt]
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt hwin_lt] at hmod
  dsimp only [res] at hg ⊢
  simp only [convInnerSeedCPS, withStrictNat_eq, withStrictBool_eq, swarSumAbsCPS,
    mkSwarSumSpecStrict_eq, swarAbsPackedStrict_eq, swarFoldDownStrict_eq] at hg ⊢
  have hdenom_r : (0 : ℝ) < ((extraDiv * sf : ℕ) : ℝ) := by exact_mod_cast hdenom_pos
  have hsf_r : (sf : ℝ) = (2 : ℝ) ^ 64 := by dsimp only [sf]; norm_num [Nat.shiftLeft_eq]
  have hwin_err :
      (∑ i ∈ Finset.range winLen,
        |(biasedLimbInner rWin.1 i : ℝ) -
          (biasedLimbInner uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)|) ≤
        (rWin.2 : ℝ) / ((extraDiv * sf : ℕ) : ℝ) := by
    rw [hwin_rem, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hu_eq_i : natLimb 160 uWin i = natLimb 160 uProd (loIdx + i) := by
      dsimp only [uWin, natLimb]
      rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, nat_div_mod_eq_mod_mul_div,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_safe : i * 160 + 160 ≤ winLen * 160)),
        ← nat_div_mod_eq_mod_mul_div, nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
        ← pow_add]
      congr 2; ring
    have hrb := roundDivBiasedInner_sound (natLimb 160 uProd (loIdx + i)) (extraDiv * sf)
      hdenom_pos (huProd_limbs_lt (loIdx + i) (by dsimp only [loIdx, winLen, lc]; omega_safe))
    rw [← hu_eq_i, hwin_eq i hi] at hrb
    rcases hrb with ⟨_, h1, h2, _⟩
    rw [hu_eq_i] at h1 h2
    rw [abs_le, sub_le_iff_le_add, le_sub_iff_add_le]
    have hd1 : ((biasedLimbInner rWin.1 i : ℝ) * ((extraDiv * sf : ℕ) : ℝ) -
        (biasedLimbInner uProd (loIdx + i) : ℝ)) ≤
        ((roundDivBiased160 (natLimb 160 uProd (loIdx + i)) (extraDiv * sf)).2 : ℝ) := by
      exact_mod_cast h1
    have hd2 : ((biasedLimbInner uProd (loIdx + i) : ℝ) -
        (biasedLimbInner rWin.1 i : ℝ) * ((extraDiv * sf : ℕ) : ℝ)) ≤
        ((roundDivBiased160 (natLimb 160 uProd (loIdx + i)) (extraDiv * sf)).2 : ℝ) := by
      exact_mod_cast h2
    constructor <;> rw [div_le_div_iff₀ (by positivity) (by positivity)] <;> nlinarith [hdenom_r]
  by_cases hlo0 : (loIdx == 0) = true
  · rw [if_pos hlo0] at hg ⊢
    dsimp only at hg ⊢
    simp only [Bool.and_eq_true, Bool.true_and] at hg
    have hlo_z : loIdx = 0 := beq_iff_eq.mp hlo0
    have hm_eq : mout = mc := by dsimp only [loIdx] at hlo_z; omega_safe
    change ‖evalLaurentInnerC mout
      (unbiasTwosInner mout
        (((rWin.1 + (1 <<< (winLen * 160)) - repLimbMaskStrict winLen 160 (1 <<< 158)) &&&
          ((1 <<< (winLen * 160)) - 1)))) y - _‖ ≤ _
    rw [hunbias_rWin]
    have hsplit_zero :
        ‖evalLaurentInnerC mout rWin.1 y -
          evalLaurentInnerC mc uProd y / ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
        (∑ i ∈ Finset.range winLen,
          |(biasedLimbInner rWin.1 i : ℝ) -
            (biasedLimbInner uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)|) / (2 : ℝ) ^ 64 := by
      unfold evalLaurentInnerC
      rw [hm_eq, hlo_z]
      simp only [zero_add, winLen, hm_eq]
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      have heq_t :
          ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) -
          ((biasedLimbInner uProd i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
            ((extraDiv : ℂ) * (2 : ℂ) ^ 64) =
          (((biasedLimbInner rWin.1 i : ℝ) -
            (biasedLimbInner uProd i : ℝ) / ((extraDiv * sf : ℕ) : ℝ)) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
        push_cast [hsf_r]; ring
      rw [heq_t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div,
        Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_ofNat]
    refine hsplit_zero.trans (div_le_div_of_nonneg_right (hwin_err.trans ?_) (by positivity))
    rw [div_le_iff₀ hdenom_r]
    have hnat : rWin.2 ≤ ((0 + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) := by
      have hdm := Nat.div_add_mod (0 + rWin.2 + extraDiv * sf - 1) (extraDiv * sf)
      have hml := Nat.mod_lt (0 + rWin.2 + extraDiv * sf - 1) hdenom_pos
      have hmc : ((0 + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) =
          (extraDiv * sf) * ((0 + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) := mul_comm _ _
      omega_safe
    exact_mod_cast hnat
  · rw [if_neg hlo0] at hg ⊢
    dsimp only at hg ⊢
    simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨⟨_, _⟩, _⟩, hg1, hg2⟩
    have hlo_lt : loIdx < 65536 := by dsimp only [loIdx]; omega_safe
    obtain ⟨_, hs1⟩ := swarSumAbs_sound loIdx 160 158 9
      (uProd &&& ((1 <<< (loIdx * 160)) - 1)) (by decide) hlo_lt hlo_pow (by decide) (by decide) hg1
    obtain ⟨_, hs2⟩ := swarSumAbs_sound loIdx 160 158 9
      (uProd >>> ((loIdx + winLen) * 160)) (by decide) hlo_lt hlo_pow (by decide) (by decide) hg2
    change ‖evalLaurentInnerC mout
      (unbiasTwosInner mout
        (((rWin.1 + (1 <<< (winLen * 160)) - repLimbMaskStrict winLen 160 (1 <<< 158)) &&&
          ((1 <<< (winLen * 160)) - 1)))) y - _‖ ≤ _
    rw [hunbias_rWin]
    have hmc_split : 2 * mc + 1 = (loIdx + winLen) + loIdx := by dsimp only [loIdx, winLen]; omega_safe
    set sLo := swarSumAbs (mkSwarSumSpec loIdx 160 158 9) (uProd &&& ((1 <<< (loIdx * 160)) - 1))
    set sHi := swarSumAbs (mkSwarSumSpec loIdx 160 158 9) (uProd >>> ((loIdx + winLen) * 160))
    have hsplit_all :
        ‖evalLaurentInnerC mout rWin.1 y -
          evalLaurentInnerC mc uProd y / ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
        ((rWin.2 : ℝ) + (sLo : ℝ) + (sHi : ℝ)) /
          ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
      unfold evalLaurentInnerC
      rw [hmc_split, Finset.sum_range_add, Finset.sum_range_add, add_div, add_div]
      have hterm_win :
          ‖(∑ i ∈ Finset.range winLen,
              ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) -
            (∑ i ∈ Finset.range winLen,
              ((biasedLimbInner uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
          (rWin.2 : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine ((norm_sum_le _ _).trans ?_).trans (div_le_div_of_nonneg_right hwin_err (by positivity))
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        have hsh : (((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) = (i : ℤ) - (mout : ℤ) := by
          dsimp only [loIdx]; omega_safe
        rw [hsh]
        have heq_t :
            ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
              Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) -
            ((biasedLimbInner uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
              Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64) =
            (((biasedLimbInner rWin.1 i : ℝ) -
              (biasedLimbInner uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)) /
                (2 : ℝ) ^ 64 : ℂ) *
              Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
          push_cast [hsf_r]; ring
        rw [heq_t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div,
          Complex.norm_real, Real.norm_eq_abs, norm_pow, Complex.norm_ofNat]
      have hterm_lo :
          ‖(∑ i ∈ Finset.range loIdx,
              ((biasedLimbInner uProd i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
          (sLo : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        dsimp only [sLo]
        rw [hs1, div_right_comm _ ((extraDiv * sf : ℕ) : ℝ) ((2 : ℝ) ^ 64), norm_div]
        have hnorm_den : ‖((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ = ((extraDiv * sf : ℕ) : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
          push_cast [hsf_r]; rfl
        rw [hnorm_den, div_le_div_iff₀ (by positivity) (by positivity)]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hlimb : natLimb 160 (uProd &&& ((1 <<< (loIdx * 160)) - 1)) i = natLimb 160 uProd i := by
          dsimp only [natLimb]
          rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, nat_div_mod_eq_mod_mul_div,
            Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega_safe : i * 160 + 160 ≤ loIdx * 160)),
            ← nat_div_mod_eq_mod_mul_div]
        rw [hlimb]; dsimp only [biasedLimbInner]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact le_rfl
      have hterm_hi :
          ‖(∑ i ∈ Finset.range loIdx,
              ((biasedLimbInner uProd (loIdx + winLen + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((loIdx + winLen + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ ≤
          (sHi : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        dsimp only [sHi]
        rw [hs2, div_right_comm _ ((extraDiv * sf : ℕ) : ℝ) ((2 : ℝ) ^ 64), norm_div]
        have hnorm_den : ‖((extraDiv : ℂ) * (2 : ℂ) ^ 64)‖ = ((extraDiv * sf : ℕ) : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
          push_cast [hsf_r]; rfl
        rw [hnorm_den, div_le_div_iff₀ (by positivity) (by positivity)]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, Complex.norm_ofNat]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hlimb : natLimb 160 (uProd >>> ((loIdx + winLen) * 160)) i =
            natLimb 160 uProd (loIdx + winLen + i) := by
          dsimp only [natLimb]
          rw [nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
          congr 2; ring
        rw [hlimb]; dsimp only [biasedLimbInner]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact le_rfl
      have hrearr :
          (∑ i ∈ Finset.range winLen,
              ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) -
            ((∑ i ∈ Finset.range loIdx,
                ((biasedLimbInner uProd i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                  Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 64) +
              (∑ i ∈ Finset.range winLen,
                ((biasedLimbInner uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                  Complex.exp (((((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 64) +
              (∑ i ∈ Finset.range loIdx,
                ((biasedLimbInner uProd (loIdx + winLen + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                  Complex.exp (((((loIdx + winLen + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 64)) =
          ((∑ i ∈ Finset.range winLen,
              ((biasedLimbInner rWin.1 i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) -
            (∑ i ∈ Finset.range winLen,
              ((biasedLimbInner uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)) -
          ((∑ i ∈ Finset.range loIdx,
              ((biasedLimbInner uProd i : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)) -
          ((∑ i ∈ Finset.range loIdx,
              ((biasedLimbInner uProd (loIdx + winLen + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
                Complex.exp (((((loIdx + winLen + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 64)) := by ring
      rw [hrearr]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
      have hsum_add :
          (rWin.2 : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 +
            (sLo : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 +
            (sHi : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 =
          ((rWin.2 : ℝ) + (sLo : ℝ) + (sHi : ℝ)) /
            ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by ring
      rw [← hsum_add]
      exact add_le_add (add_le_add hterm_win hterm_lo) hterm_hi
    refine hsplit_all.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [div_le_iff₀ hdenom_r]
    have hnat : (sLo + sHi) + rWin.2 ≤
        (((sLo + sHi) + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) := by
      have hdm := Nat.div_add_mod ((sLo + sHi) + rWin.2 + extraDiv * sf - 1) (extraDiv * sf)
      have hml := Nat.mod_lt ((sLo + sHi) + rWin.2 + extraDiv * sf - 1) hdenom_pos
      have hmc : (((sLo + sHi) + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) =
          (extraDiv * sf) * (((sLo + sHi) + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) := mul_comm _ _
      omega_safe
    have hnat' : rWin.2 + sLo + sHi ≤
        (((sLo + sHi) + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) := by
      omega_safe
    exact_mod_cast hnat'

lemma addCenteredTwosInner_eval (fkeep mnt accTwos ntTwos : ℕ) (hle : mnt ≤ fkeep)
    (hkeep_lt : 2 * fkeep + 1 < 65536) (hnt_lt : 2 * mnt + 1 < 65536)
    (res : Bool × ℕ)
    (hres : addCenteredTwos160CPS fkeep mnt accTwos ntTwos (fun g r => (g, r)) = res)
    (hsum_bd : ∀ i < 2 * mnt + 1,
      |biasedLimbInner (unbiasTwosInner fkeep accTwos) (fkeep - mnt + i) +
        biasedLimbInner (unbiasTwosInner mnt ntTwos) i| < ((2 ^ 158 : ℕ) : ℤ))
    (hacc_bd : ∀ idx < 2 * fkeep + 1, natLimb 160 (unbiasTwosInner fkeep accTwos) idx < 2 ^ 159) :
    ∀ y : ℝ,
      evalLaurentInnerC fkeep (unbiasTwosInner fkeep res.2) y =
        evalLaurentInnerC fkeep (unbiasTwosInner fkeep accTwos) y +
          evalLaurentInnerC mnt (unbiasTwosInner mnt ntTwos) y := by
  intro y
  set lnt := 2 * mnt + 1
  set lkeep := 2 * fkeep + 1
  set pad := fkeep - mnt
  have hacc_lt : unbiasTwosInner fkeep accTwos < 2 ^ (lkeep * 160) := by
    dsimp only [unbiasTwosInner, lkeep]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hacc_eq :
      (unbiasTwosInner fkeep accTwos : ℤ) =
        ∑ idx ∈ Finset.range lkeep,
          (natLimb 160 (unbiasTwosInner fkeep accTwos) idx : ℤ) * ((2 ^ 160 : ℕ) : ℤ) ^ idx := by
    exact_mod_cast nat_eq_sum_natLimb 160 lkeep (unbiasTwosInner fkeep accTwos) hacc_lt
  have hnt_lt_pow : unbiasTwosInner mnt ntTwos < 2 ^ (lnt * 160) := by
    dsimp only [unbiasTwosInner, lnt]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hlimb_res : ∀ idx < lkeep,
      biasedLimbInner (unbiasTwosInner fkeep res.2) idx =
        biasedLimbInner (unbiasTwosInner fkeep accTwos) idx +
          (if pad ≤ idx ∧ idx < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (idx - pad) else 0) := by
    intro idx hidx
    set cVal : ℕ → ℕ := fun k =>
      (biasedLimbInner (unbiasTwosInner fkeep accTwos) k + (2 ^ 158 : ℤ) +
        (if pad ≤ k ∧ k < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (k - pad) else 0)).toNat
    have hc_cast : ∀ k < lkeep, (cVal k : ℤ) =
        (natLimb 160 (unbiasTwosInner fkeep accTwos) k : ℤ) +
        (if pad ≤ k ∧ k < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (k - pad) else 0) := by
      intro k hk
      dsimp only [cVal, biasedLimbInner]
      split_ifs with hk_in
      · have hs := (abs_lt.mp (hsum_bd (k - pad) (by dsimp only [lnt]; omega_safe))).1
        rw [show fkeep - mnt + (k - pad) = k from by dsimp only [pad]; omega_safe] at hs
        dsimp only [biasedLimbInner] at hs
        omega_safe
      · omega_safe
    have hc_lt : ∀ k < lkeep, cVal k < 2 ^ 160 := by
      intro k hk
      have hc := hc_cast k hk
      split_ifs at hc with hk_in
      · have hs := (abs_lt.mp (hsum_bd (k - pad) (by dsimp only [lnt]; omega_safe))).2
        rw [show fkeep - mnt + (k - pad) = k from by dsimp only [pad]; omega_safe] at hs
        dsimp only [biasedLimbInner] at hs
        omega_safe
      · have hlt := hacc_bd k hk
        omega_safe
    set target := ∑ k ∈ Finset.range lkeep, cVal k * (2 ^ 160) ^ k
    set M := 2 ^ (lkeep * 160)
    have htarget_lt : target < 2 ^ (lkeep * 160) := sum_lt_pow_mul 160 lkeep cVal hc_lt
    have hu_res_lt : unbiasTwosInner fkeep res.2 < 2 ^ (lkeep * 160) := by
      dsimp only [unbiasTwosInner, lkeep]
      rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
      exact Nat.mod_lt _ (by positivity)
    have hmod_eq : (unbiasTwosInner fkeep res.2 : ℤ) ≡ (target : ℤ) [ZMOD ((2 ^ (lkeep * 160) : ℕ) : ℤ)] := by
      rw [← hres]
      simp only [addCenteredTwos160CPS, withStrictNat_eq, withStrictBool_eq]
      dsimp only [unbiasTwosInner]
      simp only [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
      have hbias_nt : repLimbMask lnt 160 (2 ^ 158) =
          ∑ k ∈ Finset.range lnt, (2 ^ 158) * (2 ^ 160) ^ k :=
        repLimbMask_eq_sum lnt 160 (2 ^ 158) hnt_lt (by decide)
      have hnt_eq : (unbiasTwosInner mnt ntTwos : ℤ) =
          ∑ k ∈ Finset.range lnt, (natLimb 160 (unbiasTwosInner mnt ntTwos) k : ℤ) * ((2 ^ 160 : ℕ) : ℤ) ^ k := by
        exact_mod_cast nat_eq_sum_natLimb 160 lnt (unbiasTwosInner mnt ntTwos) hnt_lt_pow
      have htarget_z : (target : ℤ) =
          (unbiasTwosInner fkeep accTwos : ℤ) +
            ((unbiasTwosInner mnt ntTwos : ℤ) - (repLimbMask lnt 160 (2 ^ 158) : ℤ)) *
              ((2 ^ (pad * 160) : ℕ) : ℤ) := by
        dsimp only [target]
        rw [Nat.cast_sum]
        have h1 : (∑ k ∈ Finset.range lkeep, (cVal k : ℤ) * ((2 ^ 160 : ℕ) : ℤ) ^ k) =
            (∑ k ∈ Finset.range lkeep,
              (natLimb 160 (unbiasTwosInner fkeep accTwos) k : ℤ) * ((2 ^ 160 : ℕ) : ℤ) ^ k) +
            ∑ k ∈ Finset.range lkeep,
              (if pad ≤ k ∧ k < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (k - pad) else 0) *
                ((2 ^ 160 : ℕ) : ℤ) ^ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [hc_cast k hk]; ring
        rw [h1, ← hacc_eq]
        congr 1
        have hfilt :
            (∑ k ∈ Finset.range lkeep,
              (if pad ≤ k ∧ k < pad + lnt then biasedLimbInner (unbiasTwosInner mnt ntTwos) (k - pad) else 0) *
                ((2 ^ 160 : ℕ) : ℤ) ^ k) =
            ∑ i ∈ Finset.range lnt,
              biasedLimbInner (unbiasTwosInner mnt ntTwos) i * ((2 ^ 160 : ℕ) : ℤ) ^ (pad + i) := by
          rw [← Finset.sum_filter_of_ne (p := fun k => pad ≤ k ∧ k < pad + lnt)
            (fun k _ hk => by simp [hk])]
          refine Finset.sum_bij (fun k _ => k - pad)
            (fun k hk => by rw [Finset.mem_filter] at hk; rw [Finset.mem_range]; omega_safe)
            (fun a ha b hb hab => by rw [Finset.mem_filter] at ha hb; omega_safe)
            (fun i hi => ⟨pad + i, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega_safe), by omega_safe⟩, by omega_safe⟩)
            (fun k hk => by
              rw [Finset.mem_filter] at hk
              simp only [hk.2, ↓reduceIte, Nat.add_sub_cancel' hk.2.1])
        rw [hfilt, hnt_eq, hbias_nt, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [biasedLimbInner]
        have hpow_p : ((2 ^ (pad * 160) : ℕ) : ℤ) = ((2 ^ 160 : ℕ) : ℤ) ^ pad := by
          rw [← pow_mul, mul_comm 160 pad]; push_cast; rfl
        rw [hpow_p, pow_add]; push_cast; ring
      set uAcc := unbiasTwosInner fkeep accTwos
      set uNt := unbiasTwosInner mnt ntTwos
      have hbias_nt_lt : repLimbMask lnt 160 (2 ^ 158) < 2 ^ (lnt * 160) := by
        rw [hbias_nt]
        exact sum_lt_pow_mul 160 lnt (fun _ => 2 ^ 158) (fun _ _ => by decide)
      have hpow_le_M : 2 ^ (lnt * 160) * 2 ^ (pad * 160) ≤ M := by
        rw [← pow_add, ← Nat.add_mul]
        refine Nat.pow_le_pow_right (by decide) ?_
        dsimp only [lnt, pad, lkeep]; omega_safe
      have hsub_le_acc : repLimbMask lnt 160 (2 ^ 158) * 2 ^ (pad * 160) ≤
          accTwos + uNt * 2 ^ (pad * 160) + M :=
        calc repLimbMask lnt 160 (2 ^ 158) * 2 ^ (pad * 160)
            ≤ 2 ^ (lnt * 160) * 2 ^ (pad * 160) := Nat.mul_le_mul_right _ (le_of_lt hbias_nt_lt)
          _ ≤ M := hpow_le_M
          _ ≤ accTwos + uNt * 2 ^ (pad * 160) + M := Nat.le_add_left _ _
      have hres_mod :
          ((((accTwos + uNt * 2 ^ (pad * 160) + M -
              repLimbMask lnt 160 (2 ^ 158) * 2 ^ (pad * 160)) % M +
              repLimbMask lkeep 160 (2 ^ 158)) % M : ℕ) : ℤ) ≡
            (target : ℤ) [ZMOD (M : ℤ)] := by
        rw [htarget_z]
        have huAcc_def : (uAcc : ℤ) ≡ (accTwos : ℤ) + (repLimbMask lkeep 160 (2 ^ 158) : ℤ) [ZMOD (M : ℤ)] := by
          dsimp only [uAcc, unbiasTwosInner]
          simp only [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, Int.natCast_emod]
          exact Int.mod_modEq _ _
        have h1 :
            ((((accTwos + uNt * 2 ^ (pad * 160) + M -
                repLimbMask lnt 160 (2 ^ 158) * 2 ^ (pad * 160)) % M +
                repLimbMask lkeep 160 (2 ^ 158)) % M : ℕ) : ℤ) ≡
              ((accTwos : ℤ) + (uNt : ℤ) * ((2 ^ (pad * 160) : ℕ) : ℤ) + (M : ℤ) -
                (repLimbMask lnt 160 (2 ^ 158) : ℤ) * ((2 ^ (pad * 160) : ℕ) : ℤ)) +
                (repLimbMask lkeep 160 (2 ^ 158) : ℤ) [ZMOD (M : ℤ)] := by
          rw [Int.natCast_emod, Nat.cast_add, Int.natCast_emod, Nat.cast_sub hsub_le_acc]
          push_cast
          exact (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).add_right _)
        refine h1.trans ?_
        have h2 :
            (uAcc : ℤ) + ((uNt : ℤ) - (repLimbMask lnt 160 (2 ^ 158) : ℤ)) *
              ((2 ^ (pad * 160) : ℕ) : ℤ) ≡
            ((accTwos : ℤ) + (repLimbMask lkeep 160 (2 ^ 158) : ℤ)) +
              ((uNt : ℤ) - (repLimbMask lnt 160 (2 ^ 158) : ℤ)) *
                ((2 ^ (pad * 160) : ℕ) : ℤ) [ZMOD (M : ℤ)] :=
          huAcc_def.add_right _
        refine h2.symm.trans' ?_
        rw [Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
      simpa [M, pad, uNt, unbiasTwosInner, repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul,
        nat_and_two_pow_sub_one] using hres_mod
    have hu_res_eq : unbiasTwosInner fkeep res.2 = target := by
      have h1 : (unbiasTwosInner fkeep res.2 : ℤ) % (M : ℤ) = (target : ℤ) % (M : ℤ) := hmod_eq
      rw [Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast hu_res_lt),
          Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast htarget_lt)] at h1
      exact Int.ofNat.inj h1
    have hlimb_c : natLimb 160 (unbiasTwosInner fkeep res.2) idx = cVal idx := by
      rw [hu_res_eq]
      exact natLimb_sum_pow_eq 160 lkeep (by decide) cVal hc_lt idx hidx
    rw [biasedLimbInner, hlimb_c, hc_cast idx hidx, biasedLimbInner]
    ring
  unfold evalLaurentInnerC
  have h1 :
      (∑ idx ∈ Finset.range lkeep,
        ((biasedLimbInner (unbiasTwosInner fkeep res.2) idx : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp (((((idx : ℤ) - (fkeep : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) =
      (∑ idx ∈ Finset.range lkeep,
        ((biasedLimbInner (unbiasTwosInner fkeep accTwos) idx : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp (((((idx : ℤ) - (fkeep : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I)) +
      ∑ idx ∈ Finset.range lkeep,
        (((if pad ≤ idx ∧ idx < pad + lnt then
            biasedLimbInner (unbiasTwosInner mnt ntTwos) (idx - pad) else 0 : ℤ) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp (((((idx : ℤ) - (fkeep : ℤ) : ℤ) : ℝ) / 8 * y : ℝ) * Complex.I) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    rw [Finset.mem_range] at hidx
    rw [hlimb_res idx hidx]
    push_cast; ring
  rw [h1]
  congr 1
  rw [← Finset.sum_filter_of_ne (p := fun k => pad ≤ k ∧ k < pad + lnt)
    (fun k _ hk => by simp [hk])]
  refine Finset.sum_bij (fun k _ => k - pad)
    (fun k hk => by rw [Finset.mem_filter] at hk; rw [Finset.mem_range]; omega_safe)
    (fun a ha b hb hab => by rw [Finset.mem_filter] at ha hb; omega_safe)
    (fun i hi => ⟨pad + i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega_safe), by omega_safe⟩, by omega_safe⟩)
    (fun k hk => by
      rw [Finset.mem_filter] at hk
      simp only [hk.2, ↓reduceIte]
      have hidx_eq : ((k : ℤ) - (fkeep : ℤ)) = ((k - pad : ℕ) : ℤ) - (mnt : ℤ) := by
        dsimp only [pad]; omega_safe
      rw [hidx_eq])

private lemma cauchyBound_of_lOne (aTwos ma bTwos mb : ℕ)
    (ha_pow : 2 * ma + 1 ≤ 2 ^ 10) (hb_pow : 2 * mb + 1 ≤ 2 ^ 10)
    (ha_ok : swarGuardOk (mkSwarSumSpec (2 * ma + 1) 160 158 10) (unbiasTwosInner ma aTwos) = true)
    (hb_ok : swarGuardOk (mkSwarSumSpec (2 * mb + 1) 160 158 10) (unbiasTwosInner mb bTwos) = true)
    (hmul_lt :
      swarSumAbs (mkSwarSumSpec (2 * ma + 1) 160 158 10) (unbiasTwosInner ma aTwos) *
      swarSumAbs (mkSwarSumSpec (2 * mb + 1) 160 158 10) (unbiasTwosInner mb bTwos) < 2 ^ 158) :
    ∀ k < (2 * ma + 1) + (2 * mb + 1) - 1,
      |∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
        biasedLimbInner (unbiasTwosInner mb bTwos) ij.2| < ((2 ^ 158 : ℕ) : ℤ) := by
  intro k _
  obtain ⟨_, ha_sum⟩ := swarSumAbs_sound (2 * ma + 1) 160 158 10 (unbiasTwosInner ma aTwos)
    (by decide) (by omega_safe) ha_pow (by decide) (by decide) ha_ok
  obtain ⟨_, hb_sum⟩ := swarSumAbs_sound (2 * mb + 1) 160 158 10 (unbiasTwosInner mb bTwos)
    (by decide) (by omega_safe) hb_pow (by decide) (by decide) hb_ok
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hle_prod :
      (∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        |biasedLimbInner (unbiasTwosInner ma aTwos) ij.1 *
          biasedLimbInner (unbiasTwosInner mb bTwos) ij.2|) ≤
      (∑ i ∈ Finset.range (2 * ma + 1), |biasedLimbInner (unbiasTwosInner ma aTwos) i|) *
      (∑ j ∈ Finset.range (2 * mb + 1), |biasedLimbInner (unbiasTwosInner mb bTwos) j|) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => abs_nonneg _)).trans_eq ?_
    refine Finset.sum_congr rfl fun ij _ => abs_mul _ _
  refine hle_prod.trans_lt ?_
  have ha_eq : (∑ i ∈ Finset.range (2 * ma + 1), |biasedLimbInner (unbiasTwosInner ma aTwos) i|) =
      (swarSumAbs (mkSwarSumSpec (2 * ma + 1) 160 158 10) (unbiasTwosInner ma aTwos) : ℤ) := by
    rw [ha_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [biasedLimbInner]; rw [Int.abs_eq_natAbs]; norm_cast; omega_safe
  have hb_eq : (∑ j ∈ Finset.range (2 * mb + 1), |biasedLimbInner (unbiasTwosInner mb bTwos) j|) =
      (swarSumAbs (mkSwarSumSpec (2 * mb + 1) 160 158 10) (unbiasTwosInner mb bTwos) : ℤ) := by
    rw [hb_sum]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [biasedLimbInner]; rw [Int.abs_eq_natAbs]; norm_cast; omega_safe
  rw [ha_eq, hb_eq]
  exact_mod_cast hmul_lt

private def setAtIntList : List ℤ → ℕ → ℤ → List ℤ
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setAtIntList xs i v

private def innerZSpec : List ℤ × ℕ :=
  let sfNat : ℕ := 1 <<< 64
  let sf : ℤ := (sfNat : ℤ)
  let ellNum : ℤ := 17234670337576735171
  let ellDen : ℕ := 20000000000000000000
  let modes : List (ℕ × ℤ × ℕ) := [
    (1,  2 * ellNum * 1225, ellDen * 256),
    (3, -2 * ellNum * 245,  ellDen * 768),
    (5,  2 * ellNum * 49,   ellDen * 1280),
    (7, -2 * ellNum * 5,    ellDen * 1792),
    (6,  -91762684324025364521, 50000000000000000000),
    (12,  2630271982013917217,  6250000000000000000),
    (18, -7544371695907842207,  50000000000000000000),
    (24,  1412826035912896311,  25000000000000000000),
    (30, -1900116405707627717,  100000000000000000000),
    (36,  106820616638860551,   25000000000000000000)
  ]
  modes.foldl (fun (arr, qErr) (m, num, den) =>
    let (q, rem) := roundDivSigned (num * sf) (512 * den)
    let arrA := setAtIntList arr (36 + m) q
    let arrB := setAtIntList arrA (36 - m) (-q)
    (arrB, if rem != 0 then qErr + 2 else qErr)) (List.replicate 73 (0 : ℤ), 0)

private def innerZTwos : ℕ :=
  packIntListPow2 160 (1 <<< 158) innerZSpec.1

private def innerZWOne : ℕ :=
  innerZSpec.1.foldl (fun acc x => acc + x.natAbs) 0

private lemma innerSeedWave_eval (y : ℝ) :
    let uZ := unbiasTwosInner 36 innerZTwos
    ‖evalLaurentInnerC 36 uZ y - Complex.I * ((innerPeriodicWave y / 256 : ℝ) : ℂ)‖ ≤
      (innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64 ∧
    ‖evalLaurentInnerC 36 uZ y‖ ≤ (innerZWOne : ℝ) / (2 : ℝ) ^ 64 := by
  intro uZ
  have hlim : ∀ idx < 73, biasedLimbInner uZ idx = innerZSpec.1.getD idx 0 := by
    intro idx hidx
    have : ∀ i < 73,
        biasedLimbInner (unbiasTwosInner 36 innerZTwos) i = innerZSpec.1.getD i 0 := by
      decide
    exact this idx hidx
  have hnorm_le : ‖evalLaurentInnerC 36 uZ y‖ ≤ (innerZWOne : ℝ) / (2 : ℝ) ^ 64 := by
    refine (norm_evalLaurentInnerC_le 36 uZ y).trans ?_
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right (by positivity)]
    have h1 : ∀ idx ∈ Finset.range 73,
        |(biasedLimbInner uZ idx : ℝ)| = ((innerZSpec.1.getD idx 0).natAbs : ℝ) := by
      intro idx hidx
      rw [Finset.mem_range] at hidx
      rw [hlim idx hidx, ← Int.cast_abs, Int.abs_eq_natAbs]
      rfl
    rw [show 2 * 36 + 1 = 73 from rfl, Finset.sum_congr rfl h1, ← Nat.cast_sum]
    have hsum_nat : (∑ idx ∈ Finset.range 73, (innerZSpec.1.getD idx 0).natAbs) = innerZWOne := by
      decide
    rw [hsum_nat]
  refine ⟨?_, hnorm_le⟩
  have hsym : ∀ n ≤ 36, biasedLimbInner uZ (36 - n) = -biasedLimbInner uZ (36 + n) := by
    intro n hn
    rw [hlim (36 - n) (by omega_safe), hlim (36 + n) (by omega_safe)]
    have : ∀ m ≤ 36, innerZSpec.1.getD (36 - m) 0 = -innerZSpec.1.getD (36 + m) 0 := by
      decide
    exact this n hn
  rw [evalLaurentInnerC_sym_odd hsym y]
  have hmodes :
      (innerPeriodicWave y / 256 : ℝ) =
        (innerHarmonicAmp 0 / 256) * Real.sin ((1 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 1 / 256) * Real.sin ((3 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 2 / 256) * Real.sin ((5 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 3 / 256) * Real.sin ((7 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 4 / 256) * Real.sin ((6 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 5 / 256) * Real.sin ((12 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 6 / 256) * Real.sin ((18 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 7 / 256) * Real.sin ((24 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 8 / 256) * Real.sin ((30 : ℝ) * (y / 8)) +
        (innerHarmonicAmp 9 / 256) * Real.sin ((36 : ℝ) * (y / 8)) := by
    unfold innerPeriodicWave sinePolyDeriv
    simp only [pow_zero, mul_one, trigPhase, Finset.sum_range_succ, Finset.range_zero,
      Finset.sum_empty, zero_add]
    dsimp only [innerHarmonicFreq]
    ring_nf
  rw [hmodes, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  let activeModes : Finset ℕ := {1, 3, 5, 7, 6, 12, 18, 24, 30, 36}
  let exactAmp : ℕ → ℝ := fun n =>
    if n = 1 then innerHarmonicAmp 0 / 256
    else if n = 3 then innerHarmonicAmp 1 / 256
    else if n = 5 then innerHarmonicAmp 2 / 256
    else if n = 7 then innerHarmonicAmp 3 / 256
    else if n = 6 then innerHarmonicAmp 4 / 256
    else if n = 12 then innerHarmonicAmp 5 / 256
    else if n = 18 then innerHarmonicAmp 6 / 256
    else if n = 24 then innerHarmonicAmp 7 / 256
    else if n = 30 then innerHarmonicAmp 8 / 256
    else innerHarmonicAmp 9 / 256
  have heval_sum :
      (∑ n ∈ Finset.Icc 1 36,
        (2 * (biasedLimbInner uZ (36 + n) : ℝ) / (2 : ℝ) ^ 64) * Real.sin ((n : ℝ) * (y / 8))) -
      ((innerHarmonicAmp 0 / 256) * Real.sin ((1 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 1 / 256) * Real.sin ((3 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 2 / 256) * Real.sin ((5 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 3 / 256) * Real.sin ((7 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 4 / 256) * Real.sin ((6 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 5 / 256) * Real.sin ((12 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 6 / 256) * Real.sin ((18 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 7 / 256) * Real.sin ((24 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 8 / 256) * Real.sin ((30 : ℝ) * (y / 8)) +
       (innerHarmonicAmp 9 / 256) * Real.sin ((36 : ℝ) * (y / 8))) =
      ∑ n ∈ activeModes,
        ((2 * (biasedLimbInner uZ (36 + n) : ℝ) / (2 : ℝ) ^ 64) - exactAmp n) *
          Real.sin ((n : ℝ) * (y / 8)) := by
    have hzero : ∀ n ∈ Finset.Icc 1 36, n ∉ activeModes → biasedLimbInner uZ (36 + n) = 0 := by
      intro n hn hnot
      rw [Finset.mem_Icc] at hn
      rw [hlim (36 + n) (by omega_safe)]
      have : ∀ m ∈ Finset.Icc 1 36, m ∉ ({1, 3, 5, 7, 6, 12, 18, 24, 30, 36} : Finset ℕ) →
          innerZSpec.1.getD (36 + m) 0 = 0 := by
        decide
      exact this n (Finset.mem_Icc.mpr hn) hnot
    rw [← Finset.sum_subset (s₁ := activeModes) (by decide)
      (fun n hn hnot => by simp [hzero n hn hnot])]
    dsimp only [activeModes, exactAmp]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Nat.reduceEqDiff, or_self, not_false_eq_true, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [heval_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n ∈ activeModes,
      |((2 * (biasedLimbInner uZ (36 + n) : ℝ) / (2 : ℝ) ^ 64) - exactAmp n) *
        Real.sin ((n : ℝ) * (y / 8))| ≤ 1 / (2 : ℝ) ^ 64 := by
    intro n hn
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    have hval : biasedLimbInner uZ (36 + n) = innerZSpec.1.getD (36 + n) 0 :=
      hlim (36 + n) (by fin_cases hn <;> decide)
    rw [hval]
    fin_cases hn <;>
      dsimp only [exactAmp, innerHarmonicAmp, pengLinearCoeff, ramp8PiCoeff, pengInnerAmp] <;>
      norm_num [innerZSpec, setAtIntList, roundDivSigned]
  have h10 : (∑ _n ∈ activeModes, (1 : ℝ) / (2 : ℝ) ^ 64) = 10 / (2 : ℝ) ^ 64 := by
    simp [activeModes]
    norm_num
  have hq20 : (innerZSpec.2 : ℝ) = 20 := by
    have : innerZSpec.2 = 20 := by decide
    rw [this]; norm_num
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [h10, hq20]
  norm_num

private def runInnerSqPure : ℕ → ℕ → ℕ → Bool → Bool × ℕ × ℕ
  | 0, eCur, errCur, gAcc => (gAcc, eCur, errCur)
  | rem + 1, eCur, errCur, gAcc =>
      let sfNat := 1 <<< 64
      sumAbsTwos160CPS 160 eCur fun gE w1Ec =>
      convInnerSeedCPS eCur 160 eCur 160 160 1 fun gSq eNext _ eSq =>
      let errNext := (errCur * (sfNat + w1Ec) + sfNat - 1) / sfNat + eSq
      runInnerSqPure rem eNext errNext (gAcc && gE && gSq && (w1Ec < (1 <<< 70)))

private def runInnerTayPure : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Bool × ℕ × ℕ
  | 0, _, _, _, acc, errTe, sumErrT, gAcc =>
      runInnerSqPure 6 acc (errTe + 1000) (gAcc && decide (sumErrT + 185 ≤ errTe + 1000))
  | rem + 1, m, term, mTerm, acc, errT, sumErrT, gAcc =>
      let sfNat := 1 <<< 64
      let w1Z0 := innerZWOne
      let z0QErr := innerZSpec.2
      sumAbsTwos160CPS mTerm term fun gTW termW1 =>
      convInnerSeedCPS term mTerm innerZTwos 36 160 m fun gC nt mNt eS =>
      let errT' := (errT * w1Z0 + z0QErr * termW1 + z0QErr * errT + m * sfNat - 1) /
        (m * sfNat) + eS
      sumAbsTwos160CPS 160 acc fun gA w1A =>
      sumAbsTwos160CPS mNt nt fun gN w1N =>
      addCenteredTwos160CPS 160 mNt acc nt fun gAdd acc' =>
      let okStep := gTW && decide (termW1 * w1Z0 < 2 ^ 158) && gC &&
        gA && decide (w1A < 2 ^ 157) && gN && decide (w1N < 2 ^ 157) && gAdd
      runInnerTayPure rem (m + 1) nt mNt acc' errT' (sumErrT + errT') (gAcc && okStep)

private def checkInnerSeedPure : Bool :=
  let sfNat := 1 <<< 64
  sumAbsTwos160CPS 36 innerZTwos fun gZ wZ =>
  addCenteredTwos160CPS 160 0 0 sfNat fun gZero accZero =>
  let res := runInnerTayPure 8 1 sfNat 0 accZero 0 0 (gZero && gZ && (wZ == innerZWOne))
  res.1 && (res.2.1 == innerSeedE1Twos321) && (res.2.2 == innerSeedErrE1)

private theorem innerSeedPure_ok : checkInnerSeedPure = true := by
  decide +kernel

private lemma runInnerSqPure_flag :
    ∀ (r eC errC : ℕ) (gS : Bool), (runInnerSqPure r eC errC gS).1 = true → gS = true
  | 0, _, _, gS, h => h
  | r + 1, eC, errC, gS, h => by
      simp only [runInnerSqPure] at h
      have hsub := runInnerSqPure_flag r _ _ _ h
      simp only [Bool.and_eq_true] at hsub
      exact hsub.1.1.1

private lemma runInnerTayPure_flag :
    ∀ (r m t mt a e se : ℕ) (g : Bool), (runInnerTayPure r m t mt a e se g).1 = true → g = true
  | 0, _, _, _, a, e, se, g, h => by
      simp only [runInnerTayPure] at h
      have hsub := runInnerSqPure_flag 6 a (e + 1000) _ h
      simp only [Bool.and_eq_true] at hsub
      exact hsub.1
  | r + 1, m, t, mt, a, e, se, g, h => by
      simp only [runInnerTayPure] at h
      have hsub := runInnerTayPure_flag r (m + 1) _ _ _ _ _ _ h
      simp only [Bool.and_eq_true] at hsub
      exact hsub.1

/-- **Certified Uniform `L^∞(ℝ)` Accuracy of the Degree-`160` Seed `E₁(y)`**:
`‖evalLaurentInnerC 160 (unbiasTwosInner 160 innerSeedE1Twos321) y - exp(i (B(y) / 4))‖ ≤ innerSeedErrE1 / 2^64`. -/
theorem innerSeedFirst_certified (y : ℝ) :
    ‖evalLaurentInnerC 160 (unbiasTwosInner 160 innerSeedE1Twos321) y -
      Complex.exp ((((innerPeriodicWave y / 4 : ℝ)) : ℂ) * Complex.I)‖ ≤
      (innerSeedErrE1 : ℝ) / (2 : ℝ) ^ 64 := by
  have hpure := innerSeedPure_ok
  unfold checkInnerSeedPure at hpure
  simp only [Bool.and_eq_true, beq_iff_eq] at hpure
  rcases hpure with ⟨⟨hrun_ok, he1_eq⟩, herr_eq⟩
  rw [← he1_eq, ← herr_eq]
  set sfNat : ℕ := 1 <<< 64
  have hsf_eq : (sfNat : ℝ) = (2 : ℝ) ^ 64 := by dsimp only [sfNat]; norm_num [Nat.shiftLeft_eq]
  set z0 : ℂ := Complex.I * ((innerPeriodicWave y / 256 : ℝ) : ℂ)
  set Z0 : ℂ := evalLaurentInnerC 36 (unbiasTwosInner 36 innerZTwos) y
  obtain ⟨hz_err, hz_norm⟩ := innerSeedWave_eval y
  have hgZ_pair : swarGuardOk (mkSwarSumSpec 73 160 158 10) (unbiasTwosInner 36 innerZTwos) = true ∧
      swarSumAbs (mkSwarSumSpec 73 160 158 10) (unbiasTwosInner 36 innerZTwos) = innerZWOne := by
    have hf0 := runInnerTayPure_flag 8 1 sfNat 0 _ 0 0 _ hrun_ok
    rw [sumAbsTwosInner_sound 36 innerZTwos] at hf0
    simp only [Bool.and_eq_true, beq_iff_eq] at hf0
    exact ⟨hf0.1.2, hf0.2⟩
  -- Prove `runInnerSqPure` invariant on the unit circle:
  have hsq_inv : ∀ (r eC errC : ℕ) (gS : Bool) (θ : ℝ),
      (runInnerSqPure r eC errC gS).1 = true →
      ‖evalLaurentInnerC 160 (unbiasTwosInner 160 eC) y -
        Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ (errC : ℝ) / (2 : ℝ) ^ 64 →
      let sq := runInnerSqPure r eC errC gS
      ‖evalLaurentInnerC 160 (unbiasTwosInner 160 sq.2.1) y -
        Complex.exp ((((2 : ℝ) ^ r * θ : ℝ) : ℂ) * Complex.I)‖ ≤
        (sq.2.2 : ℝ) / (2 : ℝ) ^ 64 := by
    intro r
    induction r with
    | zero =>
        intro eC errC gS θ _ heC
        simpa [runInnerSqPure] using heC
    | succ r ih =>
        intro eC errC gS θ hsq_ok heC
        simp only [runInnerSqPure] at hsq_ok ⊢
        set eSum := sumAbsTwos160CPS 160 eC (fun g w => (g, w))
        set gE := eSum.1; set w1Ec := eSum.2
        set sqRes := convInnerSeedCPS eC 160 eC 160 160 1 (fun g o _ e => (g, o, e))
        set gSq := sqRes.1; set eNext := sqRes.2.1; set eSq := sqRes.2.2
        set errNext := (errC * (sfNat + w1Ec) + sfNat - 1) / sfNat + eSq
        have hflags := runInnerSqPure_flag r eNext errNext _ hsq_ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hflags
        rcases hflags with ⟨⟨⟨_, hgE⟩, hgSq⟩, hw1_lt⟩
        have hgE_guard : swarGuardOk (mkSwarSumSpec 321 160 158 10) (unbiasTwosInner 160 eC) = true ∧
            swarSumAbs (mkSwarSumSpec 321 160 158 10) (unbiasTwosInner 160 eC) = w1Ec := by
          have hs : sumAbsTwos160CPS 160 eC (fun g w => (g, w)) = (true, w1Ec) := by
            have : eSum = (gE, w1Ec) := rfl; rw [hgE] at this; exact this
          rw [sumAbsTwosInner_sound 160 eC] at hs
          exact Prod.mk.injEq _ _ _ _ |>.mp hs
        have he_norm : ‖evalLaurentInnerC 160 (unbiasTwosInner 160 eC) y‖ ≤ (w1Ec : ℝ) / (2 : ℝ) ^ 64 := by
          simpa [hgE_guard.2] using sumAbsTwosInner_norm_le (m := 160) (polyTwos := eC)
            (by decide) (by decide) hgE_guard.1 y
        have hconv := convInnerSeed_eval_bound eC 160 eC 160 160 1
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (cauchyBound_of_lOne eC 160 eC 160 (by decide) (by decide) hgE_guard.1 hgE_guard.1
            (by rw [hgE_guard.2]; rw [Nat.shiftLeft_eq, one_mul] at hw1_lt; nlinarith))
          hgSq y
        have heNext_err :
            ‖evalLaurentInnerC 160 (unbiasTwosInner 160 eNext) y -
              Complex.exp ((((2 : ℝ) * θ : ℝ) : ℂ) * Complex.I)‖ ≤
              (errNext : ℝ) / (2 : ℝ) ^ 64 := by
          set F : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
          set E : ℂ := evalLaurentInnerC 160 (unbiasTwosInner 160 eC) y
          have hF_sq : F * F = Complex.exp ((((2 : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
            dsimp only [F]; rw [← Complex.exp_add]; congr 1; push_cast; ring
          have hF_norm : ‖F‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
          have hid : evalLaurentInnerC 160 (unbiasTwosInner 160 eNext) y - F * F =
              (evalLaurentInnerC 160 (unbiasTwosInner 160 eNext) y - (E * E) / (1 : ℂ)) +
              (E - F) * (E + F) := by ring
          rw [← hF_sq, hid]
          refine (norm_add_le _ _).trans ?_
          have hprod : ‖(E - F) * (E + F)‖ ≤
              (((errC * (sfNat + w1Ec) + sfNat - 1) / sfNat : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
            rw [norm_mul]
            have hsum_ef : ‖E + F‖ ≤ ((sfNat + w1Ec : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
              refine (norm_add_le E F).trans ?_
              rw [hF_norm]
              push_cast [hsf_eq]
              rw [add_div, div_self (by positivity)]
              linarith [he_norm]
            calc ‖E - F‖ * ‖E + F‖
                ≤ ((errC : ℝ) / (2 : ℝ) ^ 64) * (((sfNat + w1Ec : ℕ) : ℝ) / (2 : ℝ) ^ 64) :=
                  mul_le_mul heC hsum_ef (norm_nonneg _) (by positivity)
              _ = ((errC * (sfNat + w1Ec) : ℕ) : ℝ) / (2 : ℝ) ^ 64 / (2 : ℝ) ^ 64 := by
                  push_cast; ring
              _ ≤ (((errC * (sfNat + w1Ec) + sfNat - 1) / sfNat : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
                  gcongr
                  rw [div_le_iff₀ (by positivity)]
                  have hle : errC * (sfNat + w1Ec) ≤
                      ((errC * (sfNat + w1Ec) + sfNat - 1) / sfNat) * sfNat := by
                    have := Nat.div_add_mod (errC * (sfNat + w1Ec) + sfNat - 1) sfNat
                    have := Nat.mod_lt (errC * (sfNat + w1Ec) + sfNat - 1) (by positivity : 0 < sfNat)
                    omega_safe
                  have : ((errC * (sfNat + w1Ec) : ℕ) : ℝ) ≤
                      (((errC * (sfNat + w1Ec) + sfNat - 1) / sfNat : ℕ) : ℝ) * (sfNat : ℝ) := by
                    exact_mod_cast hle
                  linarith [hsf_eq]
          refine (add_le_add hconv hprod).trans ?_
          dsimp only [errNext]; push_cast; rw [add_div, add_comm]
        have hstep := ih eNext errNext _ (2 * θ) hsq_ok heNext_err
        have hpow_θ : (2 : ℝ) ^ r * (2 * θ) = (2 : ℝ) ^ (r + 1) * θ := by rw [pow_succ]; ring
        simpa [hpow_θ] using hstep
  -- Prove `runInnerTayPure` invariant across the 8 Taylor steps:
  have htay_inv : ∀ (rem m term mTerm acc errT sumErrT : ℕ) (gAcc : Bool),
      rem + m = 9 → 1 ≤ m → mTerm ≤ 160 →
      (runInnerTayPure rem m term mTerm acc errT sumErrT gAcc).1 = true →
      ‖evalLaurentInnerC mTerm (unbiasTwosInner mTerm term) y -
        z0 ^ (m - 1) / ((m - 1).factorial : ℂ)‖ ≤ (errT : ℝ) / (2 : ℝ) ^ 64 →
      ‖evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y -
        ∑ j ∈ Finset.range m, z0 ^ j / (j.factorial : ℂ)‖ ≤ (sumErrT : ℝ) / (2 : ℝ) ^ 64 →
      let res := runInnerTayPure rem m term mTerm acc errT sumErrT gAcc
      ‖evalLaurentInnerC 160 (unbiasTwosInner 160 res.2.1) y -
        Complex.exp ((((innerPeriodicWave y / 4 : ℝ)) : ℂ) * Complex.I)‖ ≤
        (res.2.2 : ℝ) / (2 : ℝ) ^ 64 := by
    intro rem
    induction rem with
    | zero =>
        intro m term mTerm acc errTe sumErrT gAcc hsum _ _ hok _ hacc
        have hm9 : m = 9 := by omega_safe
        subst hm9
        simp only [runInnerTayPure] at hok ⊢
        have hf := runInnerSqPure_flag 6 acc (errTe + 1000) _ hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
        have hsum_le : sumErrT + 185 ≤ errTe + 1000 := hf.2
        have hz0_norm : ‖z0‖ ≤ 1 / 20 := by
          dsimp only [z0]
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 256)]
          have hb := abs_innerPeriodicWave_le y
          linarith
        have htay_rem := norm_cexp_sub_taylor_nine_le hz0_norm
        have h185 : (1 : ℝ) / 10 ^ 17 ≤ (185 : ℝ) / (2 : ℝ) ^ 64 := by norm_num
        have hz0_exp : Complex.exp z0 =
            Complex.exp (((innerPeriodicWave y / 256 : ℝ) : ℂ) * Complex.I) := by
          dsimp only [z0]; rw [mul_comm]
        have hacc_cexp :
            ‖evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y -
              Complex.exp (((innerPeriodicWave y / 256 : ℝ) : ℂ) * Complex.I)‖ ≤
              ((errTe + 1000 : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
          rw [← hz0_exp]
          have hid : evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y - Complex.exp z0 =
              (evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y -
                ∑ j ∈ Finset.range 9, z0 ^ j / (j.factorial : ℂ)) -
              (Complex.exp z0 - ∑ j ∈ Finset.range 9, z0 ^ j / (j.factorial : ℂ)) := by ring
          rw [hid]
          refine (norm_sub_le _ _).trans ?_
          have hle_nat : ((sumErrT + 185 : ℕ) : ℝ) ≤ ((errTe + 1000 : ℕ) : ℝ) := by
            exact_mod_cast hsum_le
          push_cast at hle_nat ⊢
          linarith [hacc, htay_rem, h185]
        have hsq6 := hsq_inv 6 acc (errTe + 1000) _ (innerPeriodicWave y / 256) hok hacc_cexp
        have h64 : (2 : ℝ) ^ 6 * (innerPeriodicWave y / 256) = innerPeriodicWave y / 4 := by ring
        simpa [h64] using hsq6
    | succ rem ih =>
        intro m term mTerm acc errT sumErrT gAcc hsum hm1 hmTerm hok hterm hacc
        simp only [runInnerTayPure] at hok ⊢
        set tSum := sumAbsTwos160CPS mTerm term (fun g w => (g, w))
        set gTW := tSum.1; set termW1 := tSum.2
        set cRes := convInnerSeedCPS term mTerm innerZTwos 36 160 m (fun g o mO e => (g, o, mO, e))
        set gC := cRes.1; set nt := cRes.2.1; set mNt := cRes.2.2.1; set eS := cRes.2.2.2
        set errT' := (errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) /
          (m * sfNat) + eS
        set aSum := sumAbsTwos160CPS 160 acc (fun g w => (g, w))
        set gA := aSum.1; set w1A := aSum.2
        set nSum := sumAbsTwos160CPS mNt nt (fun g w => (g, w))
        set gN := nSum.1; set w1N := nSum.2
        set addRes := addCenteredTwos160CPS 160 mNt acc nt (fun g r => (g, r))
        set gAdd := addRes.1; set acc' := addRes.2
        have hflags := runInnerTayPure_flag rem (m + 1) nt mNt acc' errT' (sumErrT + errT') _ hok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hflags
        rcases hflags with ⟨_, ⟨⟨⟨⟨⟨⟨⟨hgTW, hw1_mul⟩, hgC⟩, hgA⟩, hw1A_lt⟩, hgN⟩, hw1N_lt⟩, hgAdd⟩
        have hmNt_le : mNt ≤ 160 := by
          dsimp only [mNt, cRes, convInnerSeedCPS]; split_ifs <;> omega_safe
        have hgTW_pair : swarGuardOk (mkSwarSumSpec (2 * mTerm + 1) 160 158 10)
            (unbiasTwosInner mTerm term) = true ∧
            swarSumAbs (mkSwarSumSpec (2 * mTerm + 1) 160 158 10)
              (unbiasTwosInner mTerm term) = termW1 := by
          have hs : sumAbsTwos160CPS mTerm term (fun g w => (g, w)) = (true, termW1) := by
            have : tSum = (gTW, termW1) := rfl; rw [hgTW] at this; exact this
          rw [sumAbsTwosInner_sound mTerm term] at hs
          exact Prod.mk.injEq _ _ _ _ |>.mp hs
        have hterm_norm : ‖evalLaurentInnerC mTerm (unbiasTwosInner mTerm term) y‖ ≤
            (termW1 : ℝ) / (2 : ℝ) ^ 64 := by
          simpa [hgTW_pair.2] using sumAbsTwosInner_norm_le (m := mTerm) (polyTwos := term)
            (by omega_safe) (by omega_safe) hgTW_pair.1 y
        have hconv := convInnerSeed_eval_bound term mTerm innerZTwos 36 160 m
          (by omega_safe) (by decide) (by omega_safe) (by dsimp only [mNt] at hmNt_le; split_ifs <;> omega_safe)
          (by split_ifs <;> omega_safe)
          (cauchyBound_of_lOne term mTerm innerZTwos 36 (by omega_safe) (by decide) hgTW_pair.1 hgZ_pair.1
            (by rw [hgTW_pair.2, hgZ_pair.2]; exact hw1_mul))
          hgC y
        have hnt_err :
            ‖evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y -
              z0 ^ m / (m.factorial : ℂ)‖ ≤ (errT' : ℝ) / (2 : ℝ) ^ 64 := by
          set T : ℂ := z0 ^ (m - 1) / ((m - 1).factorial : ℂ)
          set Eterm : ℂ := evalLaurentInnerC mTerm (unbiasTwosInner mTerm term) y
          have hpow_m : z0 ^ m / (m.factorial : ℂ) = (T * z0) / (m : ℂ) := by
            have hm_eq : m = (m - 1) + 1 := by omega_safe
            conv_lhs => rw [hm_eq, pow_succ, Nat.factorial_succ]
            have hne1 : (((m - 1).factorial : ℂ)) ≠ 0 :=
              Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            have hne2 : ((m : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega_safe)
            have hm_cast : ((((m - 1) + 1 : ℕ) : ℂ)) = (m : ℂ) := by congr 1; omega_safe
            dsimp only [T]; push_cast; rw [hm_cast]; field_simp [hne1, hne2]
          rw [hpow_m]
          have hid : evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y - (T * z0) / (m : ℂ) =
              (evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y - (Eterm * Z0) / (m : ℂ)) +
              ((Eterm - T) * Z0 + Eterm * (Z0 - z0) - (Eterm - T) * (Z0 - z0)) / (m : ℂ) := by
            have hne2 : ((m : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega_safe)
            field_simp [hne2]; ring
          rw [hid]
          refine (norm_add_le _ _).trans ?_
          have hrem_bd :
              ‖((Eterm - T) * Z0 + Eterm * (Z0 - z0) - (Eterm - T) * (Z0 - z0)) / (m : ℂ)‖ ≤
              (((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) /
                (m * sfNat) : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
            rw [norm_div, Complex.norm_natCast]
            have htri3 : ‖(Eterm - T) * Z0 + Eterm * (Z0 - z0) - (Eterm - T) * (Z0 - z0)‖ ≤
                ‖Eterm - T‖ * ‖Z0‖ + ‖Eterm‖ * ‖Z0 - z0‖ + ‖Eterm - T‖ * ‖Z0 - z0‖ := by
              have h1 := norm_sub_le ((Eterm - T) * Z0 + Eterm * (Z0 - z0)) ((Eterm - T) * (Z0 - z0))
              have h2 := norm_add_le ((Eterm - T) * Z0) (Eterm * (Z0 - z0))
              simp only [norm_mul] at h1 h2
              linarith
            have hnum3 : ‖Eterm - T‖ * ‖Z0‖ + ‖Eterm‖ * ‖Z0 - z0‖ + ‖Eterm - T‖ * ‖Z0 - z0‖ ≤
                ((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT : ℕ) : ℝ) /
                  ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := by
              have p1 : ‖Eterm - T‖ * ‖Z0‖ ≤ ((errT : ℝ) / (2 : ℝ) ^ 64) * ((innerZWOne : ℝ) / (2 : ℝ) ^ 64) :=
                mul_le_mul hterm hz_norm (norm_nonneg _) (by positivity)
              have p2 : ‖Eterm‖ * ‖Z0 - z0‖ ≤ ((termW1 : ℝ) / (2 : ℝ) ^ 64) * ((innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64) :=
                mul_le_mul hterm_norm hz_err (norm_nonneg _) (by positivity)
              have p3 : ‖Eterm - T‖ * ‖Z0 - z0‖ ≤ ((errT : ℝ) / (2 : ℝ) ^ 64) * ((innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64) :=
                mul_le_mul hterm hz_err (norm_nonneg _) (by positivity)
              push_cast
              calc ‖Eterm - T‖ * ‖Z0‖ + ‖Eterm‖ * ‖Z0 - z0‖ + ‖Eterm - T‖ * ‖Z0 - z0‖
                  ≤ ((errT : ℝ) / (2 : ℝ) ^ 64) * ((innerZWOne : ℝ) / (2 : ℝ) ^ 64) +
                    ((termW1 : ℝ) / (2 : ℝ) ^ 64) * ((innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64) +
                    ((errT : ℝ) / (2 : ℝ) ^ 64) * ((innerZSpec.2 : ℝ) / (2 : ℝ) ^ 64) := by linarith
                _ = _ := by ring
            have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega_safe : 0 < m)
            calc ‖(Eterm - T) * Z0 + Eterm * (Z0 - z0) - (Eterm - T) * (Z0 - z0)‖ / (m : ℝ)
                ≤ (((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT : ℕ) : ℝ) /
                    ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64)) / (m : ℝ) :=
                  div_le_div_of_nonneg_right (htri3.trans hnum3) hm_pos.le
              _ = (((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT : ℕ) : ℝ) /
                    ((m * sfNat : ℕ) : ℝ)) / (2 : ℝ) ^ 64 := by
                  push_cast [hsf_eq]; ring
              _ ≤ (((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) /
                    (m * sfNat) : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
                  gcongr
                  have hmsf_pos : 0 < m * sfNat := Nat.mul_pos (by omega_safe) (by positivity)
                  rw [div_le_iff₀ (by exact_mod_cast hmsf_pos)]
                  have hle : errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT ≤
                      ((errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) /
                        (m * sfNat)) * (m * sfNat) := by
                    have := Nat.div_add_mod
                      (errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) (m * sfNat)
                    have := Nat.mod_lt
                      (errT * innerZWOne + innerZSpec.2 * termW1 + innerZSpec.2 * errT + m * sfNat - 1) hmsf_pos
                    omega_safe
                  exact_mod_cast hle
          have hconv' :
              ‖evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y - (Eterm * Z0) / (m : ℂ)‖ ≤
              (eS : ℝ) / (2 : ℝ) ^ 64 := by
            simpa [nt, mNt, eS, cRes] using hconv
          refine (add_le_add hconv' hrem_bd).trans ?_
          dsimp only [errT']; push_cast; rw [add_div, add_comm]
        -- Centered addition `acc' = acc + nt`:
        have hgA_pair : swarGuardOk (mkSwarSumSpec 321 160 158 10) (unbiasTwosInner 160 acc) = true ∧
            swarSumAbs (mkSwarSumSpec 321 160 158 10) (unbiasTwosInner 160 acc) = w1A := by
          have hs : sumAbsTwos160CPS 160 acc (fun g w => (g, w)) = (true, w1A) := by
            have : aSum = (gA, w1A) := rfl; rw [hgA] at this; exact this
          rw [sumAbsTwosInner_sound 160 acc] at hs
          exact Prod.mk.injEq _ _ _ _ |>.mp hs
        have hgN_pair : swarGuardOk (mkSwarSumSpec (2 * mNt + 1) 160 158 10) (unbiasTwosInner mNt nt) = true ∧
            swarSumAbs (mkSwarSumSpec (2 * mNt + 1) 160 158 10) (unbiasTwosInner mNt nt) = w1N := by
          have hs : sumAbsTwos160CPS mNt nt (fun g w => (g, w)) = (true, w1N) := by
            have : nSum = (gN, w1N) := rfl; rw [hgN] at this; exact this
          rw [sumAbsTwosInner_sound mNt nt] at hs
          exact Prod.mk.injEq _ _ _ _ |>.mp hs
        obtain ⟨hacc_limbs, hacc_abs⟩ := swarSumAbs_sound 321 160 158 10 (unbiasTwosInner 160 acc)
          (by decide) (by decide) (by decide) (by decide) (by decide) hgA_pair.1
        obtain ⟨_, hnt_abs⟩ := swarSumAbs_sound (2 * mNt + 1) 160 158 10 (unbiasTwosInner mNt nt)
          (by decide) (by omega_safe) (by omega_safe) (by decide) (by decide) hgN_pair.1
        have hadd_eval := addCenteredTwosInner_eval 160 mNt acc nt hmNt_le (by decide) (by omega_safe)
          addRes rfl
          (fun i hi => by
            have h1 : (biasedLimbInner (unbiasTwosInner 160 acc) (160 - mNt + i)).natAbs ≤ w1A := by
              rw [← hgA_pair.2, hacc_abs]
              have hmem : 160 - mNt + i ∈ Finset.range 321 := Finset.mem_range.mpr (by omega_safe)
              have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
              dsimp only [biasedLimbInner]; omega_safe
            have h2 : (biasedLimbInner (unbiasTwosInner mNt nt) i).natAbs ≤ w1N := by
              rw [← hgN_pair.2, hnt_abs]
              have hmem : i ∈ Finset.range (2 * mNt + 1) := Finset.mem_range.mpr hi
              have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
              dsimp only [biasedLimbInner]; omega_safe
            have htri_z := abs_add_le
              (biasedLimbInner (unbiasTwosInner 160 acc) (160 - mNt + i))
              (biasedLimbInner (unbiasTwosInner mNt nt) i)
            rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at htri_z
            have : (w1A : ℤ) + (w1N : ℤ) < ((2 ^ 158 : ℕ) : ℤ) := by
              have : w1A + w1N < 2 ^ 158 := by omega_safe
              exact_mod_cast this
            omega_safe)
          hacc_limbs y
        have hacc'_err :
            ‖evalLaurentInnerC 160 (unbiasTwosInner 160 acc') y -
              ∑ j ∈ Finset.range (m + 1), z0 ^ j / (j.factorial : ℂ)‖ ≤
              ((sumErrT + errT' : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
          rw [show acc' = addRes.2 from rfl, hadd_eval, Finset.sum_range_succ]
          have hid : (evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y +
              evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y) -
              ((∑ j ∈ Finset.range m, z0 ^ j / (j.factorial : ℂ)) + z0 ^ m / (m.factorial : ℂ)) =
              (evalLaurentInnerC 160 (unbiasTwosInner 160 acc) y -
                ∑ j ∈ Finset.range m, z0 ^ j / (j.factorial : ℂ)) +
              (evalLaurentInnerC mNt (unbiasTwosInner mNt nt) y - z0 ^ m / (m.factorial : ℂ)) := by ring
          rw [hid]
          refine (norm_add_le _ _).trans ((add_le_add hacc hnt_err).trans ?_)
          push_cast; rw [add_div]
        exact ih (m + 1) nt mNt acc' errT' (sumErrT + errT') _
          (by omega_safe) (by omega_safe) hmNt_le hok
          (by simpa [Nat.add_sub_cancel] using hnt_err) hacc'_err
  -- Now discharge base cases `term = sfNat (mTerm = 0)` and `accZero = addCentered 160 0 0 sfNat`:
  have hterm0 : evalLaurentInnerC 0 (unbiasTwosInner 0 sfNat) y = 1 := by
    unfold evalLaurentInnerC
    simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero,
      sub_self, Int.cast_zero, zero_div, zero_mul, Complex.exp_zero, mul_one]
    have hlimb : biasedLimbInner (unbiasTwosInner 0 sfNat) 0 = 2 ^ 64 := by decide
    rw [hlimb]; push_cast; rw [div_self (by positivity)]; norm_num
  have hacc0 : evalLaurentInnerC 160
      (unbiasTwosInner 160 (addCenteredTwos160CPS 160 0 0 sfNat (fun g r => (g, r))).2) y = 1 := by
    have h0_eval : evalLaurentInnerC 160 (unbiasTwosInner 160 0) y = 0 := by
      unfold evalLaurentInnerC
      refine Finset.sum_eq_zero fun idx hidx => ?_
      rw [Finset.mem_range] at hidx
      have hlimb : biasedLimbInner (unbiasTwosInner 160 0) idx = 0 := by
        dsimp only [unbiasTwosInner, biasedLimbInner]
        simp only [zero_add, repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
        have hbias_eq := repLimbMask_eq_sum 321 160 (2 ^ 158) (by decide) (by decide)
        have hbias_lt : repLimbMask 321 160 (2 ^ 158) < 2 ^ (321 * 160) := by
          rw [hbias_eq]; exact sum_lt_pow_mul 160 321 (fun _ => 2 ^ 158) (fun _ _ => by decide)
        rw [Nat.mod_eq_of_lt hbias_lt, hbias_eq,
          natLimb_sum_pow_eq 160 321 (by decide) (fun _ => 2 ^ 158) (fun _ _ => by decide) idx hidx]
        ring
      rw [hlimb]; simp
    have h0_limbs : ∀ idx < 321, natLimb 160 (unbiasTwosInner 160 0) idx < 2 ^ 159 := by
      intro idx hidx
      dsimp only [unbiasTwosInner]
      simp only [zero_add, repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
      have hbias_eq := repLimbMask_eq_sum 321 160 (2 ^ 158) (by decide) (by decide)
      have hbias_lt : repLimbMask 321 160 (2 ^ 158) < 2 ^ (321 * 160) := by
        rw [hbias_eq]; exact sum_lt_pow_mul 160 321 (fun _ => 2 ^ 158) (fun _ _ => by decide)
      rw [Nat.mod_eq_of_lt hbias_lt, hbias_eq,
        natLimb_sum_pow_eq 160 321 (by decide) (fun _ => 2 ^ 158) (fun _ _ => by decide) idx hidx]
      decide
    rw [addCenteredTwosInner_eval 160 0 0 sfNat (by decide) (by decide) (by decide) _ rfl
      (fun i hi => by
        rcases Nat.lt_one_iff.mp hi with rfl
        have h1 : biasedLimbInner (unbiasTwosInner 160 0) 160 = 0 := by decide
        have h2 : biasedLimbInner (unbiasTwosInner 0 sfNat) 0 = 2 ^ 64 := by decide
        rw [Nat.sub_zero, Nat.add_zero, h1, h2]; norm_num)
      h0_limbs y, h0_eval, hterm0, zero_add]
  exact htay_inv 8 1 sfNat 0
    (addCenteredTwos160CPS 160 0 0 sfNat (fun _ r => r)) 0 0 _
    rfl le_rfl (Nat.zero_le _) hrun_ok
    (by simp [hterm0])
    (by simp [hacc0, addCenteredTwos160CPS])

/-! ## 5. Fast Windowed Super-Channel Stage Engine Soundness -/

private lemma natLimb_testBit_gen (w u i r : ℕ) (hr : r < w) :
    (natLimb w u i).testBit r = u.testBit (i * w + r) := by
  unfold natLimb
  rw [Nat.testBit_mod_two_pow]
  simp only [hr, decide_true, Bool.true_and, Nat.testBit_shiftRight, add_comm]

private lemma testBit_sub_pow_two_self (d x : ℕ) (hx : 2 ^ d ≤ x) :
    (x - 2 ^ d).testBit d = !(x.testBit d) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hxd : x / 2 ^ d = (x - 2 ^ d) / 2 ^ d + 1 := by
    have h1 := Nat.div_add_mod x (2 ^ d)
    have h2 := Nat.div_add_mod (x - 2 ^ d) (2 ^ d)
    omega_safe
  rw [hxd]
  cases hmod : ((x - 2 ^ d) / 2 ^ d) % 2 with
  | zero => simp [Nat.add_mod, hmod]
  | succ k =>
      have hk : k = 0 := by omega_safe
      subst hk; simp [Nat.add_mod, hmod]

private lemma testBit_repLimbMask_rev (E w d b : ℕ) (hw : 0 < w) (hE : E ≤ 12) (hd : d ≤ E)
    (hb : b < 2 ^ (E + 1) * w) :
    (repLimbMaskStrict (1 <<< (E - d)) (2 * ((1 <<< d) * w))
      ((1 <<< ((1 <<< d) * w)) - 1)).testBit b =
      !(b / w).testBit d := by
  set numBlocks := 1 <<< (E - d)
  set halfLimbs := 1 <<< d
  set hbBits := halfLimbs * w
  set blockW := 2 * hbBits
  set mHalf := (1 <<< hbBits) - 1
  have hhalf_pos : 0 < halfLimbs := by
    dsimp only [halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hhb_pos : 0 < hbBits := Nat.mul_pos hhalf_pos hw
  have hbw_pos : 0 < blockW := by dsimp only [blockW]; omega_safe
  have hcnt : numBlocks < 65536 := by
    dsimp only [numBlocks]; rw [Nat.shiftLeft_eq, one_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega_safe)) (by decide)
  have hm_lt : mHalf < 2 ^ blockW := by
    dsimp only [mHalf, blockW]; rw [Nat.shiftLeft_eq, one_mul]
    have h1 : 1 ≤ 2 ^ hbBits := Nat.one_le_pow _ _ (by decide)
    have h2 : 2 ^ hbBits < 2 ^ (2 * hbBits) := Nat.pow_lt_pow_right (by decide) (by omega_safe)
    omega_safe
  rw [repLimbMaskStrict_eq, repLimbMask_eq_sum numBlocks blockW mHalf hcnt hm_lt,
    sum_mul_pow_testBit blockW hbw_pos numBlocks _ (fun _ _ => hm_lt)]
  have hmul : numBlocks * blockW = 2 ^ (E + 1) * w := by
    dsimp only [numBlocks, blockW, hbBits, halfLimbs]
    rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
    calc 2 ^ (E - d) * (2 * (2 ^ d * w))
        = (2 ^ (E - d) * 2 ^ d * 2) * w := by ring
      _ = 2 ^ (E - d + d + 1) * w := by rw [← pow_add, ← pow_succ]; ring
      _ = 2 ^ (E + 1) * w := by congr 2; omega_safe
  have hdiv_lt : b / blockW < numBlocks := by
    rw [Nat.div_lt_iff_lt_mul hbw_pos]; linarith
  simp only [hdiv_lt, decide_true, Bool.true_and]
  have hm_tb : mHalf.testBit (b % blockW) = decide (b % blockW < hbBits) := by
    dsimp only [mHalf]; rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  rw [hm_tb]
  have hw_rem : b % w < w := Nat.mod_lt b hw
  have hbw_eq : blockW = (2 * halfLimbs) * w := by dsimp only [blockW, hbBits]; ring
  have hdiv_mod : b % blockW = ((b / w) % (2 * halfLimbs)) * w + b % w := by
    have hhalf_pos' : 0 < 2 * halfLimbs := by
      dsimp only [halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]; positivity
    have hbw : b = (b / w) * w + b % w := (Nat.div_add_mod b w).symm
    have hdm := (Nat.div_add_mod (b / w) (2 * halfLimbs)).symm
    have hlt_mod : ((b / w) % (2 * halfLimbs)) * w + b % w < (2 * halfLimbs) * w := by
      have := Nat.mod_lt (b / w) hhalf_pos'; nlinarith
    conv_lhs => rw [hbw, hbw_eq, hdm]
    rw [show ((2 * halfLimbs) * ((b / w) / (2 * halfLimbs)) + (b / w) % (2 * halfLimbs)) * w + b % w =
        (((b / w) % (2 * halfLimbs)) * w + b % w) + ((b / w) / (2 * halfLimbs)) * ((2 * halfLimbs) * w) by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_mod]
  have hlt_iff : b % blockW < hbBits ↔ (b / w) % (2 * halfLimbs) < halfLimbs := by
    rw [hdiv_mod]; dsimp only [hbBits]
    constructor <;> intro h
    · by_contra hge
      have hle : halfLimbs ≤ (b / w) % (2 * halfLimbs) := Nat.le_of_not_lt hge
      nlinarith [Nat.mul_le_mul_right w hle]
    · have hle : (b / w) % (2 * halfLimbs) + 1 ≤ halfLimbs := h
      nlinarith [Nat.mul_le_mul_right w hle]
  have htb_d : (b / w).testBit d = decide (halfLimbs ≤ (b / w) % (2 * halfLimbs)) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ d = halfLimbs from by
      dsimp only [halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]]
    have hmod2 : (b / w) % (2 * halfLimbs) =
        ((b / w) / halfLimbs % 2) * halfLimbs + (b / w) % halfLimbs := by
      calc (b / w) % (2 * halfLimbs)
          = ((((b / w) / halfLimbs / 2 * 2 + (b / w) / halfLimbs % 2) * halfLimbs +
              (b / w) % halfLimbs)) % (2 * halfLimbs) := by
                rw [Nat.div_add_mod ((b / w) / halfLimbs) 2, Nat.div_add_mod (b / w) halfLimbs]
        _ = (((b / w) / halfLimbs % 2) * halfLimbs + (b / w) % halfLimbs +
              ((b / w) / halfLimbs / 2) * (2 * halfLimbs)) % (2 * halfLimbs) := by ring_nf
        _ = ((b / w) / halfLimbs % 2) * halfLimbs + (b / w) % halfLimbs := by
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
              have hm1 : (b / w) / halfLimbs % 2 < 2 := Nat.mod_lt _ (by decide)
              have hm2 : (b / w) % halfLimbs < halfLimbs := Nat.mod_lt _ hhalf_pos
              nlinarith
    have hm1 : (b / w) / halfLimbs % 2 = 0 ∨ (b / w) / halfLimbs % 2 = 1 := by omega_safe
    have hm2 : (b / w) % halfLimbs < halfLimbs := Nat.mod_lt _ hhalf_pos
    rcases hm1 with h0 | h1 <;> simp [hmod2, h0, h1] <;> omega_safe
  by_cases hlt : b % blockW < hbBits
  · have hlt' : (b / w) % (2 * halfLimbs) < halfLimbs := hlt_iff.mp hlt
    have htb : (b / w).testBit d = false := by rw [htb_d]; simp; omega_safe
    simp [hlt, htb]
  · have hge' : halfLimbs ≤ (b / w) % (2 * halfLimbs) := by
      have := hlt_iff.mt hlt; omega_safe
    have htb : (b / w).testBit d = true := by rw [htb_d]; simp [hge']
    simp [hlt, htb]

private lemma revButterflyOne_sound (E w d u : ℕ) (hw : 0 < w) (hE : E ≤ 12) (hd : d ≤ E)
    (hu : u < 2 ^ (2 ^ (E + 1) * w)) :
    let hb := (1 <<< d) * w
    let comb := repLimbMaskStrict (1 <<< (E - d)) (2 * hb) ((1 <<< hb) - 1)
    let out := ((u &&& comb) <<< hb) + ((u >>> hb) &&& comb)
    out < 2 ^ (2 ^ (E + 1) * w) ∧
      ∀ b < 2 ^ (E + 1) * w,
        out.testBit b = u.testBit (((b / w) ^^^ (1 <<< d)) * w + b % w) := by
  intro hb comb out
  set N := 2 ^ (E + 1)
  have hpow : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
  have hhb_pos : 0 < hb := by dsimp only [hb]; rw [hpow]; positivity
  have hcomb_lt : comb < 2 ^ (N * w) := by
    dsimp only [comb]
    have hcnt : 1 <<< (E - d) < 65536 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega_safe)) (by decide)
    have hval_lt : (1 <<< hb) - 1 < 2 ^ (2 * hb) := by
      rw [Nat.shiftLeft_eq, one_mul]
      have h1 : 1 ≤ 2 ^ hb := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ hb < 2 ^ (2 * hb) := Nat.pow_lt_pow_right (by decide) (by omega_safe)
      omega_safe
    rw [repLimbMaskStrict_eq, repLimbMask_eq_sum _ _ _ hcnt hval_lt]
    have hsum_lt := sum_lt_pow_mul (2 * hb) (1 <<< (E - d)) (fun _ => (1 <<< hb) - 1)
      (fun _ _ => hval_lt)
    have hmul : (1 <<< (E - d)) * (2 * hb) = N * w := by
      dsimp only [hb, N]; rw [Nat.shiftLeft_eq, hpow, one_mul]
      calc 2 ^ (E - d) * (2 * (2 ^ d * w))
          = 2 ^ (E - d + d + 1) * w := by rw [← pow_add, ← pow_succ]; ring
        _ = 2 ^ (E + 1) * w := by congr 2; omega_safe
    simpa [hmul] using hsum_lt
  have hhigh_tb : ∀ q : ℕ, N - 2 ^ d ≤ q → q < N → q.testBit d = true := by
    intro q hq_ge hq_lt
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h2 : (2 ^ (E + 1 - d) - 1) * 2 ^ d ≤ q := by
      rw [Nat.sub_mul, one_mul, ← pow_add, show E + 1 - d + d = E + 1 by omega_safe]
      exact hq_ge
    have h3 : q < 2 ^ (E + 1 - d) * 2 ^ d := by
      rw [← pow_add, show E + 1 - d + d = E + 1 by omega_safe]
      exact hq_lt
    have hq_div_ge := Nat.div_le_div_right h2 (c := 2 ^ d)
    rw [Nat.mul_div_cancel _ (by positivity)] at hq_div_ge
    have hq_div_lt : q / 2 ^ d < 2 ^ (E + 1 - d) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h3
    have hq_div : q / 2 ^ d = 2 ^ (E + 1 - d) - 1 := by omega_safe
    rw [hq_div]
    have heven : 2 ∣ 2 ^ (E + 1 - d) := by
      rw [show E + 1 - d = (E - d) + 1 by omega_safe, pow_succ]; exact dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := heven
    have hm_pos : 1 ≤ m := by
      have : 1 ≤ 2 ^ (E + 1 - d) := Nat.one_le_pow _ _ (by decide); omega_safe
    rw [show 2 ^ (E + 1 - d) - 1 = 2 * (m - 1) + 1 by omega_safe, Nat.mul_add_mod]
    rfl
  have hdisj : ((u &&& comb) <<< hb) &&& ((u >>> hb) &&& comb) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hlt : b < N * w
    · by_cases hge : hb ≤ b
      · have h1 := testBit_repLimbMask_rev E w d b hw hE hd hlt
        have h2 := testBit_repLimbMask_rev E w d (b - hb) hw hE hd (by omega_safe)
        have hdiv : (b - hb) / w = b / w - 2 ^ d := by
          dsimp only [hb]; rw [hpow, mul_comm (2 ^ d) w, Nat.sub_mul_div]
        have hle : 2 ^ d ≤ b / w := by
          rw [Nat.le_div_iff_mul_le hw]; simpa [hb, hpow] using hge
        rw [h1, h2, hdiv, testBit_sub_pow_two_self d (b / w) hle]
        cases (b / w).testBit d <;> simp
      · simp [hge]
    · have hcomb_b : comb.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hcomb_lt (Nat.pow_le_pow_right (by decide) (by omega_safe)))
      simp [hcomb_b]
  have hout_eq : out = (((u &&& comb) <<< hb) ||| ((u >>> hb) &&& comb)) :=
    nat_add_eq_or_of_and_eq_zero hdisj
  have hbit_ge : ∀ b, N * w ≤ b → out.testBit b = false := by
    intro b hb_ge
    rw [hout_eq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and]
    have hcomb_b : comb.testBit b = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hcomb_lt (Nat.pow_le_pow_right (by decide) hb_ge))
    by_cases hge : hb ≤ b
    · by_cases hsub_lt : b - hb < N * w
      · have hcomb_sub := testBit_repLimbMask_rev E w d (b - hb) hw hE hd hsub_lt
        have hdiv_ge : N - 2 ^ d ≤ (b - hb) / w := by
          rw [Nat.le_div_iff_mul_le hw, Nat.sub_mul]
          dsimp only [hb] at hge ⊢; rw [← hpow]; omega_safe
        have hdiv_lt : (b - hb) / w < N := (Nat.div_lt_iff_lt_mul hw).mpr hsub_lt
        rw [hcomb_sub, hhigh_tb _ hdiv_ge hdiv_lt]
        simp [hge, hcomb_b]
      · have hcomb_sub : comb.testBit (b - hb) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hcomb_lt (Nat.pow_le_pow_right (by decide) (by omega_safe)))
        simp [hge, hcomb_sub, hcomb_b]
    · simp [hge, hcomb_b]
  have hout_lt : out < 2 ^ (N * w) := by
    have hmask : out = out &&& (2 ^ (N * w) - 1) := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hlt : b < N * w
      · simp [hlt]
      · simp [hlt, hbit_ge b (Nat.le_of_not_lt hlt)]
    rw [hmask]
    exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (by positivity) (by decide))
  refine ⟨hout_lt, fun b hb_lt => ?_⟩
  rw [hout_eq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
    Nat.testBit_shiftRight]
  have hcomb_b := testBit_repLimbMask_rev E w d b hw hE hd hb_lt
  cases htb : (b / w).testBit d
  · have hxor : (b / w) ^^^ (1 <<< d) = b / w + (1 <<< d) := by
      rw [hpow, nat_xor_two_pow_eq_add htb]
    have hidx_eq : (((b / w) ^^^ (1 <<< d)) * w + b % w) = b + hb := by
      rw [hxor, Nat.add_mul]; have := Nat.div_add_mod b w; dsimp only [hb]; omega_safe
    rw [hidx_eq, hcomb_b, htb]
    simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]
    by_cases hge : hb ≤ b
    · have hcomb_sub := testBit_repLimbMask_rev E w d (b - hb) hw hE hd (by omega_safe)
      have hdiv_sub : (b - hb) / w = b / w - 2 ^ d := by
        dsimp only [hb]; rw [hpow, mul_comm (2 ^ d) w, Nat.sub_mul_div]
      have hle : 2 ^ d ≤ b / w := by
        rw [Nat.le_div_iff_mul_le hw]; simpa [hb, hpow] using hge
      rw [hcomb_sub, hdiv_sub, testBit_sub_pow_two_self d (b / w) hle, htb]
      simp [hge, Nat.add_comm]
    · simp [hge, Nat.add_comm]
  · have hge_div : 2 ^ d ≤ b / w := by
      by_contra hlt
      have htb_f : (b / w).testBit d = false := Nat.testBit_lt_two_pow (by omega_safe)
      rw [htb_f] at htb; cases htb
    have hge : hb ≤ b := by
      dsimp only [hb]; rw [hpow]; exact (Nat.le_div_iff_mul_le hw).mp hge_div
    have htb_sub : (b / w - 2 ^ d).testBit d = false := by
      rw [testBit_sub_pow_two_self d (b / w) hge_div, htb]; rfl
    have hxor : (b / w) ^^^ (1 <<< d) = b / w - (1 <<< d) := by
      rw [hpow]
      have hadd := nat_xor_two_pow_eq_add htb_sub
      have hxc : ∀ (x y : ℕ), (x ^^^ y) ^^^ y = x := fun x y => by
        apply Nat.eq_of_testBit_eq; intro i
        rw [Nat.testBit_xor, Nat.testBit_xor]; cases x.testBit i <;> cases y.testBit i <;> rfl
      have h1 : ((b / w - 2 ^ d) ^^^ 2 ^ d) ^^^ 2 ^ d = (b / w - 2 ^ d + 2 ^ d) ^^^ 2 ^ d := by
        rw [hadd]
      rw [hxc, Nat.sub_add_cancel hge_div] at h1
      exact h1.symm
    have hidx_eq : (((b / w) ^^^ (1 <<< d)) * w + b % w) = b - hb := by
      rw [hxor, Nat.sub_mul]; have := Nat.div_add_mod b w; dsimp only [hb]; omega_safe
    have hcomb_sub := testBit_repLimbMask_rev E w d (b - hb) hw hE hd (by omega_safe)
    have hdiv_sub : (b - hb) / w = b / w - 2 ^ d := by
      dsimp only [hb]; rw [hpow, mul_comm (2 ^ d) w, Nat.sub_mul_div]
    rw [hidx_eq, hcomb_b, htb, hcomb_sub, hdiv_sub, htb_sub]
    simp [hge]

private lemma xor_two_pow_sub_one_eq_sub :
    ∀ (N x : ℕ), x < 2 ^ N → x ^^^ (2 ^ N - 1) = 2 ^ N - 1 - x := by
  intro N
  have hcomp : ∀ (M y b : ℕ), y < 2 ^ M → b < M →
      (2 ^ M - 1 - y).testBit b = !(y.testBit b) := by
    intro M
    induction M with
    | zero => intro _ b _ hb; omega_safe
    | succ M ih =>
        intro y b hy hbM
        have hpow_pos : 1 ≤ 2 ^ M := Nat.one_le_pow _ _ (by decide)
        have h2M : 2 ^ (M + 1) - 1 - y = 2 * (2 ^ M - 1 - y / 2) + (1 - y % 2) := by
          rw [pow_succ]; omega_safe
        cases b with
        | zero =>
            rw [h2M, Nat.testBit_zero, Nat.testBit_zero]
            have hm : y % 2 = 0 ∨ y % 2 = 1 := by omega_safe
            rcases hm with h0 | h1 <;> simp [Nat.mul_add_mod, h0, h1]
        | succ b =>
            have hdiv : (2 ^ (M + 1) - 1 - y) / 2 = 2 ^ M - 1 - y / 2 := by omega_safe
            rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
            exact ih (y / 2) b (by rw [pow_succ] at hy; omega_safe) (by omega_safe)
  intro x hx
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < N
  · rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one]
    simp only [hb, decide_true, Bool.xor_true]
    exact (hcomp N x b hx hb).symm
  · have hge : N ≤ b := Nat.le_of_not_lt hb
    have h1 : x ^^^ (2 ^ N - 1) < 2 ^ b := by
      refine lt_of_lt_of_le (Nat.xor_lt_two_pow hx ?_) (Nat.pow_le_pow_right (by decide) hge)
      exact Nat.sub_lt (by positivity) (by decide)
    have h2 : 2 ^ N - 1 - x < 2 ^ b :=
      lt_of_lt_of_le (by omega_safe) (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

lemma applyRevInnerModes_eq (u i : ℕ) (hu : u < 2 ^ (512 * 160)) (hi : i < 512) :
    natLimb 160 (applyRev512_160 mkRev512Steps160 u) i = natLimb 160 u (511 - i) := by
  have hgo : ∀ (k v : ℕ), k ≤ 9 → v < 2 ^ (512 * 160) → ∀ j < 512,
      natLimb 160 (applyRev512_160 (mkRev512Steps160.go k) v) j =
        natLimb 160 v (j ^^^ (2 ^ k - 1)) := by
    intro k
    induction k with
    | zero =>
        intro v _ _ j _
        simp [mkRev512Steps160.go, applyRev512_160]
    | succ rem ih =>
        intro v hrem hv j hj
        have hstep := revButterflyOne_sound 8 160 rem v (by decide) (by decide) (by omega_safe)
          (by simpa using hv)
        dsimp only at hstep
        have hdef : mkRev512Steps160.go (rem + 1) =
            (repLimbMaskStrict (1 <<< (8 - rem)) (2 * ((1 <<< rem) * 160))
              ((1 <<< ((1 <<< rem) * 160)) - 1), (1 <<< rem) * 160) ::
              mkRev512Steps160.go rem := by
          simp only [mkRev512Steps160.go, withStrictNat_eq]
        rw [hdef, applyRev512_160]
        simp only [withStrictNat_eq]
        rw [ih _ (by omega_safe) (by simpa using hstep.1) j hj]
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 160
        · rw [natLimb_testBit_gen 160 _ _ r hr, natLimb_testBit_gen 160 _ _ r hr]
          have hj_xor : j ^^^ (2 ^ rem - 1) < 512 :=
            Nat.xor_lt_two_pow hj
              (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega_safe)))
          rw [hstep.2 _ (by show (j ^^^ (2 ^ rem - 1)) * 160 + r < 2 ^ (8 + 1) * 160; nlinarith)]
          have hdiv : ((j ^^^ (2 ^ rem - 1)) * 160 + r) / 160 = j ^^^ (2 ^ rem - 1) := by
            rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, add_zero]
          have hmod : ((j ^^^ (2 ^ rem - 1)) * 160 + r) % 160 = r := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          rw [hdiv, hmod, show 1 <<< rem = 2 ^ rem from by rw [Nat.shiftLeft_eq, one_mul]]
          have hxor_eq : (j ^^^ (2 ^ rem - 1)) ^^^ (2 ^ rem) = j ^^^ (2 ^ (rem + 1) - 1) := by
            rw [Nat.xor_assoc]
            congr 1
            have h1 : 2 ^ rem - 1 + 2 ^ rem = 2 ^ (rem + 1) - 1 := by rw [pow_succ]; omega_safe
            rw [← h1]
            exact (nat_xor_two_pow_eq_add
              (Nat.testBit_lt_two_pow (Nat.sub_lt (by positivity) (by decide)))).symm
          rw [hxor_eq]
        · have hr1 : natLimb 160 _ (j ^^^ (2 ^ rem - 1)) < 2 ^ r :=
            lt_of_lt_of_le (natLimb_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega_safe))
          have hr2 : natLimb 160 v (j ^^^ (2 ^ (rem + 1) - 1)) < 2 ^ r :=
            lt_of_lt_of_le (natLimb_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega_safe))
          rw [Nat.testBit_lt_two_pow hr1, Nat.testBit_lt_two_pow hr2]
  rw [mkRev512Steps160, hgo 9 u (le_refl 9) hu i hi,
    xor_two_pow_sub_one_eq_sub 9 i (by simpa using hi)]
  rfl

lemma applyRevInnerHermite_eq (u i : ℕ) (hu : u < 2 ^ (1472 * 192)) (hi : i < 1472) :
    natLimb 192 (applyRev2048To1472_192 mkRev2048Steps192 u) i = natLimb 192 u (1471 - i) := by
  have hu2 : u < 2 ^ (2048 * 192) :=
    lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega_safe))
  have hgo : ∀ (k v : ℕ), k ≤ 11 → v < 2 ^ (2048 * 192) → ∀ j < 1472,
      natLimb 192 (applyRev2048To1472_192 (mkRev2048Steps192.go k) v) j =
        natLimb 192 v ((j + 576) ^^^ (2 ^ k - 1)) := by
    intro k
    induction k with
    | zero =>
        intro v _ _ j _
        simp only [mkRev2048Steps192.go, applyRev2048To1472_192, Nat.pow_zero, Nat.sub_self,
          Nat.xor_zero]
        dsimp only [natLimb]
        rw [nat_shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
        congr 2; ring
    | succ rem ih =>
        intro v hrem hv j hj
        have hstep := revButterflyOne_sound 10 192 rem v (by decide) (by decide) (by omega_safe)
          (by simpa using hv)
        dsimp only at hstep
        have hdef : mkRev2048Steps192.go (rem + 1) =
            (repLimbMaskStrict (1 <<< (10 - rem)) (2 * ((1 <<< rem) * 192))
              ((1 <<< ((1 <<< rem) * 192)) - 1), (1 <<< rem) * 192) ::
              mkRev2048Steps192.go rem := by
          simp only [mkRev2048Steps192.go, withStrictNat_eq]
        rw [hdef, applyRev2048To1472_192]
        simp only [withStrictNat_eq]
        rw [ih _ (by omega_safe) (by simpa using hstep.1) j hj]
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 192
        · rw [natLimb_testBit_gen 192 _ _ r hr, natLimb_testBit_gen 192 _ _ r hr]
          have hj_xor : (j + 576) ^^^ (2 ^ rem - 1) < 2048 :=
            Nat.xor_lt_two_pow (by omega_safe)
              (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega_safe)))
          rw [hstep.2 _ (by show ((j + 576) ^^^ (2 ^ rem - 1)) * 192 + r < 2 ^ (10 + 1) * 192; nlinarith)]
          have hdiv : (((j + 576) ^^^ (2 ^ rem - 1)) * 192 + r) / 192 = (j + 576) ^^^ (2 ^ rem - 1) := by
            rw [Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, add_zero]
          have hmod : (((j + 576) ^^^ (2 ^ rem - 1)) * 192 + r) % 192 = r := by
            rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
          rw [hdiv, hmod, show 1 <<< rem = 2 ^ rem from by rw [Nat.shiftLeft_eq, one_mul]]
          have hxor_eq : ((j + 576) ^^^ (2 ^ rem - 1)) ^^^ (2 ^ rem) = (j + 576) ^^^ (2 ^ (rem + 1) - 1) := by
            rw [Nat.xor_assoc]
            congr 1
            have h1 : 2 ^ rem - 1 + 2 ^ rem = 2 ^ (rem + 1) - 1 := by rw [pow_succ]; omega_safe
            rw [← h1]
            exact (nat_xor_two_pow_eq_add
              (Nat.testBit_lt_two_pow (Nat.sub_lt (by positivity) (by decide)))).symm
          rw [hxor_eq]
        · have hr1 : natLimb 192 _ _ < 2 ^ r :=
            lt_of_lt_of_le (natLimb_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega_safe))
          have hr2 : natLimb 192 v _ < 2 ^ r :=
            lt_of_lt_of_le (natLimb_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by omega_safe))
          rw [Nat.testBit_lt_two_pow hr1, Nat.testBit_lt_two_pow hr2]
  rw [mkRev2048Steps192, hgo 11 u (le_refl 11) hu2 i hi,
    xor_two_pow_sub_one_eq_sub 11 (i + 576) (by show i + 576 < 2 ^ 11; omega_safe)]
  congr 1; omega_safe

/-! ### 5b. Windowed 4-Stream `272`-Bit × `32`-Mode Super-Channel Soundness -/

@[simp] private lemma withStrictSwarSumSpec_eq {α : Type}
    (s : SwarSumSpec) (f : SwarSumSpec → α) :
    withStrictSwarSumSpec s f = f s := by
  rcases s with ⟨_, _, _, _, _, _⟩
  simp [withStrictSwarSumSpec, withStrictNat_eq, withStrictPairList_eq]

private lemma strictRevTriples_eq {α : Type} :
    ∀ (xs acc : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → α),
      strictRevTriples xs acc f = f (xs.reverse ++ acc)
  | [], acc, f => by simp [strictRevTriples]
  | (a, b, c) :: xs, acc, f => by
      simp [strictRevTriples, withStrictNat_eq, strictRevTriples_eq xs ((a, b, c) :: acc) f,
        List.append_assoc]

@[simp] private lemma withStrictTripleList_eq {α : Type}
    (xs : List (ℕ × ℕ × ℕ)) (f : List (ℕ × ℕ × ℕ) → α) :
    withStrictTripleList xs f = f xs := by
  simp [withStrictTripleList, strictRevTriples_eq]

private lemma strictRevSuperTilesCPS_eq {α : Type} :
    ∀ (ts acc : List SuperTile32_272) (k : List SuperTile32_272 → α),
      strictRevSuperTilesCPS ts acc k = k (ts.reverse ++ acc)
  | [], acc, k => by simp [strictRevSuperTilesCPS]
  | t :: ts, acc, k => by
      simp [strictRevSuperTilesCPS, strictRevSuperTilesCPS_eq ts (t :: acc) k, List.append_assoc]

private lemma revQuad_eq :
    ∀ (qs acc : List Quad272), revQuad272 qs acc = qs.reverse ++ acc
  | [], acc => by simp [revQuad272]
  | q :: qs, acc => by simp [revQuad272, revQuad_eq qs (q :: acc), List.append_assoc]

private lemma dropStrict_eq_drop {α : Type} :
    ∀ (k : ℕ) (xs : List α), dropStrict k xs = xs.drop k
  | 0, xs => rfl
  | _ + 1, [] => rfl
  | k + 1, _ :: xs => dropStrict_eq_drop k xs

private def lookupCarrierEven (idx : ℕ) : ℕ × ℕ :=
  if idx < 128 then innerGaussEvenSubharmonic68.getD idx (0, 0)
  else if idx < 256 then innerGaussEvenLowerCarrier68.getD (idx - 128) (0, 0)
  else if idx < 384 then innerGaussEvenMidCarrier68.getD (idx - 256) (0, 0)
  else innerGaussEvenUpperCarrier68.getD (idx - 384) (0, 0)

private def lookupCarrierOdd (idx : ℕ) : ℕ × ℕ :=
  if idx < 128 then innerGaussOddSubharmonic68.getD idx (0, 0)
  else if idx < 256 then innerGaussOddLowerCarrier68.getD (idx - 128) (0, 0)
  else if idx < 384 then innerGaussOddMidCarrier68.getD (idx - 256) (0, 0)
  else innerGaussOddUpperCarrier68.getD (idx - 384) (0, 0)

private lemma lookupCarrier_certified :
    lookupCarrierEven 511 = (0, 0) ∧
    lookupCarrierOdd 511 = (0, 0) ∧
    ∀ idx < 511, gaussRowValid (idx + 1) (lookupCarrierEven idx) (lookupCarrierOdd idx) := by
  have hup_e : innerGaussEvenUpperCarrier68.length = 127 := rfl
  have hup_o : innerGaussOddUpperCarrier68.length = 127 := rfl
  have h511_e : lookupCarrierEven 511 = (0, 0) := by
    unfold lookupCarrierEven
    simp only [show ¬(511 < 128) by decide, show ¬(511 < 256) by decide,
      show ¬(511 < 384) by decide, ↓reduceIte, show 511 - 384 = 127 by decide,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega_safe : innerGaussEvenUpperCarrier68.length ≤ 127)]
    rfl
  have h511_o : lookupCarrierOdd 511 = (0, 0) := by
    unfold lookupCarrierOdd
    simp only [show ¬(511 < 128) by decide, show ¬(511 < 256) by decide,
      show ¬(511 < 384) by decide, ↓reduceIte, show 511 - 384 = 127 by decide,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega_safe : innerGaussOddUpperCarrier68.length ≤ 127)]
    rfl
  refine ⟨h511_e, h511_o, fun idx hidx => ?_⟩
  unfold lookupCarrierEven lookupCarrierOdd
  by_cases h1 : idx < 128
  · simp only [h1, ↓reduceIte]
    have h := innerGaussSubharmonic_certified.2.2 idx h1
    rwa [Nat.add_comm 1 idx] at h
  · by_cases h2 : idx < 256
    · simp only [h1, h2, ↓reduceIte]
      have h := innerGaussLowerCarrier_certified.2.2 (idx - 128) (by omega_safe)
      rwa [show 129 + (idx - 128) = idx + 1 by omega_safe] at h
    · by_cases h3 : idx < 384
      · simp only [h1, h2, h3, ↓reduceIte]
        have h := innerGaussMidCarrier_certified.2.2 (idx - 256) (by omega_safe)
        rwa [show 257 + (idx - 256) = idx + 1 by omega_safe] at h
      · simp only [h1, h2, h3, ↓reduceIte]
        have h := innerGaussUpperCarrier_certified.2.2 (idx - 384) (by omega_safe)
        rwa [show 385 + (idx - 384) = idx + 1 by omega_safe] at h

/-- Generic zero-carry reversed Kronecker dot-product extractor:
for `N ≤ 2^E`, `E < w`, and `A i * B j < 2^(w - E)`, limb `N - 1` of
`(∑_{i < N} A(N - 1 - i) (2^w)^i) * (∑_{j < N} B(j) (2^w)^j)` equals `∑_{t < N} A(t) B(t)`. -/
private lemma kroneckerRevDot_eq (N E w : ℕ) (hN : 0 < N) (hNE : N ≤ 2 ^ E) (hEw : E < w)
    (A B : ℕ → ℕ) (hAB : ∀ i < N, ∀ j < N, A i * B j < 2 ^ (w - E)) :
    natLimb w
      ((∑ i ∈ Finset.range N, A (N - 1 - i) * (2 ^ w) ^ i) *
        (∑ j ∈ Finset.range N, B j * (2 ^ w) ^ j)) (N - 1) =
    ∑ t ∈ Finset.range N, A t * B t := by
  have hw : 0 < w := lt_of_le_of_lt (Nat.zero_le E) hEw
  have hcauchy_z := sum_radix_mul_eq_cauchy ((2 ^ w : ℕ) : ℤ) N N
    (fun i => (A (N - 1 - i) : ℤ)) (fun j => (B j : ℤ)) hN hN
  have hcauchy :
      (∑ i ∈ Finset.range N, A (N - 1 - i) * (2 ^ w) ^ i) *
        (∑ j ∈ Finset.range N, B j * (2 ^ w) ^ j) =
      ∑ k ∈ Finset.range (N + N - 1),
        (∑ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij => ij.1 + ij.2 = k),
          A (N - 1 - ij.1) * B ij.2) * (2 ^ w) ^ k := by
    exact_mod_cast hcauchy_z
  have hc_lt : ∀ k < N + N - 1,
      (∑ ij ∈ (Finset.range N ×ˢ Finset.range N).filter (fun ij => ij.1 + ij.2 = k),
        A (N - 1 - ij.1) * B ij.2) < 2 ^ w := by
    intro k hk
    set Sk := (Finset.range N ×ˢ Finset.range N).filter (fun ij => ij.1 + ij.2 = k)
    have hne : Sk.Nonempty := by
      by_cases hkN : k < N
      · refine ⟨(0, k), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, zero_add k⟩⟩
        · exact Finset.mem_range.mpr hN
        · exact Finset.mem_range.mpr hkN
      · refine ⟨(k - (N - 1), N - 1),
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨?_, ?_⟩, by omega_safe⟩⟩ <;>
          exact Finset.mem_range.mpr (by omega_safe)
    have hterm_lt : ∀ ij ∈ Sk, A (N - 1 - ij.1) * B ij.2 < 2 ^ (w - E) := by
      intro ij hij
      have hp := Finset.mem_product.mp (Finset.mem_filter.mp hij).1
      have h1 := Finset.mem_range.mp hp.1
      have h2 := Finset.mem_range.mp hp.2
      exact hAB (N - 1 - ij.1) (by omega_safe) ij.2 h2
    have hsum_lt : (∑ ij ∈ Sk, A (N - 1 - ij.1) * B ij.2) < ∑ _ ∈ Sk, 2 ^ (w - E) :=
      Finset.sum_lt_sum_of_nonempty hne hterm_lt
    rw [Finset.sum_const, smul_eq_mul] at hsum_lt
    have hcard : Sk.card ≤ N := by
      have hinj : Set.InjOn Prod.fst (Sk : Set (ℕ × ℕ)) := by
        intro a ha b hb hfst
        have ha2 := (Finset.mem_filter.mp ha).2
        have hb2 := (Finset.mem_filter.mp hb).2
        exact Prod.ext hfst (by dsimp at hfst; omega_safe)
      have hmaps : Set.MapsTo Prod.fst (Sk : Set (ℕ × ℕ)) (Finset.range N : Set ℕ) := by
        intro ij hij
        exact (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).1
      simpa using Finset.card_le_card_of_injOn Prod.fst hmaps hinj
    calc (∑ ij ∈ Sk, A (N - 1 - ij.1) * B ij.2)
        < Sk.card * 2 ^ (w - E) := hsum_lt
      _ ≤ 2 ^ E * 2 ^ (w - E) := Nat.mul_le_mul_right _ (hcard.trans hNE)
      _ = 2 ^ w := by rw [← pow_add, Nat.add_sub_of_le (le_of_lt hEw)]
  rw [hcauchy, natLimb_sum_pow_eq w (N + N - 1) hw _ hc_lt (N - 1) (by omega_safe)]
  refine Finset.sum_bij (fun (ij : ℕ × ℕ) _ => ij.2)
    (fun ij hij => (Finset.mem_product.mp (Finset.mem_filter.mp hij).1).2)
    (fun a ha b hb hsnd => by
      have ha2 := (Finset.mem_filter.mp ha).2
      have hb2 := (Finset.mem_filter.mp hb).2
      exact Prod.ext (by omega_safe) hsnd)
    (fun t ht => by
      have ht_lt := Finset.mem_range.mp ht
      refine ⟨(N - 1 - t, t), ?_, rfl⟩
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega_safe), ht⟩, by omega_safe⟩)
    (fun ij hij => by
      have hsum := (Finset.mem_filter.mp hij).2
      have hsub : N - 1 - ij.1 = ij.2 := by omega_safe
      rw [hsub])

private def quadStreamNat (c : ℕ) : Quad272 → ℕ
  | .mk sA sB sC sD =>
      match c with
      | 0 => sA
      | 1 => sB
      | 2 => sC
      | _ => sD

private lemma comb_extract_quad_stream (pAl c : ℕ) (hc : c < 4) :
    ((pAl >>> (68 * c)) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) =
      ∑ q' ∈ Finset.range 368, natLimb 68 pAl (4 * q' + c) * (2 ^ 272) ^ q' := by
  have hm68 : (1 <<< 68) - 1 = 2 ^ 68 - 1 := by decide
  rw [repLimbMaskStrict_eq, hm68, repLimbMask_eq_sum 368 272 (2 ^ 68 - 1) (by decide) (by decide)]
  set comb := ∑ i ∈ Finset.range 368, (2 ^ 68 - 1) * (2 ^ 272) ^ i
  have hlimb_lt : ∀ q' < 368, natLimb 68 pAl (4 * q' + c) < 2 ^ 272 :=
    fun q' _ => lt_of_lt_of_le (natLimb_lt 68 pAl _) (Nat.pow_le_pow_right (by decide) (by decide))
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_and, Nat.testBit_shiftRight]
  by_cases hb : b < 368 * 272
  · let q' := b / 272
    let r := b % 272
    have hq_lt : q' < 368 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
    have hr_lt : r < 272 := Nat.mod_lt b (by decide)
    have hb_eq : b = q' * 272 + r := by
      dsimp only [q', r]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b 272).symm
    rw [hb_eq,
      sum_mul_pow_testBit 272 (by decide) 368 _ (fun _ _ => by decide) q' r hr_lt,
      sum_mul_pow_testBit 272 (by decide) 368 _ hlimb_lt q' r hr_lt]
    simp only [hq_lt, ↓reduceIte, Nat.testBit_two_pow_sub_one]
    by_cases hr68 : r < 68
    · simp only [hr68, decide_true, Bool.and_true]
      rw [natLimb_testBit_gen 68 pAl (4 * q' + c) r hr68]
      congr 1; ring
    · simp only [hr68, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow
        (lt_of_lt_of_le (natLimb_lt 68 pAl _)
          (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr68)))).symm
  · have hge : 368 * 272 ≤ b := Nat.le_of_not_lt hb
    have hcomb_lt : comb < 2 ^ b :=
      lt_of_lt_of_le (sum_lt_pow_mul 272 368 _ (fun _ _ => by decide))
        (Nat.pow_le_pow_right (by decide) hge)
    have hrhs_lt : (∑ q' ∈ Finset.range 368, natLimb 68 pAl (4 * q' + c) * (2 ^ 272) ^ q') < 2 ^ b :=
      lt_of_lt_of_le (sum_lt_pow_mul 272 368 _ hlimb_lt)
        (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_lt_two_pow hcomb_lt, Bool.and_false, Nat.testBit_lt_two_pow hrhs_lt]

private lemma lookupGaussRow_zero_of_p_zero (rLo k : ℕ) :
    lookupGaussRowPacked (rLo, 0) k = 0 := by
  unfold lookupGaussRowPacked natLimb
  split_ifs <;> simp

private lemma lookupGaussRow_zero_of_ge (row : ℕ × ℕ) (h1 : row.1 ≤ 1472)
    (hp : row.2 < (2 ^ 68) ^ (1472 - row.1)) {k : ℕ} (hk : 1472 ≤ k) :
    lookupGaussRowPacked row k = 0 := by
  unfold lookupGaussRowPacked natLimb
  by_cases hlt : k < row.1
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hle : 1472 - row.1 ≤ k - row.1 := by omega_safe
    have hp' : row.2 < 2 ^ ((k - row.1) * 68) := by
      rw [← pow_mul] at hp
      exact lt_of_lt_of_le hp (Nat.pow_le_pow_right (by decide) (by nlinarith))
    rw [Nat.div_eq_of_lt hp', Nat.zero_mod]

private lemma splitRow_quad_sound (qMin : ℕ) (hqMin : qMin ≤ 368) (row : ℕ × ℕ)
    (h1 : row.1 ≤ 1472) (hp : row.2 < (2 ^ 68) ^ (1472 - row.1))
    (hok : ((row.2 == 0) || decide (qMin ≤ (row.1 >>> 2))) = true) (c : ℕ) (hc : c < 4) :
    let comb := repLimbMaskStrict 368 272 ((1 <<< 68) - 1)
    let qOut := splitRow68ToQuad272Rel comb qMin row.1 row.2
    quadStreamNat c qOut =
      ∑ j ∈ Finset.range (368 - qMin),
        lookupGaussRowPacked row (4 * (qMin + j) + c) * (2 ^ 272) ^ j ∧
    quadStreamNat c qOut * (2 ^ 272) ^ qMin =
      ∑ q ∈ Finset.range 368, lookupGaussRowPacked row (4 * q + c) * (2 ^ 272) ^ q := by
  rcases row with ⟨rLo, p68⟩
  dsimp only
  unfold splitRow68ToQuad272Rel
  by_cases hpz : p68 = 0
  · subst hpz
    simp [lookupGaussRow_zero_of_p_zero, quadStreamNat]
    rcases c with _ | _ | _ | c <;> simp
  · have hp_beq : (p68 == 0) = false := beq_eq_false_iff_ne.mpr hpz
    simp only [hp_beq, Bool.false_or, decide_eq_true_eq] at hok
    simp only [hp_beq, Bool.false_eq_true, ↓reduceIte, withStrictNat_eq]
    have hqLo_eq : rLo >>> 2 = rLo / 4 := by
      rw [nat_shiftRight_eq_div_pow]; rfl
    have hrem_eq : rLo &&& 3 = rLo % 4 := by
      have : (3 : ℕ) = 2 ^ 2 - 1 := by decide
      rw [this, nat_and_two_pow_sub_one]; rfl
    set qLo := rLo / 4
    set rem4 := rLo % 4
    have hqMin_le : qMin ≤ qLo := by rwa [hqLo_eq] at hok
    have hqLo_le : qLo ≤ 368 := by dsimp only [qLo]; omega_safe
    set pAl := p68 <<< (68 * rem4)
    have hstream_raw :
        quadStreamNat c
          (.mk (((pAl &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))))
               ((((pAl >>> 68) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))))
               ((((pAl >>> 136) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))))
               ((((pAl >>> 204) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))))) =
        (((pAl >>> (68 * c)) &&& repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) <<< (272 * (qLo - qMin))) := by
      have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
      rcases hc_cases with rfl | rfl | rfl | rfl <;> simp [quadStreamNat]
    rw [hqLo_eq, hrem_eq]
    change quadStreamNat c _ = _ ∧ quadStreamNat c _ * _ = _
    rw [hstream_raw, comb_extract_quad_stream pAl c hc, Nat.shiftLeft_eq]
    have hpAl_limb : ∀ q' < 368,
        natLimb 68 pAl (4 * q' + c) = lookupGaussRowPacked (rLo, p68) (4 * (qLo + q') + c) := by
      intro q' _
      have hrLo_split : rLo = 4 * qLo + rem4 := by dsimp only [qLo, rem4]; omega_safe
      unfold lookupGaussRowPacked
      dsimp only
      by_cases hlt : 4 * (qLo + q') + c < rLo
      · simp only [hlt, ↓reduceIte]
        have hlt_rem : 4 * q' + c < rem4 := by omega_safe
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 68
        · rw [natLimb_testBit_gen 68 pAl _ r hr]
          dsimp only [pAl]; rw [Nat.testBit_shiftLeft]
          have hbit_lt : (4 * q' + c) * 68 + r < 68 * rem4 := by nlinarith
          simp [Nat.not_le.mpr hbit_lt]
        · rw [Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (natLimb_lt 68 pAl _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))]
          simp
      · simp only [hlt, ↓reduceIte]
        have hge_rem : rem4 ≤ 4 * q' + c := by omega_safe
        apply Nat.eq_of_testBit_eq
        intro r
        by_cases hr : r < 68
        · rw [natLimb_testBit_gen 68 pAl _ r hr, natLimb_testBit_gen 68 p68 _ r hr]
          dsimp only [pAl]; rw [Nat.testBit_shiftLeft]
          have hge_bit : 68 * rem4 ≤ (4 * q' + c) * 68 + r := by nlinarith
          simp only [hge_bit, decide_true, Bool.true_and]
          congr 1; omega_safe
        · have h1' := lt_of_lt_of_le (natLimb_lt 68 pAl _)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))
          have h2' := lt_of_lt_of_le (natLimb_lt 68 p68 _)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))
          rw [Nat.testBit_lt_two_pow h1', Nat.testBit_lt_two_pow h2']
    have htrunc :
        (∑ q' ∈ Finset.range 368, natLimb 68 pAl (4 * q' + c) * (2 ^ 272) ^ q') =
        ∑ q' ∈ Finset.range (368 - qLo),
          lookupGaussRowPacked (rLo, p68) (4 * (qLo + q') + c) * (2 ^ 272) ^ q' := by
      have hsplit368 : 368 = (368 - qLo) + qLo := by omega_safe
      conv_lhs => rw [hsplit368, Finset.sum_range_add]
      have hzero_hi :
          ∑ x ∈ Finset.range qLo,
            natLimb 68 pAl (4 * (368 - qLo + x) + c) * (2 ^ 272) ^ (368 - qLo + x) = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hx_lt := Finset.mem_range.mp hx
        rw [hpAl_limb (368 - qLo + x) (by omega_safe),
          lookupGaussRow_zero_of_ge (rLo, p68) h1 hp (by omega_safe), zero_mul]
      rw [hzero_hi, add_zero]
      refine Finset.sum_congr rfl fun q' hq' => ?_
      rw [hpAl_limb q' (lt_of_lt_of_le (Finset.mem_range.mp hq') (Nat.sub_le _ _))]
    have hrel_eq :
        (∑ q' ∈ Finset.range (368 - qLo),
          lookupGaussRowPacked (rLo, p68) (4 * (qLo + q') + c) * (2 ^ 272) ^ q') *
          2 ^ (272 * (qLo - qMin)) =
        ∑ j ∈ Finset.range (368 - qMin),
          lookupGaussRowPacked (rLo, p68) (4 * (qMin + j) + c) * (2 ^ 272) ^ j := by
      have hsplit_rel : 368 - qMin = (qLo - qMin) + (368 - qLo) := by omega_safe
      conv_rhs => rw [hsplit_rel, Finset.sum_range_add]
      have hzero_lo :
          ∑ j ∈ Finset.range (qLo - qMin),
            lookupGaussRowPacked (rLo, p68) (4 * (qMin + j) + c) * (2 ^ 272) ^ j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hj_lt := Finset.mem_range.mp hj
        have hlt_rLo : 4 * (qMin + j) + c < rLo := by dsimp only [qLo] at hj_lt ⊢; omega_safe
        unfold lookupGaussRowPacked; simp [hlt_rLo]
      rw [hzero_lo, zero_add, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q' _ => ?_
      have hpow_mul : (2 ^ 272) ^ q' * 2 ^ (272 * (qLo - qMin)) = (2 ^ 272) ^ (qLo - qMin + q') := by
        rw [mul_comm 272 (qLo - qMin), pow_mul', ← pow_add, add_comm]
      have hidx : qMin + (qLo - qMin + q') = qLo + q' := by omega_safe
      rw [mul_assoc, hpow_mul, hidx]
    rw [htrunc, hrel_eq]
    refine ⟨rfl, ?_⟩
    have hsplit_full : 368 = qMin + (368 - qMin) := by omega_safe
    conv_rhs => rw [hsplit_full, Finset.sum_range_add]
    have hzero_pre :
        ∑ q ∈ Finset.range qMin, lookupGaussRowPacked (rLo, p68) (4 * q + c) * (2 ^ 272) ^ q = 0 := by
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq_lt := Finset.mem_range.mp hq
      have hlt_rLo : 4 * q + c < rLo := by dsimp only [qLo] at hqMin_le; omega_safe
      unfold lookupGaussRowPacked; simp [hlt_rLo]
    rw [hzero_pre, zero_add, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, add_comm j qMin]

private lemma minQList_le :
    ∀ (k cur : ℕ) (xs : List (ℕ × ℕ)), cur ≤ 368 → minQList k cur xs ≤ 368
  | 0, cur, _, hcur => by
      unfold minQList; split_ifs <;> omega_safe
  | _ + 1, cur, [], hcur => by
      unfold minQList; split_ifs <;> omega_safe
  | k + 1, cur, (r, p) :: xs, hcur => by
      unfold minQList
      by_cases hp : p == 0
      · simp only [hp, ↓reduceIte]; exact minQList_le k cur xs hcur
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : (r >>> 2) < cur
        · simp only [hlt, ↓reduceIte]; exact minQList_le k (r >>> 2) xs (by omega_safe)
        · simp only [hlt, ↓reduceIte]; exact minQList_le k cur xs hcur

private lemma findChLen_ge_two (mv : ℕ) : 2 ≤ findChLen272 mv := by
  have hb : ∀ (fuel lo hi : ℕ), 2 ≤ findChLen272.bsearch mv fuel lo hi := by
    intro fuel
    induction fuel with
    | zero => intro lo hi; simp [findChLen272.bsearch]
    | succ fuel ih =>
        intro lo hi
        unfold findChLen272.bsearch
        split_ifs
        · omega_safe
        · exact ih _ _
        · exact ih _ _
  unfold findChLen272
  split_ifs <;> exact hb _ _ _

private lemma collectQuads_spec (comb qMin : ℕ) :
    ∀ (k : ℕ) (xs : List (ℕ × ℕ)) (mv sA sB sC sD : ℕ) (okQ : Bool) (qRev : List Quad272),
      let padded : List (ℕ × ℕ) := List.ofFn (fun (i : Fin k) => xs.getD i.1 (0, 0))
      let qsNew : List Quad272 :=
        padded.map (fun rp => splitRow68ToQuad272Rel comb qMin rp.1 rp.2)
      match collect32Quads comb qMin k xs mv sA sB sC sD okQ qRev with
      | .mk quads _ sA' sB' sC' sD' okQ' rem =>
          quads = qRev.reverse ++ qsNew ∧
          rem = xs.drop k ∧
          (okQ' = true →
            okQ = true ∧
            ∀ i < k,
              let rp := xs.getD i (0, 0)
              ((rp.2 == 0) || decide (qMin ≤ (rp.1 >>> 2))) = true) ∧
          sA' = sA + ∑ i ∈ Finset.range k, quadStreamNat 0 (qsNew.getD i (.mk 0 0 0 0)) ∧
          sB' = sB + ∑ i ∈ Finset.range k, quadStreamNat 1 (qsNew.getD i (.mk 0 0 0 0)) ∧
          sC' = sC + ∑ i ∈ Finset.range k, quadStreamNat 2 (qsNew.getD i (.mk 0 0 0 0)) ∧
          sD' = sD + ∑ i ∈ Finset.range k, quadStreamNat 3 (qsNew.getD i (.mk 0 0 0 0)) := by
  intro k
  induction k with
  | zero =>
      intro xs mv sA sB sC sD okQ qRev
      simp [collect32Quads, revQuad_eq]
  | succ k ih =>
      intro xs mv sA sB sC sD okQ qRev
      cases xs with
      | nil =>
          have hstep := ih [] mv sA sB sC sD okQ (.mk 0 0 0 0 :: qRev)
          dsimp only [collect32Quads]
          rcases hres : collect32Quads comb qMin k [] mv sA sB sC sD okQ (.mk 0 0 0 0 :: qRev) with
            ⟨quads, mvO, sAO, sBO, sCO, sDO, okQO, remO⟩
          rw [hres] at hstep
          rcases hstep with ⟨hq, hrem, hok_imp, hsA, hsB, hsC, hsD⟩
          have hz : splitRow68ToQuad272Rel comb qMin 0 0 = .mk 0 0 0 0 := rfl
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hq, List.reverse_cons, List.append_assoc]
            congr 1
            simp [List.ofFn_succ, hz]
          · simpa using hrem
          · intro hokT
            obtain ⟨hok0, hall⟩ := hok_imp hokT
            refine ⟨hok0, fun i hi => ?_⟩
            simp
          · rw [hsA, Finset.sum_range_succ']; simp [List.ofFn_succ, hz, quadStreamNat]
          · rw [hsB, Finset.sum_range_succ']; simp [List.ofFn_succ, hz, quadStreamNat]
          · rw [hsC, Finset.sum_range_succ']; simp [List.ofFn_succ, hz, quadStreamNat]
          · rw [hsD, Finset.sum_range_succ']; simp [List.ofFn_succ, hz, quadStreamNat]
      | cons rp xs =>
          rcases rp with ⟨r, p⟩
          dsimp only [collect32Quads]
          rcases hsp : splitRow68ToQuad272Rel comb qMin r p with ⟨sa, sb, sc, sd⟩
          simp only [withStrictNat_eq, withStrictBool_eq]
          set okHere := (p == 0) || decide (qMin ≤ (r >>> 2))
          set mv' := if maxNat4 sa sb sc sd ≥ mv then maxNat4 sa sb sc sd else mv
          have hstep := ih xs mv' (sA + sa) (sB + sb) (sC + sc) (sD + sd)
            (okQ && okHere) (.mk sa sb sc sd :: qRev)
          rcases hres : collect32Quads comb qMin k xs mv' (sA + sa) (sB + sb) (sC + sc) (sD + sd)
              (okQ && okHere) (.mk sa sb sc sd :: qRev) with
            ⟨quads, mvO, sAO, sBO, sCO, sDO, okQO, remO⟩
          rw [hres] at hstep
          rcases hstep with ⟨hq, hrem, hok_imp, hsA, hsB, hsC, hsD⟩
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [hq, List.reverse_cons, List.append_assoc]
            congr 1
            simp [List.ofFn_succ, hsp]
          · simpa using hrem
          · intro hokT
            obtain ⟨hokAnd, hall⟩ := hok_imp hokT
            simp only [Bool.and_eq_true] at hokAnd
            refine ⟨hokAnd.1, fun i hi => ?_⟩
            rcases i with _ | i
            · simpa using hokAnd.2
            · exact hall i (Nat.lt_of_succ_lt_succ hi)
          · rw [hsA, Finset.sum_range_succ']; simp [List.ofFn_succ, hsp, quadStreamNat, Nat.add_assoc, Nat.add_comm sa]
          · rw [hsB, Finset.sum_range_succ']; simp [List.ofFn_succ, hsp, quadStreamNat, Nat.add_assoc, Nat.add_comm sb]
          · rw [hsC, Finset.sum_range_succ']; simp [List.ofFn_succ, hsp, quadStreamNat, Nat.add_assoc, Nat.add_comm sc]
          · rw [hsD, Finset.sum_range_succ']; simp [List.ofFn_succ, hsp, quadStreamNat, Nat.add_assoc, Nat.add_comm sd]

private lemma packQuadTree_spec (chBits cap : ℕ) :
    ∀ (d : ℕ) (qs : List Quad272),
      2 ^ d ≤ qs.length →
      match packQuadTree chBits cap d qs with
      | .mk mA mB mC mD ok rem =>
          rem = qs.drop (2 ^ d) ∧
          (ok = true →
            (∀ t < 2 ^ d, ∀ c < 4, quadStreamNat c (qs.getD t (.mk 0 0 0 0)) < cap) ∧
            mA = ∑ t ∈ Finset.range (2 ^ d),
              quadStreamNat 0 (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t ∧
            mB = ∑ t ∈ Finset.range (2 ^ d),
              quadStreamNat 1 (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t ∧
            mC = ∑ t ∈ Finset.range (2 ^ d),
              quadStreamNat 2 (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t ∧
            mD = ∑ t ∈ Finset.range (2 ^ d),
              quadStreamNat 3 (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t) := by
  intro d
  induction d with
  | zero =>
      intro qs hlen
      cases qs with
      | nil => simp at hlen
      | cons q rest =>
          rcases q with ⟨a, b, c, dVal⟩
          simp only [packQuadTree, withStrictBool_eq, Nat.pow_zero, List.drop_succ_cons,
            List.drop_zero, Finset.range_one, Finset.sum_singleton, mul_one]
          refine ⟨rfl, fun hok => ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          rcases hok with ⟨⟨⟨ha, hb⟩, hc⟩, hd⟩
          refine ⟨fun t ht cIdx hcIdx => ?_, ?_⟩
          · rcases Nat.lt_one_iff.mp ht with rfl
            have : cIdx = 0 ∨ cIdx = 1 ∨ cIdx = 2 ∨ cIdx = 3 := by omega_safe
            rcases this with rfl | rfl | rfl | rfl <;> simp [quadStreamNat, ha, hb, hc, hd]
          · simp [quadStreamNat]
  | succ d ih =>
      intro qs hlen
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [packQuadTree]
      have h1 := ih qs (by omega_safe)
      rcases hp1 : packQuadTree chBits cap d qs with ⟨aLo, bLo, cLo, dLo, okLo, qsMid⟩
      rw [hp1] at h1
      have hmid_len : 2 ^ d ≤ qsMid.length := by rw [h1.1, List.length_drop]; omega_safe
      have h2 := ih qsMid hmid_len
      rcases hp2 : packQuadTree chBits cap d qsMid with ⟨aHi, bHi, cHi, dHi, okHi, qsOut⟩
      rw [hp2] at h2
      simp only [withStrictNat_eq, withStrictBool_eq]
      refine ⟨by rw [h2.1, h1.1, List.drop_drop, hpow], fun hok => ?_⟩
      simp only [Bool.and_eq_true] at hok
      obtain ⟨hcap1, hmA1, hmB1, hmC1, hmD1⟩ := h1.2 hok.1
      obtain ⟨hcap2, hmA2, hmB2, hmC2, hmD2⟩ := h2.2 hok.2
      have hget_mid : ∀ t < 2 ^ d,
          qsMid.getD t (.mk 0 0 0 0) = qs.getD (2 ^ d + t) (.mk 0 0 0 0) := by
        intro t ht
        rw [h1.1, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
      have hsh_eq : ∀ x : ℕ, x <<< ((1 <<< d) * chBits) = x * (2 ^ chBits) ^ (2 ^ d) := by
        intro x
        rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm (2 ^ d) chBits, pow_mul]
      have hmerge_stream : ∀ cIdx : ℕ,
          (∑ t ∈ Finset.range (2 ^ d), quadStreamNat cIdx (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t) +
            ((∑ t ∈ Finset.range (2 ^ d), quadStreamNat cIdx (qsMid.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t) <<<
              ((1 <<< d) * chBits)) =
          ∑ t ∈ Finset.range (2 ^ (d + 1)),
            quadStreamNat cIdx (qs.getD t (.mk 0 0 0 0)) * (2 ^ chBits) ^ t := by
        intro cIdx
        rw [hsh_eq, hpow, Finset.sum_range_add, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [hget_mid t (Finset.mem_range.mp ht), mul_assoc, ← pow_add, add_comm t (2 ^ d)]
      refine ⟨fun t ht cIdx hcIdx => ?_, ?_, ?_, ?_, ?_⟩
      · by_cases hlt : t < 2 ^ d
        · exact hcap1 t hlt cIdx hcIdx
        · have hsub : t - 2 ^ d < 2 ^ d := by omega_safe
          have h := hcap2 (t - 2 ^ d) hsub cIdx hcIdx
          rw [hget_mid (t - 2 ^ d) hsub, show 2 ^ d + (t - 2 ^ d) = t by omega_safe] at h
          exact h
      · rw [hmA1, hmA2]; exact hmerge_stream 0
      · rw [hmB1, hmB2]; exact hmerge_stream 1
      · rw [hmC1, hmC2]; exact hmerge_stream 2
      · rw [hmD1, hmD2]; exact hmerge_stream 3



private def superGroupStream (c : ℕ) (g : SuperGroup32_272) : ℕ :=
  match c with
  | 0 => g.m0
  | 1 => g.m1
  | 2 => g.m2
  | _ => g.m3

private def superGroupValid (lookupFn : ℕ → ℕ × ℕ) (base : ℕ) (grp : SuperGroup32_272) : Prop :=
  ∃ qMin chLen : ℕ,
    qMin ≤ 368 ∧
    2 ≤ chLen ∧
    qMin + chLen ≤ 369 ∧
    grp.shBits = qMin * 272 ∧
    grp.chBits = chLen * 272 ∧
    grp.topShift31 = 31 * grp.chBits ∧
    grp.chMask = 2 ^ grp.chBits - 1 ∧
    ∀ c < 4,
      ∃ B : ℕ → ℕ,
        (∀ t < 32, B t < 2 ^ ((chLen - 2) * 272 + 68)) ∧
        (∀ t < 32,
          B t * (2 ^ 272) ^ qMin =
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c) * (2 ^ 272) ^ q) ∧
        superGroupStream c grp = ∑ t ∈ Finset.range 32, B t * (2 ^ grp.chBits) ^ t

private lemma popGroup_sound (lookupFn : ℕ → ℕ × ℕ) (xs : List (ℕ × ℕ)) (base : ℕ)
    (hxs : ∀ t < 32, xs.getD t (0, 0) = lookupFn (base + t))
    (hrows : ∀ t < 32,
      let r := lookupFn (base + t)
      r.1 ≤ 1472 ∧ r.2 < (2 ^ 68) ^ (1472 - r.1))
    (accA accB accC accD : ℕ) :
    let comb := repLimbMaskStrict 368 272 ((1 <<< 68) - 1)
    match pop32ToGroup comb xs accA accB accC accD with
    | .mk grp okGrp nA nB nC nD rem =>
        rem = xs.drop 32 ∧
        (okGrp = true →
          superGroupValid lookupFn base grp ∧
          nA = accA + ∑ t ∈ Finset.range 32,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + 0) * (2 ^ 272) ^ q ∧
          nB = accB + ∑ t ∈ Finset.range 32,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + 1) * (2 ^ 272) ^ q ∧
          nC = accC + ∑ t ∈ Finset.range 32,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + 2) * (2 ^ 272) ^ q ∧
          nD = accD + ∑ t ∈ Finset.range 32,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + 3) * (2 ^ 272) ^ q) := by
  intro comb
  dsimp only [pop32ToGroup]
  simp only [withStrictNat_eq]
  set qMin := minQList 32 368 xs
  have hqMin : qMin ≤ 368 := minQList_le 32 368 xs (le_refl _)
  have hcol := collectQuads_spec comb qMin 32 xs 0 0 0 0 0 true []
  rcases hc : collect32Quads comb qMin 32 xs 0 0 0 0 0 true [] with
    ⟨quads, mv, sA, sB, sC, sD, okQ, rem⟩
  rw [hc] at hcol
  rcases hcol with ⟨hquads_eq, hrem_eq, hokQ_imp, hsA, hsB, hsC, hsD⟩
  simp only [List.reverse_nil, List.nil_append, zero_add] at hquads_eq hsA hsB hsC hsD
  set chLen := findChLen272 mv
  have hchLen_ge : 2 ≤ chLen := findChLen_ge_two mv
  set chBits := chLen * 272
  set cap := 1 <<< ((chLen - 2) * 272 + 68)
  have hq_len : 2 ^ 5 ≤ quads.length := by
    rw [hquads_eq, List.length_map, List.length_ofFn]; decide
  have hpack := packQuadTree_spec chBits cap 5 quads hq_len
  rcases hp : packQuadTree chBits cap 5 quads with ⟨m0, m1, m2, m3, okCap, _⟩
  rw [hp] at hpack
  simp only [withStrictBool_eq, withStrictNat_eq]
  refine ⟨hrem_eq, fun hokAll => ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hokAll
  rcases hokAll with ⟨⟨hokQ, hokCap⟩, hqsum_le⟩
  obtain ⟨_, hq_rows⟩ := hokQ_imp hokQ
  obtain ⟨hcap_bd, hm0, hm1, hm2, hm3⟩ := hpack.2 hokCap
  have hquad_get : ∀ t < 32,
      quads.getD t (.mk 0 0 0 0) =
        splitRow68ToQuad272Rel comb qMin
          (lookupFn (base + t)).1 (lookupFn (base + t)).2 := by
    intro t ht
    rw [hquads_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_ofFn]
    simp only [ht, ↓reduceDIte, Option.map_some, Option.getD_some, hxs t ht]
  have hsplit_t : ∀ t < 32, ∀ c < 4,
      quadStreamNat c (quads.getD t (.mk 0 0 0 0)) * (2 ^ 272) ^ qMin =
        ∑ q ∈ Finset.range 368,
          lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c) * (2 ^ 272) ^ q := by
    intro t ht c hcIdx
    have hrv := hrows t ht
    have hok_t := hq_rows t ht
    rw [hxs t ht] at hok_t
    rw [hquad_get t ht]
    exact (splitRow_quad_sound qMin hqMin (lookupFn (base + t)) hrv.1 hrv.2 hok_t c hcIdx).2
  have hsh_pow : ∀ s : ℕ, (s <<< (qMin * 272)) = s * (2 ^ 272) ^ qMin := by
    intro s; rw [Nat.shiftLeft_eq, mul_comm qMin 272, pow_mul]
  have hcap_eq : cap = 2 ^ ((chLen - 2) * 272 + 68) := by
    dsimp only [cap]; rw [Nat.shiftLeft_eq, one_mul]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨qMin, chLen, hqMin, hchLen_ge, hqsum_le, rfl, rfl, rfl,
      by simp [Nat.shiftLeft_eq], fun c hcIdx => ?_⟩
    refine ⟨fun t => quadStreamNat c (quads.getD t (.mk 0 0 0 0)),
      fun t ht => hcap_eq ▸ hcap_bd t (by simpa using ht) c hcIdx,
      fun t ht => hsplit_t t ht c hcIdx, ?_⟩
    have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
    rcases this with rfl | rfl | rfl | rfl
    · simpa [superGroupStream] using hm0
    · simpa [superGroupStream] using hm1
    · simpa [superGroupStream] using hm2
    · simpa [superGroupStream] using hm3
  · rw [hsh_pow, hsA, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun t ht => ?_
    rwa [← hquads_eq]
  · rw [hsh_pow, hsB, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun t ht => ?_
    rwa [← hquads_eq]
  · rw [hsh_pow, hsC, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun t ht => ?_
    rwa [← hquads_eq]
  · rw [hsh_pow, hsD, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun t ht => ?_
    rwa [← hquads_eq]

private def superTileValid (b : ℕ) (tile : SuperTile32_272) : Prop :=
  superGroupValid lookupCarrierEven (32 * b) tile.ev ∧
  superGroupValid lookupCarrierOdd (32 * b) tile.od

private def dummySuperTile : SuperTile32_272 :=
  { ev := ⟨0,0,0,0,0,0,0,0⟩, od := ⟨0,0,0,0,0,0,0,0⟩ }

private lemma buildSuperTiles_chunk_sound :
    ∀ (cnt bBase : ℕ) (ges gos : List (ℕ × ℕ)) (okAcc : Bool)
      (se0 se1 se2 se3 so0 so1 so2 so3 : ℕ) (acc : List SuperTile32_272)
      {α : Type}
      (k : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α),
      (∀ i < 32 * cnt, ges.getD i (0, 0) = lookupCarrierEven (32 * bBase + i)) →
      (∀ i < 32 * cnt, gos.getD i (0, 0) = lookupCarrierOdd (32 * bBase + i)) →
      (okAcc = true →
        acc.length = bBase ∧
        (∀ b < bBase, superTileValid (bBase - 1 - b) (acc.getD b dummySuperTile)) ∧
        (∀ c < 4,
          (match c with | 0 => se0 | 1 => se1 | 2 => se2 | _ => se3) =
            ∑ idx ∈ Finset.range (32 * bBase),
              ∑ q ∈ Finset.range 368,
                lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c) * (2 ^ 272) ^ q) ∧
        (∀ c < 4,
          (match c with | 0 => so0 | 1 => so1 | 2 => so2 | _ => so3) =
            ∑ idx ∈ Finset.range (32 * bBase),
              ∑ q ∈ Finset.range 368,
                lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c) * (2 ^ 272) ^ q)) →
      ∃ tilesOut okOut nse0 nse1 nse2 nse3 nso0 nso1 nso2 nso3,
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
          ges gos okAcc se0 se1 se2 se3 so0 so1 so2 so3 acc k =
          k tilesOut okOut nse0 nse1 nse2 nse3 nso0 nso1 nso2 nso3 ∧
        (okOut = true →
          okAcc = true ∧
          tilesOut.length = bBase + cnt ∧
          (∀ b < bBase + cnt, superTileValid (bBase + cnt - 1 - b) (tilesOut.getD b dummySuperTile)) ∧
          (∀ c < 4,
            (match c with | 0 => nse0 | 1 => nse1 | 2 => nse2 | _ => nse3) =
              ∑ idx ∈ Finset.range (32 * (bBase + cnt)),
                ∑ q ∈ Finset.range 368,
                  lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c) * (2 ^ 272) ^ q) ∧
          (∀ c < 4,
            (match c with | 0 => nso0 | 1 => nso1 | 2 => nso2 | _ => nso3) =
              ∑ idx ∈ Finset.range (32 * (bBase + cnt)),
                ∑ q ∈ Finset.range 368,
                  lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c) * (2 ^ 272) ^ q)) := by
  obtain ⟨h511_e, h511_o, hgauss_all⟩ := lookupCarrier_certified
  have he_valid : ∀ idx, (lookupCarrierEven idx).1 ≤ 1472 ∧
      (lookupCarrierEven idx).2 < (2 ^ 68) ^ (1472 - (lookupCarrierEven idx).1) := by
    intro idx
    by_cases hlt : idx < 511
    · have hv := hgauss_all idx hlt; exact ⟨hv.2.1, hv.2.2.2.2.1⟩
    · have hge : 127 ≤ idx - 384 := by omega_safe
      have hlen : innerGaussEvenUpperCarrier68.length = 127 := rfl
      have hget : lookupCarrierEven idx = (0, 0) := by
        unfold lookupCarrierEven
        simp only [show ¬(idx < 128) by omega_safe, show ¬(idx < 256) by omega_safe,
          show ¬(idx < 384) by omega_safe, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega_safe : innerGaussEvenUpperCarrier68.length ≤ idx - 384)]
        rfl
      rw [hget]; exact ⟨by decide, by positivity⟩
  have ho_valid : ∀ idx, (lookupCarrierOdd idx).1 ≤ 1472 ∧
      (lookupCarrierOdd idx).2 < (2 ^ 68) ^ (1472 - (lookupCarrierOdd idx).1) := by
    intro idx
    by_cases hlt : idx < 511
    · have hv := hgauss_all idx hlt; exact ⟨hv.1 ▸ hv.2.1, hv.2.2.2.2.2.1⟩
    · have hge : 127 ≤ idx - 384 := by omega_safe
      have hlen : innerGaussOddUpperCarrier68.length = 127 := rfl
      have hget : lookupCarrierOdd idx = (0, 0) := by
        unfold lookupCarrierOdd
        simp only [show ¬(idx < 128) by omega_safe, show ¬(idx < 256) by omega_safe,
          show ¬(idx < 384) by omega_safe, ↓reduceIte, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by omega_safe : innerGaussOddUpperCarrier68.length ≤ idx - 384)]
        rfl
      rw [hget]; exact ⟨by decide, by positivity⟩
  intro cnt
  induction cnt with
  | zero =>
      intro bBase ges gos okAcc se0 se1 se2 se3 so0 so1 so2 so3 acc α k _ _ hinv
      refine ⟨acc, okAcc, se0, se1, se2, se3, so0, so1, so2, so3, rfl, fun hok => ?_⟩
      obtain ⟨h1, h2, h3, h4⟩ := hinv hok
      simpa using ⟨hok, h1, h2, h3, h4⟩
  | succ cnt ih =>
      intro bBase ges gos okAcc se0 se1 se2 se3 so0 so1 so2 so3 acc α k hges hgos hinv
      set comb := repLimbMaskStrict 368 272 ((1 <<< 68) - 1)
      dsimp only [build4SuperTilesCPS]
      have hpE := popGroup_sound lookupCarrierEven ges (32 * bBase)
        (fun t ht => hges t (by omega_safe)) (fun t _ => he_valid (32 * bBase + t)) se0 se1 se2 se3
      rcases hpe_eq : pop32ToGroup comb ges se0 se1 se2 se3 with
        ⟨grpE, okE, nse0, nse1, nse2, nse3, ges'⟩
      rw [hpe_eq] at hpE
      have hpO := popGroup_sound lookupCarrierOdd gos (32 * bBase)
        (fun t ht => hgos t (by omega_safe)) (fun t _ => ho_valid (32 * bBase + t)) so0 so1 so2 so3
      rcases hpo_eq : pop32ToGroup comb gos so0 so1 so2 so3 with
        ⟨grpO, okO, nso0, nso1, nso2, nso3, gos'⟩
      rw [hpo_eq] at hpO
      simp only [withStrictBool_eq]
      have hges' : ∀ i < 32 * cnt, ges'.getD i (0, 0) = lookupCarrierEven (32 * (bBase + 1) + i) := by
        intro i hi
        rw [hpE.1, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
          hges (32 + i) (by omega_safe)]
        congr 1; ring
      have hgos' : ∀ i < 32 * cnt, gos'.getD i (0, 0) = lookupCarrierOdd (32 * (bBase + 1) + i) := by
        intro i hi
        rw [hpO.1, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD,
          hgos (32 + i) (by omega_safe)]
        congr 1; ring
      have hnext_inv : (okAcc && okE && okO) = true →
          ({ ev := grpE, od := grpO } :: acc).length = bBase + 1 ∧
          (∀ b < bBase + 1, superTileValid (bBase + 1 - 1 - b)
            (({ ev := grpE, od := grpO } :: acc).getD b dummySuperTile)) ∧
          (∀ c < 4,
            (match c with | 0 => nse0 | 1 => nse1 | 2 => nse2 | _ => nse3) =
              ∑ idx ∈ Finset.range (32 * (bBase + 1)),
                ∑ q ∈ Finset.range 368,
                  lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c) * (2 ^ 272) ^ q) ∧
          (∀ c < 4,
            (match c with | 0 => nso0 | 1 => nso1 | 2 => nso2 | _ => nso3) =
              ∑ idx ∈ Finset.range (32 * (bBase + 1)),
                ∑ q ∈ Finset.range 368,
                  lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c) * (2 ^ 272) ^ q) := by
        intro hok3
        simp only [Bool.and_eq_true] at hok3
        rcases hok3 with ⟨⟨hokA, hokE⟩, hokO⟩
        obtain ⟨hlenA, htilesA, hseA, hsoA⟩ := hinv hokA
        obtain ⟨hgE, hnse0, hnse1, hnse2, hnse3⟩ := hpE.2 hokE
        obtain ⟨hgO, hnso0, hnso1, hnso2, hnso3⟩ := hpO.2 hokO
        refine ⟨by simp [hlenA], fun b hb => ?_, fun c hc => ?_, fun c hc => ?_⟩
        · rcases b with _ | b
          · simp [superTileValid, hgE, hgO]
          · simp only [List.getD_cons_succ]
            have h := htilesA b (by omega_safe)
            have hidx : bBase + 1 - 1 - (b + 1) = bBase - 1 - b := by omega_safe
            rwa [hidx]
        · have hsplit : 32 * (bBase + 1) = 32 * bBase + 32 := by ring
          rw [hsplit, Finset.sum_range_add]
          have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
          rcases this with rfl | rfl | rfl | rfl
          · rw [hnse0, hseA 0 (by decide)]
          · rw [hnse1, hseA 1 (by decide)]
          · rw [hnse2, hseA 2 (by decide)]
          · rw [hnse3, hseA 3 (by decide)]
        · have hsplit : 32 * (bBase + 1) = 32 * bBase + 32 := by ring
          rw [hsplit, Finset.sum_range_add]
          have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
          rcases this with rfl | rfl | rfl | rfl
          · rw [hnso0, hsoA 0 (by decide)]
          · rw [hnso1, hsoA 1 (by decide)]
          · rw [hnso2, hsoA 2 (by decide)]
          · rw [hnso3, hsoA 3 (by decide)]
      obtain ⟨tilesOut, okOut, o0, o1, o2, o3, p0, p1, p2, p3, heq, hout⟩ :=
        ih (bBase + 1) ges' gos' (okAcc && okE && okO)
          nse0 nse1 nse2 nse3 nso0 nso1 nso2 nso3
          ({ ev := grpE, od := grpO } :: acc) k hges' hgos' hnext_inv
      refine ⟨tilesOut, okOut, o0, o1, o2, o3, p0, p1, p2, p3, heq, fun hokOut => ?_⟩
      obtain ⟨hok3, hlenO, htilesO, hseO, hsoO⟩ := hout hokOut
      simp only [Bool.and_eq_true] at hok3
      have hadd : bBase + 1 + cnt = bBase + (cnt + 1) := by omega_safe
      rw [hadd] at hlenO htilesO hseO hsoO
      exact ⟨hok3.1.1, hlenO, htilesO, hseO, hsoO⟩

private lemma mkInnerFastStage_tiles_sound (mBuf depthL e1Twos321 : ℕ) :
    let fst := mkInnerFastStageVal mBuf depthL e1Twos321
    fst.base = mkInnerPowerStageCPS mBuf depthL e1Twos321 id ∧
    fst.rev512_160 = mkRev512Steps160 ∧
    fst.rev2048_192 = mkRev2048Steps192 ∧
    fst.rep368_272_b190 = repLimbMaskStrict 368 272 (1 <<< 190) ∧
    fst.exp272To768 = mkExpandStrideSteps 9 272 768 ∧
    fst.g0P = 2 ^ 64 ∧
    fst.limbMask192 = 2 ^ 192 - 1 ∧
    fst.rep1472_192_m40 = repLimbMaskStrict 1472 192 ((1 <<< 40) - 1) ∧
    (fst.tilesOk = true →
      fst.tiles16.length = 16 ∧
      (∀ b < 16, superTileValid b (fst.tiles16.getD b dummySuperTile)) ∧
      (∀ c < 4,
        (match c with
          | 0 => fst.biasE0 | 1 => fst.biasE1 | 2 => fst.biasE2 | _ => fst.biasE3) =
          (2 ^ 72) * ∑ idx ∈ Finset.range 512,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c) * (2 ^ 272) ^ q) ∧
      (∀ c < 4,
        (match c with
          | 0 => fst.biasO0 | 1 => fst.biasO1 | 2 => fst.biasO2 | _ => fst.biasO3) =
          (2 ^ 72) * ∑ idx ∈ Finset.range 512,
            ∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c) * (2 ^ 272) ^ q)) := by
  dsimp only [mkInnerFastStageVal, mkInnerFastStageCPS]
  set base0 := mkInnerPowerStageCPS mBuf depthL e1Twos321 id
  have hmk_eq : ∀ {α : Type} (f : InnerPowerStage → α),
      mkInnerPowerStageCPS mBuf depthL e1Twos321 f = f base0 := by
    intro α f
    dsimp only [base0, mkInnerPowerStageCPS]
    simp only [withStrictNat_eq]
  rw [hmk_eq]
  simp only [withStrictNat_eq, withStrictBool_eq, withStrictSwarSumSpec_eq,
    withStrictTripleList_eq, withStrictPairList_eq]
  have hc1 := buildSuperTiles_chunk_sound 4 0
    innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
    (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
      build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
        fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
          innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
          fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
          build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
            innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
            fun t4 tilesOk se0 se1 se2 se3 so0 so1 so2 so3 =>
            (t4, tilesOk, se0, se1, se2, se3, so0, so1, so2, so3))
    (fun i hi => by unfold lookupCarrierEven; simp [show i < 128 by omega_safe])
    (fun i hi => by unfold lookupCarrierOdd; simp [show i < 128 by omega_safe])
    (fun _ => ⟨rfl, fun _ h => by omega_safe, fun c _ => by cases c with | zero => rfl | succ c => cases c with | zero => rfl | succ c => cases c <;> rfl,
      fun c _ => by cases c with | zero => rfl | succ c => cases c with | zero => rfl | succ c => cases c <;> rfl⟩)
  obtain ⟨t1, ok1, se10, se11, se12, se13, so10, so11, so12, so13, heq1, hout1⟩ := hc1
  have hc2 := buildSuperTiles_chunk_sound 4 4
    innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1
    se10 se11 se12 se13 so10 so11 so12 so13 t1
    (fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
      build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
        fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
          innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
          fun t4 tilesOk se0 se1 se2 se3 so0 so1 so2 so3 =>
          (t4, tilesOk, se0, se1, se2, se3, so0, so1, so2, so3))
    (fun i hi => by
      unfold lookupCarrierEven
      simp [show ¬(128 + i < 128) by omega_safe, show 128 + i < 256 by omega_safe])
    (fun i hi => by
      unfold lookupCarrierOdd
      simp [show ¬(128 + i < 128) by omega_safe, show 128 + i < 256 by omega_safe])
    (fun hok1 => by
      obtain ⟨_, h1, h2, h3, h4⟩ := hout1 hok1
      simpa using ⟨h1, h2, h3, h4⟩)
  obtain ⟨t2, ok2, se20, se21, se22, se23, so20, so21, so22, so23, heq2, hout2⟩ := hc2
  have hc3 := buildSuperTiles_chunk_sound 4 8
    innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2
    se20 se21 se22 se23 so20 so21 so22 so23 t2
    (fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
      build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
        fun t4 tilesOk se0 se1 se2 se3 so0 so1 so2 so3 =>
        (t4, tilesOk, se0, se1, se2, se3, so0, so1, so2, so3))
    (fun i hi => by
      unfold lookupCarrierEven
      simp [show ¬(256 + i < 128) by omega_safe, show ¬(256 + i < 256) by omega_safe,
        show 256 + i < 384 by omega_safe])
    (fun i hi => by
      unfold lookupCarrierOdd
      simp [show ¬(256 + i < 128) by omega_safe, show ¬(256 + i < 256) by omega_safe,
        show 256 + i < 384 by omega_safe])
    (fun hok2 => by
      obtain ⟨_, h1, h2, h3, h4⟩ := hout2 hok2
      simpa using ⟨h1, h2, h3, h4⟩)
  obtain ⟨t3, ok3, se30, se31, se32, se33, so30, so31, so32, so33, heq3, hout3⟩ := hc3
  have hc4 := buildSuperTiles_chunk_sound 4 12
    innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3
    se30 se31 se32 se33 so30 so31 so32 so33 t3
    (fun t4 tilesOk se0 se1 se2 se3 so0 so1 so2 so3 =>
      (t4, tilesOk, se0, se1, se2, se3, so0, so1, so2, so3))
    (fun i hi => by
      unfold lookupCarrierEven
      simp [show ¬(384 + i < 128) by omega_safe, show ¬(384 + i < 256) by omega_safe,
        show ¬(384 + i < 384) by omega_safe])
    (fun i hi => by
      unfold lookupCarrierOdd
      simp [show ¬(384 + i < 128) by omega_safe, show ¬(384 + i < 256) by omega_safe,
        show ¬(384 + i < 384) by omega_safe])
    (fun hok3 => by
      obtain ⟨_, h1, h2, h3, h4⟩ := hout3 hok3
      simpa using ⟨h1, h2, h3, h4⟩)
  obtain ⟨t4, ok4, se40, se41, se42, se43, so40, so41, so42, so43, heq4, hout4⟩ := hc4
  -- Lift the continuation out of `(t4, ok4, ...)` using CPS polymorphism of `build4SuperTilesCPS`!
  have hbuild_poly : ∀ {α : Type}
      (k : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α),
      build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
        innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
        (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
          build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
            innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
            fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
            build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
              innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
              fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
              build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
                k) =
      k t4 ok4 se40 se41 se42 se43 so40 so41 so42 so43 := by
    intro α k
    have hnat : ∀ (cnt : ℕ) (ges gos : List (ℕ × ℕ)) (okA : Bool)
        (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (ac : List SuperTile32_272)
        (f : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → α),
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
          ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac f =
        let r := build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
          ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac
          (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9))
        f r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
          r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2 := by
      intro cnt
      induction cnt with
      | zero => intros; rfl
      | succ cnt ih =>
          intro ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac f
          dsimp only [build4SuperTilesCPS]
          rcases pop32ToGroup (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) ges a0 a1 a2 a3 with
            ⟨gE, oE, na0, na1, na2, na3, gs'⟩
          rcases pop32ToGroup (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) gos b0 b1 b2 b3 with
            ⟨gO, oO, nb0, nb1, nb2, nb3, go'⟩
          simp only [withStrictBool_eq]
          exact ih gs' go' _ _ _ _ _ _ _ _ _ _ f
    have h4tuple :
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
          innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
          (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
            build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
              innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
              fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
              build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
                fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
                build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
                  (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9))) =
        (t4, ok4, se40, se41, se42, se43, so40, so41, so42, so43) := by
      rw [heq1, heq2, heq3, heq4]
    clear hnat
    have h_gen : ∀ {β : Type} (g : (List SuperTile32_272 × Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) → β),
        build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
          innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
          (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
            build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
              innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
              fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
              build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
                fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
                build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                  innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
                  (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => g (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9))) =
        g (t4, ok4, se40, se41, se42, se43, so40, so41, so42, so43) := by
      intro β g
      have hcomm : ∀ (cnt : ℕ) (ges gos : List (ℕ × ℕ)) (okA : Bool)
          (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ) (ac : List SuperTile32_272)
          (f : List SuperTile32_272 → Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ →
            (List SuperTile32_272 × Bool × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)),
          build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
            ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac
            (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => g (f x0 x1 x2 x3 x4 x5 x6 x7 x8 x9)) =
          g (build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
            ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac f) := by
        intro cnt
        induction cnt with
        | zero => intros; rfl
        | succ cnt ih =>
            intro ges gos okA a0 a1 a2 a3 b0 b1 b2 b3 ac f
            dsimp only [build4SuperTilesCPS]
            rcases pop32ToGroup (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) ges a0 a1 a2 a3 with
              ⟨gE, oE, na0, na1, na2, na3, gs'⟩
            rcases pop32ToGroup (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) gos b0 b1 b2 b3 with
              ⟨gO, oO, nb0, nb1, nb2, nb3, go'⟩
            simp only [withStrictBool_eq]
            exact ih gs' go' _ _ _ _ _ _ _ _ _ _ f
      -- Push `g` outside the 4 nested `build4SuperTilesCPS` calls!
      have hs1 := hcomm 4 innerGaussEvenSubharmonic68 innerGaussOddSubharmonic68 true 0 0 0 0 0 0 0 0 []
        (fun t1 ok1 se0 se1 se2 se3 so0 so1 so2 so3 =>
          build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
            innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68 ok1 se0 se1 se2 se3 so0 so1 so2 so3 t1
            fun t2 ok2 se0 se1 se2 se3 so0 so1 so2 so3 =>
            build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
              innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68 ok2 se0 se1 se2 se3 so0 so1 so2 so3 t2
              fun t3 ok3 se0 se1 se2 se3 so0 so1 so2 so3 =>
              build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) 4
                innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68 ok3 se0 se1 se2 se3 so0 so1 so2 so3 t3
                (fun x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 => (x0, x1, x2, x3, x4, x5, x6, x7, x8, x9)))
      rw [← h4tuple, ← hs1]
      congr 1; ext t1' ok1' a0' a1' a2' a3' b0' b1' b2' b3'
      rw [← hcomm 4 innerGaussEvenLowerCarrier68 innerGaussOddLowerCarrier68]
      congr 1; ext t2' ok2' c0' c1' c2' c3' d0' d1' d2' d3'
      rw [← hcomm 4 innerGaussEvenMidCarrier68 innerGaussOddMidCarrier68]
      congr 1; ext t3' ok3' e0' e1' e2' e3' f0' f1' f2' f3'
      rw [← hcomm 4 innerGaussEvenUpperCarrier68 innerGaussOddUpperCarrier68]
    exact h_gen (fun r => k r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1
      r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2)
  rw [hbuild_poly]
  simp only [strictRevSuperTilesCPS_eq, List.append_nil, withStrictNat_eq]
  refine ⟨by cases base0; rfl, rfl, rfl, rfl, rfl,
    by simp [Nat.shiftLeft_eq], by simp [Nat.shiftLeft_eq], rfl, fun hok4 => ?_⟩
  obtain ⟨_, hlen4, htiles4, hse4, hso4⟩ := hout4 hok4
  have hsh72 : ∀ s : ℕ, s <<< 72 = 2 ^ 72 * s := by
    intro s; rw [Nat.shiftLeft_eq, mul_comm]
  refine ⟨by simp [hlen4], fun b hb => ?_, fun c hc => ?_, fun c hc => ?_⟩
  · have hrev_get : t4.reverse.getD b dummySuperTile = t4.getD (15 - b) dummySuperTile := by
      have hlen_t4 : t4.length = 16 := hlen4
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega_safe)]
      congr 2; omega_safe
    rw [hrev_get]
    have h := htiles4 (15 - b) (by omega_safe)
    simpa [show 12 + 4 - 1 - (15 - b) = b by omega_safe] using h
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
    rcases this with rfl | rfl | rfl | rfl
    · rw [hsh72, hse4 0 (by decide)]
    · rw [hsh72, hse4 1 (by decide)]
    · rw [hsh72, hse4 2 (by decide)]
    · rw [hsh72, hse4 3 (by decide)]
  · have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
    rcases this with rfl | rfl | rfl | rfl
    · rw [hsh72, hso4 0 (by decide)]
    · rw [hsh72, hso4 1 (by decide)]
    · rw [hsh72, hso4 2 (by decide)]
    · rw [hsh72, hso4 3 (by decide)]

private lemma peelOneMode_sound (uHi uLo : ℕ)
    (hHi : (biasedLimbInner uHi 0).natAbs < 2 ^ 71)
    (hLo : (biasedLimbInner uLo 0).natAbs < 2 ^ 71) :
    let cP := biasedLimbInner uHi 0
    let cN := biasedLimbInner uLo 0
    match peelOneMode160 ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) uHi uLo with
    | .mk cB sB csAbs uHi' uLo' =>
        uHi' = uHi / 2 ^ 160 ∧
        uLo' = uLo / 2 ^ 160 ∧
        cB < 2 ^ 73 ∧
        sB < 2 ^ 73 ∧
        (cB : ℤ) = cP + cN + 2 ^ 72 ∧
        (sB : ℤ) = cP - cN + 2 ^ 72 ∧
        csAbs = (cP + cN).natAbs + (cP - cN).natAbs := by
  dsimp only [peelOneMode160, biasedLimbInner] at hHi hLo ⊢
  simp only [withStrictNat_eq]
  have hm160 : (1 <<< 160) - 1 = 2 ^ 160 - 1 := by decide
  have hb159 : (1 <<< 159 : ℕ) = 2 ^ 159 := by decide
  have hb72 : (1 <<< 72 : ℕ) = 2 ^ 72 := by decide
  rw [hm160, hb159, hb72, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one,
    nat_shiftRight_eq_div_pow, nat_shiftRight_eq_div_pow]
  have hP0 : uHi % 2 ^ 160 = natLimb 160 uHi 0 := by unfold natLimb; simp
  have hN0 : uLo % 2 ^ 160 = natLimb 160 uLo 0 := by unfold natLimb; simp
  rw [hP0, hN0]
  set vP := natLimb 160 uHi 0
  set vN := natLimb 160 uLo 0
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · omega_safe
  · omega_safe
  · omega_safe
  · omega_safe
  · split_ifs <;> omega_safe

private lemma natLimb_div_pow_mul (w u k i : ℕ) :
    natLimb w (u / (2 ^ w) ^ k) i = natLimb w u (k + i) := by
  unfold natLimb
  rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add]
  congr 2; ring

private lemma peelRevTree_sound (eChBits oChBits : ℕ) (he : 0 < eChBits) (ho : 0 < oChBits) :
    ∀ (d uHi uLo : ℕ),
      (∀ t < 2 ^ d,
        (biasedLimbInner uHi t).natAbs < 2 ^ 71 ∧
        (biasedLimbInner uLo t).natAbs < 2 ^ 71) →
      match peelRevTree ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) eChBits oChBits d uHi uLo with
      | .mk cRev sRev csSum uHiOut uLoOut =>
          uHiOut = uHi / (2 ^ 160) ^ (2 ^ d) ∧
          uLoOut = uLo / (2 ^ 160) ^ (2 ^ d) ∧
          csSum = ∑ t ∈ Finset.range (2 ^ d),
            ((biasedLimbInner uHi t + biasedLimbInner uLo t).natAbs +
              (biasedLimbInner uHi t - biasedLimbInner uLo t).natAbs) ∧
          ∃ (cArr sArr : ℕ → ℕ),
            (∀ t < 2 ^ d, cArr t < 2 ^ 73 ∧ sArr t < 2 ^ 73 ∧
              (cArr t : ℤ) = biasedLimbInner uHi t + biasedLimbInner uLo t + 2 ^ 72 ∧
              (sArr t : ℤ) = biasedLimbInner uHi t - biasedLimbInner uLo t + 2 ^ 72) ∧
            cRev = ∑ i ∈ Finset.range (2 ^ d), cArr (2 ^ d - 1 - i) * (2 ^ eChBits) ^ i ∧
            sRev = ∑ i ∈ Finset.range (2 ^ d), sArr (2 ^ d - 1 - i) * (2 ^ oChBits) ^ i := by
  intro d
  induction d with
  | zero =>
      intro uHi uLo hbd
      dsimp only [peelRevTree]
      obtain ⟨hHi0, hLo0⟩ := hbd 0 (by decide)
      have hp := peelOneMode_sound uHi uLo hHi0 hLo0
      rcases hpeel : peelOneMode160 ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) uHi uLo with
        ⟨cB, sB, csAbs, uHi', uLo'⟩
      rw [hpeel] at hp
      rcases hp with ⟨huH, huL, hcB_lt, hsB_lt, hcB_z, hsB_z, hcs⟩
      simp only [Nat.pow_zero, pow_one, Finset.range_one, Finset.sum_singleton, Nat.sub_self, mul_one]
      refine ⟨huH, huL, hcs, fun _ => cB, fun _ => sB, fun t ht => ?_, rfl, rfl⟩
      rcases Nat.lt_one_iff.mp ht with rfl
      exact ⟨hcB_lt, hsB_lt, hcB_z, hsB_z⟩
  | succ d ih =>
      intro uHi uLo hbd
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
      dsimp only [peelRevTree]
      have h1 := ih uHi uLo (fun t ht => hbd t (by omega_safe))
      rcases hp1 : peelRevTree ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) eChBits oChBits d uHi uLo with
        ⟨cLo, sLo, aLo, uHiMid, uLoMid⟩
      rw [hp1] at h1
      rcases h1 with ⟨hHiM, hLoM, haLo, cArr1, sArr1, hArr1, hcLo, hsLo⟩
      have hmid_limb : ∀ t,
          biasedLimbInner uHiMid t = biasedLimbInner uHi (2 ^ d + t) ∧
          biasedLimbInner uLoMid t = biasedLimbInner uLo (2 ^ d + t) := by
        intro t
        dsimp only [biasedLimbInner]
        rw [hHiM, hLoM, natLimb_div_pow_mul, natLimb_div_pow_mul]
        exact ⟨rfl, rfl⟩
      have h2 := ih uHiMid uLoMid (fun t ht => by
        rw [(hmid_limb t).1, (hmid_limb t).2]
        exact hbd (2 ^ d + t) (by omega_safe))
      rcases hp2 : peelRevTree ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) eChBits oChBits d uHiMid uLoMid with
        ⟨cHi, sHi, aHi, uHiOut, uLoOut⟩
      rw [hp2] at h2
      rcases h2 with ⟨hHiO, hLoO, haHi, cArr2, sArr2, hArr2, hcHi, hsHi⟩
      simp only [withStrictNat_eq]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hHiO, hHiM, Nat.div_div_eq_div_mul, ← pow_add, ← hpow]
      · rw [hLoO, hLoM, Nat.div_div_eq_div_mul, ← pow_add, ← hpow]
      · rw [haLo, haHi, hpow, Finset.sum_range_add]
        congr 1
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [(hmid_limb t).1, (hmid_limb t).2]
      · let cArr : ℕ → ℕ := fun t => if t < 2 ^ d then cArr1 t else cArr2 (t - 2 ^ d)
        let sArr : ℕ → ℕ := fun t => if t < 2 ^ d then sArr1 t else sArr2 (t - 2 ^ d)
        refine ⟨cArr, sArr, fun t ht => ?_, ?_, ?_⟩
        · dsimp only [cArr, sArr]
          by_cases hlt : t < 2 ^ d
          · simp only [hlt, ↓reduceIte]; exact hArr1 t hlt
          · simp only [hlt, ↓reduceIte]
            have hsub : t - 2 ^ d < 2 ^ d := by omega_safe
            obtain ⟨hA, hB, hC, hD⟩ := hArr2 (t - 2 ^ d) hsub
            rw [(hmid_limb (t - 2 ^ d)).1, (hmid_limb (t - 2 ^ d)).2,
              show 2 ^ d + (t - 2 ^ d) = t by omega_safe] at hC hD
            exact ⟨hA, hB, hC, hD⟩
        · have hsh : cLo <<< ((1 <<< d) * eChBits) = cLo * (2 ^ eChBits) ^ (2 ^ d) := by
            rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm (2 ^ d) eChBits, pow_mul]
          rw [hsh, hcHi, hcLo, hpow, Finset.sum_range_add, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi_lt := Finset.mem_range.mp hi
            dsimp only [cArr]
            have hge : ¬(2 ^ d + 2 ^ d - 1 - i < 2 ^ d) := by omega_safe
            simp only [hge, ↓reduceIte, show 2 ^ d + 2 ^ d - 1 - i - 2 ^ d = 2 ^ d - 1 - i by omega_safe]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi_lt := Finset.mem_range.mp hi
            dsimp only [cArr]
            have hlt : 2 ^ d + 2 ^ d - 1 - (2 ^ d + i) < 2 ^ d := by omega_safe
            simp only [hlt, ↓reduceIte, show 2 ^ d + 2 ^ d - 1 - (2 ^ d + i) = 2 ^ d - 1 - i by omega_safe]
            rw [mul_assoc, ← pow_add, add_comm i (2 ^ d)]
        · have hsh : sLo <<< ((1 <<< d) * oChBits) = sLo * (2 ^ oChBits) ^ (2 ^ d) := by
            rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, mul_comm (2 ^ d) oChBits, pow_mul]
          rw [hsh, hsHi, hsLo, hpow, Finset.sum_range_add, Finset.sum_mul]
          congr 1
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi_lt := Finset.mem_range.mp hi
            dsimp only [sArr]
            have hge : ¬(2 ^ d + 2 ^ d - 1 - i < 2 ^ d) := by omega_safe
            simp only [hge, ↓reduceIte, show 2 ^ d + 2 ^ d - 1 - i - 2 ^ d = 2 ^ d - 1 - i by omega_safe]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hi_lt := Finset.mem_range.mp hi
            dsimp only [sArr]
            have hlt : 2 ^ d + 2 ^ d - 1 - (2 ^ d + i) < 2 ^ d := by omega_safe
            simp only [hlt, ↓reduceIte, show 2 ^ d + 2 ^ d - 1 - (2 ^ d + i) = 2 ^ d - 1 - i by omega_safe]
            rw [mul_assoc, ← pow_add, add_comm i (2 ^ d)]

private lemma addSuperProdShifted_sound (lookupFn : ℕ → ℕ × ℕ) (base : ℕ)
    (grp : SuperGroup32_272) (hgrp : superGroupValid lookupFn base grp)
    (A : ℕ → ℕ) (hA : ∀ t < 32, A t < 2 ^ 73)
    (mul : ℕ) (hmul : mul = ∑ i ∈ Finset.range 32, A (31 - i) * (2 ^ grp.chBits) ^ i)
    (c : ℕ) (hc : c < 4) (acc : ℕ) :
    addSuperProdShifted grp.shBits grp.topShift31 grp.chMask acc mul (superGroupStream c grp) =
      acc + ∑ q ∈ Finset.range 368,
        (∑ t ∈ Finset.range 32, A t * lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c)) *
          (2 ^ 272) ^ q := by
  rcases hgrp with ⟨qMin, chLen, _, hchLen_ge, _, hsh, hch, hts, hcm, hstreams⟩
  obtain ⟨B, hB_cap, hB_poly, hmat_eq⟩ := hstreams c hc
  unfold addSuperProdShifted
  have hgoal_rhs :
      (∑ q ∈ Finset.range 368,
        (∑ t ∈ Finset.range 32, A t * lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c)) *
          (2 ^ 272) ^ q) =
      (∑ t ∈ Finset.range 32, A t * B t) * (2 ^ 272) ^ qMin := by
    calc (∑ q ∈ Finset.range 368,
          (∑ t ∈ Finset.range 32, A t * lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c)) *
            (2 ^ 272) ^ q)
        = ∑ t ∈ Finset.range 32,
            A t * (∑ q ∈ Finset.range 368,
              lookupGaussRowPacked (lookupFn (base + t)) (4 * q + c) * (2 ^ 272) ^ q) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ t ∈ Finset.range 32, A t * (B t * (2 ^ 272) ^ qMin) := by
          refine Finset.sum_congr rfl fun t ht => by rw [hB_poly t (Finset.mem_range.mp ht)]
      _ = (∑ t ∈ Finset.range 32, A t * B t) * (2 ^ 272) ^ qMin := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun t _ => by ring
  rw [hgoal_rhs]
  by_cases hmz : superGroupStream c grp = 0
  · have hm_beq : (superGroupStream c grp == 0) = true := beq_iff_eq.mpr hmz
    simp only [hm_beq, ↓reduceIte]
    rw [hmz] at hmat_eq
    have hB_zero : ∀ t < 32, B t = 0 := by
      intro t ht
      have hle := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr ht)
        (f := fun t => B t * (2 ^ grp.chBits) ^ t)
      rw [← hmat_eq] at hle
      have hpos : 0 < (2 ^ grp.chBits) ^ t := by positivity
      exact (mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle)).resolve_right (ne_of_gt hpos)
    have hdot_zero : ∑ t ∈ Finset.range 32, A t * B t = 0 :=
      Finset.sum_eq_zero fun t ht => by rw [hB_zero t (Finset.mem_range.mp ht), mul_zero]
    rw [hdot_zero, zero_mul, add_zero]
  · have hm_beq : (superGroupStream c grp == 0) = false := beq_eq_false_iff_ne.mpr hmz
    simp only [hm_beq, Bool.false_eq_true, ↓reduceIte]
    congr 1
    have hEw : 5 < grp.chBits := by rw [hch]; omega_safe
    have hAB : ∀ i < 32, ∀ j < 32, A i * B j < 2 ^ (grp.chBits - 5) := by
      intro i hi j hj
      calc A i * B j
          < 2 ^ 73 * 2 ^ ((chLen - 2) * 272 + 68) :=
            Nat.mul_lt_mul'' (hA i hi) (hB_cap j hj)
        _ = 2 ^ ((chLen - 2) * 272 + 141) := by rw [← pow_add]; congr 1; omega_safe
        _ ≤ 2 ^ (grp.chBits - 5) := by
            refine Nat.pow_le_pow_right (by decide) ?_
            rw [hch]; omega_safe
    have hlimb_extract :
        (((mul * superGroupStream c grp) >>> grp.topShift31) &&& grp.chMask) =
          natLimb grp.chBits (mul * superGroupStream c grp) 31 := by
      unfold natLimb
      rw [hts, hcm, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
    rw [hlimb_extract, hmul, hmat_eq,
      kroneckerRevDot_eq 32 5 grp.chBits (by decide) (by decide) hEw A B hAB,
      Nat.shiftLeft_eq, hsh, mul_comm qMin 272, pow_mul]

private lemma contractSuperTiles_sound :
    ∀ (bRem bBase : ℕ) (ts : List SuperTile32_272) (uHi uLo : ℕ)
      (ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS : ℕ)
      (uHiOrig uLoOrig : ℕ),
      bBase + bRem = 16 →
      ts.length = bRem →
      (∀ i < bRem, superTileValid (bBase + i) (ts.getD i dummySuperTile)) →
      uHi = uHiOrig / (2 ^ 160) ^ (32 * bBase) →
      uLo = uLoOrig / (2 ^ 160) ^ (32 * bBase) →
      (∀ idx < 512,
        (biasedLimbInner uHiOrig idx).natAbs < 2 ^ 71 ∧
        (biasedLimbInner uLoOrig idx).natAbs < 2 ^ 71) →
      (∀ c < 4,
        (match c with | 0 => ae0 | 1 => ae1 | 2 => ae2 | _ => ae3) =
          ∑ q ∈ Finset.range 368,
            (∑ idx ∈ Finset.range (32 * bBase),
              (biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c)) * (2 ^ 272) ^ q) →
      (∀ c < 4,
        (match c with | 0 => ao0 | 1 => ao1 | 2 => ao2 | _ => ao3) =
          ∑ q ∈ Finset.range 368,
            (∑ idx ∈ Finset.range (32 * bBase),
              (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c)) * (2 ^ 272) ^ q) →
      sCS = ∑ idx ∈ Finset.range (32 * bBase),
        ((biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx).natAbs +
          (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx).natAbs) →
      match contractSuperTiles16 ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) ts uHi uLo
          ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS with
      | .mk fe0 fe1 fe2 fe3 fo0 fo1 fo2 fo3 fsCS =>
          fsCS = ∑ idx ∈ Finset.range 512,
            ((biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx).natAbs +
              (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx).natAbs) ∧
          (∀ c < 4,
            (match c with | 0 => fe0 | 1 => fe1 | 2 => fe2 | _ => fe3) =
              ∑ q ∈ Finset.range 368,
                (∑ idx ∈ Finset.range 512,
                  (biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                    lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c)) * (2 ^ 272) ^ q) ∧
          (∀ c < 4,
            (match c with | 0 => fo0 | 1 => fo1 | 2 => fo2 | _ => fo3) =
              ∑ q ∈ Finset.range 368,
                (∑ idx ∈ Finset.range 512,
                  (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                    lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c)) * (2 ^ 272) ^ q) := by
  intro bRem
  induction bRem with
  | zero =>
      intro bBase ts uHi uLo ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS uHiOrig uLoOrig
        hsum hlen _ _ _ _ hae hao hcs
      cases ts with
      | nil =>
          have hb : bBase = 16 := by omega_safe
          subst hb
          simpa [contractSuperTiles16] using ⟨hcs, hae, hao⟩
      | cons _ _ => simp at hlen
  | succ bRem ih =>
      intro bBase ts uHi uLo ae0 ae1 ae2 ae3 ao0 ao1 ao2 ao3 sCS uHiOrig uLoOrig
        hsum hlen htiles huH huL hbd hae hao hcs
      cases ts with
      | nil => simp at hlen
      | cons tile ts =>
          rcases tile with ⟨grpE, grpO⟩
          have htile0 := htiles 0 (by omega_safe)
          simp only [Nat.add_zero, List.getD_cons_zero] at htile0
          obtain ⟨hgE, hgO⟩ := htile0
          have hech_pos : 0 < grpE.chBits := by
            rcases hgE with ⟨_, chL, _, hge2, _, _, hch, _⟩; rw [hch]; omega_safe
          have hoch_pos : 0 < grpO.chBits := by
            rcases hgO with ⟨_, chL, _, hge2, _, _, hch, _⟩; rw [hch]; omega_safe
          have hlimb_shift : ∀ t,
              biasedLimbInner uHi t = biasedLimbInner uHiOrig (32 * bBase + t) ∧
              biasedLimbInner uLo t = biasedLimbInner uLoOrig (32 * bBase + t) := by
            intro t
            dsimp only [biasedLimbInner]
            rw [huH, huL, natLimb_div_pow_mul, natLimb_div_pow_mul]
            exact ⟨rfl, rfl⟩
          have hpeel := peelRevTree_sound grpE.chBits grpO.chBits hech_pos hoch_pos 5 uHi uLo
            (fun t ht => by
              rw [(hlimb_shift t).1, (hlimb_shift t).2]
              exact hbd (32 * bBase + t) (by show 32 * bBase + t < 512; omega_safe))
          rcases grpE with ⟨esh, ech, ets31, ecm, em0, em1, em2, em3⟩
          rcases grpO with ⟨osh, och, ots31, ocm, om0, om1, om2, om3⟩
          dsimp only [contractSuperTiles16]
          rcases hp : peelRevTree ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72) ech och 5 uHi uLo with
            ⟨cRev, sRev, a32, uHi', uLo'⟩
          rw [hp] at hpeel
          rcases hpeel with ⟨huH', huL', ha32, cArr, sArr, hArr, hcRev, hsRev⟩
          simp only [withStrictNat_eq]
          have hA_ev : ∀ t < 32, cArr t < 2 ^ 73 := fun t ht => (hArr t (by simpa using ht)).1
          have hA_od : ∀ t < 32, sArr t < 2 ^ 73 := fun t ht => (hArr t (by simpa using ht)).2.1
          have hcArr_toNat : ∀ t < 32,
              cArr t = (biasedLimbInner uHiOrig (32 * bBase + t) +
                biasedLimbInner uLoOrig (32 * bBase + t) + 2 ^ 72).toNat := by
            intro t ht
            have hz := (hArr t (by simpa using ht)).2.2.1
            rw [(hlimb_shift t).1, (hlimb_shift t).2] at hz
            omega_safe
          have hsArr_toNat : ∀ t < 32,
              sArr t = (biasedLimbInner uHiOrig (32 * bBase + t) -
                biasedLimbInner uLoOrig (32 * bBase + t) + 2 ^ 72).toNat := by
            intro t ht
            have hz := (hArr t (by simpa using ht)).2.2.2
            rw [(hlimb_shift t).1, (hlimb_shift t).2] at hz
            omega_safe
          set gE : SuperGroup32_272 := ⟨esh, ech, ets31, ecm, em0, em1, em2, em3⟩
          set gO : SuperGroup32_272 := ⟨osh, och, ots31, ocm, om0, om1, om2, om3⟩
          have hstep_stream : ∀ (isEv : Bool) (c : ℕ) (hc : c < 4),
              (if isEv then
                addSuperProdShifted gE.shBits gE.topShift31 gE.chMask
                  (match c with | 0 => ae0 | 1 => ae1 | 2 => ae2 | _ => ae3) cRev (superGroupStream c gE)
               else
                addSuperProdShifted gO.shBits gO.topShift31 gO.chMask
                  (match c with | 0 => ao0 | 1 => ao1 | 2 => ao2 | _ => ao3) sRev (superGroupStream c gO)) =
              if isEv then
                ∑ q ∈ Finset.range 368,
                  (∑ idx ∈ Finset.range (32 * (bBase + 1)),
                    (biasedLimbInner uHiOrig idx + biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                      lookupGaussRowPacked (lookupCarrierEven idx) (4 * q + c)) * (2 ^ 272) ^ q
              else
                ∑ q ∈ Finset.range 368,
                  (∑ idx ∈ Finset.range (32 * (bBase + 1)),
                    (biasedLimbInner uHiOrig idx - biasedLimbInner uLoOrig idx + 2 ^ 72).toNat *
                      lookupGaussRowPacked (lookupCarrierOdd idx) (4 * q + c)) * (2 ^ 272) ^ q := by
            intro isEv c hc
            cases isEv
            · simp only [Bool.false_eq_true, ↓reduceIte]
              rw [addSuperProdShifted_sound lookupCarrierOdd (32 * bBase) gO hgO sArr hA_od sRev hsRev c hc,
                hao c hc, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← add_mul, show 32 * (bBase + 1) = 32 * bBase + 32 by ring, Finset.sum_range_add]
              congr 2
              refine Finset.sum_congr rfl fun t ht => by rw [hsArr_toNat t (Finset.mem_range.mp ht)]
            · simp only [↓reduceIte]
              rw [addSuperProdShifted_sound lookupCarrierEven (32 * bBase) gE hgE cArr hA_ev cRev hcRev c hc,
                hae c hc, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => ?_
              rw [← add_mul, show 32 * (bBase + 1) = 32 * bBase + 32 by ring, Finset.sum_range_add]
              congr 2
              refine Finset.sum_congr rfl fun t ht => by rw [hcArr_toNat t (Finset.mem_range.mp ht)]
          exact ih (bBase + 1) ts uHi' uLo'
            (addSuperProdShifted esh ets31 ecm ae0 cRev em0)
            (addSuperProdShifted esh ets31 ecm ae1 cRev em1)
            (addSuperProdShifted esh ets31 ecm ae2 cRev em2)
            (addSuperProdShifted esh ets31 ecm ae3 cRev em3)
            (addSuperProdShifted osh ots31 ocm ao0 sRev om0)
            (addSuperProdShifted osh ots31 ocm ao1 sRev om1)
            (addSuperProdShifted osh ots31 ocm ao2 sRev om2)
            (addSuperProdShifted osh ots31 ocm ao3 sRev om3)
            (sCS + a32) uHiOrig uLoOrig
            (by omega_safe) (by simp at hlen; exact hlen)
            (fun i hi => by
              have h := htiles (i + 1) (by omega_safe)
              simpa [show bBase + (i + 1) = bBase + 1 + i by omega_safe] using h)
            (by rw [huH', huH, Nat.div_div_eq_div_mul, ← pow_add,
              show 32 * bBase + 2 ^ 5 = 32 * (bBase + 1) by ring])
            (by rw [huL', huL, Nat.div_div_eq_div_mul, ← pow_add,
              show 32 * bBase + 2 ^ 5 = 32 * (bBase + 1) by ring])
            hbd
            (fun c hc => by
              have h := hstep_stream true c hc
              have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
              rcases this with rfl | rfl | rfl | rfl <;> simpa [gE, superGroupStream] using h)
            (fun c hc => by
              have h := hstep_stream false c hc
              have : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega_safe
              rcases this with rfl | rfl | rfl | rfl <;> simpa [gO, superGroupStream] using h)
            (by
              rw [hcs, ha32, show 32 * (bBase + 1) = 32 * bBase + 2 ^ 5 by ring, Finset.sum_range_add]
              congr 1
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [(hlimb_shift t).1, (hlimb_shift t).2])

private lemma mergeStreams_sound (st : InnerPowerStage)
    (hmod : st.mod192Full = 2 ^ (1472 * 192))
    (hmask : st.mask192Full = 2 ^ (1472 * 192) - 1)
    (hbias : st.bias192Full = repLimbMaskStrict 1472 192 (1 <<< 190))
    (lookupFn : ℕ → ℕ × ℕ)
    (hlimb65 : ∀ idx < 512, ∀ k < 1472, lookupGaussRowPacked (lookupFn idx) k < 2 ^ 65)
    (W : ℕ → ℤ) (hW : ∀ idx < 512, |W idx| < 2 ^ 72)
    (a0 a1 a2 a3 b0 b1 b2 b3 : ℕ)
    (ha : ∀ c < 4,
      (match c with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) =
        ∑ q ∈ Finset.range 368,
          (∑ idx ∈ Finset.range 512,
            (W idx + 2 ^ 72).toNat * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) * (2 ^ 272) ^ q)
    (hb : ∀ c < 4,
      (match c with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3) =
        (2 ^ 72) * ∑ idx ∈ Finset.range 512,
          ∑ q ∈ Finset.range 368,
            lookupGaussRowPacked (lookupFn idx) (4 * q + c) * (2 ^ 272) ^ q) :
    let out := merge4Streams272To192Mod st
      (repLimbMaskStrict 368 272 (1 <<< 190)) (mkExpandStrideSteps 9 272 768)
      a0 a1 a2 a3 b0 b1 b2 b3
    (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
      ((out : ℤ) -
        ∑ r ∈ Finset.range 1472,
          (∑ idx ∈ Finset.range 512, W idx * (lookupGaussRowPacked (lookupFn idx) r : ℤ)) *
            ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
  intro out
  dsimp only [out, merge4Streams272To192Mod]
  simp only [withStrictNat_eq]
  let V : ℕ → ℤ := fun r => ∑ idx ∈ Finset.range 512, W idx * (lookupGaussRowPacked (lookupFn idx) r : ℤ)
  have hV_bd : ∀ r < 1472, |V r| < 2 ^ 190 := by
    intro r hr
    calc |V r|
        ≤ ∑ idx ∈ Finset.range 512, |W idx * (lookupGaussRowPacked (lookupFn idx) r : ℤ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ < ∑ _ ∈ Finset.range 512, (2 ^ 72 * 2 ^ 65 : ℤ) := by
          refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by decide)⟩ fun idx hidx => ?_
          have hi := Finset.mem_range.mp hidx
          rw [abs_mul, Int.abs_natCast]
          exact mul_lt_mul'' (hW idx hi) (by exact_mod_cast hlimb65 idx hi r hr)
            (abs_nonneg _) (Nat.cast_nonneg _)
      _ = 512 * 2 ^ 72 * 2 ^ 65 := by simp [Finset.sum_const]; ring
      _ < 2 ^ 190 := by norm_num
  have hstream_exp : ∀ c < 4,
      applyStrideSteps (mkExpandStrideSteps 9 272 768)
        (((match c with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) +
          repLimbMaskStrict 368 272 (1 <<< 190)) -
          (match c with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3)) =
      ∑ q ∈ Finset.range 368, (V (4 * q + c) + 2 ^ 190).toNat * (2 ^ 768) ^ q := by
    intro c hc
    have hb_swap :
        (2 ^ 72) * (∑ idx ∈ Finset.range 512,
          ∑ q ∈ Finset.range 368, lookupGaussRowPacked (lookupFn idx) (4 * q + c) * (2 ^ 272) ^ q) =
        ∑ q ∈ Finset.range 368,
          (∑ idx ∈ Finset.range 512, 2 ^ 72 * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) * (2 ^ 272) ^ q := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun idx _ => by ring
    have hrep : repLimbMaskStrict 368 272 (1 <<< 190) =
        ∑ q ∈ Finset.range 368, 2 ^ 190 * (2 ^ 272) ^ q := by
      rw [repLimbMaskStrict_eq, show (1 <<< 190 : ℕ) = 2 ^ 190 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum 368 272 (2 ^ 190) (by decide) (by decide)]
    have hsub_eq :
        (((match c with | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3) +
          repLimbMaskStrict 368 272 (1 <<< 190)) -
          (match c with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3)) =
        ∑ q ∈ Finset.range 368, (V (4 * q + c) + 2 ^ 190).toNat * (2 ^ 272) ^ q := by
      rw [ha c hc, hb c hc, hb_swap, hrep]
      have hterm : ∀ q ∈ Finset.range 368,
          (∑ idx ∈ Finset.range 512,
            (W idx + 2 ^ 72).toNat * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) + 2 ^ 190 =
          (V (4 * q + c) + 2 ^ 190).toNat +
            (∑ idx ∈ Finset.range 512, 2 ^ 72 * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) := by
        intro q hq
        have hq_lt := Finset.mem_range.mp hq
        have hv_lt := hV_bd (4 * q + c) (by omega_safe)
        have hV_nonneg : 0 ≤ V (4 * q + c) + 2 ^ 190 := by
          have := neg_abs_le (V (4 * q + c)); linarith
        have hz_eq :
            (((∑ idx ∈ Finset.range 512,
              (W idx + 2 ^ 72).toNat * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) + 2 ^ 190 : ℕ) : ℤ) =
            (((V (4 * q + c) + 2 ^ 190).toNat +
              (∑ idx ∈ Finset.range 512, 2 ^ 72 * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) : ℕ) : ℤ) := by
          push_cast
          rw [Int.toNat_of_nonneg hV_nonneg]
          dsimp only [V]
          have hW_pos : ∀ idx ∈ Finset.range 512,
              ((W idx + 2 ^ 72).toNat : ℤ) = W idx + 2 ^ 72 := by
            intro idx hidx
            have hw := hW idx (Finset.mem_range.mp hidx)
            have := neg_abs_le (W idx)
            exact Int.toNat_of_nonneg (by linarith)
          have hsum_split :
              (∑ idx ∈ Finset.range 512,
                ((W idx + 2 ^ 72).toNat : ℤ) * (lookupGaussRowPacked (lookupFn idx) (4 * q + c) : ℤ)) =
              (∑ idx ∈ Finset.range 512,
                W idx * (lookupGaussRowPacked (lookupFn idx) (4 * q + c) : ℤ)) +
              (∑ idx ∈ Finset.range 512,
                (2 ^ 72 : ℤ) * (lookupGaussRowPacked (lookupFn idx) (4 * q + c) : ℤ)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun idx hidx => ?_
            rw [hW_pos idx hidx, add_mul]
          linarith
        exact_mod_cast hz_eq
      have hadd_poly :
          (∑ q ∈ Finset.range 368,
            (∑ idx ∈ Finset.range 512,
              (W idx + 2 ^ 72).toNat * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) * (2 ^ 272) ^ q) +
          (∑ q ∈ Finset.range 368, 2 ^ 190 * (2 ^ 272) ^ q) =
          (∑ q ∈ Finset.range 368, (V (4 * q + c) + 2 ^ 190).toNat * (2 ^ 272) ^ q) +
          (∑ q ∈ Finset.range 368,
            (∑ idx ∈ Finset.range 512, 2 ^ 72 * lookupGaussRowPacked (lookupFn idx) (4 * q + c)) * (2 ^ 272) ^ q) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q hq => ?_
        rw [← add_mul, ← add_mul, hterm q hq]
      rw [hadd_poly, Nat.add_sub_cancel]
    rw [hsub_eq]
    let fPad : ℕ → ℕ := fun q => if q < 368 then (V (4 * q + c) + 2 ^ 190).toNat else 0
    have hf_lt : ∀ q < 2 ^ 9, fPad q < 2 ^ 272 := by
      intro q _
      dsimp only [fPad]
      split_ifs with hq
      · have hv := hV_bd (4 * q + c) (by omega_safe)
        have hlt_z : V (4 * q + c) + 2 ^ 190 < (2 ^ 272 : ℤ) := by
          have := le_abs_self (V (4 * q + c)); linarith
        omega_safe
      · positivity
    have hpad_sum : ∀ w : ℕ,
        (∑ q ∈ Finset.range 368, (V (4 * q + c) + 2 ^ 190).toNat * (2 ^ w) ^ q) =
        ∑ q ∈ Finset.range (2 ^ 9), fPad q * (2 ^ w) ^ q := by
      intro w
      have h512 : 2 ^ 9 = 368 + 144 := by decide
      rw [h512, Finset.sum_range_add]
      have hz_hi : ∑ x ∈ Finset.range 144, fPad (368 + x) * (2 ^ w) ^ (368 + x) = 0 :=
        Finset.sum_eq_zero fun x _ => by dsimp only [fPad]; simp [show ¬(368 + x < 368) by omega_safe]
      rw [hz_hi, add_zero]
      refine Finset.sum_congr rfl fun q hq => by
        dsimp only [fPad]; simp [Finset.mem_range.mp hq]
    rw [hpad_sum 272,
      applyStrideSteps_mkExpandStrideSteps_eq 9 272 768 (by decide) (by decide) (by decide) fPad hf_lt,
      ← hpad_sum 768]
  have hu0 := hstream_exp 0 (by decide)
  have hu1 := hstream_exp 1 (by decide)
  have hu2 := hstream_exp 2 (by decide)
  have hu3 := hstream_exp 3 (by decide)
  dsimp only at hu0 hu1 hu2 hu3
  rw [hu0, hu1, hu2, hu3]
  have hinterleave :
      (∑ q ∈ Finset.range 368, (V (4 * q + 0) + 2 ^ 190).toNat * (2 ^ 768) ^ q) +
      ((∑ q ∈ Finset.range 368, (V (4 * q + 1) + 2 ^ 190).toNat * (2 ^ 768) ^ q) <<< 192) +
      ((∑ q ∈ Finset.range 368, (V (4 * q + 2) + 2 ^ 190).toNat * (2 ^ 768) ^ q) <<< 384) +
      ((∑ q ∈ Finset.range 368, (V (4 * q + 3) + 2 ^ 190).toNat * (2 ^ 768) ^ q) <<< 576) =
      ∑ r ∈ Finset.range 1472, (V r + 2 ^ 190).toNat * (2 ^ 192) ^ r := by
    simp only [Nat.shiftLeft_eq]
    have h768 : ∀ q c : ℕ,
        (2 ^ 768) ^ q * 2 ^ (192 * c) = (2 ^ 192) ^ (4 * q + c) := by
      intro q c
      rw [show 768 = 192 * 4 by decide, pow_mul, pow_mul, ← pow_mul, pow_mul' 2 192 c,
        ← pow_add]
    have hrhs_mod4 :
        (∑ r ∈ Finset.range 1472, (V r + 2 ^ 190).toNat * (2 ^ 192) ^ r) =
        ∑ q ∈ Finset.range 368,
          ((V (4 * q + 0) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 0) +
           (V (4 * q + 1) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 1) +
           (V (4 * q + 2) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 2) +
           (V (4 * q + 3) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 3)) := by
      have hind : ∀ n : ℕ,
          (∑ r ∈ Finset.range (4 * n), (V r + 2 ^ 190).toNat * (2 ^ 192) ^ r) =
          ∑ q ∈ Finset.range n,
            ((V (4 * q + 0) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 0) +
             (V (4 * q + 1) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 1) +
             (V (4 * q + 2) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 2) +
             (V (4 * q + 3) + 2 ^ 190).toNat * (2 ^ 192) ^ (4 * q + 3)) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
            rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring,
              Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
              Finset.sum_range_succ, ih, Finset.sum_range_succ]
            ring
      exact hind 368
    rw [hrhs_mod4, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.sum_add_distrib]
    congr 1; congr 1; congr 1
    · refine Finset.sum_congr rfl fun q _ => ?_
      have := h768 q 0; simp only [Nat.mul_zero, pow_zero, mul_one] at this; rw [this]
    · refine Finset.sum_congr rfl fun q _ => by
        rw [mul_assoc, show (2 ^ 192 : ℕ) = 2 ^ (192 * 1) by ring, h768 q 1]
    · refine Finset.sum_congr rfl fun q _ => by
        rw [mul_assoc, show (2 ^ 384 : ℕ) = 2 ^ (192 * 2) by rfl, h768 q 2]
    · refine Finset.sum_congr rfl fun q _ => by
        rw [mul_assoc, show (2 ^ 576 : ℕ) = 2 ^ (192 * 3) by rfl, h768 q 3]
  rw [hinterleave, hmod, hmask, hbias, nat_and_two_pow_sub_one]
  set uAll := ∑ r ∈ Finset.range 1472, (V r + 2 ^ 190).toNat * (2 ^ 192) ^ r
  have hbias_sum : repLimbMaskStrict 1472 192 (1 <<< 190) =
      ∑ r ∈ Finset.range 1472, 2 ^ 190 * (2 ^ 192) ^ r := by
    rw [repLimbMaskStrict_eq, show (1 <<< 190 : ℕ) = 2 ^ 190 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 1472 192 (2 ^ 190) (by decide) (by decide)]
  have hbias_le : repLimbMaskStrict 1472 192 (1 <<< 190) ≤ uAll + 2 ^ (1472 * 192) := by
    rw [hbias_sum]
    exact le_trans (le_of_lt (sum_lt_pow_mul 192 1472 _ (fun _ _ => by decide)))
      (Nat.le_add_left _ _)
  have hmod_z :
      ((((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190)) % 2 ^ (1472 * 192) : ℕ) : ℤ) -
        ∑ r ∈ Finset.range 1472, V r * ((2 ^ 192 : ℕ) : ℤ) ^ r) =
      ((((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190)) % 2 ^ (1472 * 192) : ℕ) : ℤ) -
        ((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ)) +
      ((2 ^ (1472 * 192) : ℕ) : ℤ) := by
    rw [Nat.cast_sub hbias_le, Nat.cast_add]
    have hu_minus_b :
        (uAll : ℤ) - (repLimbMaskStrict 1472 192 (1 <<< 190) : ℤ) =
          ∑ r ∈ Finset.range 1472, V r * ((2 ^ 192 : ℕ) : ℤ) ^ r := by
      dsimp only [uAll]
      rw [hbias_sum]
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hv := hV_bd r (Finset.mem_range.mp hr)
      have := neg_abs_le (V r)
      rw [Int.toNat_of_nonneg (by linarith)]
      ring
    linarith
  rw [hmod_z]
  refine dvd_add ?_ (dvd_refl _)
  rw [Int.natCast_mod]
  have := Int.emod_def ((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ)
    ((2 ^ (1472 * 192) : ℕ) : ℤ)
  refine ⟨-(((uAll + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ) /
    ((2 ^ (1472 * 192) : ℕ) : ℤ)), ?_⟩
  linarith

private lemma expandAlt_sound (st : InnerPowerStage)
    (hexp : st.exp36To192 = mkExpandStrideSteps 11 36 192)
    (heven : st.evenComb192 = repLimbMaskStrict 736 384 ((1 <<< 192) - 1))
    (hodd : st.oddTwo36_192 = (repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192)
    (hrep131 : st.rep1472_192_131 = repLimbMaskStrict 1472 192 (1 <<< 131))
    (hmod : st.mod192Full = 2 ^ (1472 * 192))
    (hmask : st.mask192Full = 2 ^ (1472 * 192) - 1)
    (row36 : ℕ) (hrow : row36 < 2 ^ (1472 * 36)) :
    (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
      ((expandAlt36To192 st row36 : ℤ) -
        ∑ r ∈ Finset.range 1472,
          ((-1 : ℤ) ^ r * packed36Coeff row36 r * (2 ^ 96 : ℤ)) *
            ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
  unfold expandAlt36To192
  simp only [withStrictNat_eq, hexp, heven, hodd, hrep131, hmod, hmask]
  have hrow2048 : row36 < 2 ^ (2 ^ 11 * 36) :=
    lt_of_lt_of_le hrow (Nat.pow_le_pow_right (by decide) (by decide))
  have hrow_sum := nat_eq_sum_natLimb 36 (2 ^ 11) row36 hrow2048
  have hu192_eq : applyStrideSteps (mkExpandStrideSteps 11 36 192) row36 =
      ∑ r ∈ Finset.range 1472, natLimb 36 row36 r * (2 ^ 192) ^ r := by
    conv_lhs => rw [hrow_sum]
    rw [applyStrideSteps_mkExpandStrideSteps_eq 11 36 192 (by decide) (by decide) (by decide)
      (natLimb 36 row36) (fun i _ => natLimb_lt 36 row36 i)]
    have hsplit : 2 ^ 11 = 1472 + 576 := by decide
    rw [hsplit, Finset.sum_range_add]
    have hz_hi : ∑ x ∈ Finset.range 576,
        natLimb 36 row36 (1472 + x) * (2 ^ 192) ^ (1472 + x) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      have hlt_x : row36 < 2 ^ ((1472 + x) * 36) :=
        lt_of_lt_of_le hrow (Nat.pow_le_pow_right (by decide) (by omega_safe))
      unfold natLimb; rw [Nat.div_eq_of_lt hlt_x, Nat.zero_mod, zero_mul]
    rw [hz_hi, add_zero]
  rw [hu192_eq]
  set u192 := ∑ r ∈ Finset.range 1472, natLimb 36 row36 r * (2 ^ 192) ^ r
  have heven_eq : (u192 &&& repLimbMaskStrict 736 384 ((1 <<< 192) - 1)) =
      ∑ r ∈ Finset.range 1472, (if r % 2 = 0 then natLimb 36 row36 r else 0) * (2 ^ 192) ^ r := by
    rw [repLimbMaskStrict_eq, show (1 <<< 192) - 1 = 2 ^ 192 - 1 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 736 384 (2 ^ 192 - 1) (by decide) (by decide)]
    have hd_lt : ∀ r < 1472, natLimb 36 row36 r < 2 ^ 192 :=
      fun r _ => lt_of_lt_of_le (natLimb_lt 36 row36 r) (Nat.pow_le_pow_right (by decide) (by decide))
    have hd_ev_lt : ∀ r < 1472, (if r % 2 = 0 then natLimb 36 row36 r else 0) < 2 ^ 192 := by
      intro r hr; split_ifs; · exact hd_lt r hr; · positivity
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_and]
    by_cases hb : b < 1472 * 192
    · let r := b / 192
      let k := b % 192
      have hr_lt : r < 1472 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
      have hk_lt : k < 192 := Nat.mod_lt b (by decide)
      have hb_eq : b = r * 192 + k := by
        dsimp only [r, k]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b 192).symm
      have hb_384 : r * 192 + k = (r / 2) * 384 + ((r % 2) * 192 + k) := by
        have := Nat.div_add_mod r 2; omega_safe
      rw [hb_eq,
        sum_mul_pow_testBit 192 (by decide) 1472 _ hd_lt r k hk_lt,
        sum_mul_pow_testBit 192 (by decide) 1472 _ hd_ev_lt r k hk_lt]
      rw [hb_384, sum_mul_pow_testBit 384 (by decide) 736 _ (fun _ _ => by decide)
        (r / 2) ((r % 2) * 192 + k) (by omega_safe)]
      have hr2_lt : r / 2 < 736 := by omega_safe
      simp only [hr_lt, hr2_lt, ↓reduceIte, Nat.testBit_two_pow_sub_one]
      rcases Nat.mod_two_eq_zero_or_one r with hm | hm <;> simp [hm, hk_lt]
    · have hge : 1472 * 192 ≤ b := Nat.le_of_not_lt hb
      have hm_lt : (∑ i ∈ Finset.range 736, (2 ^ 192 - 1) * (2 ^ 384) ^ i) < 2 ^ b :=
        lt_of_lt_of_le (by simpa using sum_lt_pow_mul 384 736 _ (fun _ _ => by decide))
          (Nat.pow_le_pow_right (by decide) (by omega_safe))
      have hrhs_lt : (∑ r ∈ Finset.range 1472,
          (if r % 2 = 0 then natLimb 36 row36 r else 0) * (2 ^ 192) ^ r) < 2 ^ b :=
        lt_of_lt_of_le (sum_lt_pow_mul 192 1472 _ hd_ev_lt)
          (Nat.pow_le_pow_right (by decide) hge)
      rw [Nat.testBit_lt_two_pow hm_lt, Bool.and_false, Nat.testBit_lt_two_pow hrhs_lt]
  rw [heven_eq]
  set uEven := ∑ r ∈ Finset.range 1472, (if r % 2 = 0 then natLimb 36 row36 r else 0) * (2 ^ 192) ^ r
  have huOdd_eq : u192 - uEven =
      ∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else natLimb 36 row36 r) * (2 ^ 192) ^ r := by
    have hsplit_u : u192 =
        (∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else natLimb 36 row36 r) * (2 ^ 192) ^ r) + uEven := by
      dsimp only [u192, uEven]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
    rw [hsplit_u, Nat.add_sub_cancel]
  have hodd36_eq : ((repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192) =
      ∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else 2 ^ 36) * (2 ^ 192) ^ r := by
    rw [repLimbMaskStrict_eq, show (1 <<< 36 : ℕ) = 2 ^ 36 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 736 384 (2 ^ 36) (by decide) (by decide), Nat.shiftLeft_eq,
      Finset.sum_mul]
    have hind : ∀ n : ℕ,
        (∑ r ∈ Finset.range (2 * n), (if r % 2 = 0 then 0 else 2 ^ 36) * (2 ^ 192) ^ r) =
        ∑ j ∈ Finset.range n, 2 ^ 36 * (2 ^ 384) ^ j * 2 ^ 192 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ,
            Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have hev : (2 * n) % 2 = 0 := by omega_safe
          have hod : (2 * n + 1) % 2 = 1 := by omega_safe
          simp only [hev, hod, ↓reduceIte, zero_mul, add_zero, show ¬(1 = 0) by decide]
          congr 1
          rw [show 384 = 192 * 2 by decide, pow_mul, ← pow_mul, mul_comm 2 n,
            mul_assoc (2 ^ 36), ← pow_succ]
    exact (hind 736).symm
  have huAlt_eq : uEven + (((repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192) - (u192 - uEven)) =
      ∑ r ∈ Finset.range 1472,
        (if r % 2 = 0 then natLimb 36 row36 r else 2 ^ 36 - natLimb 36 row36 r) * (2 ^ 192) ^ r := by
    rw [huOdd_eq, hodd36_eq]
    have hdiff_sum :
        (∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else 2 ^ 36) * (2 ^ 192) ^ r) =
        (∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else 2 ^ 36 - natLimb 36 row36 r) * (2 ^ 192) ^ r) +
        (∑ r ∈ Finset.range 1472, (if r % 2 = 0 then 0 else natLimb 36 row36 r) * (2 ^ 192) ^ r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hlt := natLimb_lt 36 row36 r
      split_ifs <;> [ring; (rw [← add_mul, Nat.sub_add_cancel (le_of_lt hlt)])]
    rw [hdiff_sum, Nat.add_sub_cancel]
    dsimp only [uEven]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => by split_ifs <;> ring
  rw [huAlt_eq, nat_and_two_pow_sub_one]
  set uAlt := ∑ r ∈ Finset.range 1472,
    (if r % 2 = 0 then natLimb 36 row36 r else 2 ^ 36 - natLimb 36 row36 r) * (2 ^ 192) ^ r
  have hrep131_sum : repLimbMaskStrict 1472 192 (1 <<< 131) =
      ∑ r ∈ Finset.range 1472, 2 ^ 131 * (2 ^ 192) ^ r := by
    rw [repLimbMaskStrict_eq, show (1 <<< 131 : ℕ) = 2 ^ 131 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 1472 192 (2 ^ 131) (by decide) (by decide)]
  have hrep_le : repLimbMaskStrict 1472 192 (1 <<< 131) ≤ (uAlt <<< 96) + 2 ^ (1472 * 192) := by
    rw [hrep131_sum]
    exact le_trans (le_of_lt (sum_lt_pow_mul 192 1472 _ (fun _ _ => by decide)))
      (Nat.le_add_left _ _)
  set raw := (uAlt <<< 96) + 2 ^ (1472 * 192) - repLimbMaskStrict 1472 192 (1 <<< 131)
  have hraw_z :
      (raw : ℤ) - ((2 ^ (1472 * 192) : ℕ) : ℤ) =
        ∑ r ∈ Finset.range 1472,
          ((-1 : ℤ) ^ r * packed36Coeff row36 r * (2 ^ 96 : ℤ)) * ((2 ^ 192 : ℕ) : ℤ) ^ r := by
    dsimp only [raw, uAlt]
    rw [Nat.cast_sub hrep_le, Nat.cast_add, Nat.shiftLeft_eq, hrep131_sum]
    push_cast
    rw [Finset.sum_mul, ← sub_eq_add_neg]
    have hcancel : ∀ a b c : ℤ, a + b - c - b = a - c := fun _ _ _ => by ring
    -- Simplify `(uAlt * 2^96 + mod - rep) - mod = uAlt * 2^96 - rep`:
    have hlhs_simp :
        (∑ x ∈ Finset.range 1472,
          ((if x % 2 = 0 then natLimb 36 row36 x else 2 ^ 36 - natLimb 36 row36 x : ℕ) : ℤ) *
            (2 ^ 192) ^ x * 2 ^ 96) + 2 ^ (1472 * 192) -
          (∑ x ∈ Finset.range 1472, (2 ^ 131 : ℤ) * (2 ^ 192) ^ x) - 2 ^ (1472 * 192) =
        ∑ r ∈ Finset.range 1472,
          (((if r % 2 = 0 then natLimb 36 row36 r else 2 ^ 36 - natLimb 36 row36 r : ℕ) : ℤ) * 2 ^ 96 -
            2 ^ 131) * (2 ^ 192) ^ r := by
      rw [hcancel, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hlhs_simp]
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    rw [packedCoeff_eq_natLimb_inner]
    have hlt := natLimb_lt 36 row36 r
    have hdiv2 : r = 2 * (r / 2) + r % 2 := (Nat.div_add_mod r 2).symm
    rcases Nat.mod_two_eq_zero_or_one r with hm | hm
    · conv_rhs => rw [hdiv2, hm, add_zero, pow_mul, neg_one_sq, one_pow]
      simp only [hm, ↓reduceIte]; ring
    · conv_rhs => rw [hdiv2, hm, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
      simp only [hm, show ¬(1 = 0) by decide, ↓reduceIte, Nat.cast_sub (le_of_lt hlt)]
      push_cast; ring
  have hmod_def := Int.emod_def (raw : ℤ) ((2 ^ (1472 * 192) : ℕ) : ℤ)
  rw [← hraw_z, ← Int.natCast_mod]
  refine ⟨1 - (raw : ℤ) / ((2 ^ (1472 * 192) : ℕ) : ℤ), ?_⟩
  linarith

private lemma sumSqCeilDiffFast_sound (fst : InnerFastStage)
    (hbase : fst.base = mkInnerPowerStageCPS fst.base.mBuf 14 innerSeedE1Twos321 id ∨
      (fst.base.mod192Full = 2 ^ (1472 * 192) ∧
       fst.base.mask192Full = 2 ^ (1472 * 192) - 1 ∧
       fst.base.bias192Full = repLimbMaskStrict 1472 192 (1 <<< 190) ∧
       fst.base.spec192 = mkSwarSumSpec 1472 192 190 11 ∧
       fst.base.rep1472_192_sfMinus1 = repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) ∧
       fst.base.rep1472_192_mask120 = repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) ∧
       fst.base.rep1472_192_1 = repLimbMaskStrict 1472 192 1))
    (hrev : fst.rev2048_192 = mkRev2048Steps192)
    (hlm : fst.limbMask192 = 2 ^ 192 - 1)
    (hm40 : fst.rep1472_192_m40 = repLimbMaskStrict 1472 192 ((1 <<< 40) - 1))
    (radCoord64 diffMod : ℕ) (D : ℕ → ℤ)
    (hD_bd : ∀ r < 1472, |D r| < 2 ^ 180)
    (hD_mod : (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
      ((diffMod : ℤ) - ∑ r ∈ Finset.range 1472, D r * ((2 ^ 192 : ℕ) : ℤ) ^ r)) :
    let res := sumSqCeilDiff192FastCPS fst radCoord64 diffMod (fun g s => (g, s))
    res.1 = true →
      ∑ r ∈ Finset.range 1472,
        (|(D r : ℝ)| / (2 : ℝ) ^ 128 + (radCoord64 : ℝ) / (2 : ℝ) ^ 64) ^ 2 ≤
      (res.2 : ℝ) / (2 : ℝ) ^ 128 := by
  have hst_props :
      fst.base.mod192Full = 2 ^ (1472 * 192) ∧
      fst.base.mask192Full = 2 ^ (1472 * 192) - 1 ∧
      fst.base.bias192Full = repLimbMaskStrict 1472 192 (1 <<< 190) ∧
      fst.base.spec192 = mkSwarSumSpec 1472 192 190 11 ∧
      fst.base.rep1472_192_sfMinus1 = repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) ∧
      fst.base.rep1472_192_mask120 = repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) ∧
      fst.base.rep1472_192_1 = repLimbMaskStrict 1472 192 1 := by
    rcases hbase with h1 | h2
    · rw [h1]; dsimp only [mkInnerPowerStageCPS]
      simp [withStrictNat_eq, mkSwarSumSpecStrict_eq, Nat.shiftLeft_eq]
    · exact h2
  rcases hst_props with ⟨hmod, hmask, hbias, hspec, hsfM1, hmask120, hrep1⟩
  intro res hgOk
  dsimp only [res, sumSqCeilDiff192FastCPS] at hgOk ⊢
  simp only [withStrictNat_eq, withStrictBool_eq, swarAbsPackedStrict_eq,
    hmask, hbias, hspec, hsfM1, hmask120, hrep1, hrev, hlm, hm40] at hgOk ⊢
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hgOk
  rcases hgOk with ⟨⟨⟨_, _⟩, hrad_lt⟩, hd64_mask⟩
  have h38 : (1 <<< 38 : ℕ) = 2 ^ 38 := by decide
  rw [h38] at hrad_lt
  have huDiff_eq :
      ((diffMod + repLimbMaskStrict 1472 192 (1 <<< 190)) &&& (2 ^ (1472 * 192) - 1)) =
        ∑ r ∈ Finset.range 1472, (D r + 2 ^ 190).toNat * (2 ^ 192) ^ r := by
    rw [nat_and_two_pow_sub_one]
    have hbias_sum : repLimbMaskStrict 1472 192 (1 <<< 190) =
        ∑ r ∈ Finset.range 1472, 2 ^ 190 * (2 ^ 192) ^ r := by
      rw [repLimbMaskStrict_eq, show (1 <<< 190 : ℕ) = 2 ^ 190 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum 1472 192 (2 ^ 190) (by decide) (by decide)]
    set target := ∑ r ∈ Finset.range 1472, (D r + 2 ^ 190).toNat * (2 ^ 192) ^ r
    have htarget_lt : target < 2 ^ (1472 * 192) := by
      refine sum_lt_pow_mul 192 1472 _ fun r hr => ?_
      have hd := hD_bd r hr
      have := le_abs_self (D r)
      have hlt_z : D r + 2 ^ 190 < (2 ^ 192 : ℤ) := by linarith
      omega_safe
    have hdvd_target : (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
        (((diffMod + repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ) - (target : ℤ)) := by
      have htarget_z :
          (target : ℤ) =
            (∑ r ∈ Finset.range 1472, D r * ((2 ^ 192 : ℕ) : ℤ) ^ r) +
              (repLimbMaskStrict 1472 192 (1 <<< 190) : ℤ) := by
        dsimp only [target]; rw [hbias_sum]; push_cast; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r hr => ?_
        have hd := hD_bd r (Finset.mem_range.mp hr)
        have := neg_abs_le (D r)
        rw [Int.toNat_of_nonneg (by linarith), add_mul]
      rw [Nat.cast_add, htarget_z, add_sub_add_right_eq_sub]
      exact hD_mod
    have hmod_eq_z :
        (((diffMod + repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ) %
          ((2 ^ (1472 * 192) : ℕ) : ℤ)) = (target : ℤ) := by
      obtain ⟨q, hq⟩ := hdvd_target
      have heq_z : ((diffMod + repLimbMaskStrict 1472 192 (1 <<< 190) : ℕ) : ℤ) =
          (target : ℤ) + ((2 ^ (1472 * 192) : ℕ) : ℤ) * q := by linarith
      rw [heq_z, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast htarget_lt)]
    rw [← Int.natCast_mod] at hmod_eq_z
    exact_mod_cast hmod_eq_z
  rw [huDiff_eq] at hd64_mask ⊢
  set uDiff := ∑ r ∈ Finset.range 1472, (D r + 2 ^ 190).toNat * (2 ^ 192) ^ r
  have huDiff_limb : ∀ r < 1472, natLimb 192 uDiff r = (D r + 2 ^ 190).toNat := by
    refine natLimb_sum_pow_eq 192 1472 (by decide) _ fun i hi => ?_
    have hd := hD_bd i hi; have := le_abs_self (D i)
    have hlt_z : D i + 2 ^ 190 < (2 ^ 192 : ℤ) := by linarith
    omega_safe
  have huDiff_lt : uDiff < 2 ^ (1472 * 192) := by
    refine sum_lt_pow_mul 192 1472 _ fun i hi => ?_
    have hd := hD_bd i hi; have := le_abs_self (D i)
    have hlt_z : D i + 2 ^ 190 < (2 ^ 192 : ℤ) := by linarith
    omega_safe
  have habsP_eq : swarAbsPacked (mkSwarSumSpec 1472 192 190 11) uDiff =
      ∑ r ∈ Finset.range 1472, (D r).natAbs * (2 ^ 192) ^ r := by
    rw [swarAbsPacked_eq_sum 1472 192 190 11 uDiff (by decide) (by decide) (by decide) huDiff_lt
      (fun i hi => by
        rw [huDiff_limb i hi]
        have hd := hD_bd i hi; have := le_abs_self (D i)
        have hlt_z : D i + 2 ^ 190 < (2 ^ 191 : ℤ) := by linarith
        omega_safe)]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [huDiff_limb r (Finset.mem_range.mp hr)]
    have hd := hD_bd r (Finset.mem_range.mp hr); have := neg_abs_le (D r)
    rw [Int.toNat_of_nonneg (by linarith), add_sub_cancel_right]
  rw [habsP_eq] at hd64_mask ⊢
  let d64 : ℕ → ℕ := fun r => ((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 + radCoord64
  have hd64P_eq :
      (((((∑ r ∈ Finset.range 1472, (D r).natAbs * (2 ^ 192) ^ r) +
          repLimbMaskStrict 1472 192 ((1 <<< 64) - 1)) >>> 64) &&&
          repLimbMaskStrict 1472 192 ((1 <<< 120) - 1)) +
        repLimbMaskStrict 1472 192 1 * radCoord64) =
      ∑ r ∈ Finset.range 1472, d64 r * (2 ^ 192) ^ r := by
    have hsf_sum : repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) =
        ∑ r ∈ Finset.range 1472, (2 ^ 64 - 1) * (2 ^ 192) ^ r := by
      rw [repLimbMaskStrict_eq, show (1 <<< 64) - 1 = 2 ^ 64 - 1 by decide,
        repLimbMask_eq_sum 1472 192 (2 ^ 64 - 1) (by decide) (by decide)]
    have h1_sum : repLimbMaskStrict 1472 192 1 * radCoord64 =
        ∑ r ∈ Finset.range 1472, radCoord64 * (2 ^ 192) ^ r := by
      rw [repLimbMaskStrict_eq, repLimbMask_eq_sum 1472 192 1 (by decide) (by decide),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hadd_sf :
        (∑ r ∈ Finset.range 1472, (D r).natAbs * (2 ^ 192) ^ r) +
          repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) =
        ∑ r ∈ Finset.range 1472, ((D r).natAbs + (2 ^ 64 - 1)) * (2 ^ 192) ^ r := by
      rw [hsf_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ => (add_mul _ _ _).symm
    have hlimb_180 : ∀ r < 1472, (D r).natAbs + (2 ^ 64 - 1) < 2 ^ 181 := by
      intro r hr
      have hd := hD_bd r hr
      rw [← Int.natCast_natAbs] at hd
      have hna : (D r).natAbs < 2 ^ 180 := by exact_mod_cast hd
      omega_safe
    have hshr_mask :
        (((∑ r ∈ Finset.range 1472, ((D r).natAbs + (2 ^ 64 - 1)) * (2 ^ 192) ^ r) >>> 64) &&&
          repLimbMaskStrict 1472 192 ((1 <<< 120) - 1)) =
        ∑ r ∈ Finset.range 1472, (((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64) * (2 ^ 192) ^ r := by
      -- Notice `mask120 = mask128 &&& mask120`, and `q_r < 2^117 < 2^120`!
      have h128 := swarParallelShr_eq_sum 1472 192 64 (by decide) (by decide)
        (fun r => (D r).natAbs + (2 ^ 64 - 1))
        (fun r hr => lt_of_lt_of_le (hlimb_180 r hr) (Nat.pow_le_pow_right (by decide) (by decide)))
      dsimp only at h128
      have hmask_sub : repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) =
          repLimbMask 1472 192 (2 ^ (192 - 64) - 1) &&&
            repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) := by
        rw [repLimbMaskStrict_eq, show (1 <<< 120) - 1 = 2 ^ 120 - 1 by simp [Nat.shiftLeft_eq],
          repLimbMask_eq_sum 1472 192 (2 ^ 120 - 1) (by decide) (by decide),
          repLimbMask_eq_sum 1472 192 (2 ^ (192 - 64) - 1) (by decide) (by decide)]
        apply Nat.eq_of_testBit_eq
        intro b
        rw [Nat.testBit_and]
        by_cases hb : b < 1472 * 192
        · let r := b / 192; let k := b % 192
          have hr_lt : r < 1472 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
          have hk_lt : k < 192 := Nat.mod_lt b (by decide)
          have hb_eq : b = r * 192 + k := by
            dsimp only [r, k]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b 192).symm
          rw [hb_eq,
            sum_mul_pow_testBit 192 (by decide) 1472 _ (fun _ _ => by decide) r k hk_lt,
            sum_mul_pow_testBit 192 (by decide) 1472 _ (fun _ _ => by decide) r k hk_lt]
          simp only [hr_lt, ↓reduceIte, Nat.testBit_two_pow_sub_one]
          by_cases hk120 : k < 120
          · have hk128 : k < 192 - 64 := by omega_safe
            simp [hk120, hk128]
          · simp [hk120]
        · have hge := Nat.le_of_not_lt hb
          have hlt2 : (∑ i ∈ Finset.range 1472, (2 ^ 120 - 1) * (2 ^ 192) ^ i) < 2 ^ b :=
            lt_of_lt_of_le (sum_lt_pow_mul 192 1472 _ (fun _ _ => by decide))
              (Nat.pow_le_pow_right (by decide) hge)
          rw [Nat.testBit_lt_two_pow hlt2, Bool.and_false]
      conv_lhs => rw [hmask_sub, ← Nat.and_assoc, h128]
      rw [repLimbMaskStrict_eq, show (1 <<< 120) - 1 = 2 ^ 120 - 1 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum 1472 192 (2 ^ 120 - 1) (by decide) (by decide)]
      have hq_120 : ∀ r < 1472, ((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 < 2 ^ 120 := by
        intro r hr
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        exact lt_of_lt_of_le (hlimb_180 r hr) (by norm_num)
      have hq_192 : ∀ r < 1472, ((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 < 2 ^ 192 :=
        fun r hr => lt_of_lt_of_le (hq_120 r hr) (Nat.pow_le_pow_right (by decide) (by decide))
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_and]
      by_cases hb : b < 1472 * 192
      · let r := b / 192; let k := b % 192
        have hr_lt : r < 1472 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb
        have hk_lt : k < 192 := Nat.mod_lt b (by decide)
        have hb_eq : b = r * 192 + k := by
          dsimp only [r, k]; rw [Nat.mul_comm]; exact (Nat.div_add_mod b 192).symm
        rw [hb_eq,
          sum_mul_pow_testBit 192 (by decide) 1472 _ hq_192 r k hk_lt,
          sum_mul_pow_testBit 192 (by decide) 1472 _ (fun _ _ => by decide) r k hk_lt]
        simp only [hr_lt, ↓reduceIte, Nat.testBit_two_pow_sub_one]
        by_cases hk120 : k < 120
        · simp [hk120]
        · simp only [hk120, decide_false, Bool.and_false]
          exact (Nat.testBit_lt_two_pow
            (lt_of_lt_of_le (hq_120 r hr_lt)
              (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk120)))).symm
      · have hge := Nat.le_of_not_lt hb
        have hlt1 : (∑ r ∈ Finset.range 1472,
            (((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64) * (2 ^ 192) ^ r) < 2 ^ b :=
          lt_of_lt_of_le (sum_lt_pow_mul 192 1472 _ hq_192)
            (Nat.pow_le_pow_right (by decide) hge)
        rw [Nat.testBit_lt_two_pow hlt1, Bool.false_and]
    rw [hadd_sf, hshr_mask, h1_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => (add_mul _ _ _).symm
  rw [hd64P_eq] at hd64_mask ⊢
  set d64P := ∑ r ∈ Finset.range 1472, d64 r * (2 ^ 192) ^ r
  have hd64_lt192 : ∀ r < 1472, d64 r < 2 ^ 192 := by
    intro r hr
    dsimp only [d64]
    have hd := hD_bd r hr
    rw [← Int.natCast_natAbs] at hd
    have hna : (D r).natAbs < 2 ^ 180 := by exact_mod_cast hd
    have hq : ((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 < 2 ^ 120 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega_safe
    omega_safe
  have hd64P_lt : d64P < 2 ^ (1472 * 192) := sum_lt_pow_mul 192 1472 d64 hd64_lt192
  have hd64_lt40 : ∀ r < 1472, d64 r < 2 ^ 40 := by
    intro r hr
    have hlimb := natLimb_sum_pow_eq 192 1472 (by decide) d64 hd64_lt192 r hr
    rw [← hlimb]
    by_contra hge
    have hge' : 2 ^ 40 ≤ natLimb 192 d64P r := Nat.le_of_not_lt hge
    -- Look at the highest set bit `k := Nat.log2 (natLimb 192 d64P r) ∈ [40, 192)`:
    let k := Nat.log2 (natLimb 192 d64P r)
    have hne : natLimb 192 d64P r ≠ 0 := by omega_safe
    have hk_ge : 40 ≤ k := by
      dsimp only [k]; rw [Nat.le_log2 hne]; exact hge'
    have hk_lt : k < 192 := by
      dsimp only [k]
      by_contra hk192
      have h192 : 2 ^ 192 ≤ natLimb 192 d64P r :=
        le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk192)) (Nat.log2_self_le hne)
      exact not_lt.mpr h192 (natLimb_lt 192 d64P r)
    have htb_true : (natLimb 192 d64P r).testBit k = true := Nat.testBit_log2 hne
    rw [natLimb_testBit_gen 192 d64P r k hk_lt] at htb_true
    have htb_lhs := congrArg (fun x => x.testBit (r * 192 + k)) hd64_mask
    rw [Nat.testBit_and, htb_true, Bool.true_and, repLimbMaskStrict_eq,
      show (1 <<< 40) - 1 = 2 ^ 40 - 1 by decide,
      repLimbMask_eq_sum 1472 192 (2 ^ 40 - 1) (by decide) (by decide),
      sum_mul_pow_testBit 192 (by decide) 1472 _ (fun _ _ => by decide) r k hk_lt] at htb_lhs
    simp [hr, Nat.testBit_two_pow_sub_one, show ¬(k < 40) by omega_safe] at htb_lhs
  -- Reversed word `d64Rev = ∑ i < 1472, d64 (1471 - i) * (2^192)^i`:
  set d64Rev := applyRev2048To1472_192 mkRev2048Steps192 d64P
  have hd64Rev_eq : d64Rev = ∑ i ∈ Finset.range 1472, d64 (1471 - i) * (2 ^ 192) ^ i := by
    have hd64Rev_lt : d64Rev < 2 ^ (1472 * 192) := by
      -- Each of the 11 butterfly steps preserves `< 2^(2048 * 192)`, then `>>> (576 * 192)` gives `< 2^(1472 * 192)`!
      have hgo_lt : ∀ (k v : ℕ), k ≤ 11 → v < 2 ^ (2048 * 192) →
          applyRev2048To1472_192 (mkRev2048Steps192.go k) v < 2 ^ (1472 * 192) := by
        intro k
        induction k with
        | zero =>
            intro v _ hv
            simp only [mkRev2048Steps192.go, applyRev2048To1472_192, nat_shiftRight_eq_div_pow]
            rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
            exact hv
        | succ rem ih =>
            intro v hrem hv
            have hstep := revButterflyOne_sound 10 192 rem v (by decide) (by decide) (by omega_safe)
              (by simpa using hv)
            have hdef : mkRev2048Steps192.go (rem + 1) =
                (repLimbMaskStrict (1 <<< (10 - rem)) (2 * ((1 <<< rem) * 192))
                  ((1 <<< ((1 <<< rem) * 192)) - 1), (1 <<< rem) * 192) ::
                  mkRev2048Steps192.go rem := by
              simp only [mkRev2048Steps192.go, withStrictNat_eq]
            rw [hdef, applyRev2048To1472_192]
            simp only [withStrictNat_eq]
            exact ih _ (by omega_safe) (by simpa using hstep.1)
      exact hgo_lt 11 d64P (le_refl 11)
        (lt_of_lt_of_le hd64P_lt (Nat.pow_le_pow_right (by decide) (by decide)))
    rw [nat_eq_sum_natLimb 192 1472 d64Rev hd64Rev_lt]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    rw [applyRevInnerHermite_eq d64P i hd64P_lt hi_lt,
      natLimb_sum_pow_eq 192 1472 (by decide) d64 hd64_lt192 (1471 - i) (by omega_safe)]
  have hdot_eq :
      (((d64P * d64Rev) >>> (1471 * 192)) &&& (2 ^ 192 - 1)) =
        ∑ r ∈ Finset.range 1472, (d64 r) ^ 2 := by
    have hlimb : (((d64P * d64Rev) >>> (1471 * 192)) &&& (2 ^ 192 - 1)) =
        natLimb 192 (d64Rev * d64P) 1471 := by
      unfold natLimb
      rw [mul_comm d64P d64Rev, nat_and_two_pow_sub_one, nat_shiftRight_eq_div_pow]
    rw [hlimb, hd64Rev_eq]
    have hAB : ∀ i < 1472, ∀ j < 1472, d64 i * d64 j < 2 ^ (192 - 11) := by
      intro i hi j hj
      calc d64 i * d64 j < 2 ^ 40 * 2 ^ 40 := Nat.mul_lt_mul'' (hd64_lt40 i hi) (hd64_lt40 j hj)
        _ < 2 ^ (192 - 11) := by decide
    rw [kroneckerRevDot_eq 1472 11 192 (by decide) (by decide) (by decide) d64 d64 hAB]
    refine Finset.sum_congr rfl fun r _ => (sq (d64 r)).symm
  rw [hdot_eq, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_le_sum fun r hr => ?_
  have hceil_le : |(D r : ℝ)| / (2 : ℝ) ^ 128 + (radCoord64 : ℝ) / (2 : ℝ) ^ 64 ≤
      (d64 r : ℝ) / (2 : ℝ) ^ 64 := by
    dsimp only [d64]
    have hna_eq : |(D r : ℝ)| = ((D r).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hdiv_ceil : (D r).natAbs ≤ (((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64) * 2 ^ 64 := by
      have hrem := Nat.mod_lt ((D r).natAbs + (2 ^ 64 - 1)) (by positivity : 0 < 2 ^ 64)
      have hdm := Nat.div_add_mod ((D r).natAbs + (2 ^ 64 - 1)) (2 ^ 64)
      omega_safe
    have hdiv_real : ((D r).natAbs : ℝ) ≤
        ((((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64 := by
      have : ((D r).natAbs : ℝ) ≤
          (((((D r).natAbs + (2 ^ 64 - 1)) / 2 ^ 64) * 2 ^ 64 : ℕ) : ℝ) := by
        exact_mod_cast hdiv_ceil
      simpa using this
    rw [hna_eq, Nat.cast_add, add_div]
    gcongr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hpow : (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 = (2 : ℝ) ^ 128 := by norm_num
    nlinarith
  have hsq : (|(D r : ℝ)| / (2 : ℝ) ^ 128 + (radCoord64 : ℝ) / (2 : ℝ) ^ 64) ^ 2 ≤
      ((d64 r : ℝ) / (2 : ℝ) ^ 64) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hceil_le 2
  refine hsq.trans (le_of_eq ?_)
  push_cast; ring

private lemma headD_drop_eq_getD (xs : List ℕ) (k : ℕ) :
    (xs.drop k).headD 0 = xs.getD k 0 := by
  induction xs generalizing k with
  | nil => simp [List.getD]
  | cons x xs ih =>
      cases k with
      | zero => simp [List.getD]
      | succ k => simpa [List.getD] using ih k

lemma allInnerRows_lt_pow {n : ℕ} (hn : n < 633) :
    allInnerEvenRows36.getD n 0 < 2 ^ (1472 * 36) ∧
    allInnerOddRows36.getD n 0 < 2 ^ (1472 * 36) := by
  have hsingle : ∀ {evRows odRows : List ℕ},
      checkInnerCarrierNorms evRows odRows = true →
      evRows.length = odRows.length ∧
        ∀ idx < evRows.length,
          evRows.getD idx 0 < 2 ^ (1472 * 36) ∧ odRows.getD idx 0 < 2 ^ (1472 * 36) := by
    intro evRows odRows hok
    unfold checkInnerCarrierNorms at hok
    simp only [withStrictNat_eq, Bool.and_eq_true, beq_iff_eq] at hok
    rcases hok with ⟨hlen, hgo⟩
    refine ⟨hlen, ?_⟩
    set absSpec := mkSwarSumSpecStrict 1472 36 35 0
    set cap33Mask := repLimbMaskStrict 1472 36 ((1 <<< 33) - 1)
    set exp36To80 := mkExpandStrideSteps 11 36 80
    set one80 := repLimbMaskStrict 1472 80 1
    set limbMask80 := (1 <<< 80) - 1
    set foldSpec80 := mkSwarSumSpecStrict 1472 80 78 11
    have hlow_lt : ∀ u : ℕ,
        swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80 foldSpec80.folds u
          (fun g _ => g) = true → u < 2 ^ (1472 * 36) := by
      intro u hg
      unfold swarSumSqRow36CPS at hg
      simp only [withStrictNat_eq, withStrictBool_eq] at hg
      -- `buildQuads 8 []` simply evaluates its continuation on a concrete 8-element list:
      have hbq : ∀ (j : ℕ) (ac : List (ℕ × ℕ × ℕ × ℕ))
          (kf : List (ℕ × ℕ × ℕ × ℕ) → Bool),
          (∃ qs, swarSumSqRow36CPS.buildQuads one80 limbMask80
            (applyStrideSteps exp36To80 (swarAbsPackedStrict absSpec u)) j ac kf = kf qs) := by
        intro j; induction j with
        | zero => intro ac kf; exact ⟨ac, rfl⟩
        | succ j ih =>
            intro ac kf; unfold swarSumSqRow36CPS.buildQuads
            simp only [withStrictNat_eq]; exact ih _ kf
      obtain ⟨qs, hqs⟩ := hbq 8 [] _
      rw [hqs] at hg
      simp only [withStrictNat_eq, Bool.and_eq_true, beq_iff_eq] at hg
      have hmask : absSpec.lowMaskK = 2 ^ (1472 * 36) - 1 := by
        dsimp only [absSpec]; rw [mkSwarSumSpecStrict_eq]; dsimp only [mkSwarSumSpec]
        rw [repLimbMask_eq_sum 1472 36 ((1 <<< 36) - 1) (by decide) (by decide)]
        have h36 : (1 <<< 36) - 1 = 2 ^ 36 - 1 := by decide
        rw [h36]
        have hgeom : ∀ K : ℕ,
            ∑ i ∈ Finset.range K, (2 ^ 36 - 1) * (2 ^ 36) ^ i = 2 ^ (K * 36) - 1 := by
          intro K; induction K with
          | zero => simp
          | succ K ih =>
              rw [Finset.sum_range_succ, ih]
              have hp : 1 ≤ 2 ^ (K * 36) := Nat.one_le_pow _ _ (by decide)
              have hpow : (2 ^ 36) ^ K = 2 ^ (K * 36) := by
                rw [← pow_mul, Nat.mul_comm]
              have hstep : 2 ^ ((K + 1) * 36) = 2 ^ (K * 36) * 2 ^ 36 := by
                have h1 : (K + 1) * 36 = K * 36 + 36 := by ring
                rw [h1, pow_add]
              rw [hpow, hstep, Nat.sub_mul, one_mul, Nat.mul_comm (2 ^ 36) (2 ^ (K * 36))]
              have hle : 2 ^ (K * 36) ≤ 2 ^ (K * 36) * 2 ^ 36 :=
                Nat.le_mul_of_pos_right _ (by positivity)
              omega_safe
        exact hgeom 1472
      rw [hmask, nat_and_two_pow_sub_one] at hg
      rw [← hg.1]; exact Nat.mod_lt u (by positivity)
    have hwalk : ∀ (es os : List ℕ), es.length = os.length →
        checkInnerCarrierNorms.go (1 <<< 64) absSpec cap33Mask exp36To80 one80 limbMask80
          foldSpec80 es os = true →
        ∀ idx < es.length, es.getD idx 0 < 2 ^ (1472 * 36) ∧ os.getD idx 0 < 2 ^ (1472 * 36) := by
      intro es; induction es with
      | nil => intro _ _ _ idx hidx; simp at hidx
      | cons he hes ih =>
          intro os hlo hchk idx hidx
          rcases os with _ | ⟨ho, hos⟩
          · simp at hlo
          · unfold checkInnerCarrierNorms.go at hchk
            rw [swarSumSqRowInnerCPS_eta] at hchk
            set gE := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
              foldSpec80.folds he (fun g _ => g)
            set sqE := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
              foldSpec80.folds he (fun _ s => s)
            rw [swarSumSqRowInnerCPS_eta] at hchk
            set gO := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
              foldSpec80.folds ho (fun g _ => g)
            set sqO := swarSumSqRow36CPS absSpec cap33Mask exp36To80 one80 limbMask80
              foldSpec80.folds ho (fun _ s => s)
            by_cases hcond : (gE && gO && decide (sqE + sqO ≤ 1 <<< 64)) = true
            · simp only [hcond, ↓reduceIte] at hchk
              simp only [Bool.and_eq_true] at hcond
              rcases idx with _ | idx
              · exact ⟨hlow_lt he hcond.1.1, hlow_lt ho hcond.1.2⟩
              · exact ih hos (Nat.succ.inj hlo) hchk idx (Nat.lt_of_succ_lt_succ hidx)
            · simp [hcond] at hchk
    exact hwalk evRows odRows hlen hgo
  have hall := pair_list_bound_append
    (pair_list_bound_append
      (pair_list_bound_append
        (pair_list_bound_append (hsingle innerFundamentalNorms_ok)
          (hsingle innerLowerCarrierNorms_ok))
        (hsingle innerCentralCarrierNorms_ok))
      (hsingle innerUpperCarrierNorms_ok))
    (hsingle innerEvanescentNorms_ok)
  change allInnerEvenRows36.length = allInnerOddRows36.length ∧ _ at hall
  have hlen_ev : allInnerEvenRows36.length = 633 := innerStaticHeader_facts.2.2.2.2.1
  exact hall.2 n (hlen_ev.symm ▸ hn)

private lemma liftInnerStageMod_sound (curMod mOld mNew depthL : ℕ)
    (hle : mOld ≤ mNew) (hNew : mNew ≤ 5344) (y : ℝ) :
    let stNew := mkInnerPowerStageCPS mNew depthL innerSeedE1Twos321 id
    evalLaurentInnerC mNew
      (unbiasTwosInner mNew (liftInnerStageMod curMod mOld stNew)) y =
    evalLaurentInnerC mOld (unbiasTwosInner mOld curMod) y := by
  intro stNew
  have hst_fields :
      stNew.mBuf = mNew ∧
      stNew.modL = 2 ^ ((2 * mNew + 1) * 160) ∧
      stNew.maskL = 2 ^ ((2 * mNew + 1) * 160) - 1 ∧
      stNew.biasL = repLimbMaskStrict (2 * mNew + 1) 160 (1 <<< 158) := by
    dsimp only [stNew, mkInnerPowerStageCPS]
    simp [withStrictNat_eq, Nat.shiftLeft_eq]
  rcases hst_fields with ⟨hmBuf, hmodL, hmaskL, hbiasL⟩
  unfold liftInnerStageMod
  rw [hmBuf]
  by_cases heq : mOld = mNew
  · subst heq; simp
  · have hbeq : (mOld == mNew) = false := beq_eq_false_iff_ne.mpr heq
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, withStrictNat_eq, hmodL, hmaskL, hbiasL]
    set lOld := 2 * mOld + 1
    set lNew := 2 * mNew + 1
    set pad := mNew - mOld
    set uOld := unbiasTwosInner mOld curMod
    have huOld_def : ((curMod + repLimbMaskStrict lOld 160 (1 <<< 158)) &&&
        ((1 <<< (lOld * 160)) - 1)) = uOld := rfl
    rw [huOld_def]
    have huOld_lt : uOld < 2 ^ (lOld * 160) := by
      dsimp only [uOld, unbiasTwosInner]
      rw [show (1 <<< ((2 * mOld + 1) * 160)) - 1 = 2 ^ (lOld * 160) - 1 by
        dsimp only [lOld]; simp [Nat.shiftLeft_eq], nat_and_two_pow_sub_one]
      exact Nat.mod_lt _ (by positivity)
    set padBias := repLimbMaskStrict pad 160 (1 <<< 158)
    have hpad_sum : padBias = ∑ i ∈ Finset.range pad, 2 ^ 158 * (2 ^ 160) ^ i := by
      dsimp only [padBias]
      rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum pad 160 (2 ^ 158) (by dsimp only [pad]; omega_safe) (by decide)]
    have hpad_lt : padBias < 2 ^ (pad * 160) := by
      rw [hpad_sum]; exact sum_lt_pow_mul 160 pad _ (fun _ _ => by decide)
    set uNew := padBias + (uOld <<< (pad * 160)) + (padBias <<< ((pad + lOld) * 160))
    let fNew : ℕ → ℕ := fun idx =>
      if idx < pad then 2 ^ 158
      else if idx < pad + lOld then natLimb 160 uOld (idx - pad)
      else 2 ^ 158
    have hfNew_lt : ∀ idx < lNew, fNew idx < 2 ^ 160 := by
      intro idx _; dsimp only [fNew]; split_ifs
      · decide
      · exact natLimb_lt 160 uOld _
      · decide
    have huNew_sum : uNew = ∑ idx ∈ Finset.range lNew, fNew idx * (2 ^ 160) ^ idx := by
      have hlNew_split : lNew = (pad + lOld) + pad := by dsimp only [lNew, lOld, pad]; omega_safe
      rw [hlNew_split, Finset.sum_range_add, Finset.sum_range_add]
      dsimp only [uNew]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, hpad_sum, nat_eq_sum_natLimb 160 lOld uOld huOld_lt]
      congr 1; congr 1
      · refine Finset.sum_congr rfl fun i hi => by
          dsimp only [fNew]; simp [Finset.mem_range.mp hi]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi_lt := Finset.mem_range.mp hi
        dsimp only [fNew]
        simp only [show ¬(pad + i < pad) by omega_safe, show pad + i < pad + lOld by omega_safe,
          ↓reduceIte, Nat.add_sub_cancel_left]
        rw [mul_assoc, mul_comm pad 160, pow_mul, ← pow_add, add_comm i pad]
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i hi => ?_
        dsimp only [fNew]
        simp only [show ¬(pad + lOld + i < pad) by omega_safe,
          show ¬(pad + lOld + i < pad + lOld) by omega_safe, ↓reduceIte]
        rw [mul_assoc, mul_comm (pad + lOld) 160, pow_mul, ← pow_add, add_comm i (pad + lOld)]
    have huNew_lt : uNew < 2 ^ (lNew * 160) := by
      rw [huNew_sum]; exact sum_lt_pow_mul 160 lNew fNew hfNew_lt
    have hunbias_eq :
        unbiasTwosInner mNew
          (((uNew + 2 ^ (lNew * 160) - repLimbMaskStrict lNew 160 (1 <<< 158)) &&&
            (2 ^ (lNew * 160) - 1))) = uNew := by
      unfold unbiasTwosInner
      rw [show (1 <<< ((2 * mNew + 1) * 160)) - 1 = 2 ^ (lNew * 160) - 1 by
        dsimp only [lNew]; simp [Nat.shiftLeft_eq]]
      rw [nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
      have hbias_lt : repLimbMaskStrict lNew 160 (1 <<< 158) < 2 ^ (lNew * 160) := by
        rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
          repLimbMask_eq_sum lNew 160 (2 ^ 158) (by dsimp only [lNew]; omega_safe) (by decide)]
        exact sum_lt_pow_mul 160 lNew _ (fun _ _ => by decide)
      have hmod_add :
          ((uNew + 2 ^ (lNew * 160) - repLimbMaskStrict lNew 160 (1 <<< 158)) % 2 ^ (lNew * 160) +
            repLimbMaskStrict lNew 160 (1 <<< 158)) % 2 ^ (lNew * 160) =
          (uNew + 2 ^ (lNew * 160)) % 2 ^ (lNew * 160) := by
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (le_trans (le_of_lt hbias_lt) (Nat.le_add_left _ _))]
      change ((uNew + 2 ^ (lNew * 160) - repLimbMaskStrict lNew 160 (1 <<< 158)) % 2 ^ (lNew * 160) +
        repLimbMaskStrict lNew 160 (1 <<< 158)) % 2 ^ (lNew * 160) = uNew
      rw [hmod_add, Nat.add_mod_right, Nat.mod_eq_of_lt huNew_lt]
    rw [hunbias_eq]
    unfold evalLaurentInnerC
    have hlNew_split : 2 * mNew + 1 = (pad + lOld) + pad := by dsimp only [lOld, pad]; omega_safe
    rw [hlNew_split, Finset.sum_range_add, Finset.sum_range_add]
    have hlimb_uNew : ∀ idx < lNew, natLimb 160 uNew idx = fNew idx := by
      rw [huNew_sum]; exact natLimb_sum_pow_eq 160 lNew (by decide) fNew hfNew_lt
    have hz_lo : ∑ idx ∈ Finset.range pad,
        ((biasedLimbInner uNew idx : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp ((((((idx : ℤ) - (mNew : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) = 0 := by
      refine Finset.sum_eq_zero fun idx hidx => ?_
      have hi := Finset.mem_range.mp hidx
      dsimp only [biasedLimbInner]
      rw [hlimb_uNew idx (by dsimp only [lNew, pad] at hi ⊢; omega_safe)]
      dsimp only [fNew]; simp [hi]
    have hz_hi : ∑ i ∈ Finset.range pad,
        ((biasedLimbInner uNew (pad + lOld + i) : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
          Complex.exp (((((((pad + lOld + i : ℕ) : ℤ) - (mNew : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_lt := Finset.mem_range.mp hi
      dsimp only [biasedLimbInner]
      rw [hlimb_uNew (pad + lOld + i) (by dsimp only [lNew, lOld, pad] at hi_lt ⊢; omega_safe)]
      dsimp only [fNew]
      simp [show ¬(pad + lOld + i < pad) by omega_safe, show ¬(pad + lOld + i < pad + lOld) by omega_safe]
    rw [hz_lo, zero_add, hz_hi, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    have hlimb_mid : biasedLimbInner uNew (pad + i) = biasedLimbInner uOld i := by
      dsimp only [biasedLimbInner]
      rw [hlimb_uNew (pad + i) (by dsimp only [lNew, lOld, pad] at hi_lt ⊢; omega_safe)]
      dsimp only [fNew]
      simp [show ¬(pad + i < pad) by omega_safe, show pad + i < pad + lOld by omega_safe]
    have hmode_eq : (((pad + i : ℕ) : ℤ) - (mNew : ℤ)) = ((i : ℤ) - (mOld : ℤ)) := by
      dsimp only [pad]; omega_safe
    rw [hlimb_mid, hmode_eq]

private lemma finset_complex_sq_triangle {ι : Type*} (S : Finset ι) (F G H : ι → ℂ)
    {e₁ e₂ : ℝ} (he₁ : 0 ≤ e₁) (he₂ : 0 ≤ e₂)
    (h1 : (∑ i ∈ S, ‖F i - G i‖ ^ 2) ≤ e₁ ^ 2)
    (h2 : (∑ i ∈ S, ‖G i - H i‖ ^ 2) ≤ e₂ ^ 2) :
    (∑ i ∈ S, ‖F i - H i‖ ^ 2) ≤ (e₁ + e₂) ^ 2 := by
  have htri : ∀ i ∈ S, ‖F i - H i‖ ^ 2 ≤ (‖F i - G i‖ + ‖G i - H i‖) ^ 2 := by
    intro i _
    have h := norm_sub_le (F i) (G i) (H i)
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  refine (Finset.sum_le_sum htri).trans ?_
  have hrew : ∀ i, (‖F i - G i‖ + ‖G i - H i‖) ^ 2 =
      (‖F i - G i‖ - 0) ^ 2 + 2 * ((‖F i - G i‖ - 0) * (0 - (-‖G i - H i‖))) +
        (0 - (-‖G i - H i‖)) ^ 2 := fun _ => by ring
  have hlin := finset_l2_triangle S (fun i => ‖F i - G i‖) (fun _ => 0) (fun i => -‖G i - H i‖)
    he₁ he₂ (by simpa using h1) (by simpa using h2)
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) hlin
  ring

private lemma finset_sum_sq_triangle {τ ι : Type*} [DecidableEq τ]
    (T : Finset τ) (S : Finset ι) (X : τ → ι → ℝ) (b : τ → ℝ)
    (hb_nn : ∀ t ∈ T, 0 ≤ b t)
    (hX : ∀ t ∈ T, (∑ i ∈ S, (X t i) ^ 2) ≤ (b t) ^ 2) :
    (∑ i ∈ S, (∑ t ∈ T, X t i) ^ 2) ≤ (∑ t ∈ T, b t) ^ 2 := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T' ha ih =>
      have hb_a : 0 ≤ b a := hb_nn a (Finset.mem_insert_self a T')
      have hb_T' : 0 ≤ ∑ t ∈ T', b t :=
        Finset.sum_nonneg fun t ht => hb_nn t (Finset.mem_insert_of_mem ht)
      have hX_a : (∑ i ∈ S, (X a i - 0) ^ 2) ≤ (b a) ^ 2 := by
        simpa using hX a (Finset.mem_insert_self a T')
      have hX_T' : (∑ i ∈ S, (0 - (-∑ t ∈ T', X t i)) ^ 2) ≤ (∑ t ∈ T', b t) ^ 2 := by
        simpa using ih (fun t ht => hb_nn t (Finset.mem_insert_of_mem ht))
          (fun t ht => hX t (Finset.mem_insert_of_mem ht))
      have htri := finset_l2_triangle S (X a) (fun _ => 0) (fun i => -∑ t ∈ T', X t i)
        hb_a hb_T' hX_a hX_T'
      simpa [Finset.sum_insert ha, sub_neg_eq_add] using htri

private lemma innerSeedBase_swar_bound :
    swarGuardOk (mkSwarSumSpec 321 160 158 9) (unbiasTwosInner 160 innerSeedE1Twos321) = true ∧
    swarSumAbs (mkSwarSumSpec 321 160 158 9) (unbiasTwosInner 160 innerSeedE1Twos321) < 2 ^ 65 := by
  decide

/-! ## 6. Full 14-Stage Inner Wave Verification and 4D Box `ℓ²` Perturbation Theorem -/

private lemma four_factor_complex_sq_bound (u v : ℕ → ℂ) {η : ℝ} (hη : 0 ≤ η)
    (hu : (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2) ≤ 1)
    (hv : (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) ≤ 1)
    (hdiff : (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2) ≤ η ^ 2) :
    (∑ β ∈ auxDegreeBox, ‖(∏ r : Fin 4, u (β r)) - (∏ r : Fin 4, v (β r))‖ ^ 2) ≤
      (4 * η) ^ 2 := by
  let F0 : (Fin 4 → ℕ) → ℂ := fun β => u (β 0) * u (β 1) * u (β 2) * u (β 3)
  let F1 : (Fin 4 → ℕ) → ℂ := fun β => v (β 0) * u (β 1) * u (β 2) * u (β 3)
  let F2 : (Fin 4 → ℕ) → ℂ := fun β => v (β 0) * v (β 1) * u (β 2) * u (β 3)
  let F3 : (Fin 4 → ℕ) → ℂ := fun β => v (β 0) * v (β 1) * v (β 2) * u (β 3)
  let F4 : (Fin 4 → ℕ) → ℂ := fun β => v (β 0) * v (β 1) * v (β 2) * v (β 3)
  have hprod_eq : ∀ β : Fin 4 → ℕ,
      (∏ r : Fin 4, u (β r)) = F0 β ∧ (∏ r : Fin 4, v (β r)) = F4 β := by
    intro β
    simp [Fin.prod_univ_four, F0, F4, mul_assoc]
  -- Factorization helper over `auxDegreeBox = (Finset.range 2944)^4`:
  have hbox_prod : ∀ (g0 g1 g2 g3 : ℕ → ℝ),
      (∑ β ∈ auxDegreeBox, g0 (β 0) * g1 (β 1) * g2 (β 2) * g3 (β 3)) =
        (∑ k ∈ Finset.range 2944, g0 k) * (∑ k ∈ Finset.range 2944, g1 k) *
          (∑ k ∈ Finset.range 2944, g2 k) * (∑ k ∈ Finset.range 2944, g3 k) := by
    intro g0 g1 g2 g3
    let g : Fin 4 → ℕ → ℝ := ![g0, g1, g2, g3]
    have hpi := (Fintype.prod_sum (f := g) (s := fun _ => Finset.range 2944)).symm
    unfold auxDegreeBox
    simpa [Fin.prod_univ_four, g, mul_assoc] using hpi
  have hstep0 : (∑ β ∈ auxDegreeBox, ‖F0 β - F1 β‖ ^ 2) ≤ η ^ 2 := by
    have heq : ∀ β, ‖F0 β - F1 β‖ ^ 2 =
        ‖u (β 0) - v (β 0)‖ ^ 2 * ‖u (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 := by
      intro β
      have : F0 β - F1 β = (u (β 0) - v (β 0)) * u (β 1) * u (β 2) * u (β 3) := by
        dsimp only [F0, F1]; ring
      rw [this, norm_mul, norm_mul, norm_mul]; ring
    simp_rw [heq]
    rw [hbox_prod]
    have hnn_u : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_d : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2)
        ≤ η ^ 2 * 1 * 1 * 1 := by
          gcongr
      _ = η ^ 2 := by ring
  have hstep1 : (∑ β ∈ auxDegreeBox, ‖F1 β - F2 β‖ ^ 2) ≤ η ^ 2 := by
    have heq : ∀ β, ‖F1 β - F2 β‖ ^ 2 =
        ‖v (β 0)‖ ^ 2 * ‖u (β 1) - v (β 1)‖ ^ 2 * ‖u (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 := by
      intro β
      have : F1 β - F2 β = v (β 0) * (u (β 1) - v (β 1)) * u (β 2) * u (β 3) := by
        dsimp only [F1, F2]; ring
      rw [this, norm_mul, norm_mul, norm_mul]; ring
    simp_rw [heq]; rw [hbox_prod]
    have hnn_u : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_v : 0 ≤ ∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_d : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2)
        ≤ 1 * η ^ 2 * 1 * 1 := by gcongr
      _ = η ^ 2 := by ring
  have hstep2 : (∑ β ∈ auxDegreeBox, ‖F2 β - F3 β‖ ^ 2) ≤ η ^ 2 := by
    have heq : ∀ β, ‖F2 β - F3 β‖ ^ 2 =
        ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖u (β 2) - v (β 2)‖ ^ 2 * ‖u (β 3)‖ ^ 2 := by
      intro β
      have : F2 β - F3 β = v (β 0) * v (β 1) * (u (β 2) - v (β 2)) * u (β 3) := by
        dsimp only [F2, F3]; ring
      rw [this, norm_mul, norm_mul, norm_mul]; ring
    simp_rw [heq]; rw [hbox_prod]
    have hnn_u : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_v : 0 ≤ ∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_d : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k‖ ^ 2)
        ≤ 1 * 1 * η ^ 2 * 1 := by gcongr
      _ = η ^ 2 := by ring
  have hstep3 : (∑ β ∈ auxDegreeBox, ‖F3 β - F4 β‖ ^ 2) ≤ η ^ 2 := by
    have heq : ∀ β, ‖F3 β - F4 β‖ ^ 2 =
        ‖v (β 0)‖ ^ 2 * ‖v (β 1)‖ ^ 2 * ‖v (β 2)‖ ^ 2 * ‖u (β 3) - v (β 3)‖ ^ 2 := by
      intro β
      have : F3 β - F4 β = v (β 0) * v (β 1) * v (β 2) * (u (β 3) - v (β 3)) := by
        dsimp only [F3, F4]; ring
      rw [this, norm_mul, norm_mul, norm_mul]; ring
    simp_rw [heq]; rw [hbox_prod]
    have hnn_v : 0 ≤ ∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnn_d : 0 ≤ ∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖v k‖ ^ 2) *
          (∑ k ∈ Finset.range 2944, ‖u k - v k‖ ^ 2)
        ≤ 1 * 1 * 1 * η ^ 2 := by gcongr
      _ = η ^ 2 := by ring
  have h02 := finset_complex_sq_triangle auxDegreeBox F0 F1 F2 hη hη hstep0 hstep1
  have h24 := finset_complex_sq_triangle auxDegreeBox F2 F3 F4 hη hη hstep2 hstep3
  have h04 := finset_complex_sq_triangle auxDegreeBox F0 F2 F4 (by linarith) (by linarith) h02 h24
  have hrew : (∑ β ∈ auxDegreeBox, ‖(∏ r : Fin 4, u (β r)) - (∏ r : Fin 4, v (β r))‖ ^ 2) =
      ∑ β ∈ auxDegreeBox, ‖F0 β - F4 β‖ ^ 2 :=
    Finset.sum_congr rfl fun β _ => by rw [(hprod_eq β).1, (hprod_eq β).2]
  rw [hrew]
  exact h04.trans (le_of_eq (by ring))

private lemma natLimb_mod_pow (w M u j : ℕ) (hw : 0 < w) (hj : j < M) :
    natLimb w (u % 2 ^ (M * w)) j = natLimb w u j := by
  unfold natLimb
  have hsplit : M * w = j * w + (w + (M - 1 - j) * w) := by
    have : M = j + (1 + (M - 1 - j)) := by omega_safe
    calc M * w = (j + (1 + (M - 1 - j))) * w := by rw [← this]
      _ = j * w + (w + (M - 1 - j) * w) := by ring
  rw [hsplit, pow_add, pow_add]
  exact mod_mul_div_mod u (2 ^ (j * w)) (2 ^ w) (2 ^ ((M - 1 - j) * w)) (by positivity)

private lemma innerFast_extract_modes (mBuf uAll : ℕ) (hm : 511 ≤ mBuf) :
    let m160 := (1 <<< 160) - 1
    let bias160 := 1 <<< 158
    let uFromM511 := uAll >>> ((mBuf - 511) * 160)
    let uLo511 := uFromM511 &&& ((1 <<< (511 * 160)) - 1)
    let c0U := (uFromM511 >>> (511 * 160)) &&& m160
    let uHi511 := (uFromM511 >>> (512 * 160)) &&& ((1 <<< (511 * 160)) - 1)
    let uHi512 := uHi511 + (bias160 <<< (511 * 160))
    let uLoFwd512 := applyRev512_160 mkRev512Steps160 (bias160 + (uLo511 <<< 160))
    c0U = natLimb 160 uAll mBuf ∧
    biasedLimbInner uHi512 511 = 0 ∧
    biasedLimbInner uLoFwd512 511 = 0 ∧
    (∀ idx < 511,
      biasedLimbInner uHi512 idx = biasedLimbInner uAll (mBuf + 1 + idx) ∧
      biasedLimbInner uLoFwd512 idx = biasedLimbInner uAll (mBuf - 1 - idx)) := by
  intro m160 bias160 uFromM511 uLo511 c0U uHi511 uHi512 uLoFwd512
  have hfrom_limb : ∀ j : ℕ, natLimb 160 uFromM511 j = natLimb 160 uAll (mBuf - 511 + j) := by
    intro j
    dsimp only [uFromM511]
    rw [nat_shiftRight_eq_div_pow, mul_comm (mBuf - 511) 160, pow_mul, natLimb_div_pow_mul]
  have hc0 : c0U = natLimb 160 uAll mBuf := by
    have : c0U = natLimb 160 uFromM511 511 := by
      dsimp only [c0U, m160, natLimb]
      rw [show (1 <<< 160) - 1 = 2 ^ 160 - 1 by decide, nat_and_two_pow_sub_one,
        nat_shiftRight_eq_div_pow]
    rw [this, hfrom_limb 511, show mBuf - 511 + 511 = mBuf by omega_safe]
  have huHi511_lt : uHi511 < 2 ^ (511 * 160) := by
    dsimp only [uHi511]
    rw [show (1 <<< (511 * 160)) - 1 = 2 ^ (511 * 160) - 1 by simp [Nat.shiftLeft_eq],
      nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have huHi511_limb : ∀ idx < 511, natLimb 160 uHi511 idx = natLimb 160 uAll (mBuf + 1 + idx) := by
    intro idx hidx
    dsimp only [uHi511]
    rw [show (1 <<< (511 * 160)) - 1 = 2 ^ (511 * 160) - 1 by simp [Nat.shiftLeft_eq],
      nat_and_two_pow_sub_one, natLimb_mod_pow 160 511 _ idx (by decide) hidx,
      nat_shiftRight_eq_div_pow, mul_comm 512 160, pow_mul, natLimb_div_pow_mul,
      hfrom_limb, show mBuf - 511 + (512 + idx) = mBuf + 1 + idx by omega_safe]
  let fHi : ℕ → ℕ := fun idx => if idx < 511 then natLimb 160 uHi511 idx else 2 ^ 158
  have hfHi_lt : ∀ idx < 512, fHi idx < 2 ^ 160 := by
    intro idx _; dsimp only [fHi]; split_ifs; · exact natLimb_lt 160 uHi511 idx; · decide
  have huHi512_sum : uHi512 = ∑ idx ∈ Finset.range 512, fHi idx * (2 ^ 160) ^ idx := by
    dsimp only [uHi512, bias160]
    rw [Finset.sum_range_succ, nat_eq_sum_natLimb 160 511 uHi511 huHi511_lt]
    congr 1
    · refine Finset.sum_congr rfl fun idx hidx => by
        dsimp only [fHi]; simp [Finset.mem_range.mp hidx]
    · dsimp only [fHi]; simp [Nat.shiftLeft_eq, pow_mul]
  have huLo511_lt : uLo511 < 2 ^ (511 * 160) := by
    dsimp only [uLo511]
    rw [show (1 <<< (511 * 160)) - 1 = 2 ^ (511 * 160) - 1 by simp [Nat.shiftLeft_eq],
      nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have huLo511_limb : ∀ j < 511, natLimb 160 uLo511 j = natLimb 160 uAll (mBuf - 511 + j) := by
    intro j hj
    dsimp only [uLo511]
    rw [show (1 <<< (511 * 160)) - 1 = 2 ^ (511 * 160) - 1 by simp [Nat.shiftLeft_eq],
      nat_and_two_pow_sub_one, natLimb_mod_pow 160 511 _ j (by decide) hj, hfrom_limb]
  let fLoPad : ℕ → ℕ := fun k => if k = 0 then 2 ^ 158 else natLimb 160 uLo511 (k - 1)
  have hfLoPad_lt : ∀ k < 512, fLoPad k < 2 ^ 160 := by
    intro k _; dsimp only [fLoPad]; split_ifs; · decide; · exact natLimb_lt 160 uLo511 _
  have huLoPad_sum : bias160 + (uLo511 <<< 160) =
      ∑ k ∈ Finset.range 512, fLoPad k * (2 ^ 160) ^ k := by
    dsimp only [bias160]
    rw [Finset.sum_range_succ', nat_eq_sum_natLimb 160 511 uLo511 huLo511_lt,
      Nat.shiftLeft_eq, one_mul, Finset.sum_mul, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ => by
      dsimp only [fLoPad]; simp [mul_assoc, ← pow_succ]
  have huLoPad_lt : bias160 + (uLo511 <<< 160) < 2 ^ (512 * 160) := by
    rw [huLoPad_sum]; exact sum_lt_pow_mul 160 512 fLoPad hfLoPad_lt
  refine ⟨hc0, ?_, ?_, fun idx hidx => ⟨?_, ?_⟩⟩
  · dsimp only [biasedLimbInner]
    rw [huHi512_sum, natLimb_sum_pow_eq 160 512 (by decide) fHi hfHi_lt 511 (by decide)]
    dsimp only [fHi]; simp
  · dsimp only [biasedLimbInner, uLoFwd512]
    rw [applyRevInnerModes_eq _ 511 huLoPad_lt (by decide), Nat.sub_self,
      huLoPad_sum, natLimb_sum_pow_eq 160 512 (by decide) fLoPad hfLoPad_lt 0 (by decide)]
    dsimp only [fLoPad]; simp
  · dsimp only [biasedLimbInner]
    rw [huHi512_sum, natLimb_sum_pow_eq 160 512 (by decide) fHi hfHi_lt idx (by omega_safe)]
    dsimp only [fHi]; simp [hidx, huHi511_limb idx hidx]
  · dsimp only [biasedLimbInner, uLoFwd512]
    rw [applyRevInnerModes_eq _ idx huLoPad_lt (by omega_safe),
      huLoPad_sum, natLimb_sum_pow_eq 160 512 (by decide) fLoPad hfLoPad_lt (511 - idx) (by omega_safe)]
    dsimp only [fLoPad]
    have hne0 : 511 - idx ≠ 0 := by omega_safe
    simp only [hne0, ↓reduceIte, huLo511_limb (511 - idx - 1) (by omega_safe),
      show mBuf - 511 + (511 - idx - 1) = mBuf - 1 - idx by omega_safe]

private lemma innerFast_next_poly_sound (mBuf depthL : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (hpow : 2 * mBuf + 1 ≤ 2 ^ depthL) (hdepth : depthL ≤ 14)
    (curMod w1N : ℕ)
    (hw1_lt : w1N < 2 ^ 71)
    (huAll_lt : unbiasTwosInner mBuf curMod < 2 ^ ((2 * mBuf + 1) * 160))
    (hw1_eq : w1N = ∑ i ∈ Finset.range (2 * mBuf + 1),
      (biasedLimbInner (unbiasTwosInner mBuf curMod) i).natAbs) :
    let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
    let st := fst.base
    let uAll := unbiasTwosInner mBuf curMod
    let curNeg := uAll < st.biasL
    let curMag := if curNeg then st.biasL - uAll else uAll - st.biasL
    let magProd := (curMag * fst.e1Mag) &&& st.maskP
    let rawP := if curNeg != fst.e1Neg then (st.modP - magProd) &&& st.maskP else magProd
    let uP := (rawP + st.biasP) &&& st.maskP
    let uTLo := uP &&& st.maskTail
    let uTHi := uP >>> ((160 + st.lBuf) * 160)
    let gTLo := swarSumAbsCPS st.specTail uTLo (fun g _ => g)
    let tailLo := swarSumAbsCPS st.specTail uTLo (fun _ s => s)
    let gTHi := swarSumAbsCPS st.specTail uTHi (fun g _ => g)
    let tailHi := swarSumAbsCPS st.specTail uTHi (fun _ s => s)
    let eTail := (tailLo + tailHi + (1 <<< 64) - 1) >>> 64
    let centralU := (uP >>> (160 * 160)) &&& st.maskL
    let nxtSh := ((centralU + st.rHalfL) >>> 64) &&& st.kShiftL
    let nxtM := (nxtSh + st.modL - st.bAfterL) &&& st.maskL
    (gTLo && gTHi) = true →
      ∀ y : ℝ,
        ‖evalLaurentInnerC mBuf uAll y *
            evalLaurentInnerC 160 (unbiasTwosInner 160 innerSeedE1Twos321) y -
          evalLaurentInnerC mBuf (unbiasTwosInner mBuf nxtM) y‖ ≤
        ((eTail + (mBuf + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
  intro fst st uAll curNeg curMag magProd rawP uP uTLo uTHi gTLo tailLo gTHi tailHi
    eTail centralU nxtSh nxtM hgTail y
  simp only [Bool.and_eq_true] at hgTail
  set lBuf := 2 * mBuf + 1
  set lProd := lBuf + 320
  have hst_eq : st = mkInnerPowerStageCPS mBuf depthL innerSeedE1Twos321 id :=
    (mkInnerFastStage_tiles_sound mBuf depthL innerSeedE1Twos321).1
  have hst_fields :
      st.mBuf = mBuf ∧ st.lBuf = lBuf ∧
      st.modL = 2 ^ (lBuf * 160) ∧ st.maskL = 2 ^ (lBuf * 160) - 1 ∧
      st.biasL = repLimbMaskStrict lBuf 160 (1 <<< 158) ∧
      st.rHalfL = repLimbMaskStrict lBuf 160 (1 <<< 63) ∧
      st.kShiftL = repLimbMaskStrict lBuf 160 ((1 <<< 96) - 1) ∧
      st.bAfterL = repLimbMaskStrict lBuf 160 (1 <<< 94) ∧
      st.modP = 2 ^ (lProd * 160) ∧ st.maskP = 2 ^ (lProd * 160) - 1 ∧
      st.biasP = repLimbMaskStrict lProd 160 (1 <<< 158) ∧
      st.specTail = mkSwarSumSpec 160 160 158 8 ∧
      st.maskTail = 2 ^ (160 * 160) - 1 := by
    rw [hst_eq]; dsimp only [mkInnerPowerStageCPS, lBuf, lProd]
    simp [withStrictNat_eq, mkSwarSumSpecStrict_eq, Nat.shiftLeft_eq]
  rcases hst_fields with ⟨_, hlBuf_eq, hmodL, hmaskL, hbiasL, hrHalfL, hkShiftL, hbAfterL,
    hmodP, hmaskP, hbiasP, hspecTail, hmaskTail⟩
  -- Unpack `uE1` and its `ℓ¹` norm `< 2^65`:
  set uE1 := unbiasTwosInner 160 innerSeedE1Twos321
  obtain ⟨hgE1, hw1E1_lt⟩ := innerSeedBase_swar_bound
  obtain ⟨huE1_lt, hw1E1_eq⟩ := swarSumAbs_sound 321 160 158 9 uE1
    (by decide) (by decide) (by decide) (by decide) (by decide) hgE1
  set w1E1 := swarSumAbs (mkSwarSumSpec 321 160 158 9) uE1
  -- Establish `(uAll : ℤ) - (st.biasL : ℤ)` and `(uE1 : ℤ) - (bias321 : ℤ)`:
  let A : ℕ → ℤ := biasedLimbInner uAll
  let B : ℕ → ℤ := biasedLimbInner uE1
  have huAll_poly : (uAll : ℤ) - (st.biasL : ℤ) =
      ∑ i ∈ Finset.range lBuf, A i * ((2 ^ 160 : ℕ) : ℤ) ^ i := by
    rw [hbiasL, repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum lBuf 160 (2 ^ 158) (by dsimp only [lBuf]; omega_safe) (by decide)]
    conv_lhs => rw [nat_eq_sum_natLimb 160 lBuf uAll huAll_lt]
    push_cast; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [A, biasedLimbInner]; ring
  set bias321 := repLimbMaskStrict 321 160 (1 <<< 158)
  have huE1_poly : (uE1 : ℤ) - (bias321 : ℤ) =
      ∑ j ∈ Finset.range 321, B j * ((2 ^ 160 : ℕ) : ℤ) ^ j := by
    dsimp only [bias321]
    rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
      repLimbMask_eq_sum 321 160 (2 ^ 158) (by decide) (by decide)]
    conv_lhs => rw [nat_eq_sum_natLimb 160 321 uE1 huE1_lt]
    push_cast; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by dsimp only [B, biasedLimbInner]; ring
  have he1_sign :
      (if fst.e1Neg then -(fst.e1Mag : ℤ) else (fst.e1Mag : ℤ)) = (uE1 : ℤ) - (bias321 : ℤ) := by
    have hpair : (fst.e1Neg, fst.e1Mag) =
        (decide (uE1 < bias321), if uE1 < bias321 then bias321 - uE1 else uE1 - bias321) := by
      dsimp only [fst, mkInnerFastStageVal, mkInnerFastStageCPS]
      set b0 := mkInnerPowerStageCPS mBuf depthL innerSeedE1Twos321 id
      have hmk : ∀ {α : Type} (f : InnerPowerStage → α),
          mkInnerPowerStageCPS mBuf depthL innerSeedE1Twos321 f = f b0 := by
        intro α f; dsimp only [b0, mkInnerPowerStageCPS]; simp only [withStrictNat_eq]
      rw [hmk]
      simp only [withStrictNat_eq, withStrictBool_eq, withStrictSwarSumSpec_eq,
        withStrictTripleList_eq, withStrictPairList_eq]
      -- `build4SuperTilesCPS` does not touch `e1Neg` or `e1Mag`:
      have hconst : ∀ {β : Type} (cVal : β) (cnt : ℕ) (ges gos : List (ℕ × ℕ)) (okA : Bool)
          (a0 a1 a2 a3 b1 b2 b3 b4 : ℕ) (ac : List SuperTile32_272),
          build4SuperTilesCPS (repLimbMaskStrict 368 272 ((1 <<< 68) - 1)) cnt
            ges gos okA a0 a1 a2 a3 b1 b2 b3 b4 ac (fun _ _ _ _ _ _ _ _ _ _ => cVal) = cVal := by
        intro β cVal cnt; induction cnt with
        | zero => intros; rfl
        | succ cnt ih =>
            intros; dsimp only [build4SuperTilesCPS]
            rcases pop32ToGroup _ _ _ _ _ _ with ⟨_, _, _, _, _, _, _⟩
            rcases pop32ToGroup _ _ _ _ _ _ with ⟨_, _, _, _, _, _, _⟩
            simp only [withStrictBool_eq]; exact ih _ _ _ _ _ _ _ _ _ _ _ _
      have hrev_const : ∀ {β : Type} (cVal : β) (ts ac : List SuperTile32_272),
          strictRevSuperTilesCPS ts ac (fun _ => cVal) = cVal := by
        intro β cVal ts ac; rw [strictRevSuperTilesCPS_eq]
      -- Evaluate `(fst.e1Neg, fst.e1Mag)` by projecting out of the record:
      change (build4SuperTilesCPS _ 4 _ _ _ _ _ _ _ _ _ _ _ _ fun t1 ok1 a0 a1 a2 a3 c0 c1 c2 c3 =>
        build4SuperTilesCPS _ 4 _ _ ok1 a0 a1 a2 a3 c0 c1 c2 c3 t1 fun t2 ok2 a0 a1 a2 a3 c0 c1 c2 c3 =>
        build4SuperTilesCPS _ 4 _ _ ok2 a0 a1 a2 a3 c0 c1 c2 c3 t2 fun t3 ok3 a0 a1 a2 a3 c0 c1 c2 c3 =>
        build4SuperTilesCPS _ 4 _ _ ok3 a0 a1 a2 a3 c0 c1 c2 c3 t3 fun t4 _ _ _ _ _ _ _ _ _ =>
        strictRevSuperTilesCPS t4 [] fun _ =>
        (decide (uE1 < bias321), if uE1 < bias321 then bias321 - uE1 else uE1 - bias321)) = _
      simp only [hrev_const, hconst]
    have h1 := congrArg Prod.fst hpair
    have h2 := congrArg Prod.snd hpair
    dsimp only at h1 h2
    rw [h1, h2]
    by_cases hlt : uE1 < bias321
    · simp [hlt]; omega_safe
    · simp [hlt]; omega_safe
  have hcur_sign :
      (if curNeg then -(curMag : ℤ) else (curMag : ℤ)) = (uAll : ℤ) - (st.biasL : ℤ) := by
    dsimp only [curNeg, curMag]
    by_cases hlt : uAll < st.biasL
    · simp [hlt]; omega_safe
    · simp [hlt]; omega_safe
  -- Product polynomial coefficients `P k`:
  let P : ℕ → ℤ := fun k =>
    ∑ ij ∈ (Finset.range lBuf ×ˢ Finset.range 321).filter (fun ij => ij.1 + ij.2 = k),
      A ij.1 * B ij.2
  have hP_bd : ∀ k < lProd, |P k| < 2 ^ 136 := by
    intro k _
    have hle : |P k| ≤ (w1N : ℤ) * (w1E1 : ℤ) := by
      dsimp only [P]
      calc |∑ ij ∈ (Finset.range lBuf ×ˢ Finset.range 321).filter (fun ij => ij.1 + ij.2 = k),
              A ij.1 * B ij.2|
          ≤ ∑ ij ∈ (Finset.range lBuf ×ˢ Finset.range 321).filter (fun ij => ij.1 + ij.2 = k),
              |A ij.1 * B ij.2| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ ij ∈ Finset.range lBuf ×ˢ Finset.range 321, |A ij.1| * |B ij.2| := by
            refine le_trans (le_of_eq (Finset.sum_congr rfl fun ij _ => abs_mul _ _)) ?_
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
        _ = (∑ i ∈ Finset.range lBuf, |A i|) * (∑ j ∈ Finset.range 321, |B j|) := by
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = (w1N : ℤ) * (w1E1 : ℤ) := by
            rw [hw1_eq, hw1E1_eq]; push_cast
            congr 1 <;> (refine Finset.sum_congr rfl fun idx _ => ?_;
              dsimp only [A, B, biasedLimbInner]; rw [Int.abs_eq_natAbs, Int.cast_natCast])
    calc |P k| ≤ (w1N : ℤ) * (w1E1 : ℤ) := hle
      _ < (2 ^ 71 : ℤ) * (2 ^ 65 : ℤ) :=
          mul_lt_mul'' (by exact_mod_cast hw1_lt) (by exact_mod_cast hw1E1_lt)
            (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      _ = 2 ^ 136 := by norm_num
  have hrawP_mod : (((2 ^ (lProd * 160) : ℕ) : ℤ)) ∣
      ((rawP : ℤ) - ∑ k ∈ Finset.range lProd, P k * ((2 ^ 160 : ℕ) : ℤ) ^ k) := by
    have hcauchy := sum_radix_mul_eq_cauchy ((2 ^ 160 : ℕ) : ℤ) lBuf 321 A B
      (by dsimp only [lBuf]; omega_safe) (by decide)
    have hlProd_eq : lBuf + 321 - 1 = lProd := by dsimp only [lProd]; omega_safe
    rw [hlProd_eq] at hcauchy
    have hprod_eq : ((uAll : ℤ) - (st.biasL : ℤ)) * ((uE1 : ℤ) - (bias321 : ℤ)) =
        ∑ k ∈ Finset.range lProd, P k * ((2 ^ 160 : ℕ) : ℤ) ^ k := by
      rw [huAll_poly, huE1_poly]; exact hcauchy
    rw [← hprod_eq, ← hcur_sign, ← he1_sign]
    dsimp only [rawP, magProd]
    rw [hmodP, hmaskP, nat_and_two_pow_sub_one]
    set M := ((2 ^ (lProd * 160) : ℕ) : ℤ)
    set prodNat := curMag * fst.e1Mag
    have hrem_lt : prodNat % 2 ^ (lProd * 160) < 2 ^ (lProd * 160) :=
      Nat.mod_lt _ (by positivity)
    cases hcn : curNeg <;> cases hen : fst.e1Neg
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_mod]
      have := Int.emod_def (prodNat : ℤ) M
      refine ⟨-((prodNat : ℤ) / M), ?_⟩; push_cast at this ⊢; linarith
    · simp only [bne_iff_ne, ne_eq, Bool.false_ne_true, not_false_eq_true, decide_true,
        ↓reduceIte, nat_and_two_pow_sub_one, Int.natCast_mod,
        Nat.cast_sub (le_of_lt hrem_lt), Int.natCast_mod]
      have h1 := Int.emod_def (M - (prodNat : ℤ) % M) M
      have h2 := Int.emod_def (prodNat : ℤ) M
      refine ⟨1 - (prodNat : ℤ) / M - (M - (prodNat : ℤ) % M) / M, ?_⟩
      push_cast at h1 h2 ⊢; linarith
    · rw [show (true != false) = true from rfl]
      simp only [↓reduceIte, nat_and_two_pow_sub_one, Int.natCast_mod,
        Nat.cast_sub (le_of_lt hrem_lt), Int.natCast_mod]
      have h1 := Int.emod_def (M - (prodNat : ℤ) % M) M
      have h2 := Int.emod_def (prodNat : ℤ) M
      refine ⟨1 - (prodNat : ℤ) / M - (M - (prodNat : ℤ) % M) / M, ?_⟩
      push_cast at h1 h2 ⊢; linarith
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Int.natCast_mod]
      have := Int.emod_def (prodNat : ℤ) M
      refine ⟨-((prodNat : ℤ) / M), ?_⟩; push_cast at this ⊢; linarith
  have huP_eq : uP = ∑ k ∈ Finset.range lProd, (P k + 2 ^ 158).toNat * (2 ^ 160) ^ k := by
    dsimp only [uP]
    rw [hmaskP, hbiasP, nat_and_two_pow_sub_one]
    have hbiasP_sum : repLimbMaskStrict lProd 160 (1 <<< 158) =
        ∑ k ∈ Finset.range lProd, 2 ^ 158 * (2 ^ 160) ^ k := by
      rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum lProd 160 (2 ^ 158) (by dsimp only [lProd, lBuf]; omega_safe) (by decide)]
    set target := ∑ k ∈ Finset.range lProd, (P k + 2 ^ 158).toNat * (2 ^ 160) ^ k
    have htarget_lt : target < 2 ^ (lProd * 160) := by
      refine sum_lt_pow_mul 160 lProd _ fun k hk => ?_
      have hp := hP_bd k hk; have := le_abs_self (P k)
      have hlt_z : P k + 2 ^ 158 < (2 ^ 160 : ℤ) := by linarith
      omega_safe
    have htarget_z : (target : ℤ) =
        (∑ k ∈ Finset.range lProd, P k * ((2 ^ 160 : ℕ) : ℤ) ^ k) +
          (repLimbMaskStrict lProd 160 (1 <<< 158) : ℤ) := by
      dsimp only [target]; rw [hbiasP_sum]; push_cast; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hp := hP_bd k (Finset.mem_range.mp hk); have := neg_abs_le (P k)
      rw [Int.toNat_of_nonneg (by linarith), add_mul]
    obtain ⟨q, hq⟩ := hrawP_mod
    have heq_z : ((rawP + repLimbMaskStrict lProd 160 (1 <<< 158) : ℕ) : ℤ) =
        (target : ℤ) + ((2 ^ (lProd * 160) : ℕ) : ℤ) * q := by
      rw [Nat.cast_add, htarget_z]; linarith
    have hmod_z : (((rawP + repLimbMaskStrict lProd 160 (1 <<< 158) : ℕ) : ℤ) %
        ((2 ^ (lProd * 160) : ℕ) : ℤ)) = (target : ℤ) := by
      rw [heq_z, Int.add_mul_emod_self_left,
        Int.emod_eq_of_lt (Nat.cast_nonneg _) (by exact_mod_cast htarget_lt)]
    rw [← Int.natCast_mod] at hmod_z
    exact_mod_cast hmod_z
  have huP_limb : ∀ k < lProd, natLimb 160 uP k = (P k + 2 ^ 158).toNat := by
    rw [huP_eq]
    refine natLimb_sum_pow_eq 160 lProd (by decide) _ fun k hk => ?_
    have hp := hP_bd k hk; have := le_abs_self (P k)
    have hlt_z : P k + 2 ^ 158 < (2 ^ 160 : ℤ) := by linarith
    omega_safe
  -- Extract `tailLo` and `tailHi` via `swarSumAbs_sound`:
  have htailLo_eq : tailLo = ∑ k ∈ Finset.range 160, (P k).natAbs := by
    dsimp only [tailLo, gTLo, swarSumAbsCPS] at hgTail ⊢
    simp only [withStrictNat_eq, withStrictBool_eq, swarAbsPackedStrict_eq,
      swarFoldDownStrict_eq, hspecTail] at hgTail ⊢
    obtain ⟨_, hsum⟩ := swarSumAbs_sound 160 160 158 8 uTLo
      (by decide) (by decide) (by decide) (by decide) (by decide) hgTail.1
    rw [hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt := Finset.mem_range.mp hk
    dsimp only [uTLo]
    rw [hmaskTail, nat_and_two_pow_sub_one, natLimb_mod_pow 160 160 uP k (by decide) hk_lt,
      huP_limb k (by dsimp only [lProd, lBuf]; omega_safe)]
    have hp := hP_bd k (by dsimp only [lProd, lBuf]; omega_safe); have := neg_abs_le (P k)
    rw [Int.toNat_of_nonneg (by linarith), show ((2 ^ 158 : ℕ) : ℤ) = 2 ^ 158 by rfl,
      add_sub_cancel_right]
  have htailHi_eq : tailHi = ∑ k ∈ Finset.range 160, (P (160 + lBuf + k)).natAbs := by
    dsimp only [tailHi, gTHi, swarSumAbsCPS] at hgTail ⊢
    simp only [withStrictNat_eq, withStrictBool_eq, swarAbsPackedStrict_eq,
      swarFoldDownStrict_eq, hspecTail] at hgTail ⊢
    obtain ⟨_, hsum⟩ := swarSumAbs_sound 160 160 158 8 uTHi
      (by decide) (by decide) (by decide) (by decide) (by decide) hgTail.2
    rw [hsum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt := Finset.mem_range.mp hk
    dsimp only [uTHi]
    rw [hlBuf_eq, nat_shiftRight_eq_div_pow, mul_comm (160 + lBuf) 160, pow_mul,
      natLimb_div_pow_mul, huP_limb (160 + lBuf + k) (by dsimp only [lProd, lBuf]; omega_safe)]
    have hp := hP_bd (160 + lBuf + k) (by dsimp only [lProd, lBuf]; omega_safe); have := neg_abs_le (P (160 + lBuf + k))
    rw [Int.toNat_of_nonneg (by linarith), show ((2 ^ 158 : ℕ) : ℤ) = 2 ^ 158 by rfl,
      add_sub_cancel_right]
  -- Extract `centralU` and `unbiasTwosInner mBuf nxtM`:
  have hcentralU_eq : centralU =
      ∑ i ∈ Finset.range lBuf, (P (160 + i) + 2 ^ 158).toNat * (2 ^ 160) ^ i := by
    dsimp only [centralU]
    rw [hmaskL, nat_and_two_pow_sub_one]
    have hlt_c : centralU < 2 ^ (lBuf * 160) := by
      dsimp only [centralU]; rw [hmaskL, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
    conv_lhs => rw [← hmaskL, ← nat_and_two_pow_sub_one]; rw [hmaskL]
    change centralU = _
    rw [nat_eq_sum_natLimb 160 lBuf centralU hlt_c]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_lt := Finset.mem_range.mp hi
    dsimp only [centralU]
    rw [hmaskL, nat_and_two_pow_sub_one, natLimb_mod_pow 160 lBuf _ i (by decide) hi_lt,
      nat_shiftRight_eq_div_pow, pow_mul, natLimb_div_pow_mul,
      huP_limb (160 + i) (by dsimp only [lProd, lBuf] at hi_lt ⊢; omega_safe)]
  let Q : ℕ → ℤ := fun i =>
    ((((P (160 + i) + 2 ^ 158).toNat + 2 ^ 63) / 2 ^ 64 : ℕ) : ℤ) - 2 ^ 94
  have hQ_round : ∀ i < lBuf, |Q i * 2 ^ 64 - P (160 + i)| ≤ 2 ^ 63 ∧ |Q i| < 2 ^ 80 := by
    intro i hi
    have hp := hP_bd (160 + i) (by dsimp only [lProd, lBuf] at hi ⊢; omega_safe)
    have h1 := neg_abs_le (P (160 + i)); have h2 := le_abs_self (P (160 + i))
    set X := (P (160 + i) + 2 ^ 158).toNat + 2 ^ 63
    have hX_z : (X : ℤ) = P (160 + i) + 2 ^ 158 + 2 ^ 63 := by
      dsimp only [X]; push_cast; rw [Int.toNat_of_nonneg (by linarith)]
    have hdm := Nat.div_add_mod X (2 ^ 64)
    have hrem := Nat.mod_lt X (by positivity : 0 < 2 ^ 64)
    have hdm_z : ((X / 2 ^ 64 : ℕ) : ℤ) * 2 ^ 64 + ((X % 2 ^ 64 : ℕ) : ℤ) = (X : ℤ) := by
      exact_mod_cast hdm
    have hrem_z : 0 ≤ ((X % 2 ^ 64 : ℕ) : ℤ) ∧ ((X % 2 ^ 64 : ℕ) : ℤ) < 2 ^ 64 :=
      ⟨Nat.cast_nonneg _, by exact_mod_cast hrem⟩
    dsimp only [Q]
    constructor
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  have hnxt_unbias : unbiasTwosInner mBuf nxtM =
      ∑ i ∈ Finset.range lBuf, (Q i + 2 ^ 158).toNat * (2 ^ 160) ^ i := by
    have hnxtSh_eq : nxtSh =
        ∑ i ∈ Finset.range lBuf,
          (((P (160 + i) + 2 ^ 158).toNat + 2 ^ 63) / 2 ^ 64) * (2 ^ 160) ^ i := by
      dsimp only [nxtSh]
      rw [hcentralU_eq, hrHalfL, hkShiftL, repLimbMaskStrict_eq, repLimbMaskStrict_eq,
        show (1 <<< 63 : ℕ) = 2 ^ 63 by simp [Nat.shiftLeft_eq],
        show (1 <<< 96) - 1 = 2 ^ (160 - 64) - 1 by decide,
        repLimbMask_eq_sum lBuf 160 (2 ^ 63) (by dsimp only [lBuf]; omega_safe) (by decide),
        ← Finset.sum_add_distrib]
      have hadd_in :
          (∑ x ∈ Finset.range lBuf,
            ((P (160 + x) + 2 ^ 158).toNat * (2 ^ 160) ^ x + 2 ^ 63 * (2 ^ 160) ^ x)) =
          ∑ x ∈ Finset.range lBuf,
            ((P (160 + x) + 2 ^ 158).toNat + 2 ^ 63) * (2 ^ 160) ^ x :=
        Finset.sum_congr rfl fun x _ => (add_mul _ _ _).symm
      rw [hadd_in]
      exact swarParallelShr_eq_sum lBuf 160 64 (by dsimp only [lBuf]; omega_safe) (by decide) _
        (fun i hi => by
          have hp := hP_bd (160 + i) (by dsimp only [lProd, lBuf] at hi ⊢; omega_safe)
          have := le_abs_self (P (160 + i))
          have hlt_z : P (160 + i) + 2 ^ 158 + 2 ^ 63 < (2 ^ 160 : ℤ) := by linarith
          omega_safe)
    unfold unbiasTwosInner
    dsimp only [nxtM]
    rw [hnxtSh_eq, hmodL, hmaskL, hbAfterL,
      show (1 <<< ((2 * mBuf + 1) * 160)) - 1 = 2 ^ (lBuf * 160) - 1 by
        dsimp only [lBuf]; simp [Nat.shiftLeft_eq],
      nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
    set target := ∑ i ∈ Finset.range lBuf, (Q i + 2 ^ 158).toNat * (2 ^ 160) ^ i
    have htarget_lt : target < 2 ^ (lBuf * 160) := by
      refine sum_lt_pow_mul 160 lBuf _ fun i hi => ?_
      have hq := (hQ_round i hi).2; have := le_abs_self (Q i)
      have hlt_z : Q i + 2 ^ 158 < (2 ^ 160 : ℤ) := by linarith
      omega_safe
    have hbAfter_sum : repLimbMaskStrict lBuf 160 (1 <<< 94) =
        ∑ i ∈ Finset.range lBuf, 2 ^ 94 * (2 ^ 160) ^ i := by
      rw [repLimbMaskStrict_eq, show (1 <<< 94 : ℕ) = 2 ^ 94 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum lBuf 160 (2 ^ 94) (by dsimp only [lBuf]; omega_safe) (by decide)]
    have hbiasL_sum : repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158) =
        ∑ i ∈ Finset.range lBuf, 2 ^ 158 * (2 ^ 160) ^ i := by
      dsimp only [lBuf]
      rw [repLimbMaskStrict_eq, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq],
        repLimbMask_eq_sum (2 * mBuf + 1) 160 (2 ^ 158) (by omega_safe) (by decide)]
    have hbAfter_lt : repLimbMaskStrict lBuf 160 (1 <<< 94) < 2 ^ (lBuf * 160) := by
      rw [hbAfter_sum]; exact sum_lt_pow_mul 160 lBuf _ (fun _ _ => by decide)
    set sSh := ∑ i ∈ Finset.range lBuf,
      (((P (160 + i) + 2 ^ 158).toNat + 2 ^ 63) / 2 ^ 64) * (2 ^ 160) ^ i
    have hmod_collapse :
        ((sSh + 2 ^ (lBuf * 160) - repLimbMaskStrict lBuf 160 (1 <<< 94)) % 2 ^ (lBuf * 160) +
          repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158)) % 2 ^ (lBuf * 160) =
        (sSh + 2 ^ (lBuf * 160) - repLimbMaskStrict lBuf 160 (1 <<< 94) +
          repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158)) % 2 ^ (lBuf * 160) := by
      rw [Nat.mod_add_mod]
    change ((sSh + 2 ^ (lBuf * 160) - repLimbMaskStrict lBuf 160 (1 <<< 94)) % 2 ^ (lBuf * 160) +
      repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158)) % 2 ^ (lBuf * 160) = target
    rw [hmod_collapse]
    have hexact_eq :
        sSh + 2 ^ (lBuf * 160) - repLimbMaskStrict lBuf 160 (1 <<< 94) +
          repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158) =
        target + 2 ^ (lBuf * 160) := by
      have hz :
          (((sSh + 2 ^ (lBuf * 160) - repLimbMaskStrict lBuf 160 (1 <<< 94) +
            repLimbMaskStrict (2 * mBuf + 1) 160 (1 <<< 158) : ℕ) : ℤ)) =
          ((target + 2 ^ (lBuf * 160) : ℕ) : ℤ) := by
        rw [Nat.cast_add, Nat.cast_sub (le_trans (le_of_lt hbAfter_lt) (Nat.le_add_left _ _)),
          Nat.cast_add, Nat.cast_add]
        dsimp only [sSh, target]
        rw [hbAfter_sum, hbiasL_sum]; push_cast
        have hsum_eq :
            (∑ x ∈ Finset.range lBuf,
              ((((P (160 + x) + 2 ^ 158).toNat + 2 ^ 63) / 2 ^ 64 : ℕ) : ℤ) * (2 ^ 160) ^ x) -
            (∑ x ∈ Finset.range lBuf, (2 ^ 94 : ℤ) * (2 ^ 160) ^ x) +
            (∑ x ∈ Finset.range lBuf, (2 ^ 158 : ℤ) * (2 ^ 160) ^ x) =
            ∑ x ∈ Finset.range lBuf, ((Q x + 2 ^ 158).toNat : ℤ) * (2 ^ 160) ^ x := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hq := (hQ_round i (Finset.mem_range.mp hi)).2; have := neg_abs_le (Q i)
          rw [Int.toNat_of_nonneg (by linarith)]; dsimp only [Q]; ring
        linarith
      exact_mod_cast hz
    rw [hexact_eq, Nat.add_mod_right, Nat.mod_eq_of_lt htarget_lt]
  -- Now compare `evalLaurentInnerC mBuf uAll y * evalLaurentInnerC 160 uE1 y` vs `evalLaurentInnerC mBuf (unbiasTwosInner mBuf nxtM) y`!
  let E_mode : ℕ → ℂ := fun k =>
    Complex.exp ((((((k : ℤ) - ((mBuf + 160 : ℕ) : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I)
  have hE_norm : ∀ k, ‖E_mode k‖ = 1 := fun k => by
    dsimp only [E_mode]; exact Complex.norm_exp_ofReal_mul_I _
  have hprod_laurent :
      evalLaurentInnerC mBuf uAll y * evalLaurentInnerC 160 uE1 y =
        ∑ k ∈ Finset.range lProd, (((P k : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode k := by
    unfold evalLaurentInnerC
    rw [Finset.sum_mul]
    have hprod_2d :
        (∑ i ∈ Finset.range (2 * mBuf + 1),
          ∑ j ∈ Finset.range (2 * 160 + 1),
            ((((A i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) *
              Complex.exp ((((((i : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I)) *
            ((((B j : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) *
              Complex.exp ((((((j : ℤ) - (160 : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I))) =
        ∑ ij ∈ Finset.range lBuf ×ˢ Finset.range 321,
          ((((A ij.1 * B ij.2 : ℤ) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (ij.1 + ij.2) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp_mul :
          Complex.exp ((((((i : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) *
            Complex.exp ((((((j : ℤ) - (160 : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) =
          E_mode (i + j) := by
        dsimp only [E_mode]
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      calc ((((A i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * _) * ((((B j : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * _)
          = ((((A i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * (((B j : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ)) *
              (Complex.exp _ * Complex.exp _) := by ring
        _ = ((((A i * B j : ℤ) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (i + j) := by
              rw [hexp_mul]; congr 1; push_cast; ring
    have h1 :
        (∑ x ∈ Finset.range (2 * mBuf + 1),
          ((biasedLimbInner uAll x : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
            Complex.exp ((((((x : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I) *
          ∑ x_1 ∈ Finset.range (2 * 160 + 1),
            ((biasedLimbInner uE1 x_1 : ℝ) / (2 : ℝ) ^ 64 : ℂ) *
              Complex.exp ((((((x_1 : ℤ) - (160 : ℤ) : ℤ) : ℝ) / 8) * y : ℝ) * Complex.I)) =
        ∑ ij ∈ Finset.range lBuf ×ˢ Finset.range 321,
          ((((A ij.1 * B ij.2 : ℤ) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (ij.1 + ij.2) := by
      simp_rw [Finset.mul_sum]; exact hprod_2d
    rw [h1]
    -- Fiberwise partition of `Finset.range lBuf ×ˢ Finset.range 321` by `ij.1 + ij.2 ∈ Finset.range lProd`:
    have hmaps : ∀ ij ∈ Finset.range lBuf ×ˢ Finset.range 321, ij.1 + ij.2 ∈ Finset.range lProd := by
      intro ij hij
      have hp := Finset.mem_product.mp hij
      have h1' := Finset.mem_range.mp hp.1; have h2' := Finset.mem_range.mp hp.2
      exact Finset.mem_range.mpr (by dsimp only [lProd]; omega_safe)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [P]
    push_cast
    rw [Finset.sum_div, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [(Finset.mem_filter.mp hij).2]
  have hnxt_laurent :
      evalLaurentInnerC mBuf (unbiasTwosInner mBuf nxtM) y =
        ∑ i ∈ Finset.range lBuf, (((Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i) := by
    unfold evalLaurentInnerC
    have hlimb_q : ∀ i < lBuf, biasedLimbInner (unbiasTwosInner mBuf nxtM) i = Q i := by
      intro i hi
      dsimp only [biasedLimbInner]
      rw [hnxt_unbias, natLimb_sum_pow_eq 160 lBuf (by decide) _
        (fun j hj => by
          have hq := (hQ_round j hj).2; have := le_abs_self (Q j)
          have hlt_z : Q j + 2 ^ 158 < (2 ^ 160 : ℤ) := by linarith
          omega_safe) i hi]
      have hq := (hQ_round i hi).2; have := neg_abs_le (Q i)
      rw [Int.toNat_of_nonneg (by linarith), add_sub_cancel_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [hlimb_q i (Finset.mem_range.mp hi)]
    congr 1; dsimp only [E_mode]; congr 1; push_cast; ring
  rw [hprod_laurent, hnxt_laurent]
  have hlProd_split : lProd = (160 + lBuf) + 160 := by dsimp only [lProd]; omega_safe
  conv_lhs => rw [hlProd_split, Finset.sum_range_add, Finset.sum_range_add]
  have hdiff_split :
      ((∑ k ∈ Finset.range 160, (((P k : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode k +
        ∑ i ∈ Finset.range lBuf, (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (160 + i)) +
        ∑ k ∈ Finset.range 160, (((P (160 + lBuf + k) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (160 + lBuf + k)) -
        (∑ i ∈ Finset.range lBuf, (((Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)) =
      (∑ k ∈ Finset.range 160, (((P k : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode k) +
      (∑ k ∈ Finset.range 160, (((P (160 + lBuf + k) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (160 + lBuf + k)) +
      (∑ i ∈ Finset.range lBuf,
        (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)) := by
    have hmid :
        (∑ i ∈ Finset.range lBuf, (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode (160 + i)) -
          (∑ i ∈ Finset.range lBuf, (((Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)) =
        ∑ i ∈ Finset.range lBuf,
          (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by push_cast; ring
    rw [← hmid]; ring
  rw [hdiff_split]
  have hlo_bd :
      ‖∑ k ∈ Finset.range 160, (((P k : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) * E_mode k‖ ≤
        (tailLo : ℝ) / (2 : ℝ) ^ 128 := by
    refine (norm_sum_le _ _).trans ?_
    rw [htailLo_eq, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, hE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hhi_bd :
      ‖∑ k ∈ Finset.range 160, (((P (160 + lBuf + k) : ℝ) / (2 : ℝ) ^ 128 : ℝ) : ℂ) *
          E_mode (160 + lBuf + k)‖ ≤
        (tailHi : ℝ) / (2 : ℝ) ^ 128 := by
    refine (norm_sum_le _ _).trans ?_
    rw [htailHi_eq, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul, hE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128),
      ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have hmid_bd :
      ‖∑ i ∈ Finset.range lBuf,
          (((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)‖ ≤
        ((mBuf + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range lBuf,
        ‖(((P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 : ℝ) : ℂ) * E_mode (160 + i)‖ ≤
          (1 / 2 : ℝ) / (2 : ℝ) ^ 64 := by
      intro i hi
      rw [norm_mul, hE_norm, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hr := (hQ_round i (Finset.mem_range.mp hi)).1
      have hr_real : |(Q i : ℝ) * (2 : ℝ) ^ 64 - (P (160 + i) : ℝ)| ≤ (2 : ℝ) ^ 63 := by
        have : |((Q i * 2 ^ 64 - P (160 + i) : ℤ) : ℝ)| ≤ ((2 ^ 63 : ℤ) : ℝ) := by
          rw [← Int.cast_abs]; exact_mod_cast hr
        simpa using this
      have hid : (P (160 + i) : ℝ) / (2 : ℝ) ^ 128 - (Q i : ℝ) / (2 : ℝ) ^ 64 =
          -((Q i : ℝ) * (2 : ℝ) ^ 64 - (P (160 + i) : ℝ)) / (2 : ℝ) ^ 128 := by ring
      rw [hid, abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128)]
      calc |(Q i : ℝ) * (2 : ℝ) ^ 64 - (P (160 + i) : ℝ)| / (2 : ℝ) ^ 128
          ≤ (2 : ℝ) ^ 63 / (2 : ℝ) ^ 128 := by gcongr
        _ = (1 / 2 : ℝ) / (2 : ℝ) ^ 64 := by norm_num
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    dsimp only [lBuf]; push_cast; linarith [show (0 : ℝ) < (2 : ℝ) ^ 64 by positivity]
  have heTail_ge : ((tailLo + tailHi : ℝ) / (2 : ℝ) ^ 128) ≤ (eTail : ℝ) / (2 : ℝ) ^ 64 := by
    dsimp only [eTail]
    rw [nat_shiftRight_eq_div_pow, show (1 <<< 64 : ℕ) = 2 ^ 64 by decide]
    have hceil_nat : tailLo + tailHi ≤ ((tailLo + tailHi + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 := by
      have hdm := Nat.div_add_mod (tailLo + tailHi + (2 ^ 64 - 1)) (2 ^ 64)
      have hrem := Nat.mod_lt (tailLo + tailHi + (2 ^ 64 - 1)) (by positivity : 0 < 2 ^ 64)
      have heq_add : tailLo + tailHi + 2 ^ 64 - 1 = tailLo + tailHi + (2 ^ 64 - 1) := by omega_safe
      rw [heq_add]; omega_safe
    have hceil_r : (tailLo + tailHi : ℝ) ≤
        (((tailLo + tailHi + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64 := by
      have : ((tailLo + tailHi : ℕ) : ℝ) ≤
          ((((tailLo + tailHi + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 : ℕ) : ℝ) :=
        by exact_mod_cast hceil_nat
      simpa using this
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 = (2 : ℝ) ^ 128 by norm_num]
  refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _) |>.trans ?_)
  push_cast; rw [add_div]
  linarith

private lemma innerFastOneStep_sound (mBuf depthL : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (hpow : 2 * mBuf + 1 ≤ 2 ^ depthL) (hdepth : depthL ≤ 14)
    (n : ℕ) (hn_lo : 1 ≤ n) (hn_hi : n ≤ 632)
    (state : InnerWaveState)
    (hcur : ∀ y : ℝ,
      ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf state.curMod) y -
        Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (state.errCur : ℝ) / (2 : ℝ) ^ 64) :
    let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
    let state' := innerFastOneStep fst innerSeedErrE1 n
      (allInnerEvenRows36.drop n) (allInnerOddRows36.drop n)
      (innerEtaHi64.drop (n - 1)) (outerGershColNormHi32.drop n) state
    state'.okAll = true →
      state.okAll = true ∧
      state'.propAcc96 =
        state.propAcc96 + 4 * (innerEtaHi64.getD (n - 1) 0) * (outerGershColNormHi32.getD n 0) ∧
      (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - innerQuantComplex n k‖ ^ 2) ≤
        ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2 ∧
      (n < 632 →
        ∀ y : ℝ,
          ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf state'.curMod) y -
            Complex.exp ((((((n + 1 : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
          (state'.errCur : ℝ) / (2 : ℝ) ^ 64) := by
  intro fst state' hok'
  obtain ⟨hst_eq, hrev512, hrev2048, hrep272, hexp272, hg0P, hlm192, hm40, htiles_fn⟩ :=
    mkInnerFastStage_tiles_sound mBuf depthL innerSeedE1Twos321
  set st := fst.base
  set lBuf := 2 * mBuf + 1
  have hst_fields :
      st.mBuf = mBuf ∧ st.lBuf = lBuf ∧
      st.modL = 2 ^ (lBuf * 160) ∧ st.maskL = 2 ^ (lBuf * 160) - 1 ∧
      st.biasL = repLimbMaskStrict lBuf 160 (1 <<< 158) ∧
      st.specL = mkSwarSumSpec lBuf 160 158 depthL ∧
      st.mod192Full = 2 ^ (1472 * 192) ∧
      st.mask192Full = 2 ^ (1472 * 192) - 1 ∧
      st.bias192Full = repLimbMaskStrict 1472 192 (1 <<< 190) ∧
      st.spec192 = mkSwarSumSpec 1472 192 190 11 ∧
      st.exp36To192 = mkExpandStrideSteps 11 36 192 ∧
      st.evenComb192 = repLimbMaskStrict 736 384 ((1 <<< 192) - 1) ∧
      st.oddTwo36_192 = (repLimbMaskStrict 736 384 (1 <<< 36)) <<< 192 ∧
      st.rep1472_192_131 = repLimbMaskStrict 1472 192 (1 <<< 131) ∧
      st.rep1472_192_sfMinus1 = repLimbMaskStrict 1472 192 ((1 <<< 64) - 1) ∧
      st.rep1472_192_mask120 = repLimbMaskStrict 1472 192 ((1 <<< 120) - 1) ∧
      st.rep1472_192_1 = repLimbMaskStrict 1472 192 1 := by
    rw [hst_eq]; dsimp only [mkInnerPowerStageCPS, lBuf]
    simp [withStrictNat_eq, mkSwarSumSpecStrict_eq, Nat.shiftLeft_eq]
  rcases hst_fields with ⟨hmBuf, hlBuf_eq, hmodL, hmaskL, hbiasL, hspecL,
    hmod192, hmask192, hbias192, hspec192, hexp36, heven192, hodd192, hrep131,
    hsfM1, hmask120, hrep1⟩
  dsimp only [state', innerFastOneStep] at hok' ⊢
  by_cases hpre : (state.okAll && fst.tilesOk) = true
  · have hnot_pre : (!(state.okAll && fst.tilesOk)) = false := by simp [hpre]
    simp only [hnot_pre, Bool.false_eq_true, ↓reduceIte] at hok' ⊢
    simp only [Bool.and_eq_true] at hpre
    obtain ⟨hok_prev, htilesOk⟩ := hpre
    obtain ⟨htiles_len, htiles_valid, hbiasE, hbiasO⟩ := htiles_fn htilesOk
    set uAll := unbiasTwosInner mBuf state.curMod
    have huAll_def : ((state.curMod + st.biasL) &&& st.maskL) = uAll := by
      unfold unbiasTwosInner
      rw [hbiasL, hmaskL, show (1 <<< ((2 * mBuf + 1) * 160)) - 1 = 2 ^ (lBuf * 160) - 1 by
        dsimp only [lBuf]; simp [Nat.shiftLeft_eq]]
    -- Expand CPS wrappers in `innerFastOneStep`:
    have hswarL_eta : ∀ {α : Type} (k : Bool → ℕ → α),
        swarSumAbsCPS st.specL uAll k =
          k (swarGuardOk (mkSwarSumSpec lBuf 160 158 depthL) uAll)
            (swarSumAbs (mkSwarSumSpec lBuf 160 158 depthL) uAll) := by
      intro α k
      unfold swarSumAbsCPS swarGuardOk swarSumAbs
      simp only [withStrictNat_eq, withStrictBool_eq, swarAbsPackedStrict_eq,
        swarFoldDownStrict_eq, hspecL]
    have hceil_eta : ∀ {α : Type} (rad dm : ℕ) (k : Bool → ℕ → α),
        sumSqCeilDiff192FastCPS fst rad dm k =
          let p := sumSqCeilDiff192FastCPS fst rad dm (fun g s => (g, s))
          k p.1 p.2 := by
      intro α rad dm k
      unfold sumSqCeilDiff192FastCPS
      simp only [withStrictNat_eq, withStrictBool_eq]
    simp only [withStrictNat_eq, huAll_def, hswarL_eta, hmBuf, hrev512,
      headD_drop_eq_getD] at hok' ⊢
    set gOkL := swarGuardOk (mkSwarSumSpec lBuf 160 158 depthL) uAll
    set w1N := swarSumAbs (mkSwarSumSpec lBuf 160 158 depthL) uAll
    set uFromM511 := uAll >>> ((mBuf - 511) * 160)
    set uLo511 := uFromM511 &&& ((1 <<< (511 * 160)) - 1)
    set c0U := (uFromM511 >>> (511 * 160)) &&& ((1 <<< 160) - 1)
    set uHi511 := (uFromM511 >>> (512 * 160)) &&& ((1 <<< (511 * 160)) - 1)
    set uHi512 := uHi511 + ((1 <<< 158) <<< (511 * 160))
    set uLoFwd512 := applyRev512_160 mkRev512Steps160 ((1 <<< 158) + (uLo511 <<< 160))
    set c0Abs := if c0U ≥ (1 <<< 158) then c0U - (1 <<< 158) else (1 <<< 158) - c0U
    set c0Mod :=
      if c0U > (1 <<< 158) then (c0U - (1 <<< 158)) * fst.g0P
      else if c0U < (1 <<< 158) then
        (st.mod192Full - ((((1 <<< 158) - c0U) * fst.g0P) &&& st.mask192Full)) &&& st.mask192Full
      else 0
    rcases hcon : contractSuperTiles16 ((1 <<< 160) - 1) (1 <<< 159) (1 <<< 72)
        fst.tiles16 uHi512 uLoFwd512 0 0 0 0 0 0 0 0 0 with
      ⟨ae0, ae1, ae2, ae3, ao0, ao1, ao2, ao3, treeCS⟩
    simp only [withStrictNat_eq, hceil_eta] at hok' ⊢
    set evModesMod := merge4Streams272To192Mod st fst.rep368_272_b190 fst.exp272To768
      ae0 ae1 ae2 ae3 fst.biasE0 fst.biasE1 fst.biasE2 fst.biasE3
    set odModesMod := merge4Streams272To192Mod st fst.rep368_272_b190 fst.exp272To768
      ao0 ao1 ao2 ao3 fst.biasO0 fst.biasO1 fst.biasO2 fst.biasO3
    set sumAbsCS := c0Abs + treeCS
    set tEvP := expandAlt36To192 st (allInnerEvenRows36.getD n 0)
    set tOdP := expandAlt36To192 st (allInnerOddRows36.getD n 0)
    set diffEvMod := (c0Mod + evModesMod + (st.mod192Full - tEvP)) &&& st.mask192Full
    set diffOdMod := (odModesMod + (st.mod192Full - tOdP)) &&& st.mask192Full
    set radCoord64 := (sumAbsCS * 65536 + (1 <<< 64) - 1) >>> 64
    set pEv := sumSqCeilDiff192FastCPS fst radCoord64 diffEvMod (fun g s => (g, s))
    set pOd := sumSqCeilDiff192FastCPS fst radCoord64 diffOdMod (fun g s => (g, s))
    set etaWit := innerEtaHi64.getD (n - 1) 0
    -- Extract flags & `propAcc96` independent of the `if n < 632` branch:
    have hflags :
        gOkL = true ∧ pEv.1 = true ∧ pOd.1 = true ∧
        w1N < 2 ^ 71 ∧ state.errCur + 1 ≤ etaWit ∧
        pEv.2 + pOd.2 ≤ (etaWit - state.errCur - 1) ^ 2 ∧
        (if n < 632 then
          (swarSumAbsCPS st.specTail
              ((((if uAll < st.biasL != fst.e1Neg then
                    (st.modP - (((if uAll < st.biasL then st.biasL - uAll else uAll - st.biasL) * fst.e1Mag) &&& st.maskP)) &&& st.maskP
                  else ((if uAll < st.biasL then st.biasL - uAll else uAll - st.biasL) * fst.e1Mag) &&& st.maskP) + st.biasP) &&& st.maskP) &&& st.maskTail)
              (fun g _ => g) &&
            swarSumAbsCPS st.specTail
              ((((if uAll < st.biasL != fst.e1Neg then
                    (st.modP - (((if uAll < st.biasL then st.biasL - uAll else uAll - st.biasL) * fst.e1Mag) &&& st.maskP)) &&& st.maskP
                  else ((if uAll < st.biasL then st.biasL - uAll else uAll - st.biasL) * fst.e1Mag) &&& st.maskP) + st.biasP) &&& st.maskP) >>> ((160 + st.lBuf) * 160))
              (fun g _ => g))
         else true) = true := by
      have h71 : (1 <<< 71 : ℕ) = 2 ^ 71 := by decide
      by_cases hlt632 : n < 632
      · simp only [hlt632, ↓reduceIte, withStrictNat_eq] at hok' ⊢
        -- Collapse the two `swarSumAbsCPS st.specTail` calls in `hok'`:
        have hswT : ∀ {β : Type} (u : ℕ) (f : Bool → ℕ → β),
            swarSumAbsCPS st.specTail u f =
              f (swarSumAbsCPS st.specTail u (fun g _ => g))
                (swarSumAbsCPS st.specTail u (fun _ s => s)) := by
          intro β u f; unfold swarSumAbsCPS; simp only [withStrictNat_eq, withStrictBool_eq]
        rw [hswT] at hok'
        conv at hok' => arg 1; rw [hswT]
        simp only [withStrictNat_eq, Bool.and_eq_true, decide_eq_true_eq] at hok'
        rcases hok' with ⟨⟨⟨⟨⟨⟨_, hgL⟩, hgEv⟩, hgOd⟩, hgTail⟩, ⟨hw71, heta_ge⟩⟩, hsq_le⟩
        exact ⟨hgL, hgEv, hgOd, h71 ▸ hw71, heta_ge, by simpa [sq] using hsq_le,
          Bool.and_eq_true _ _ |>.mpr hgTail⟩
      · simp only [hlt632, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hok' ⊢
        rcases hok' with ⟨⟨⟨⟨⟨_, hgL⟩, hgEv⟩, hgOd⟩, ⟨hw71, heta_ge⟩⟩, hsq_le⟩
        exact ⟨hgL, hgEv, hgOd, h71 ▸ hw71, heta_ge, by simpa [sq] using hsq_le, rfl⟩
    rcases hflags with ⟨hgOkL, hpEv_ok, hpOd_ok, hw1N_lt, heta_ge, hsqDisc_le, hgTail_branch⟩
    have hprop_eq :
        (if n < 632 then
          let curNeg := uAll < st.biasL
          let curMag0 := if curNeg then st.biasL - uAll else uAll - st.biasL
          let magProd := (curMag0 * fst.e1Mag) &&& st.maskP
          let rawP := if curNeg != fst.e1Neg then (st.modP - magProd) &&& st.maskP else magProd
          let uP := (rawP + st.biasP) &&& st.maskP
          let uTLo := uP &&& st.maskTail
          let uTHi := uP >>> ((160 + st.lBuf) * 160)
          swarSumAbsCPS st.specTail uTLo fun gTLo tailLo =>
          swarSumAbsCPS st.specTail uTHi fun gTHi tailHi =>
          let eTail := (tailLo + tailHi + (1 <<< 64) - 1) >>> 64
          let centralU := (uP >>> (160 * 160)) &&& st.maskL
          let nxtSh := ((centralU + st.rHalfL) >>> 64) &&& st.kShiftL
          let nxtM := (nxtSh + st.modL - st.bAfterL) &&& st.maskL
          let eStep := eTail + (st.mBuf + 1)
          let nErr := state.errCur + ((w1N * innerSeedErrE1 + (1 <<< 64) - 1) >>> 64) + eStep
          ({ curMod := nxtM, errCur := nErr,
             propAcc96 := state.propAcc96 + 4 * etaWit * (outerGershColNormHi32.getD n 0),
             okAll := state.okAll && fst.tilesOk && gOkL && pEv.1 && pOd.1 && (gTLo && gTHi) &&
               ((w1N < (1 <<< 71)) && (etaWit ≥ state.errCur + 1) &&
                 (pEv.2 + pOd.2 ≤ (etaWit - state.errCur - 1) * (etaWit - state.errCur - 1))) } : InnerWaveState)
        else
          { curMod := state.curMod, errCur := state.errCur,
            propAcc96 := state.propAcc96 + 4 * etaWit * (outerGershColNormHi32.getD n 0),
            okAll := state.okAll && fst.tilesOk && gOkL && pEv.1 && pOd.1 && true &&
              ((w1N < (1 <<< 71)) && (etaWit ≥ state.errCur + 1) &&
                (pEv.2 + pOd.2 ≤ (etaWit - state.errCur - 1) * (etaWit - state.errCur - 1))) }).propAcc96 =
        state.propAcc96 + 4 * etaWit * (outerGershColNormHi32.getD n 0) := by
      have hswT : ∀ {β : Type} (u : ℕ) (f : Bool → ℕ → β),
          swarSumAbsCPS st.specTail u f =
            f (swarSumAbsCPS st.specTail u (fun g _ => g))
              (swarSumAbsCPS st.specTail u (fun _ s => s)) := by
        intro β u f; unfold swarSumAbsCPS; simp only [withStrictNat_eq, withStrictBool_eq]
      split_ifs <;> simp [hswT]
    obtain ⟨huAll_lt, hw1N_eq⟩ := swarSumAbs_sound lBuf 160 158 depthL uAll
      (by decide) (by dsimp only [lBuf]; omega_safe) hpow (by decide) (by omega_safe) hgOkL
    have hlimb_le_w1N : ∀ idx < lBuf, (biasedLimbInner uAll idx).natAbs ≤ w1N := by
      intro idx hidx
      rw [hw1N_eq]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hidx)
    -- Extract modes `c0U`, `uHi512`, `uLoFwd512`:
    obtain ⟨hc0_eq, hHi511, hLo511, hmodes511⟩ :=
      innerFast_extract_modes mBuf uAll (by omega_safe)
    have hmodes_bd : ∀ idx < 512,
        (biasedLimbInner uHi512 idx).natAbs < 2 ^ 71 ∧
        (biasedLimbInner uLoFwd512 idx).natAbs < 2 ^ 71 := by
      intro idx hidx
      by_cases h511 : idx < 511
      · rw [(hmodes511 idx h511).1, (hmodes511 idx h511).2]
        exact ⟨lt_of_le_of_lt (hlimb_le_w1N _ (by dsimp only [lBuf]; omega_safe)) hw1N_lt,
          lt_of_le_of_lt (hlimb_le_w1N _ (by dsimp only [lBuf]; omega_safe)) hw1N_lt⟩
      · have h511_eq : idx = 511 := by omega_safe
        subst h511_eq; rw [hHi511, hLo511]; exact ⟨by decide, by decide⟩
    have hcon_sound := contractSuperTiles_sound 16 0 fst.tiles16 uHi512 uLoFwd512
      0 0 0 0 0 0 0 0 0 uHi512 uLoFwd512 rfl htiles_len
      (fun i hi => by simpa using htiles_valid i hi)
      (by simp) (by simp) hmodes_bd
      (fun c _ => by cases c with | zero => simp | succ c => cases c with | zero => simp | succ c => cases c <;> simp)
      (fun c _ => by cases c with | zero => simp | succ c => cases c with | zero => simp | succ c => cases c <;> simp)
      (by simp)
    rw [hcon] at hcon_sound
    rcases hcon_sound with ⟨htreeCS_eq, hae_eq, hao_eq⟩
    -- Apply `mergeStreams_sound` for `evModesMod` and `odModesMod`:
    obtain ⟨h511_e, h511_o, hgauss_all⟩ := lookupCarrier_certified
    have hlimb65_ev : ∀ idx < 512, ∀ k < 1472, lookupGaussRowPacked (lookupCarrierEven idx) k < 2 ^ 65 := by
      intro idx hidx k _
      by_cases h511 : idx < 511
      · have hv := hgauss_all idx h511
        unfold lookupGaussRowPacked; split_ifs; · positivity; · exact hv.2.2.1 _
      · have : idx = 511 := by omega_safe
        subst this; rw [h511_e, lookupGaussRow_zero_of_p_zero]; positivity
    have hlimb65_od : ∀ idx < 512, ∀ k < 1472, lookupGaussRowPacked (lookupCarrierOdd idx) k < 2 ^ 65 := by
      intro idx hidx k _
      by_cases h511 : idx < 511
      · have hv := hgauss_all idx h511
        unfold lookupGaussRowPacked; split_ifs; · positivity; · exact hv.2.2.2.1 _
      · have : idx = 511 := by omega_safe
        subst this; rw [h511_o, lookupGaussRow_zero_of_p_zero]; positivity
    let Wev : ℕ → ℤ := fun idx => biasedLimbInner uHi512 idx + biasedLimbInner uLoFwd512 idx
    let Wod : ℕ → ℤ := fun idx => biasedLimbInner uHi512 idx - biasedLimbInner uLoFwd512 idx
    have hWev_bd : ∀ idx < 512, |Wev idx| < 2 ^ 72 := by
      intro idx hidx
      obtain ⟨h1, h2⟩ := hmodes_bd idx hidx
      dsimp only [Wev]
      have htri := abs_add_le (biasedLimbInner uHi512 idx) (biasedLimbInner uLoFwd512 idx)
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at htri
      have h1z : ((biasedLimbInner uHi512 idx).natAbs : ℤ) < 2 ^ 71 := by exact_mod_cast h1
      have h2z : ((biasedLimbInner uLoFwd512 idx).natAbs : ℤ) < 2 ^ 71 := by exact_mod_cast h2
      linarith
    have hWod_bd : ∀ idx < 512, |Wod idx| < 2 ^ 72 := by
      intro idx hidx
      obtain ⟨h1, h2⟩ := hmodes_bd idx hidx
      dsimp only [Wod]
      have htri := abs_sub (biasedLimbInner uHi512 idx) (biasedLimbInner uLoFwd512 idx)
      rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at htri
      have h1z : ((biasedLimbInner uHi512 idx).natAbs : ℤ) < 2 ^ 71 := by exact_mod_cast h1
      have h2z : ((biasedLimbInner uLoFwd512 idx).natAbs : ℤ) < 2 ^ 71 := by exact_mod_cast h2
      linarith
    have hevModes_dvd :
        (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
          ((evModesMod : ℤ) -
            ∑ r ∈ Finset.range 1472,
              (∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) *
                ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
      have hdvd := mergeStreams_sound st hmod192 hmask192 hbias192 lookupCarrierEven hlimb65_ev
        Wev hWev_bd ae0 ae1 ae2 ae3 fst.biasE0 fst.biasE1 fst.biasE2 fst.biasE3 hae_eq hbiasE
      dsimp only [evModesMod] at hdvd ⊢
      rw [hrep272, hexp272]
      have h511_trim : ∀ r,
          (∑ idx ∈ Finset.range 512, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) =
          ∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ) := by
        intro r; rw [Finset.sum_range_succ, h511_e, lookupGaussRow_zero_of_p_zero]; simp
      simpa [h511_trim] using hdvd
    have hodModes_dvd :
        (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
          ((odModesMod : ℤ) -
            ∑ r ∈ Finset.range 1472,
              (∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) *
                ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
      have hdvd := mergeStreams_sound st hmod192 hmask192 hbias192 lookupCarrierOdd hlimb65_od
        Wod hWod_bd ao0 ao1 ao2 ao3 fst.biasO0 fst.biasO1 fst.biasO2 fst.biasO3 hao_eq hbiasO
      dsimp only [odModesMod] at hdvd ⊢
      rw [hrep272, hexp272]
      have h511_trim : ∀ r,
          (∑ idx ∈ Finset.range 512, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) =
          ∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ) := by
        intro r; rw [Finset.sum_range_succ, h511_o, lookupGaussRow_zero_of_p_zero]; simp
      simpa [h511_trim] using hdvd
    -- `c0Mod` and `expandAlt36To192` congruences modulo `2^(1472 * 192)`:
    obtain ⟨hrowEv_lt, hrowOd_lt⟩ := allInnerRows_lt_pow (by omega_safe : n < 633)
    have htEv_dvd := expandAlt_sound st hexp36 heven192 hodd192 hrep131 hmod192 hmask192
      (allInnerEvenRows36.getD n 0) hrowEv_lt
    have htOd_dvd := expandAlt_sound st hexp36 heven192 hodd192 hrep131 hmod192 hmask192
      (allInnerOddRows36.getD n 0) hrowOd_lt
    have hc0_dvd :
        (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
          ((c0Mod : ℤ) -
            ∑ r ∈ Finset.range 1472,
              (if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) *
                ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
      have hsum_0 :
          (∑ r ∈ Finset.range 1472,
            (if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) *
              ((2 ^ 192 : ℕ) : ℤ) ^ r) =
          biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro r _ hr; simp [hr]
        · intro h; exfalso; exact h (Finset.mem_range.mpr (by decide))
      rw [hsum_0]
      dsimp only [c0Mod, biasedLimbInner]
      rw [hc0_eq, hg0P, hmod192, hmask192, show (1 <<< 158 : ℕ) = 2 ^ 158 by simp [Nat.shiftLeft_eq]]
      set v0 := natLimb 160 uAll mBuf
      have hv0_bd : ((v0 : ℤ) - 2 ^ 158).natAbs < 2 ^ 71 :=
        lt_of_le_of_lt (hlimb_le_w1N mBuf (by dsimp only [lBuf]; omega_safe)) hw1N_lt
      by_cases hgt : v0 > 2 ^ 158
      · simp only [hgt, ↓reduceIte, Nat.cast_mul, Nat.cast_sub (le_of_lt hgt)]; push_cast; simp
      · simp only [hgt, ↓reduceIte]
        by_cases hlt : v0 < 2 ^ 158
        · simp only [hlt, ↓reduceIte, nat_and_two_pow_sub_one]
          have hsub_lt : (2 ^ 158 - v0) * 2 ^ 64 < 2 ^ (1472 * 192) := by
            have : 2 ^ 158 - v0 < 2 ^ 71 := by omega_safe
            calc (2 ^ 158 - v0) * 2 ^ 64 < 2 ^ 71 * 2 ^ 64 :=
                  Nat.mul_lt_mul_of_pos_right this (by positivity)
              _ < 2 ^ (1472 * 192) := by
                  rw [← pow_add]; exact Nat.pow_lt_pow_right (by decide) (by decide)
          rw [Nat.mod_eq_of_lt hsub_lt,
            Nat.mod_eq_of_lt (Nat.sub_lt (by positivity) (Nat.mul_pos (by omega_safe) (by positivity))),
            Nat.cast_sub (le_of_lt hsub_lt), Nat.cast_mul, Nat.cast_sub (le_of_lt hlt)]
          refine ⟨1, ?_⟩; push_cast; ring
        · have heq0 : v0 = 2 ^ 158 := by omega_safe
          simp [hlt, heq0]
    let Dev : ℕ → ℤ := fun r =>
      (if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) +
      (∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) -
      ((-1 : ℤ) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * (2 ^ 96 : ℤ))
    let Dod : ℕ → ℤ := fun r =>
      (∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) -
      ((-1 : ℤ) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * (2 ^ 96 : ℤ))
    have hDev_bd : ∀ r < 1472, |Dev r| < 2 ^ 180 := by
      intro r hr
      dsimp only [Dev]
      have h1 : |(if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0)| < 2 ^ 136 := by
        split_ifs
        · rw [abs_mul, Int.abs_eq_natAbs]
          have hc0_lt : ((biasedLimbInner uAll mBuf).natAbs : ℤ) < 2 ^ 71 :=
            by exact_mod_cast lt_of_le_of_lt (hlimb_le_w1N mBuf (by dsimp only [lBuf]; omega_safe)) hw1N_lt
          have : |(2 ^ 64 : ℤ)| = 2 ^ 64 := by norm_num
          rw [this]; linarith
        · norm_num
      have h2 : |∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)| < 2 ^ 147 := by
        calc |∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)|
            ≤ ∑ idx ∈ Finset.range 511, |Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _ ∈ Finset.range 511, (2 ^ 72 * 2 ^ 65 : ℤ) := by
              refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by decide)⟩ fun idx hidx => ?_
              have hi := Finset.mem_range.mp hidx
              rw [abs_mul, Int.abs_natCast]
              exact mul_lt_mul'' (hWev_bd idx (by omega_safe))
                (by exact_mod_cast hlimb65_ev idx (by omega_safe) r hr)
                (abs_nonneg _) (Nat.cast_nonneg _)
          _ = 511 * 2 ^ 72 * 2 ^ 65 := by simp [Finset.sum_const]; ring
          _ < 2 ^ 147 := by norm_num
      have h3 : |(-1 : ℤ) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * (2 ^ 96 : ℤ)| ≤ 2 ^ 131 := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          packedCoeff_eq_natLimb_inner]
        have hlt36 := natLimb_lt 36 (allInnerEvenRows36.getD n 0) r
        have habs35 : |(natLimb 36 (allInnerEvenRows36.getD n 0) r : ℤ) - 2 ^ 35| ≤ 2 ^ 35 := by
          rw [abs_le]; constructor <;> omega_safe
        have : |(2 ^ 96 : ℤ)| = 2 ^ 96 := by norm_num
        rw [this]; nlinarith
      have htri1 := abs_sub
        ((if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0) +
          ∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ))
        ((-1 : ℤ) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * (2 ^ 96 : ℤ))
      have htri2 := abs_add_le
        (if r = 0 then biasedLimbInner uAll mBuf * (2 ^ 64 : ℤ) else 0)
        (∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ))
      linarith
    have hDod_bd : ∀ r < 1472, |Dod r| < 2 ^ 180 := by
      intro r hr
      dsimp only [Dod]
      have h2 : |∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)| < 2 ^ 147 := by
        calc |∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)|
            ≤ ∑ idx ∈ Finset.range 511, |Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ < ∑ _ ∈ Finset.range 511, (2 ^ 72 * 2 ^ 65 : ℤ) := by
              refine Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr (by decide)⟩ fun idx hidx => ?_
              have hi := Finset.mem_range.mp hidx
              rw [abs_mul, Int.abs_natCast]
              exact mul_lt_mul'' (hWod_bd idx (by omega_safe))
                (by exact_mod_cast hlimb65_od idx (by omega_safe) r hr)
                (abs_nonneg _) (Nat.cast_nonneg _)
          _ = 511 * 2 ^ 72 * 2 ^ 65 := by simp [Finset.sum_const]; ring
          _ < 2 ^ 147 := by norm_num
      have h3 : |(-1 : ℤ) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * (2 ^ 96 : ℤ)| ≤ 2 ^ 131 := by
        rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          packedCoeff_eq_natLimb_inner]
        have hlt36 := natLimb_lt 36 (allInnerOddRows36.getD n 0) r
        have habs35 : |(natLimb 36 (allInnerOddRows36.getD n 0) r : ℤ) - 2 ^ 35| ≤ 2 ^ 35 := by
          rw [abs_le]; constructor <;> omega_safe
        have : |(2 ^ 96 : ℤ)| = 2 ^ 96 := by norm_num
        rw [this]; nlinarith
      have htri1 := abs_sub
        (∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ))
        ((-1 : ℤ) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * (2 ^ 96 : ℤ))
      linarith
    have hdiffEv_dvd :
        (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
          ((diffEvMod : ℤ) - ∑ r ∈ Finset.range 1472, Dev r * ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
      dsimp only [diffEvMod]
      rw [hmod192, hmask192, nat_and_two_pow_sub_one, Int.natCast_mod]
      have htEv_lt : tEvP < 2 ^ (1472 * 192) := by
        dsimp only [tEvP]; unfold expandAlt36To192; simp only [withStrictNat_eq, hmask192, nat_and_two_pow_sub_one]
        exact Nat.mod_lt _ (by positivity)
      set M := ((2 ^ (1472 * 192) : ℕ) : ℤ)
      set raw := c0Mod + evModesMod + (2 ^ (1472 * 192) - tEvP)
      have hmod_sub : M ∣ (((raw : ℤ) % M) - (raw : ℤ)) := by
        have := Int.emod_def (raw : ℤ) M
        exact ⟨-((raw : ℤ) / M), by linarith⟩
      have hraw_sub : M ∣ ((raw : ℤ) - ∑ r ∈ Finset.range 1472, Dev r * ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
        dsimp only [raw, Dev]
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (le_of_lt htEv_lt)]
        have hlin :
            (c0Mod : ℤ) + (evModesMod : ℤ) + (M - (tEvP : ℤ)) -
              ∑ r ∈ Finset.range 1472,
                ((if r = 0 then biasedLimbInner uAll mBuf * 2 ^ 64 else 0) +
                  (∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) -
                  (-1) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * 2 ^ 96) *
                  ((2 ^ 192 : ℕ) : ℤ) ^ r =
            ((c0Mod : ℤ) - ∑ r ∈ Finset.range 1472,
              (if r = 0 then biasedLimbInner uAll mBuf * 2 ^ 64 else 0) * ((2 ^ 192 : ℕ) : ℤ) ^ r) +
            ((evModesMod : ℤ) - ∑ r ∈ Finset.range 1472,
              (∑ idx ∈ Finset.range 511, Wev idx * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℤ)) *
                ((2 ^ 192 : ℕ) : ℤ) ^ r) -
            ((tEvP : ℤ) - ∑ r ∈ Finset.range 1472,
              ((-1 : ℤ) ^ r * packed36Coeff (allInnerEvenRows36.getD n 0) r * 2 ^ 96) *
                ((2 ^ 192 : ℕ) : ℤ) ^ r) + M := by
          simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
          ring
        rw [hlin]
        exact dvd_add (dvd_sub (dvd_add hc0_dvd hevModes_dvd) htEv_dvd) (dvd_refl M)
      have := dvd_add hmod_sub hraw_sub
      simpa using this
    have hdiffOd_dvd :
        (((2 ^ (1472 * 192) : ℕ) : ℤ)) ∣
          ((diffOdMod : ℤ) - ∑ r ∈ Finset.range 1472, Dod r * ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
      dsimp only [diffOdMod]
      rw [hmod192, hmask192, nat_and_two_pow_sub_one, Int.natCast_mod]
      have htOd_lt : tOdP < 2 ^ (1472 * 192) := by
        dsimp only [tOdP]; unfold expandAlt36To192; simp only [withStrictNat_eq, hmask192, nat_and_two_pow_sub_one]
        exact Nat.mod_lt _ (by positivity)
      set M := ((2 ^ (1472 * 192) : ℕ) : ℤ)
      set raw := odModesMod + (2 ^ (1472 * 192) - tOdP)
      have hmod_sub : M ∣ (((raw : ℤ) % M) - (raw : ℤ)) := by
        have := Int.emod_def (raw : ℤ) M
        exact ⟨-((raw : ℤ) / M), by linarith⟩
      have hraw_sub : M ∣ ((raw : ℤ) - ∑ r ∈ Finset.range 1472, Dod r * ((2 ^ 192 : ℕ) : ℤ) ^ r) := by
        dsimp only [raw, Dod]
        rw [Nat.cast_add, Nat.cast_sub (le_of_lt htOd_lt)]
        have hlin :
            (odModesMod : ℤ) + (M - (tOdP : ℤ)) -
              ∑ r ∈ Finset.range 1472,
                ((∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) -
                  (-1) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * 2 ^ 96) *
                  ((2 ^ 192 : ℕ) : ℤ) ^ r =
            ((odModesMod : ℤ) - ∑ r ∈ Finset.range 1472,
              (∑ idx ∈ Finset.range 511, Wod idx * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℤ)) *
                ((2 ^ 192 : ℕ) : ℤ) ^ r) -
            ((tOdP : ℤ) - ∑ r ∈ Finset.range 1472,
              ((-1 : ℤ) ^ r * packed36Coeff (allInnerOddRows36.getD n 0) r * 2 ^ 96) *
                ((2 ^ 192 : ℕ) : ℤ) ^ r) + M := by
          simp_rw [sub_mul, Finset.sum_sub_distrib]
          ring
        rw [hlin]
        exact dvd_add (dvd_sub hodModes_dvd htOd_dvd) (dvd_refl M)
      have := dvd_add hmod_sub hraw_sub
      simpa using this
    have hsqEv_sound := sumSqCeilDiffFast_sound fst
      (Or.inr ⟨hmod192, hmask192, hbias192, hspec192, hsfM1, hmask120, hrep1⟩)
      hrev2048 hlm192 hm40 radCoord64 diffEvMod Dev hDev_bd hdiffEv_dvd hpEv_ok
    have hsqOd_sound := sumSqCeilDiffFast_sound fst
      (Or.inr ⟨hmod192, hmask192, hbias192, hspec192, hsfM1, hmask120, hrep1⟩)
      hrev2048 hlm192 hm40 radCoord64 diffOdMod Dod hDod_bd hdiffOd_dvd hpOd_ok
    -- Prove the 3-part `ℓ²` Hermite error bound at frequency `n`:
    have hl2_n :
        (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - innerQuantComplex n k‖ ^ 2) ≤
          ((etaWit : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
      -- Intermediate 1: `hermiteComplexCoeff (evalLaurentInnerC mBuf uAll)`
      let H_laur : ℕ → ℂ := hermiteComplexCoeff (evalLaurentInnerC mBuf uAll)
      -- Intermediate 2: `511`-mode truncated Hermite vector `T_trunc`
      let T_trunc : ℕ → ℂ := fun k =>
        (Complex.I ^ k) *
          ((((if k = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
            ∑ idx ∈ Finset.range 511,
              (if k % 2 = 0 then (Wev idx : ℝ) / (2 : ℝ) ^ 64
               else (Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) k : ℝ) : ℂ))
      -- Bound 1: `innerExactComplex n` vs `H_laur`:
      have hbd1 : (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - H_laur k‖ ^ 2) ≤
          ((state.errCur : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
        let F_ex : ℝ → ℂ := fun y =>
          Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)
        have hF_meas : Measurable F_ex := by
          refine Complex.continuous_exp.measurable.comp ?_
          exact (Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul measurable_innerPeriodicWave)).mul_const Complex.I
        have hb := sum_sq_normHermite_complex_sub_le hF_meas
          (measurable_evalLaurentInnerC mBuf uAll)
          (M := 1 + (state.errCur : ℝ) / (2 : ℝ) ^ 64)
          (η := (state.errCur : ℝ) / (2 : ℝ) ^ 64)
          (fun y => by
            have h1 := hcur y
            have h2 : ‖F_ex y‖ = 1 := by dsimp only [F_ex]; exact Complex.norm_exp_ofReal_mul_I _
            have h3 := norm_sub_norm_le (evalLaurentInnerC mBuf uAll y) (F_ex y)
            linarith [norm_nonneg (F_ex y)])
          (fun y => by rw [norm_sub_rev]; exact hcur y)
          (Finset.range 2944)
        simpa [innerExactComplex, H_laur, hermiteComplexCoeff, F_ex] using hb
      -- Bound 2: `H_laur` vs `T_trunc` (`|mode| ∈ [512, mBuf]`):
      have hbd2 : (∑ k ∈ Finset.range 2944, ‖H_laur k - T_trunc k‖ ^ 2) ≤
          ((1 : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
        have hcoord : ∀ k ∈ Finset.range 2944, ‖H_laur k - T_trunc k‖ ≤ 128 / 10 ^ 30 := by
          intro k hk
          have hk_le : k ≤ 2943 := by have := Finset.mem_range.mp hk; omega_safe
          dsimp only [H_laur, T_trunc]
          rw [hermiteComplexCoeff_evalLaurentInnerC, ← mul_sub, norm_mul, norm_pow,
            Complex.norm_I, one_pow, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
            Real.norm_eq_abs]
          -- Split `Finset.range (2 * mBuf + 1)` into central `511` pairs + `mBuf` and outer modes:
          set S_in : Finset ℕ := (Finset.Icc (mBuf - 511) (mBuf + 511))
          have hS_sub : S_in ⊆ Finset.range (2 * mBuf + 1) := by
            intro idx hidx
            have hi := Finset.mem_Icc.mp hidx
            exact Finset.mem_range.mpr (by omega_safe)
          have hin_eq :
              (∑ idx ∈ S_in,
                ((biasedLimbInner uAll idx : ℝ) / (2 : ℝ) ^ 64) *
                  hermiteGaussMode ((((idx : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) k) =
              (if k = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
                ∑ j ∈ Finset.range 511,
                  (if k % 2 = 0 then (Wev j : ℝ) / (2 : ℝ) ^ 64
                   else (Wod j : ℝ) / (2 : ℝ) ^ 64) *
                    hermiteGaussMode (((j + 1 : ℕ) : ℝ) / 8) k := by
            have hS_part : S_in =
                insert mBuf
                  ((Finset.range 511).image (fun j => mBuf - 1 - j) ∪
                    (Finset.range 511).image (fun j => mBuf + 1 + j)) := by
              ext idx
              simp only [S_in, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
                Finset.mem_image, Finset.mem_range]
              constructor
              · intro ⟨h1, h2⟩
                by_cases heq : idx = mBuf
                · exact Or.inl heq
                · right
                  by_cases hlt : idx < mBuf
                  · left; exact ⟨mBuf - 1 - idx, by omega_safe, by omega_safe⟩
                  · right; exact ⟨idx - mBuf - 1, by omega_safe, by omega_safe⟩
              · rintro (rfl | ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega_safe
            have hnot_mem : mBuf ∉
                ((Finset.range 511).image (fun j => mBuf - 1 - j) ∪
                  (Finset.range 511).image (fun j => mBuf + 1 + j)) := by
              simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range, not_or]
              constructor <;> rintro ⟨j, hj, heq⟩ <;> omega_safe
            have hdisj : Disjoint
                ((Finset.range 511).image (fun j => mBuf - 1 - j))
                ((Finset.range 511).image (fun j => mBuf + 1 + j)) := by
              rw [Finset.disjoint_left]
              intro x hx1 hx2
              rcases Finset.mem_image.mp hx1 with ⟨j1, hj1, rfl⟩
              rcases Finset.mem_image.mp hx2 with ⟨j2, hj2, heq⟩
              have := Finset.mem_range.mp hj1; omega_safe
            rw [hS_part, Finset.sum_insert hnot_mem, Finset.sum_union hdisj,
              Finset.sum_image (fun a ha b hb h => by
                rw [Finset.mem_coe, Finset.mem_range] at ha hb; omega_safe),
              Finset.sum_image (fun a ha b hb h => by
                rw [Finset.mem_coe, Finset.mem_range] at ha hb; omega_safe), ← Finset.sum_add_distrib]
            congr 1
            · simp only [sub_self, Int.cast_zero, zero_div]
              rcases k with _ | k
              · simp [hermiteGaussMode_zero]
              · simp [hermiteGaussMode_succ]
            · refine Finset.sum_congr rfl fun j hj => ?_
              have hj_lt := Finset.mem_range.mp hj
              obtain ⟨hHi_j, hLo_j⟩ := hmodes511 j hj_lt
              have hm_neg : ((((mBuf - 1 - j : ℕ) : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8 =
                  -(((j + 1 : ℕ) : ℝ) / 8) := by
                have : (((mBuf - 1 - j : ℕ) : ℤ) - (mBuf : ℤ)) = -((j + 1 : ℕ) : ℤ) := by omega_safe
                rw [this]; push_cast; ring
              have hm_pos : ((((mBuf + 1 + j : ℕ) : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8 =
                  ((j + 1 : ℕ) : ℝ) / 8 := by
                have : (((mBuf + 1 + j : ℕ) : ℤ) - (mBuf : ℤ)) = ((j + 1 : ℕ) : ℤ) := by omega_safe
                rw [this]
              rw [hm_neg, hm_pos, hermiteGaussMode_neg, ← hLo_j, ← hHi_j]
              dsimp only [Wev, Wod]
              have hdiv2 : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
              rcases Nat.mod_two_eq_zero_or_one k with hm2 | hm2
              · conv_lhs => rw [hdiv2, hm2, add_zero, pow_mul, neg_one_sq, one_pow]
                simp only [hm2, ↓reduceIte]; push_cast; ring
              · conv_lhs => rw [hdiv2, hm2, pow_add, pow_one, pow_mul, neg_one_sq, one_pow, one_mul]
                simp only [hm2, show ¬(1 = 0) by decide, ↓reduceIte]; push_cast; ring
          rw [← Finset.sum_sdiff hS_sub, hin_eq, add_sub_cancel_right]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          have hterm_out : ∀ idx ∈ Finset.range (2 * mBuf + 1) \ S_in,
              |((biasedLimbInner uAll idx : ℝ) / (2 : ℝ) ^ 64) *
                hermiteGaussMode ((((idx : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8) k| ≤
              (((biasedLimbInner uAll idx).natAbs : ℝ) / (2 : ℝ) ^ 64) * (1 / 10 ^ 30) := by
            intro idx hidx
            obtain ⟨hmem_r, hnot_in⟩ := Finset.mem_sdiff.mp hidx
            simp only [S_in, Finset.mem_Icc, not_and_or] at hnot_in
            have h64 : (64 : ℝ) ≤ |((((idx : ℤ) - (mBuf : ℤ) : ℤ) : ℝ) / 8)| := by
              rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), le_div_iff₀ (by norm_num)]
              have hz512 : (512 : ℤ) ≤ |(idx : ℤ) - (mBuf : ℤ)| := by
                rcases hnot_in with h1 | h2
                · rw [abs_of_neg (by omega_safe)]; omega_safe
                · rw [abs_of_nonneg (by omega_safe)]; omega_safe
              have : (512 : ℝ) ≤ ((|(idx : ℤ) - (mBuf : ℤ)| : ℤ) : ℝ) := by exact_mod_cast hz512
              simpa using this
            rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64),
              ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact mul_le_mul_of_nonneg_left (abs_hermiteGaussMode_le_of_ge_64 h64 hk_le) (by positivity)
          refine (Finset.sum_le_sum hterm_out).trans ?_
          rw [← Finset.sum_mul, ← Finset.sum_div]
          have hsub_le :
              (∑ idx ∈ Finset.range (2 * mBuf + 1) \ S_in,
                ((biasedLimbInner uAll idx).natAbs : ℝ)) ≤ (w1N : ℝ) := by
            rw [hw1N_eq]; push_cast
            exact Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun _ _ _ => Nat.cast_nonneg _)
          have hw128 : (w1N : ℝ) / (2 : ℝ) ^ 64 ≤ 128 := by
            rw [div_le_iff₀ (by positivity)]
            have : (w1N : ℝ) < ((2 ^ 71 : ℕ) : ℝ) := by exact_mod_cast hw1N_lt
            linarith [show ((2 ^ 71 : ℕ) : ℝ) = 128 * (2 : ℝ) ^ 64 by norm_num]
          calc ((∑ idx ∈ Finset.range (2 * mBuf + 1) \ S_in,
                  ((biasedLimbInner uAll idx).natAbs : ℝ)) / (2 : ℝ) ^ 64) * (1 / 10 ^ 30)
              ≤ ((w1N : ℝ) / (2 : ℝ) ^ 64) * (1 / 10 ^ 30) := by gcongr
            _ ≤ 128 * (1 / 10 ^ 30) := by gcongr
            _ = 128 / 10 ^ 30 := by ring
        calc (∑ k ∈ Finset.range 2944, ‖H_laur k - T_trunc k‖ ^ 2)
            ≤ ∑ _ ∈ Finset.range 2944, (128 / 10 ^ 30 : ℝ) ^ 2 :=
              Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hcoord k hk) 2
          _ = 2944 * (128 / 10 ^ 30 : ℝ) ^ 2 := by simp [Finset.sum_const]
          _ ≤ ((1 : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by norm_num
      -- Bound 3: `T_trunc` vs `innerQuantComplex n`:
      have hbd3 : (∑ k ∈ Finset.range 2944, ‖T_trunc k - innerQuantComplex n k‖ ^ 2) ≤
          (((etaWit - state.errCur - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
        have hrad_ge :
            ((∑ idx ∈ Finset.range 511, (|(Wev idx : ℝ)| + |(Wod idx : ℝ)|)) * 65535) / (2 : ℝ) ^ 128 ≤
              (radCoord64 : ℝ) / (2 : ℝ) ^ 64 := by
          have hcs_le :
              ∑ idx ∈ Finset.range 511, (|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) ≤ (sumAbsCS : ℝ) := by
            dsimp only [sumAbsCS]
            rw [htreeCS_eq, Finset.sum_range_succ]
            push_cast
            have hterm_eq :
                (∑ x ∈ Finset.range 511,
                  ((((biasedLimbInner uHi512 x + biasedLimbInner uLoFwd512 x).natAbs : ℝ) +
                    ((biasedLimbInner uHi512 x - biasedLimbInner uLoFwd512 x).natAbs : ℝ)))) =
                ∑ idx ∈ Finset.range 511, (|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) := by
              refine Finset.sum_congr rfl fun idx _ => ?_
              dsimp only [Wev, Wod]
              rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs,
                Int.cast_natCast, Int.cast_natCast]
            rw [hterm_eq]; linarith [Nat.cast_nonneg c0Abs]
          dsimp only [radCoord64]
          rw [nat_shiftRight_eq_div_pow, show (1 <<< 64 : ℕ) = 2 ^ 64 by decide]
          have hceil_nat : sumAbsCS * 65536 ≤ ((sumAbsCS * 65536 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 := by
            have hdm := Nat.div_add_mod (sumAbsCS * 65536 + (2 ^ 64 - 1)) (2 ^ 64)
            have hrem := Nat.mod_lt (sumAbsCS * 65536 + (2 ^ 64 - 1)) (by positivity : 0 < 2 ^ 64)
            have heq_add : sumAbsCS * 65536 + 2 ^ 64 - 1 = sumAbsCS * 65536 + (2 ^ 64 - 1) := by omega_safe
            rw [heq_add]; omega_safe
          have hceil_r : (sumAbsCS : ℝ) * 65536 ≤
              (((sumAbsCS * 65536 + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64 := by
            have : ((sumAbsCS * 65536 : ℕ) : ℝ) ≤
                ((((sumAbsCS * 65536 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 : ℕ) : ℝ) :=
              by exact_mod_cast hceil_nat
            simpa using this
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsum_nn : 0 ≤ ∑ idx ∈ Finset.range 511, (|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) :=
            Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
          nlinarith [show (2 : ℝ) ^ 64 * (2 : ℝ) ^ 64 = (2 : ℝ) ^ 128 by norm_num]
        -- Split `k ∈ Finset.range 2944` into `k = 2 * r` and `k = 2 * r + 1` (`r < 1472`):
        have hsplit2944 :
            (∑ k ∈ Finset.range 2944, ‖T_trunc k - innerQuantComplex n k‖ ^ 2) =
            (∑ r ∈ Finset.range 1472, ‖T_trunc (2 * r) - innerQuantComplex n (2 * r)‖ ^ 2) +
            (∑ r ∈ Finset.range 1472, ‖T_trunc (2 * r + 1) - innerQuantComplex n (2 * r + 1)‖ ^ 2) := by
          have hind : ∀ m : ℕ,
              (∑ k ∈ Finset.range (2 * m), ‖T_trunc k - innerQuantComplex n k‖ ^ 2) =
              (∑ r ∈ Finset.range m, ‖T_trunc (2 * r) - innerQuantComplex n (2 * r)‖ ^ 2) +
              (∑ r ∈ Finset.range m, ‖T_trunc (2 * r + 1) - innerQuantComplex n (2 * r + 1)‖ ^ 2) := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
                rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
                  Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
                ring
          exact hind 1472
        have hev_pt : ∀ r ∈ Finset.range 1472,
            ‖T_trunc (2 * r) - innerQuantComplex n (2 * r)‖ ≤
              |(Dev r : ℝ)| / (2 : ℝ) ^ 128 + (radCoord64 : ℝ) / (2 : ℝ) ^ 64 := by
          intro r hr
          have hr_lt := Finset.mem_range.mp hr
          dsimp only [T_trunc, innerQuantComplex, innerQuantEven]
          have hev_mod : (2 * r) % 2 = 0 := by omega_safe
          have hdiv2 : (2 * r) / 2 = r := by omega_safe
          have h2r0 : (2 * r = 0) ↔ (r = 0) := by omega_safe
          have hI_pow : (Complex.I : ℂ) ^ (2 * r) = (((-1 : ℝ) ^ r : ℝ) : ℂ) := by
            rw [pow_mul, Complex.I_sq]; push_cast; rfl
          simp only [hev_mod, hdiv2, h2r0, ↓reduceIte, hI_pow]
          have hfactor_sign :
              (((-1 : ℝ) ^ r : ℝ) : ℂ) *
                ((((if r = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
                  ∑ idx ∈ Finset.range 511,
                    ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                      hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) : ℝ) : ℂ)) -
                (((packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32 : ℝ) : ℂ) =
              (((-1 : ℝ) ^ r : ℝ) : ℂ) *
                (((((if r = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
                  ∑ idx ∈ Finset.range 511,
                    ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                      hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r)) -
                  (-1 : ℝ) ^ r *
                    ((packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) : ℝ) : ℂ)) := by
            push_cast
            have hsq1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
              rw [← mul_pow]; norm_num
            linear_combination
              (((packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32 : ℝ) : ℂ) * hsq1
          rw [hfactor_sign, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          -- Decompose into `Dev r / 2^128` + Gaussian table rounding:
          have hid :
              ((if r = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) +
                ∑ idx ∈ Finset.range 511,
                  ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                    hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r)) -
                (-1 : ℝ) ^ r *
                  ((packed36Coeff (allInnerEvenRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) =
              (Dev r : ℝ) / (2 : ℝ) ^ 128 +
                ∑ idx ∈ Finset.range 511,
                  ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                    (hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) -
                      (lookupGaussRowPacked (lookupCarrierEven idx) r : ℝ) / (2 : ℝ) ^ 64) := by
            dsimp only [Dev]; push_cast
            have hc0_r :
                (if r = 0 then (biasedLimbInner uAll mBuf : ℝ) * (2 : ℝ) ^ 64 else 0) / (2 : ℝ) ^ 128 =
                (if r = 0 then (biasedLimbInner uAll mBuf : ℝ) / (2 : ℝ) ^ 64 else 0) := by
              split_ifs <;> ring
            have hsum_r :
                (∑ idx ∈ Finset.range 511,
                  (Wev idx : ℝ) * (lookupGaussRowPacked (lookupCarrierEven idx) r : ℝ)) / (2 : ℝ) ^ 128 +
                (∑ idx ∈ Finset.range 511,
                  ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                    (hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) -
                      (lookupGaussRowPacked (lookupCarrierEven idx) r : ℝ) / (2 : ℝ) ^ 64)) =
                ∑ idx ∈ Finset.range 511,
                  ((Wev idx : ℝ) / (2 : ℝ) ^ 64) *
                    hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun idx _ => by ring
            linarith
          rw [hid]
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128)]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hrad_ge)
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_le_sum fun idx hidx => ?_
          have hi := Finset.mem_range.mp hidx
          have hg_err := (hgauss_all idx hi).2.2.2.2.2.2.1 r hr_lt
          rw [abs_sub_comm] at hg_err
          rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)]
          calc (|(Wev idx : ℝ)| / (2 : ℝ) ^ 64) *
                |hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r) -
                  (lookupGaussRowPacked (lookupCarrierEven idx) r : ℝ) / (2 : ℝ) ^ 64|
              ≤ (|(Wev idx : ℝ)| / (2 : ℝ) ^ 64) * (65535 / (2 : ℝ) ^ 64) :=
                mul_le_mul_of_nonneg_left hg_err (by positivity)
            _ ≤ ((|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) * 65535) / (2 : ℝ) ^ 128 := by
                have hnn : 0 ≤ |(Wod idx : ℝ)| := abs_nonneg _
                linarith [show (|(Wev idx : ℝ)| / (2 : ℝ) ^ 64) * (65535 / (2 : ℝ) ^ 64) =
                  (|(Wev idx : ℝ)| * 65535) / (2 : ℝ) ^ 128 by ring,
                  show (0 : ℝ) ≤ (|(Wod idx : ℝ)| * 65535) / (2 : ℝ) ^ 128 by positivity]
        have hod_pt : ∀ r ∈ Finset.range 1472,
            ‖T_trunc (2 * r + 1) - innerQuantComplex n (2 * r + 1)‖ ≤
              |(Dod r : ℝ)| / (2 : ℝ) ^ 128 + (radCoord64 : ℝ) / (2 : ℝ) ^ 64 := by
          intro r hr
          have hr_lt := Finset.mem_range.mp hr
          dsimp only [T_trunc, innerQuantComplex, innerQuantOdd]
          have hod_mod : (2 * r + 1) % 2 ≠ 0 := by omega_safe
          have hdiv2 : (2 * r + 1) / 2 = r := by omega_safe
          have hne0 : 2 * r + 1 ≠ 0 := by omega_safe
          have hI_pow : (Complex.I : ℂ) ^ (2 * r + 1) = Complex.I * (((-1 : ℝ) ^ r : ℝ) : ℂ) := by
            rw [pow_add, pow_one, pow_mul, Complex.I_sq]; push_cast; ring
          simp only [hod_mod, hdiv2, hne0, ↓reduceIte, zero_add, hI_pow]
          have hfactor_sign :
              (Complex.I * (((-1 : ℝ) ^ r : ℝ) : ℂ)) *
                (((∑ idx ∈ Finset.range 511,
                  ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                    hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) : ℝ) : ℂ)) -
                Complex.I * (((packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32 : ℝ) : ℂ) =
              (Complex.I * (((-1 : ℝ) ^ r : ℝ) : ℂ)) *
                ((((∑ idx ∈ Finset.range 511,
                  ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                    hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1)) -
                  (-1 : ℝ) ^ r *
                    ((packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) : ℝ) : ℂ)) := by
            push_cast
            have hsq1 : (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = 1 := by
              rw [← mul_pow]; norm_num
            linear_combination
              Complex.I * (((packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32 : ℝ) : ℂ) * hsq1
          rw [hfactor_sign, norm_mul, norm_mul, Complex.norm_I, one_mul,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have hid :
              (∑ idx ∈ Finset.range 511,
                ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                  hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1)) -
                (-1 : ℝ) ^ r *
                  ((packed36Coeff (allInnerOddRows36.getD n 0) r : ℝ) / (2 : ℝ) ^ 32) =
              (Dod r : ℝ) / (2 : ℝ) ^ 128 +
                ∑ idx ∈ Finset.range 511,
                  ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                    (hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) -
                      (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℝ) / (2 : ℝ) ^ 64) := by
            dsimp only [Dod]; push_cast
            have hsum_r :
                (∑ idx ∈ Finset.range 511,
                  (Wod idx : ℝ) * (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℝ)) / (2 : ℝ) ^ 128 +
                (∑ idx ∈ Finset.range 511,
                  ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                    (hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) -
                      (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℝ) / (2 : ℝ) ^ 64)) =
                ∑ idx ∈ Finset.range 511,
                  ((Wod idx : ℝ) / (2 : ℝ) ^ 64) *
                    hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) := by
              rw [Finset.sum_div, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun idx _ => by ring
            linarith
          rw [hid]
          refine (abs_add_le _ _).trans ?_
          rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 128)]
          gcongr
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ hrad_ge)
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_le_sum fun idx hidx => ?_
          have hi := Finset.mem_range.mp hidx
          have hg_err := (hgauss_all idx hi).2.2.2.2.2.2.2 r hr_lt
          rw [abs_sub_comm] at hg_err
          rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 64)]
          calc (|(Wod idx : ℝ)| / (2 : ℝ) ^ 64) *
                |hermiteGaussMode (((idx + 1 : ℕ) : ℝ) / 8) (2 * r + 1) -
                  (lookupGaussRowPacked (lookupCarrierOdd idx) r : ℝ) / (2 : ℝ) ^ 64|
              ≤ (|(Wod idx : ℝ)| / (2 : ℝ) ^ 64) * (65535 / (2 : ℝ) ^ 64) :=
                mul_le_mul_of_nonneg_left hg_err (by positivity)
            _ ≤ ((|(Wev idx : ℝ)| + |(Wod idx : ℝ)|) * 65535) / (2 : ℝ) ^ 128 := by
                linarith [show (|(Wod idx : ℝ)| / (2 : ℝ) ^ 64) * (65535 / (2 : ℝ) ^ 64) =
                  (|(Wod idx : ℝ)| * 65535) / (2 : ℝ) ^ 128 by ring,
                  show (0 : ℝ) ≤ (|(Wev idx : ℝ)| * 65535) / (2 : ℝ) ^ 128 by positivity]
        rw [hsplit2944]
        have hev_sq :
            (∑ r ∈ Finset.range 1472, ‖T_trunc (2 * r) - innerQuantComplex n (2 * r)‖ ^ 2) ≤
              (pEv.2 : ℝ) / (2 : ℝ) ^ 128 :=
          (Finset.sum_le_sum fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hev_pt r hr) 2).trans hsqEv_sound
        have hod_sq :
            (∑ r ∈ Finset.range 1472, ‖T_trunc (2 * r + 1) - innerQuantComplex n (2 * r + 1)‖ ^ 2) ≤
              (pOd.2 : ℝ) / (2 : ℝ) ^ 128 :=
          (Finset.sum_le_sum fun r hr => pow_le_pow_left₀ (norm_nonneg _) (hod_pt r hr) 2).trans hsqOd_sound
        have hdisc_r : ((pEv.2 : ℝ) + (pOd.2 : ℝ)) / (2 : ℝ) ^ 128 ≤
            (((etaWit - state.errCur - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 64) ^ 2 := by
          have hcast : ((pEv.2 + pOd.2 : ℕ) : ℝ) ≤ (((etaWit - state.errCur - 1) ^ 2 : ℕ) : ℝ) :=
            by exact_mod_cast hsqDisc_le
          push_cast at hcast
          rw [div_pow, show ((2 : ℝ) ^ 64) ^ 2 = (2 : ℝ) ^ 128 by norm_num]
          exact div_le_div_of_nonneg_right hcast (by positivity)
        linarith [add_div (pEv.2 : ℝ) (pOd.2 : ℝ) ((2 : ℝ) ^ 128)]
      -- Combine `hbd1`, `hbd2`, `hbd3` via `finset_complex_sq_triangle`:
      have hbd12 := finset_complex_sq_triangle (Finset.range 2944)
        (innerExactComplex n) H_laur T_trunc (by positivity) (by positivity) hbd1 hbd2
      have hbd13 := finset_complex_sq_triangle (Finset.range 2944)
        (innerExactComplex n) T_trunc (innerQuantComplex n)
        (by positivity) (by positivity) hbd12 hbd3
      have hsum_eta :
          (state.errCur : ℝ) / (2 : ℝ) ^ 64 + (1 : ℝ) / (2 : ℝ) ^ 64 +
            ((etaWit - state.errCur - 1 : ℕ) : ℝ) / (2 : ℝ) ^ 64 =
          (etaWit : ℝ) / (2 : ℝ) ^ 64 := by
        have hnat_eq : state.errCur + 1 + (etaWit - state.errCur - 1) = etaWit := by omega_safe
        have : ((state.errCur + 1 + (etaWit - state.errCur - 1) : ℕ) : ℝ) = (etaWit : ℝ) :=
          by exact_mod_cast hnat_eq
        push_cast at this; rw [← add_div, ← add_div, this]
      rwa [hsum_eta] at hbd13
    refine ⟨hok_prev, hprop_eq, hl2_n, fun hlt632 y => ?_⟩
    -- Discharge next-frequency polynomial step when `n < 632`:
    simp only [hlt632, ↓reduceIte] at hgTail_branch ⊢
    have hswT : ∀ {β : Type} (u : ℕ) (f : Bool → ℕ → β),
        swarSumAbsCPS st.specTail u f =
          f (swarSumAbsCPS st.specTail u (fun g _ => g))
            (swarSumAbsCPS st.specTail u (fun _ s => s)) := by
      intro β u f; unfold swarSumAbsCPS; simp only [withStrictNat_eq, withStrictBool_eq]
    simp only [hswT, withStrictNat_eq]
    have hnext_poly := innerFast_next_poly_sound mBuf depthL hm_lo hm_hi hpow hdepth
      state.curMod w1N hw1N_lt huAll_lt hw1N_eq hgTail_branch y
    dsimp only at hnext_poly
    -- Triangle inequality: `E_{n+1} - F_{n+1} = (E_{n+1} - E_n E_1) + E_n (E_1 - F_1) + (E_n - F_n) F_1`
    set En := evalLaurentInnerC mBuf uAll y
    set E1 := evalLaurentInnerC 160 (unbiasTwosInner 160 innerSeedE1Twos321) y
    set Fn := Complex.exp (((((n : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)
    set F1 := Complex.exp ((((innerPeriodicWave y / 4 : ℝ)) : ℂ) * Complex.I)
    have hFn1 : Complex.exp ((((((n + 1 : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I) =
        Fn * F1 := by
      dsimp only [Fn, F1]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [hFn1]
    set Enext := evalLaurentInnerC mBuf
      (unbiasTwosInner mBuf
        ((((( (((if uAll < st.biasL != fst.e1Neg then
              (st.modP - (((if uAll < st.biasL then st.biasL - uAll else uAll - st.biasL) * fst.e1Mag) &&& st.maskP)) &&& st.maskP
            else ((if uAll < st.biasL then st.biasL - uAll else uAll - st.biasL) * fst.e1Mag) &&& st.maskP) + st.biasP) &&& st.maskP) >>> (160 * 160)) &&& st.maskL) + st.rHalfL) >>> 64) &&& st.kShiftL) + st.modL - st.bAfterL) &&& st.maskL)) y
    have hEn_norm : ‖En‖ ≤ (w1N : ℝ) / (2 : ℝ) ^ 64 := by
      refine (norm_evalLaurentInnerC_le mBuf uAll y).trans ?_
      rw [← Finset.sum_div, hw1N_eq]; push_cast
      gcongr; refine Finset.sum_le_sum fun idx _ => ?_
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    have hF1_norm : ‖F1‖ = 1 := by dsimp only [F1]; exact Complex.norm_exp_ofReal_mul_I _
    have hid : Enext - Fn * F1 = -(En * E1 - Enext) + En * (E1 - F1) + (En - Fn) * F1 := by ring
    rw [hid]
    have h1 := norm_neg (En * E1 - Enext) ▸ hnext_poly
    have h2 : ‖En * (E1 - F1)‖ ≤
        ((((w1N * innerSeedErrE1 + (1 <<< 64) - 1) >>> 64 : ℕ) : ℝ)) / (2 : ℝ) ^ 64 := by
      rw [norm_mul]
      have hmul : ‖En‖ * ‖E1 - F1‖ ≤ ((w1N : ℝ) / (2 : ℝ) ^ 64) * ((innerSeedErrE1 : ℝ) / (2 : ℝ) ^ 64) :=
        mul_le_mul hEn_norm (innerSeedFirst_certified y) (norm_nonneg _) (by positivity)
      refine hmul.trans ?_
      rw [nat_shiftRight_eq_div_pow, show (1 <<< 64 : ℕ) = 2 ^ 64 by decide]
      have hceil_nat : w1N * innerSeedErrE1 ≤ ((w1N * innerSeedErrE1 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 := by
        have hdm := Nat.div_add_mod (w1N * innerSeedErrE1 + (2 ^ 64 - 1)) (2 ^ 64)
        have hrem := Nat.mod_lt (w1N * innerSeedErrE1 + (2 ^ 64 - 1)) (by positivity : 0 < 2 ^ 64)
        have heq_add : w1N * innerSeedErrE1 + 2 ^ 64 - 1 = w1N * innerSeedErrE1 + (2 ^ 64 - 1) := by omega_safe
        rw [heq_add]; omega_safe
      have hceil_r : (w1N : ℝ) * (innerSeedErrE1 : ℝ) ≤
          (((w1N * innerSeedErrE1 + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64 := by
        have : ((w1N * innerSeedErrE1 : ℕ) : ℝ) ≤
            ((((w1N * innerSeedErrE1 + 2 ^ 64 - 1) / 2 ^ 64) * 2 ^ 64 : ℕ) : ℝ) :=
          by exact_mod_cast hceil_nat
        simpa using this
      calc ((w1N : ℝ) / (2 : ℝ) ^ 64) * ((innerSeedErrE1 : ℝ) / (2 : ℝ) ^ 64)
          = ((w1N : ℝ) * (innerSeedErrE1 : ℝ)) / ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := by ring
        _ ≤ ((((w1N * innerSeedErrE1 + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) * (2 : ℝ) ^ 64) /
              ((2 : ℝ) ^ 64 * (2 : ℝ) ^ 64) := by gcongr
        _ = (((w1N * innerSeedErrE1 + 2 ^ 64 - 1) / 2 ^ 64 : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
              field_simp
    have h3 : ‖(En - Fn) * F1‖ ≤ (state.errCur : ℝ) / (2 : ℝ) ^ 64 := by
      rw [norm_mul, hF1_norm, mul_one]; exact hcur y
    refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _) |>.trans ?_)
    rw [hmBuf]; push_cast; rw [add_div, add_div]
    linarith
  · have hnot_pre : (!(state.okAll && fst.tilesOk)) = true := by
      cases hb : (state.okAll && fst.tilesOk)
      · rfl
      · exfalso; exact hpre hb
    simp [hnot_pre] at hok'

private lemma runInnerStageStepsFast_sound (mBuf depthL : ℕ)
    (hm_lo : 512 ≤ mBuf) (hm_hi : mBuf ≤ 5344)
    (hpow : 2 * mBuf + 1 ≤ 2 ^ depthL) (hdepth : depthL ≤ 14) :
    ∀ (steps nStart : ℕ) (state : InnerWaveState),
      1 ≤ nStart →
      nStart + steps ≤ 633 →
      (∀ y : ℝ,
        ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf state.curMod) y -
          Complex.exp (((((nStart : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
        (state.errCur : ℝ) / (2 : ℝ) ^ 64) →
      let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
      let sEnd := runInnerStageStepsFast fst innerSeedErrE1 steps nStart
        (allInnerEvenRows36.drop nStart) (allInnerOddRows36.drop nStart)
        (innerEtaHi64.drop (nStart - 1)) (outerGershColNormHi32.drop nStart) state
      sEnd.okAll = true →
        state.okAll = true ∧
        sEnd.propAcc96 = state.propAcc96 +
          ∑ j ∈ Finset.range steps,
            4 * (innerEtaHi64.getD (nStart + j - 1) 0) *
              (outerGershColNormHi32.getD (nStart + j) 0) ∧
        (∀ j < steps,
          (∑ k ∈ Finset.range 2944,
            ‖innerExactComplex (nStart + j) k - innerQuantComplex (nStart + j) k‖ ^ 2) ≤
          ((innerEtaHi64.getD (nStart + j - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) ∧
        (nStart + steps ≤ 632 →
          ∀ y : ℝ,
            ‖evalLaurentInnerC mBuf (unbiasTwosInner mBuf sEnd.curMod) y -
              Complex.exp ((((((nStart + steps : ℕ) : ℝ) / 4) * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
            (sEnd.errCur : ℝ) / (2 : ℝ) ^ 64) := by
  intro steps
  induction steps with
  | zero =>
      intro nStart state _ _ hcur fst sEnd hok
      refine ⟨hok, by simp [sEnd, runInnerStageStepsFast], fun _ h => by omega_safe,
        fun _ y => by simpa [sEnd, runInnerStageStepsFast] using hcur y⟩
  | succ steps ih =>
      intro nStart state hn_lo hn_hi hcur fst sEnd hok
      dsimp only [sEnd, runInnerStageStepsFast] at hok ⊢
      simp only [withStrictInnerWaveState_eq, withStrictNat_eq, withStrictList_eq,
        dropStrict_eq_drop, List.drop_drop, show nStart - 1 + 1 = nStart + 1 - 1 by omega_safe,
        Nat.add_comm 1 nStart] at hok ⊢
      set st1 := innerFastOneStep fst innerSeedErrE1 nStart
        (allInnerEvenRows36.drop nStart) (allInnerOddRows36.drop nStart)
        (innerEtaHi64.drop (nStart - 1)) (outerGershColNormHi32.drop nStart) state
      -- First notice `runInnerStageStepsFast ... st1` requires `st1.okAll = true`:
      have hst1_ok : st1.okAll = true := by
        by_contra hfalse
        have hst1_f : st1.okAll = false := Bool.eq_false_iff.mpr hfalse
        have hprop_false : ∀ (s : ℕ) (n : ℕ) (a b c d : List ℕ) (st0 : InnerWaveState),
            st0.okAll = false →
            (runInnerStageStepsFast fst innerSeedErrE1 s n a b c d st0).okAll = false := by
          intro s; induction s with
          | zero => intros _ _ _ _ _ st0 hf; exact hf
          | succ s ihs =>
              intro n a b c d st0 hf
              simp only [runInnerStageStepsFast, withStrictInnerWaveState_eq,
                withStrictNat_eq, withStrictList_eq]
              refine ihs _ _ _ _ _ _ ?_
              unfold innerFastOneStep; simp [hf]
        have hf_end := hprop_false steps (nStart + 1) _ _ _ _ st1 hst1_f
        rw [hf_end] at hok; cases hok
      obtain ⟨hok0, hprop1, hl2_0, hnext1⟩ :=
        innerFastOneStep_sound mBuf depthL hm_lo hm_hi hpow hdepth nStart hn_lo (by omega_safe)
          state hcur hst1_ok
      -- If `steps = 0`, we don't even need `nStart < 632`! Handle `steps = 0` vs `steps > 0`:
      rcases steps with _ | steps'
      · simp only [runInnerStageStepsFast, Finset.range_one, Finset.sum_singleton,
          Nat.add_zero] at hok ⊢
        refine ⟨hok0, hprop1, fun j hj => ?_, fun hle632 => hnext1 (by omega_safe)⟩
        rcases Nat.lt_one_iff.mp hj with rfl
        simpa using hl2_0
      · have hlt632 : nStart < 632 := by omega_safe
        obtain ⟨_, hprop_rest, hl2_rest, hnext_rest⟩ :=
          ih (nStart + 1) st1 (by omega_safe) (by omega_safe) (hnext1 hlt632) hok
        refine ⟨hok0, ?_, fun j hj => ?_, fun hle632 => ?_⟩
        · rw [hprop_rest, hprop1, Finset.sum_range_succ', Nat.add_zero]
          have hshift :
              (∑ k ∈ Finset.range (steps' + 1),
                4 * innerEtaHi64.getD (nStart + 1 + k - 1) 0 *
                  outerGershColNormHi32.getD (nStart + 1 + k) 0) =
              ∑ k ∈ Finset.range (steps' + 1),
                4 * innerEtaHi64.getD (nStart + (k + 1) - 1) 0 *
                  outerGershColNormHi32.getD (nStart + (k + 1)) 0 :=
            Finset.sum_congr rfl fun k _ => by
              have : nStart + 1 + k = nStart + (k + 1) := by omega_safe
              rw [this]
          rw [hshift]; omega_safe
        · rcases j with _ | j
          · simpa using hl2_0
          · have h := hl2_rest j (by omega_safe)
            have : nStart + 1 + j = nStart + (j + 1) := by omega_safe
            rwa [this] at h
        · have h := hnext_rest (by omega_safe)
          have : nStart + 1 + (steps' + 1) = nStart + (steps' + 1 + 1) := by omega_safe
          rwa [this] at h

private lemma allInnerStages_certified :
    (∀ n ∈ Finset.Icc 1 632,
      (∑ k ∈ Finset.range 2944, ‖innerExactComplex n k - innerQuantComplex n k‖ ^ 2) ≤
        ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64) ^ 2) ∧
    (∑ n ∈ Finset.Icc 1 632,
      4 * (innerEtaHi64.getD (n - 1) 0) * (outerGershColNormHi32.getD n 0)) *
        100000000 ≤ 11 * 2 ^ 96 := by
  have unpackSlice : ∀ {mBuf depthL steps nStart : ℕ}
      {initFn : InnerFastStage → InnerWaveState} {ckpt : InnerWaveState},
      runInnerFastSliceCPS mBuf depthL steps nStart initFn (fun sEnd => sEnd == ckpt) = true →
      let fst := mkInnerFastStageVal mBuf depthL innerSeedE1Twos321
      runInnerStageStepsFast fst innerSeedErrE1 steps nStart
        (allInnerEvenRows36.drop nStart) (allInnerOddRows36.drop nStart)
        (innerEtaHi64.drop (nStart - 1)) (outerGershColNormHi32.drop nStart) (initFn fst) = ckpt := by
    intro mBuf depthL steps nStart initFn ckpt h
    unfold runInnerFastSliceCPS at h
    simp only [withStrictFastStage_eq, withStrictList_eq, withStrictInnerWaveState_eq,
      dropStrict_eq_drop, beq_iff_eq] at h
    exact h
  -- Stage 1 (`mBuf = 1024, depthL = 12`): `1..48`, `49..96`
  have heq1 := unpackSlice innerFundamentalLower_ok
  have heq2 := unpackSlice innerFundamentalUpper_ok
  -- Stage 2 (`mBuf = 2048, depthL = 13`): `97..139`, `140..182`, `183..224`
  have heq3 := unpackSlice innerSubharmonicLower_ok
  have heq4 := unpackSlice innerSubharmonicUpper_ok
  have heq5 := unpackSlice innerLowCarrierLower_ok
  -- Stage 3 (`mBuf = 4096, depthL = 14`): `225..270`, `271..316`, `317..371`, `372..426`, `427..480`
  have heq6 := unpackSlice innerLowCarrierUpper_ok
  have heq7 := unpackSlice innerLowerMidBase_ok
  have heq8 := unpackSlice innerLowerMidCrest_ok
  have heq9 := unpackSlice innerMidCarrierLower_ok
  have heq10 := unpackSlice innerMidCarrierUpper_ok
  -- Stage 4 (`mBuf = 5344, depthL = 14`): `481..518`, `519..556`, `557..594`, `595..632`
  have heq11 := unpackSlice innerUpperMidLower_ok
  have heq12 := unpackSlice innerUpperMidUpper_ok
  have heq13 := unpackSlice innerHighBandwidthLower_ok
  have hfin := innerHighBandwidthUpper_ok
  unfold checkInnerHighBandwidthUpper runInnerFastSliceCPS at hfin
  simp only [withStrictFastStage_eq, withStrictList_eq, withStrictInnerWaveState_eq,
    dropStrict_eq_drop, Bool.and_eq_true, decide_eq_true_eq] at hfin
  set sEnd := runInnerStageStepsFast (mkInnerFastStageVal 5344 14 innerSeedE1Twos321)
    innerSeedErrE1 38 595 (allInnerEvenRows36.drop 595) (allInnerOddRows36.drop 595)
    (innerEtaHi64.drop 594) (outerGershColNormHi32.drop 595) innerCheckpointHighMid
  -- Propagate `okAll = true` backwards from `sEnd.okAll = true` (`hfin.1`)!
  have back_ok : ∀ {fst : InnerFastStage} {s n : ℕ} {a b c d : List ℕ} {st0 : InnerWaveState},
      (runInnerStageStepsFast fst innerSeedErrE1 s n a b c d st0).okAll = true →
      st0.okAll = true := by
    intro fst s; induction s with
    | zero => intros; assumption
    | succ s ih =>
        intro n a b c d st0 hok
        simp only [runInnerStageStepsFast, withStrictInnerWaveState_eq,
          withStrictNat_eq, withStrictList_eq] at hok
        have h1 := ih hok
        unfold innerFastOneStep at h1
        by_cases hp : (st0.okAll && fst.tilesOk) = true
        · exact (Bool.and_eq_true _ _ |>.mp hp).1
        · have hnp : (!(st0.okAll && fst.tilesOk)) = true := by
            cases hb : (st0.okAll && fst.tilesOk)
            · rfl
            · exfalso; exact hp hb
          simp [hnp] at h1
  have hok13 : innerCheckpointHighMid.okAll = true := back_ok hfin.1
  have hok12 : innerCheckpointUpperMidTop.okAll = true := back_ok (heq13.symm ▸ hok13)
  have hok11 : innerCheckpointUpperMidCore.okAll = true := back_ok (heq12.symm ▸ hok12)
  have hok10_l : ({ innerCheckpointMidTop with
      curMod := liftInnerStageMod innerCheckpointMidTop.curMod 4096
        (mkInnerFastStageVal 5344 14 innerSeedE1Twos321).base }).okAll = true :=
    back_ok (heq11.symm ▸ hok11)
  have hok10 : innerCheckpointMidTop.okAll = true := hok10_l
  have hok9 : innerCheckpointMidCore.okAll = true := back_ok (heq10.symm ▸ hok10)
  have hok8 : innerCheckpointLowerMidTop.okAll = true := back_ok (heq9.symm ▸ hok9)
  have hok7 : innerCheckpointLowerMidMid.okAll = true := back_ok (heq8.symm ▸ hok8)
  have hok6 : innerCheckpointLowTop.okAll = true := back_ok (heq7.symm ▸ hok7)
  have hok5_l : ({ innerCheckpointLowMid with
      curMod := liftInnerStageMod innerCheckpointLowMid.curMod 2048
        (mkInnerFastStageVal 4096 14 innerSeedE1Twos321).base }).okAll = true :=
    back_ok (heq6.symm ▸ hok6)
  have hok5 : innerCheckpointLowMid.okAll = true := hok5_l
  have hok4 : innerCheckpointSubharmonicTop.okAll = true := back_ok (heq5.symm ▸ hok5)
  have hok3 : innerCheckpointSubharmonicMid.okAll = true := back_ok (heq4.symm ▸ hok4)
  have hok2_l : ({ innerCheckpointFundamentalTop with
      curMod := liftInnerStageMod innerCheckpointFundamentalTop.curMod 1024
        (mkInnerFastStageVal 2048 13 innerSeedE1Twos321).base }).okAll = true :=
    back_ok (heq3.symm ▸ hok3)
  have hok2 : innerCheckpointFundamentalTop.okAll = true := hok2_l
  have hok1 : innerCheckpointFundamentalMid.okAll = true := back_ok (heq2.symm ▸ hok2)
  -- Forward propagation of invariants across all 14 slices!
  have hinit1 : ∀ y : ℝ,
      ‖evalLaurentInnerC 1024
          (unbiasTwosInner 1024
            (liftInnerStageMod innerSeedE1Twos321 160
              (mkInnerFastStageVal 1024 12 innerSeedE1Twos321).base)) y -
        Complex.exp (((((1 : ℕ) : ℝ) / 4 * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (innerSeedErrE1 : ℝ) / (2 : ℝ) ^ 64 := by
    intro y
    rw [(mkInnerFastStage_tiles_sound 1024 12 innerSeedE1Twos321).1,
      liftInnerStageMod_sound innerSeedE1Twos321 160 1024 12 (by decide) (by decide) y]
    simpa [one_div, div_eq_mul_inv, mul_comm] using innerSeedFirst_certified y
  have hs1 := runInnerStageStepsFast_sound 1024 12 (by decide) (by decide) (by decide) (by decide)
    48 1 { curMod := liftInnerStageMod innerSeedE1Twos321 160
             (mkInnerFastStageVal 1024 12 innerSeedE1Twos321).base,
           errCur := innerSeedErrE1, propAcc96 := 0, okAll := true }
    (by decide) (by decide) hinit1 (heq1.symm ▸ hok1)
  dsimp only at hs1; rw [heq1] at hs1
  have hs2 := runInnerStageStepsFast_sound 1024 12 (by decide) (by decide) (by decide) (by decide)
    48 49 innerCheckpointFundamentalMid (by decide) (by decide) (hs1.2.2.2 (by decide))
    (heq2.symm ▸ hok2)
  dsimp only at hs2; rw [heq2] at hs2
  have hinit3 : ∀ y : ℝ,
      ‖evalLaurentInnerC 2048
          (unbiasTwosInner 2048
            (liftInnerStageMod innerCheckpointFundamentalTop.curMod 1024
              (mkInnerFastStageVal 2048 13 innerSeedE1Twos321).base)) y -
        Complex.exp (((((97 : ℕ) : ℝ) / 4 * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (innerCheckpointFundamentalTop.errCur : ℝ) / (2 : ℝ) ^ 64 := by
    intro y
    rw [(mkInnerFastStage_tiles_sound 2048 13 innerSeedE1Twos321).1,
      liftInnerStageMod_sound _ 1024 2048 13 (by decide) (by decide) y]
    exact hs2.2.2.2 (by decide) y
  have hs3 := runInnerStageStepsFast_sound 2048 13 (by decide) (by decide) (by decide) (by decide)
    43 97 { innerCheckpointFundamentalTop with
            curMod := liftInnerStageMod innerCheckpointFundamentalTop.curMod 1024
              (mkInnerFastStageVal 2048 13 innerSeedE1Twos321).base }
    (by decide) (by decide) hinit3 (heq3.symm ▸ hok3)
  dsimp only at hs3; rw [heq3] at hs3
  have hs4 := runInnerStageStepsFast_sound 2048 13 (by decide) (by decide) (by decide) (by decide)
    43 140 innerCheckpointSubharmonicMid (by decide) (by decide) (hs3.2.2.2 (by decide))
    (heq4.symm ▸ hok4)
  dsimp only at hs4; rw [heq4] at hs4
  have hs5 := runInnerStageStepsFast_sound 2048 13 (by decide) (by decide) (by decide) (by decide)
    42 183 innerCheckpointSubharmonicTop (by decide) (by decide) (hs4.2.2.2 (by decide))
    (heq5.symm ▸ hok5)
  dsimp only at hs5; rw [heq5] at hs5
  have hinit6 : ∀ y : ℝ,
      ‖evalLaurentInnerC 4096
          (unbiasTwosInner 4096
            (liftInnerStageMod innerCheckpointLowMid.curMod 2048
              (mkInnerFastStageVal 4096 14 innerSeedE1Twos321).base)) y -
        Complex.exp (((((225 : ℕ) : ℝ) / 4 * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (innerCheckpointLowMid.errCur : ℝ) / (2 : ℝ) ^ 64 := by
    intro y
    rw [(mkInnerFastStage_tiles_sound 4096 14 innerSeedE1Twos321).1,
      liftInnerStageMod_sound _ 2048 4096 14 (by decide) (by decide) y]
    exact hs5.2.2.2 (by decide) y
  have hs6 := runInnerStageStepsFast_sound 4096 14 (by decide) (by decide) (by decide) (by decide)
    46 225 { innerCheckpointLowMid with
             curMod := liftInnerStageMod innerCheckpointLowMid.curMod 2048
               (mkInnerFastStageVal 4096 14 innerSeedE1Twos321).base }
    (by decide) (by decide) hinit6 (heq6.symm ▸ hok6)
  dsimp only at hs6; rw [heq6] at hs6
  have hs7 := runInnerStageStepsFast_sound 4096 14 (by decide) (by decide) (by decide) (by decide)
    46 271 innerCheckpointLowTop (by decide) (by decide) (hs6.2.2.2 (by decide))
    (heq7.symm ▸ hok7)
  dsimp only at hs7; rw [heq7] at hs7
  have hs8 := runInnerStageStepsFast_sound 4096 14 (by decide) (by decide) (by decide) (by decide)
    55 317 innerCheckpointLowerMidMid (by decide) (by decide) (hs7.2.2.2 (by decide))
    (heq8.symm ▸ hok8)
  dsimp only at hs8; rw [heq8] at hs8
  have hs9 := runInnerStageStepsFast_sound 4096 14 (by decide) (by decide) (by decide) (by decide)
    55 372 innerCheckpointLowerMidTop (by decide) (by decide) (hs8.2.2.2 (by decide))
    (heq9.symm ▸ hok9)
  dsimp only at hs9; rw [heq9] at hs9
  have hs10 := runInnerStageStepsFast_sound 4096 14 (by decide) (by decide) (by decide) (by decide)
    54 427 innerCheckpointMidCore (by decide) (by decide) (hs9.2.2.2 (by decide))
    (heq10.symm ▸ hok10)
  dsimp only at hs10; rw [heq10] at hs10
  have hinit11 : ∀ y : ℝ,
      ‖evalLaurentInnerC 5344
          (unbiasTwosInner 5344
            (liftInnerStageMod innerCheckpointMidTop.curMod 4096
              (mkInnerFastStageVal 5344 14 innerSeedE1Twos321).base)) y -
        Complex.exp (((((481 : ℕ) : ℝ) / 4 * innerPeriodicWave y : ℝ) : ℂ) * Complex.I)‖ ≤
      (innerCheckpointMidTop.errCur : ℝ) / (2 : ℝ) ^ 64 := by
    intro y
    rw [(mkInnerFastStage_tiles_sound 5344 14 innerSeedE1Twos321).1,
      liftInnerStageMod_sound _ 4096 5344 14 (by decide) (by decide) y]
    exact hs10.2.2.2 (by decide) y
  have hs11 := runInnerStageStepsFast_sound 5344 14 (by decide) (by decide) (by decide) (by decide)
    38 481 { innerCheckpointMidTop with
             curMod := liftInnerStageMod innerCheckpointMidTop.curMod 4096
               (mkInnerFastStageVal 5344 14 innerSeedE1Twos321).base }
    (by decide) (by decide) hinit11 (heq11.symm ▸ hok11)
  dsimp only at hs11; rw [heq11] at hs11
  have hs12 := runInnerStageStepsFast_sound 5344 14 (by decide) (by decide) (by decide) (by decide)
    38 519 innerCheckpointUpperMidCore (by decide) (by decide) (hs11.2.2.2 (by decide))
    (heq12.symm ▸ hok12)
  dsimp only at hs12; rw [heq12] at hs12
  have hs13 := runInnerStageStepsFast_sound 5344 14 (by decide) (by decide) (by decide) (by decide)
    38 557 innerCheckpointUpperMidTop (by decide) (by decide) (hs12.2.2.2 (by decide))
    (heq13.symm ▸ hok13)
  dsimp only at hs13; rw [heq13] at hs13
  have hs14 := runInnerStageStepsFast_sound 5344 14 (by decide) (by decide) (by decide) (by decide)
    38 595 innerCheckpointHighMid (by decide) (by decide) (hs13.2.2.2 (by decide)) hfin.1
  dsimp only at hs14
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨hn1, hn632⟩ := Finset.mem_Icc.mp hn
    by_cases h48 : n < 49
    · simpa [show 1 + (n - 1) = n by omega_safe] using hs1.2.2.1 (n - 1) (by omega_safe)
    · by_cases h96 : n < 97
      · simpa [show 49 + (n - 49) = n by omega_safe] using hs2.2.2.1 (n - 49) (by omega_safe)
      · by_cases h139 : n < 140
        · simpa [show 97 + (n - 97) = n by omega_safe] using hs3.2.2.1 (n - 97) (by omega_safe)
        · by_cases h182 : n < 183
          · simpa [show 140 + (n - 140) = n by omega_safe] using hs4.2.2.1 (n - 140) (by omega_safe)
          · by_cases h224 : n < 225
            · simpa [show 183 + (n - 183) = n by omega_safe] using hs5.2.2.1 (n - 183) (by omega_safe)
            · by_cases h270 : n < 271
              · simpa [show 225 + (n - 225) = n by omega_safe] using hs6.2.2.1 (n - 225) (by omega_safe)
              · by_cases h316 : n < 317
                · simpa [show 271 + (n - 271) = n by omega_safe] using hs7.2.2.1 (n - 271) (by omega_safe)
                · by_cases h371 : n < 372
                  · simpa [show 317 + (n - 317) = n by omega_safe] using hs8.2.2.1 (n - 317) (by omega_safe)
                  · by_cases h426 : n < 427
                    · simpa [show 372 + (n - 372) = n by omega_safe] using hs9.2.2.1 (n - 372) (by omega_safe)
                    · by_cases h480 : n < 481
                      · simpa [show 427 + (n - 427) = n by omega_safe] using hs10.2.2.1 (n - 427) (by omega_safe)
                      · by_cases h518 : n < 519
                        · simpa [show 481 + (n - 481) = n by omega_safe] using hs11.2.2.1 (n - 481) (by omega_safe)
                        · by_cases h556 : n < 557
                          · simpa [show 519 + (n - 519) = n by omega_safe] using hs12.2.2.1 (n - 519) (by omega_safe)
                          · by_cases h594 : n < 595
                            · simpa [show 557 + (n - 557) = n by omega_safe] using hs13.2.2.1 (n - 557) (by omega_safe)
                            · simpa [show 595 + (n - 595) = n by omega_safe] using hs14.2.2.1 (n - 595) (by omega_safe)
  · -- Telescope `propAcc96` across the 14 slices into `Finset.Icc 1 632`:
    let term : ℕ → ℕ := fun n =>
      4 * (innerEtaHi64.getD (n - 1) 0) * (outerGershColNormHi32.getD n 0)
    have hshift_range : ∀ (a k : ℕ),
        (∑ j ∈ Finset.range k, term (a + 1 + j)) =
          (∑ i ∈ Finset.range (a + k), term (1 + i)) -
            (∑ i ∈ Finset.range a, term (1 + i)) := by
      intro a k
      rw [Finset.sum_range_add, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ => by congr 1; omega_safe
    have hprop_tot : sEnd.propAcc96 = ∑ i ∈ Finset.range 632, term (1 + i) := by
      have p1 : innerCheckpointFundamentalMid.propAcc96 = ∑ i ∈ Finset.range 48, term (1 + i) := by
        simpa [term, zero_add] using hs1.2.1
      have p2 : innerCheckpointFundamentalTop.propAcc96 = ∑ i ∈ Finset.range 96, term (1 + i) := by
        have := hs2.2.1; change _ = _ + ∑ j ∈ Finset.range 48, term (48 + 1 + j) at this
        rw [p1, Finset.sum_range_add (n := 48) (m := 48)]; simpa [Nat.add_assoc, Nat.add_comm 1 48] using this
      have hcat : ∀ {acc a k : ℕ},
          acc = ∑ i ∈ Finset.range a, term (1 + i) →
          acc + (∑ j ∈ Finset.range k, term (a + 1 + j)) =
            ∑ i ∈ Finset.range (a + k), term (1 + i) := by
        intro acc a k hacc
        rw [hacc, Finset.sum_range_add]
        congr 1; refine Finset.sum_congr rfl fun j _ => by congr 1; omega_safe
      have p3 := (hs3.2.1).trans (hcat (a := 96) (k := 43) p2)
      have p4 := (hs4.2.1).trans (hcat (a := 139) (k := 43) p3)
      have p5 := (hs5.2.1).trans (hcat (a := 182) (k := 42) p4)
      have p6 := (hs6.2.1).trans (hcat (a := 224) (k := 46) p5)
      have p7 := (hs7.2.1).trans (hcat (a := 270) (k := 46) p6)
      have p8 := (hs8.2.1).trans (hcat (a := 316) (k := 55) p7)
      have p9 := (hs9.2.1).trans (hcat (a := 371) (k := 55) p8)
      have p10 := (hs10.2.1).trans (hcat (a := 426) (k := 54) p9)
      have p11 := (hs11.2.1).trans (hcat (a := 480) (k := 38) p10)
      have p12 := (hs12.2.1).trans (hcat (a := 518) (k := 38) p11)
      have p13 := (hs13.2.1).trans (hcat (a := 556) (k := 38) p12)
      exact (hs14.2.1).trans (hcat (a := 594) (k := 38) p13)
    have hicc_eq :
        (∑ n ∈ Finset.Icc 1 632, term n) = ∑ i ∈ Finset.range 632, term (1 + i) := by
      refine Finset.sum_bij (fun n _ => n - 1)
        (fun n hn => by have := Finset.mem_Icc.mp hn; exact Finset.mem_range.mpr (by omega_safe))
        (fun a ha b hb h => by have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega_safe)
        (fun i hi => ⟨1 + i, Finset.mem_Icc.mpr ⟨by omega_safe, by have := Finset.mem_range.mp hi; omega_safe⟩, by omega_safe⟩)
        (fun n hn => by have := Finset.mem_Icc.mp hn; congr 1; omega_safe)
    rw [← hprop_tot, ← hicc_eq] at hfin
    simpa [term, Nat.shiftLeft_eq] using hfin.2

private lemma sum_sq_midHermiteApprox_sub_tableHermiteApprox_le :
    (∑ jb ∈ headFullBox, (midHermiteApprox jb - tableHermiteApprox jb) ^ 2) ≤
      (11 / 100000000 : ℝ) ^ 2 := by
  obtain ⟨hl2_all, hprop_bd⟩ := allInnerStages_certified
  let X : ℕ → (ℕ × (Fin 4 → ℕ)) → ℝ := fun n jb =>
    if jb.1 % 2 = 0 then
      outerEvenMatrix (jb.1 / 2) n *
        ((∏ r : Fin 4, innerExactComplex n (jb.2 r)).im -
          (∏ r : Fin 4, innerQuantComplex n (jb.2 r)).im)
    else
      outerOddMatrix (jb.1 / 2) n *
        ((∏ r : Fin 4, innerExactComplex n (jb.2 r)).re -
          (∏ r : Fin 4, innerQuantComplex n (jb.2 r)).re)
  have hdiff_eq : ∀ jb ∈ headFullBox,
      midHermiteApprox jb - tableHermiteApprox jb = ∑ n ∈ Finset.Icc 1 632, X n jb := by
    intro jb hjb
    have hbeta : ∀ r : Fin 4, jb.2 r < 2944 := by
      have hp := (Finset.mem_product.mp hjb).2
      unfold auxDegreeBox at hp
      exact Finset.mem_range.mp (Fintype.mem_piFinset.mp hp r)
    have hprod0 : (∏ r : Fin 4, innerQuantComplex 0 (jb.2 r)) =
        (∏ r : Fin 4, innerExactComplex 0 (jb.2 r)) :=
      Finset.prod_congr rfl fun r _ => innerQuantComplex_zero_eq (hbeta r)
    rw [midHermiteApprox_eq_sum, tableHermiteApprox]
    have hrange_split : Finset.range 633 = insert 0 (Finset.Icc 1 632) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega_safe
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 632 := by simp
    split_ifs with hj
    · rw [← Finset.sum_sub_distrib, hrange_split, Finset.sum_insert h0_not]
      have hz0 : outerEvenMatrix (jb.1 / 2) 0 * (∏ r : Fin 4, innerExactComplex 0 (jb.2 r)).im -
          outerEvenMatrix (jb.1 / 2) 0 * (∏ r : Fin 4, innerQuantComplex 0 (jb.2 r)).im = 0 := by
        rw [hprod0, sub_self]
      rw [hz0, zero_add]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [X]; simp [hj, mul_sub]
    · rw [← Finset.sum_sub_distrib, hrange_split, Finset.sum_insert h0_not]
      have hz0 : outerOddMatrix (jb.1 / 2) 0 * (∏ r : Fin 4, innerExactComplex 0 (jb.2 r)).re -
          outerOddMatrix (jb.1 / 2) 0 * (∏ r : Fin 4, innerQuantComplex 0 (jb.2 r)).re = 0 := by
        rw [hprod0, sub_self]
      rw [hz0, zero_add]
      refine Finset.sum_congr rfl fun n _ => by dsimp only [X]; simp [hj, mul_sub]
  have hsum_rew :
      (∑ jb ∈ headFullBox, (midHermiteApprox jb - tableHermiteApprox jb) ^ 2) =
        ∑ jb ∈ headFullBox, (∑ n ∈ Finset.Icc 1 632, X n jb) ^ 2 :=
    Finset.sum_congr rfl fun jb hjb => by rw [hdiff_eq jb hjb]
  rw [hsum_rew]
  let b : ℕ → ℝ := fun n =>
    ((4 * (innerEtaHi64.getD (n - 1) 0) * (outerGershColNormHi32.getD n 0) : ℕ) : ℝ) / (2 : ℝ) ^ 96
  have hX_n : ∀ n ∈ Finset.Icc 1 632,
      (∑ jb ∈ headFullBox, (X n jb) ^ 2) ≤ (b n) ^ 2 := by
    intro n hn
    have hn_lt : n < 633 := by have := Finset.mem_Icc.mp hn; omega_safe
    unfold headFullBox
    rw [Finset.sum_product]
    -- Split `j ∈ Finset.range 2944` into `2 * a` and `2 * a + 1` (`a < 1472`):
    have hj_split : ∀ f : ℕ → ℝ,
        (∑ j ∈ Finset.range 2944, f j) =
          (∑ a ∈ Finset.range 1472, (f (2 * a) + f (2 * a + 1))) := by
      intro f
      have hind : ∀ m : ℕ,
          (∑ j ∈ Finset.range (2 * m), f j) =
            ∑ a ∈ Finset.range m, (f (2 * a) + f (2 * a + 1)) := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
            rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Finset.sum_range_succ,
              Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring
      exact hind 1472
    rw [hj_split]
    have h4D := four_factor_complex_sq_bound (innerExactComplex n) (innerQuantComplex n)
      (by positivity : (0 : ℝ) ≤ (innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)
      (sum_sq_norm_innerExactComplex_le_one n)
      (sum_sq_norm_innerQuantComplex_le_one hn_lt)
      (hl2_all n hn)
    have ha_le : ∀ a ∈ Finset.range 1472,
        (∑ β ∈ auxDegreeBox, (X n (2 * a, β)) ^ 2 +
          ∑ β ∈ auxDegreeBox, (X n (2 * a + 1, β)) ^ 2) ≤
        ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2) *
          (4 * ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)) ^ 2 := by
      intro a _
      have hev_a :
          (∑ β ∈ auxDegreeBox, (X n (2 * a, β)) ^ 2) ≤
            (outerEvenMatrix a n) ^ 2 *
              (∑ β ∈ auxDegreeBox,
                ‖(∏ r : Fin 4, innerExactComplex n (β r)) -
                  (∏ r : Fin 4, innerQuantComplex n (β r))‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun β _ => ?_
        dsimp only [X]
        have hev : (2 * a) % 2 = 0 := by omega_safe
        have hd : (2 * a) / 2 = a := by omega_safe
        simp only [hev, hd, ↓reduceIte, mul_pow, ← Complex.sub_im]
        gcongr
        have := Complex.abs_im_le_norm
          ((∏ r : Fin 4, innerExactComplex n (β r)) - (∏ r : Fin 4, innerQuantComplex n (β r)))
        exact (sq_abs _ ▸ pow_le_pow_left₀ (abs_nonneg _) this 2)
      have hod_a :
          (∑ β ∈ auxDegreeBox, (X n (2 * a + 1, β)) ^ 2) ≤
            (outerOddMatrix a n) ^ 2 *
              (∑ β ∈ auxDegreeBox,
                ‖(∏ r : Fin 4, innerExactComplex n (β r)) -
                  (∏ r : Fin 4, innerQuantComplex n (β r))‖ ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun β _ => ?_
        dsimp only [X]
        have hod : (2 * a + 1) % 2 ≠ 0 := by omega_safe
        have hd : (2 * a + 1) / 2 = a := by omega_safe
        simp only [hod, hd, ↓reduceIte, mul_pow, ← Complex.sub_re]
        gcongr
        have := Complex.abs_re_le_norm
          ((∏ r : Fin 4, innerExactComplex n (β r)) - (∏ r : Fin 4, innerQuantComplex n (β r)))
        exact (sq_abs _ ▸ pow_le_pow_left₀ (abs_nonneg _) this 2)
      calc (∑ β ∈ auxDegreeBox, (X n (2 * a, β)) ^ 2 +
              ∑ β ∈ auxDegreeBox, (X n (2 * a + 1, β)) ^ 2)
          ≤ ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2) *
              (∑ β ∈ auxDegreeBox,
                ‖(∏ r : Fin 4, innerExactComplex n (β r)) -
                  (∏ r : Fin 4, innerQuantComplex n (β r))‖ ^ 2) := by
            linarith
        _ ≤ ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2) *
              (4 * ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)) ^ 2 :=
            mul_le_mul_of_nonneg_left h4D (add_nonneg (sq_nonneg _) (sq_nonneg _))
    refine (Finset.sum_le_sum ha_le).trans ?_
    rw [← Finset.sum_mul]
    have hcol := outerMatrixColSq_le hn_lt
    calc (∑ a ∈ Finset.range 1472, ((outerEvenMatrix a n) ^ 2 + (outerOddMatrix a n) ^ 2)) *
          (4 * ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)) ^ 2
        ≤ ((outerGershColNormHi32.getD n 0 : ℝ) / (2 : ℝ) ^ 32) ^ 2 *
            (4 * ((innerEtaHi64.getD (n - 1) 0 : ℝ) / (2 : ℝ) ^ 64)) ^ 2 :=
          mul_le_mul_of_nonneg_right hcol (sq_nonneg _)
      _ = (b n) ^ 2 := by dsimp only [b]; push_cast; ring
  have hmink := finset_sum_sq_triangle (Finset.Icc 1 632) headFullBox X b
    (fun _ _ => by dsimp only [b]; positivity) hX_n
  refine hmink.trans ?_
  have hb_sum_le : (∑ n ∈ Finset.Icc 1 632, b n) ≤ 11 / 100000000 := by
    dsimp only [b]
    rw [← Finset.sum_div, ← Nat.cast_sum, div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast :
        (((∑ n ∈ Finset.Icc 1 632,
          4 * innerEtaHi64.getD (n - 1) 0 * outerGershColNormHi32.getD n 0) * 100000000 : ℕ) : ℝ) ≤
        ((11 * 2 ^ 96 : ℕ) : ℝ) := by
      exact_mod_cast hprop_bd
    simpa using hcast
  exact pow_le_pow_left₀
    (Finset.sum_nonneg fun _ _ => by dsimp only [b]; positivity) hb_sum_le 2

/-- **Certified 5D Odd-Parity Hermite–Fourier Table `ℓ²` Perturbation Bound**:
`(∑ jb ∈ headOddIndexSet, (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2)`
`  ≤ (39 / 100000000 : ℝ) ^ 2`. -/
theorem sum_sq_hermiteSignCoeff_sub_tableHermiteApprox_le :
    (∑ jb ∈ headOddIndexSet,
      (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2) ≤
      (39 / 100000000 : ℝ) ^ 2 := by
  have hfull := finset_l2_triangle headFullBox
    (hermiteSignCoeff doublyPeriodicShift) midHermiteApprox tableHermiteApprox
    (by norm_num : (0 : ℝ) ≤ 28 / 100000000)
    (by norm_num : (0 : ℝ) ≤ 11 / 100000000)
    sum_sq_hermiteSignCoeff_sub_midHermiteApprox_le
    sum_sq_midHermiteApprox_sub_tableHermiteApprox_le
  have hsub :
      (∑ jb ∈ headOddIndexSet,
        (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2) ≤
      (∑ jb ∈ headFullBox,
        (hermiteSignCoeff doublyPeriodicShift jb - tableHermiteApprox jb) ^ 2) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  exact hsub.trans (hfull.trans (le_of_eq (by norm_num)))

end

end TruthMines.RealGrothendieckConstant
