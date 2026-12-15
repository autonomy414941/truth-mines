import TruthMines.RealGrothendieckConstant.OuterHermiteFourierSeedSoundness

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

open scoped BigOperators Real

namespace TruthMines.RealGrothendieckConstant

noncomputable section

attribute [local irreducible] mkOuterRecContext

private def exprHasBigMulPowOrShift : Lean.Expr → Bool
  | .const ``repLimbMaskStrict _ => true
  | .const ``repLimbMask _ => true
  | .const ``applyRevSteps256 _ => true
  | .app (.app (.app (.app (.app (.app (.const ``HPow.hPow _) _) _) _) _) _) e =>
      match e.nat? with
      | some n => n >= 512
      | none => e.isAppOf ``HMul.hMul || exprHasBigMulPowOrShift e
  | .app (.app (.app (.app (.app (.app (.const ``HShiftLeft.hShiftLeft _) _) _) _) _) _) e =>
      match e.nat? with
      | some n => n >= 512
      | none => e.isAppOf ``HMul.hMul || exprHasBigMulPowOrShift e
  | .app (.app (.app (.app (.app (.app (.const ``HShiftRight.hShiftRight _) _) _) _) _) _) e =>
      match e.nat? with
      | some n => n >= 512
      | none => e.isAppOf ``HMul.hMul || exprHasBigMulPowOrShift e
  | .app f a => exprHasBigMulPowOrShift f || exprHasBigMulPowOrShift a
  | .lam _ t b _ => exprHasBigMulPowOrShift t || exprHasBigMulPowOrShift b
  | .forallE _ t b _ => exprHasBigMulPowOrShift t || exprHasBigMulPowOrShift b
  | .letE _ t v b _ =>
      exprHasBigMulPowOrShift t || exprHasBigMulPowOrShift v || exprHasBigMulPowOrShift b
  | .mdata _ b => exprHasBigMulPowOrShift b
  | .proj _ _ b => exprHasBigMulPowOrShift b
  | _ => false

open Lean Meta Elab Tactic in
elab "omega_step" : tactic => withMainContext do
  let mut goal ← getMainGoal
  let mdeclInit ← goal.getDecl
  for ldeclOpt in mdeclInit.lctx.decls.toList.reverse do
    if let some ldecl := ldeclOpt then
      if !ldecl.isImplementationDetail && ldecl.isLet then
        if let some v := ldecl.value? then
          if exprHasBigMulPowOrShift v then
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
        if exprHasBigMulPowOrShift ldecl.type then
          goal ← goal.tryClear ldecl.fvarId
  replaceMainGoal [goal]
  evalTactic (← `(tactic| omega))

open Lean Meta Elab Tactic in
elab "clear_lets" "[" ids:ident,* "]" : tactic => withMainContext do
  let ids := ids.getElems
  let mut goal ← getMainGoal
  for idStx in ids do
    let lctx := (← goal.getDecl).lctx
    if let some ldecl := lctx.findFromUserName? idStx.getId then
      if ldecl.isLet then
        goal ← goal.clearValue ldecl.fvarId
  replaceMainGoal [goal]

structure IsStdOuterRecContext (ctx : OuterRecContext) : Prop where
  modL : ctx.modL = 1 <<< (1441 * 256)
  maskL : ctx.maskL = (1 <<< (1441 * 256)) - 1
  biasL : ctx.biasL = repLimbMaskStrict 1441 256 (1 <<< 254)
  rHalfL : ctx.rHalfL = repLimbMaskStrict 1441 256 (1 <<< 111)
  kShiftL : ctx.kShiftL = repLimbMaskStrict 1441 256 ((1 <<< 144) - 1)
  bAfterL : ctx.bAfterL = repLimbMaskStrict 1441 256 (1 <<< 142)
  modP : ctx.modP = 1 <<< (1505 * 256)
  maskP : ctx.maskP = (1 <<< (1505 * 256)) - 1
  biasP : ctx.biasP = repLimbMaskStrict 1505 256 (1 <<< 254)
  dU65 : ctx.dU65 = packIntListPow2 256 (1 <<< 254) buildOuterDUSpec.1
  w1DU : ctx.w1DU = sumNatAbs buildOuterDUSpec.1
  uQErr : ctx.uQErr = buildOuterDUSpec.2
  dUP : ctx.dUP =
    (((packIntListPow2 256 (1 <<< 254) buildOuterDUSpec.1 + repLimbMaskStrict 65 256 (1 <<< 254)) &&&
        ((1 <<< (65 * 256)) - 1)) +
      (1 <<< (1505 * 256)) - repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (1505 * 256)) - 1)
  negDUP : ctx.negDUP = ((1 <<< (1505 * 256)) - ctx.dUP) &&& ((1 <<< (1505 * 256)) - 1)
  mod721 : ctx.mod721 = 1 <<< (721 * 256)
  mask721 : ctx.mask721 = (1 <<< (721 * 256)) - 1
  bias721 : ctx.bias721 = repLimbMaskStrict 721 256 (1 <<< 254)
  rep633_80_1 : ctx.rep633_80_1 = repLimbMaskStrict 633 80 1
  rep633_256_190 : ctx.rep633_256_190 = repLimbMaskStrict 633 256 (1 <<< 190)
  exp80To256 : ctx.exp80To256 = mkExpandStrideSteps 10 80 256
  mask32 : ctx.mask32 = (1 <<< (32 * 256)) - 1
  spec721 : ctx.spec721 = mkSwarSumSpecStrict 721 256 254 10
  spec32 : ctx.spec32 = mkSwarSumSpecStrict 32 256 254 5
  veRows80 : ctx.veRows80 = buildPackedVRowsBiased80 vePackedRows36
  voRows80 : ctx.voRows80 = buildPackedVRowsBiased80 voPackedRows36

lemma outerDUSpec_eval_ctx {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx) (s : ℝ) :
    ‖evalLaurentOuterC 32
        ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1)) s -
      Complex.I * (outerPeriodicShift s : ℂ)‖ ≤ (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 := by
  have h := (outerDUSpec_eval s).1
  rw [mkOuterRecContext_dU65, mkOuterRecContext_uQErr] at h
  rwa [hctx.dU65, hctx.uQErr]

lemma dotRowToScaledOuterCPS_lt_ctx {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx)
    (uRow36 : ℕ) (vRows80 : List ℕ) :
    (dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 uRow36 vRows80 (fun g r => (g, r))).2 < 2 ^ (721 * 256) := by
  have h := dotRow80ToScaled721CPS_lt_of_mask ctx.mod721 ctx.mask721 ctx.rep633_80_1
    ctx.rep633_256_190 ctx.exp80To256 uRow36 vRows80 hctx.mask721
  rw [dotRowOuterCPS_eta] at h
  exact h

lemma swarSumAbsCPS_ctx721_sound {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx)
    (u : ℕ) (hg : swarSumAbsCPS ctx.spec721 u (fun g _ => g) = true) :
    u < 2 ^ (721 * 256) ∧
      swarSumAbsCPS ctx.spec721 u (fun _ s => s) =
        ∑ i ∈ Finset.range 721, (biasedLimbOuter u i).natAbs := by
  rw [hctx.spec721] at hg ⊢
  obtain ⟨hu, hs⟩ := swarSumAbsCPS_strict_sound 721 256 254 10 u
    (by decide) (by decide) (by decide) (by decide) (by decide) hg
  refine ⟨hu, hs.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  unfold biasedLimbOuter; congr 1

lemma swarSumAbsCPS_ctx32_sound {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx)
    (u : ℕ) (hg : swarSumAbsCPS ctx.spec32 u (fun g _ => g) = true) :
    u < 2 ^ (32 * 256) ∧
      swarSumAbsCPS ctx.spec32 u (fun _ s => s) =
        ∑ i ∈ Finset.range 32, (biasedLimbOuter u i).natAbs := by
  rw [hctx.spec32] at hg ⊢
  obtain ⟨hu, hs⟩ := swarSumAbsCPS_strict_sound 32 256 254 5 u
    (by decide) (by decide) (by decide) (by decide) (by decide) hg
  refine ⟨hu, hs.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  unfold biasedLimbOuter; congr 1

lemma twosOuter_modEq_sum (xTwos : ℕ) :
    ((xTwos : ℤ)) ≡
      ∑ i ∈ Finset.range 1441,
        biasedLimbOuter (unbiasTwosOuter 720 xTwos) i * ((2 ^ 256 : ℕ) : ℤ) ^ i
      [ZMOD ((2 ^ (1441 * 256) : ℕ) : ℤ)] := by
  have hdvd := unbiasTwosOuter_sub_bias_dvd 720 1441 xTwos (by decide) (by decide)
  dsimp only at hdvd
  rw [show 2 * 720 + 1 = 1441 from rfl] at hdvd
  have hp0_mod := (Int.modEq_iff_dvd.mpr hdvd).symm
  set bias := repLimbMaskStrict 1441 256 (1 <<< 254)
  have hbias_lt : bias < 2 ^ (1441 * 256) := by
    dsimp only [bias]
    rw [repLimbMaskStrict_eq, show (1 <<< 254 : ℕ) = 2 ^ 254 by decide,
      repLimbMask_eq_sum 1441 256 (2 ^ 254) (by decide) (by decide)]
    exact sum_lt_pow_mul 256 1441 _ (fun _ _ => by decide)
  have hp0_eq : ((unbiasTwosOuter 720 xTwos + (1 <<< (1441 * 256)) - bias) &&&
      ((1 <<< (1441 * 256)) - 1)) =
      ((xTwos + bias) % 2 ^ (1441 * 256) + 2 ^ (1441 * 256) - bias) % 2 ^ (1441 * 256) := by
    dsimp only [unbiasTwosOuter, bias]
    rw [show 2 * 720 + 1 = 1441 from rfl]
    simp (config := { zeta := false }) only [Nat.shiftLeft_eq, one_mul]
    rw [nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
  have hx_p0 : (((unbiasTwosOuter 720 xTwos + (1 <<< (1441 * 256)) - bias) &&&
      ((1 <<< (1441 * 256)) - 1) : ℕ) : ℤ) ≡ (xTwos : ℤ) [ZMOD ((2 ^ (1441 * 256) : ℕ) : ℤ)] := by
    rw [hp0_eq]
    generalize 2 ^ (1441 * 256) = M at hbias_lt ⊢
    rw [Int.natCast_emod]
    refine (Int.mod_modEq _ _).trans ?_
    have hle : bias ≤ (xTwos + bias) % M + M :=
      (le_of_lt hbias_lt).trans (Nat.le_add_left _ _)
    rw [Nat.cast_sub hle, Nat.cast_add, Int.natCast_emod]
    refine ((Int.ModEq.add_right _ (Int.mod_modEq _ _)).sub_right (bias : ℤ)).trans ?_
    rw [Nat.cast_add]
    exact ((Int.ModEq.add_left ((xTwos : ℤ) + (bias : ℤ))
      (Int.modEq_zero_iff_dvd.mpr dvd_rfl)).sub_right (bias : ℤ)).trans (int_modEq_of_eq (by ring))
  exact hx_p0.symm.trans hp0_mod

lemma abs_mul_natCast_le {a A : ℤ} {b B : ℕ} (ha : |a| ≤ A) (hb : b ≤ B) (hA : 0 ≤ A) :
    |a * (b : ℤ)| ≤ A * (B : ℤ) := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg b)]
  exact mul_le_mul ha (by exact_mod_cast hb) (Int.natCast_nonneg b) hA

lemma le_div_ceil_shift112 (X : ℕ) :
    X ≤ ((X + (1 <<< 112) - 1) / 2 ^ 112) * 2 ^ 112 := by
  have hsf : (1 <<< 112) = 2 ^ 112 := by simp [Nat.shiftLeft_eq]
  rw [hsf]
  exact le_div_ceil_mul X (2 ^ 112) (by positivity)

lemma le_div_ceil_shift20 (X : ℕ) :
    X ≤ ((X + (1 <<< 20) - 1) / 2 ^ 20) * 2 ^ 20 := by
  have hsf : (1 <<< 20) = 2 ^ 20 := by simp [Nat.shiftLeft_eq]
  rw [hsf]
  exact le_div_ceil_mul X (2 ^ 20) (by positivity)

macro "simp_std_ctx" h:ident : tactic =>
  `(tactic| simp only [
    ($h).modL, ($h).maskL, ($h).biasL, ($h).rHalfL, ($h).kShiftL, ($h).bAfterL,
    ($h).modP, ($h).maskP, ($h).biasP, ($h).negDUP, ($h).dUP,
    ($h).dU65, ($h).w1DU, ($h).uQErr,
    ($h).mod721, ($h).mask721, ($h).bias721,
    ($h).rep633_80_1, ($h).rep633_256_190, ($h).exp80To256,
    ($h).mask32, ($h).spec721, ($h).spec32])

/-! ## 6. Full `2,943`-Step Outer Hermite Recurrence Soundness & Main Theorem -/

/-- Parity-selected real projection (`.re` for even `j`, `.im` for odd `j`). -/
def projWave (j : ℕ) (z : ℂ) : ℝ :=
  if j % 2 = 0 then z.re else z.im

lemma projWave_add (j : ℕ) (a b : ℂ) : projWave j (a + b) = projWave j a + projWave j b := by
  unfold projWave; split_ifs <;> simp

lemma projWave_sub (j : ℕ) (a b : ℂ) : projWave j (a - b) = projWave j a - projWave j b := by
  unfold projWave; split_ifs <;> simp

lemma projWave_ofReal_mul (j : ℕ) (r : ℝ) (z : ℂ) :
    projWave j ((r : ℂ) * z) = r * projWave j z := by
  unfold projWave; split_ifs <;> simp

lemma abs_projWave_le (j : ℕ) (z : ℂ) : |projWave j z| ≤ ‖z‖ := by
  unfold projWave
  split_ifs
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

/-- Real wave value of `evalLaurentOuterC 720 (unbiasTwosOuter 720 currL) s` at Hermite index `k`. -/
def outerWaveVal (k currL : ℕ) (s : ℝ) : ℝ :=
  projWave k (evalLaurentOuterC 720 (unbiasTwosOuter 720 currL) s)

/-- Signed real error of `evalLaurentOuterC 720 (unbiasTwosOuter 720 currL) s` against
`exp(-u^2/2) * normHermite k u` (real part for even `k`, imaginary part for odd `k`). -/
def outerSignedErr (k currL : ℕ) (s : ℝ) : ℝ :=
  outerWaveVal k currL s -
    Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s)

/-- Exact invariant carried across `runOuterRecSteps` at Hermite index `k ≤ 2943`. -/
def outerRecInvariant (k : ℕ) (st : OuterRecState) : Prop :=
  st.guardOk = true ∧
  st.w1Prev < 2 ^ 121 ∧
  (36 ≤ k ∨ 2 ≤ st.dCurr) ∧
  (∑ i ∈ Finset.range 1441,
    (biasedLimbOuter (unbiasTwosOuter 720 st.prevL) i).natAbs) ≤ st.w1Prev ∧
  (∀ s : ℝ,
    |outerSignedErr k st.currL s| ≤ (st.dCurr : ℝ) / (2 : ℝ) ^ 112 ∧
    (k = 0 ∨
      |outerSignedErr (k - 1) st.prevL s| ≤ (st.dPrev : ℝ) / (2 : ℝ) ^ 112 ∧
      |outerWaveVal (k - 1) st.prevL s| ≤ (st.w1Prev : ℝ) / (2 : ℝ) ^ 112) ∧
    (k < 36 ∨
      turanHermiteEnergy k (outerPeriodicShift s)
        (outerSignedErr k st.currL s) (outerSignedErr (k - 1) st.prevL s) ≤
          ((st.bTuran : ℝ) / (2 : ℝ) ^ 112) ^ 2))

lemma outerScaleBrackets_bounds {j : ℕ} (hj : j < 2944) :
    let (scLo, scHi) := (outerScaleBrackets64.drop j).headD (0, 0)
    scLo < scHi ∧
    (scLo : ℝ) / (2 : ℝ) ^ 64 ≤ (if j = 0 then √(2 / π) else √(2 / (π * (j : ℝ)))) ∧
    (if j = 0 then √(2 / π) else √(2 / (π * (j : ℝ)))) ≤ (scHi : ℝ) / (2 : ℝ) ^ 64 := by
  have hsc := outerScaleAndWitnesses_ok
  simp only [checkOuterScaleAndWitnesses, Bool.and_eq_true, beq_iff_eq] at hsc
  have hlen : outerScaleBrackets64.length = 2944 := hsc.1.1.1.1.1
  have hver : verifyOuterScaleBrackets 0 outerScaleBrackets64 = true := hsc.1.2
  have hmem : ∀ (idx : ℕ) (xs : List (Nat × Nat)),
      verifyOuterScaleBrackets idx xs = true → ∀ i < xs.length,
        let (lo, hi) := (xs.drop i).headD (0, 0)
        lo < hi ∧
        (lo : ℝ) / (2 : ℝ) ^ 64 ≤ (if idx + i = 0 then √(2 / π) else √(2 / (π * ((idx + i : ℕ) : ℝ)))) ∧
        (if idx + i = 0 then √(2 / π) else √(2 / (π * ((idx + i : ℕ) : ℝ)))) ≤ (hi : ℝ) / (2 : ℝ) ^ 64 := by
    intro idx xs hver_xs i hi_lt
    induction xs generalizing idx i with
    | nil => simp at hi_lt
    | cons hd tl ih =>
        obtain ⟨lo, hi⟩ := hd
        unfold verifyOuterScaleBrackets at hver_xs
        simp only [Bool.and_eq_true] at hver_xs
        rcases hver_xs with ⟨hver_hd, hver_tl⟩
        cases i with
        | zero =>
            simp only [List.drop_zero, List.headD_cons, Nat.add_zero]
            have hpi_lo : (314159265358979323846 : ℝ) / 100000000000000000000 ≤ π := by
              linarith [Real.pi_gt_d20]
            have hpi_hi : π ≤ (314159265358979323847 : ℝ) / 100000000000000000000 := by
              linarith [Real.pi_lt_d20]
            split_ifs with h0
            · subst h0
              simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hver_hd
              refine ⟨hver_hd.1.1, ?_, ?_⟩
              · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (lo : ℝ) / (2 : ℝ) ^ 64)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_pow, div_le_div_iff₀ (by positivity) Real.pi_pos]
                have h1 : ((lo : ℝ) ^ 2) * π ≤
                    ((lo : ℝ) ^ 2) * ((314159265358979323847 : ℝ) / 100000000000000000000) := by gcongr
                have h2 : ((lo * lo * 314159265358979323847 : ℕ) : ℝ) ≤
                    ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) := by exact_mod_cast hver_hd.1.2
                push_cast at h2; norm_num at h2 ⊢; nlinarith
              · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (hi : ℝ) / (2 : ℝ) ^ 64)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_pow, div_le_div_iff₀ Real.pi_pos (by positivity)]
                have h1 : ((hi : ℝ) ^ 2) * ((314159265358979323846 : ℝ) / 100000000000000000000) ≤
                    ((hi : ℝ) ^ 2) * π := by gcongr
                have h2 : ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) ≤
                    ((hi * hi * 314159265358979323846 : ℕ) : ℝ) := by exact_mod_cast hver_hd.2
                push_cast at h2; norm_num at h2 ⊢; nlinarith
            · have h0b : (idx == 0) = false := beq_false_of_ne h0
              simp only [h0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hver_hd
              have hidx_pos : (0 : ℝ) < (idx : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
              refine ⟨hver_hd.1.1, ?_, ?_⟩
              · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (lo : ℝ) / (2 : ℝ) ^ 64)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_pow, div_le_div_iff₀ (by positivity) (mul_pos Real.pi_pos hidx_pos)]
                have h1 : ((lo : ℝ) ^ 2 * (idx : ℝ)) * π ≤
                    ((lo : ℝ) ^ 2 * (idx : ℝ)) * ((314159265358979323847 : ℝ) / 100000000000000000000) := by gcongr
                have h2 : ((lo * lo * idx * 314159265358979323847 : ℕ) : ℝ) ≤
                    ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) := by exact_mod_cast hver_hd.1.2
                push_cast at h2; norm_num at h2 ⊢; nlinarith
              · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (hi : ℝ) / (2 : ℝ) ^ 64)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_pow, div_le_div_iff₀ (mul_pos Real.pi_pos hidx_pos) (by positivity)]
                have h1 : ((hi : ℝ) ^ 2 * (idx : ℝ)) * ((314159265358979323846 : ℝ) / 100000000000000000000) ≤
                    ((hi : ℝ) ^ 2 * (idx : ℝ)) * π := by gcongr
                have h2 : ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) ≤
                    ((hi * hi * idx * 314159265358979323846 : ℕ) : ℝ) := by exact_mod_cast hver_hd.2
                push_cast at h2; norm_num at h2 ⊢; nlinarith
        | succ i' =>
            simp only [List.length_cons] at hi_lt
            have h := ih (idx + 1) hver_tl i' (by omega_step)
            simpa [List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1 i'] using h
  simpa using hmem 0 outerScaleBrackets64 hver j (by omega_step)

lemma outerRecStepWitnesses_bounds {k : ℕ} (hk : k < 2942) :
    let (invKp1, cPrev, sqrtKp1Hi, aux1, aux2) := (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0)
    (invKp1 : ℝ) / (2 : ℝ) ^ 112 ≤ 1 / √((k + 1 : ℕ) : ℝ) ∧
    1 / √((k + 1 : ℕ) : ℝ) ≤ ((invKp1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112 ∧
    (cPrev : ℝ) / (2 : ℝ) ^ 112 ≤ √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ∧
    √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ ((cPrev + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112 ∧
    √((k + 1 : ℕ) : ℝ) ≤ (sqrtKp1Hi : ℝ) / (2 : ℝ) ^ 20 ∧
    (if k + 1 ≤ 36 then
      √(k : ℝ) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20 ∧ 1 / √((k + 1 : ℕ) : ℝ) ≤ (aux2 : ℝ) / (2 : ℝ) ^ 20
     else √(2 / ((k + 1 : ℕ) : ℝ)) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20) := by
  have hsc := outerScaleAndWitnesses_ok
  simp only [checkOuterScaleAndWitnesses, Bool.and_eq_true, beq_iff_eq] at hsc
  have hlen : outerRecStepWitnesses.length = 2942 := hsc.1.1.1.1.2
  have hver : verifyOuterRecWitnesses 0 outerRecStepWitnesses = true := hsc.2
  have hmem : ∀ (idx : ℕ) (xs : List (Nat × Nat × Nat × Nat × Nat)),
      verifyOuterRecWitnesses idx xs = true → ∀ i < xs.length,
        let (invKp1, cPrev, sqrtKp1Hi, aux1, aux2) := (xs.drop i).headD (0, 0, 0, 0, 0)
        (invKp1 : ℝ) / (2 : ℝ) ^ 112 ≤ 1 / √((idx + i + 1 : ℕ) : ℝ) ∧
        1 / √((idx + i + 1 : ℕ) : ℝ) ≤ ((invKp1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112 ∧
        (cPrev : ℝ) / (2 : ℝ) ^ 112 ≤ √(((idx + i : ℕ) : ℝ) / ((idx + i + 1 : ℕ) : ℝ)) ∧
        √(((idx + i : ℕ) : ℝ) / ((idx + i + 1 : ℕ) : ℝ)) ≤ ((cPrev + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112 ∧
        √((idx + i + 1 : ℕ) : ℝ) ≤ (sqrtKp1Hi : ℝ) / (2 : ℝ) ^ 20 ∧
        (if idx + i + 1 ≤ 36 then
          √((idx + i : ℕ) : ℝ) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20 ∧
          1 / √((idx + i + 1 : ℕ) : ℝ) ≤ (aux2 : ℝ) / (2 : ℝ) ^ 20
         else √(2 / ((idx + i + 1 : ℕ) : ℝ)) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20) := by
    intro idx xs hver_xs i hi_lt
    induction xs generalizing idx i with
    | nil => simp at hi_lt
    | cons hd tl ih =>
        obtain ⟨invKp1, cPrev, sqrtKp1Hi, aux1, aux2⟩ := hd
        simp only [verifyOuterRecWitnesses, Bool.and_eq_true, decide_eq_true_eq] at hver_xs
        cases i with
        | zero =>
            simp only [List.drop_zero, List.headD_cons, Nat.add_zero]
            have h1 := hver_xs.1.1.1.1
            have h2 := hver_xs.1.1.1.2
            have h3 := hver_xs.1.1.2
            have h4 := hver_xs.1.2
            clear hver ih hver_xs hi_lt
            have hkp1_pos : (0 : ℝ) < ((idx + 1 : ℕ) : ℝ) := by positivity
            have hsh224 : ((1 <<< 224 : ℕ) : ℝ) = ((2 : ℝ) ^ 112) ^ 2 := by norm_num
            have hsh40 : ((1 <<< 40 : ℕ) : ℝ) = ((2 : ℝ) ^ 20) ^ 2 := by norm_num
            have hsh2_40 : ((2 <<< 40 : ℕ) : ℝ) = 2 * ((2 : ℝ) ^ 20) ^ 2 := by norm_num
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (invKp1 : ℝ) / (2 : ℝ) ^ 112),
                  one_div, ← Real.sqrt_inv]
              refine Real.sqrt_le_sqrt ?_
              rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hkp1_pos]
              have hnat : ((invKp1 * invKp1 * (idx + 1) : ℕ) : ℝ) ≤ ((1 <<< 224 : ℕ) : ℝ) := by exact_mod_cast h1.1
              push_cast [hsh224, hsh40, hsh2_40] at hnat ⊢; ring_nf at hnat ⊢; linarith only [hnat]
            · rw [one_div, ← Real.sqrt_inv,
                  ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((invKp1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112)]
              refine Real.sqrt_le_sqrt ?_
              rw [div_pow, inv_eq_one_div, div_le_div_iff₀ hkp1_pos (by positivity)]
              have hnat : ((1 <<< 224 : ℕ) : ℝ) ≤ (((invKp1 + 1) * (invKp1 + 1) * (idx + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_of_lt h1.2
              push_cast [hsh224, hsh40, hsh2_40] at hnat ⊢; ring_nf at hnat ⊢; linarith only [hnat]
            · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (cPrev : ℝ) / (2 : ℝ) ^ 112)]
              refine Real.sqrt_le_sqrt ?_
              rw [div_pow, div_le_div_iff₀ (by positivity) hkp1_pos]
              have hnat : ((cPrev * cPrev * (idx + 1) : ℕ) : ℝ) ≤ ((1 <<< 224 * idx : ℕ) : ℝ) := by exact_mod_cast h2.1
              push_cast [hsh224, hsh40, hsh2_40] at hnat ⊢; ring_nf at hnat ⊢; linarith only [hnat]
            · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((cPrev + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112)]
              refine Real.sqrt_le_sqrt ?_
              rw [div_pow, div_le_div_iff₀ hkp1_pos (by positivity)]
              have hnat : ((1 <<< 224 * idx : ℕ) : ℝ) ≤ (((cPrev + 1) * (cPrev + 1) * (idx + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_of_lt h2.2
              push_cast [hsh224, hsh40, hsh2_40] at hnat ⊢; ring_nf at hnat ⊢; linarith only [hnat]
            · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (sqrtKp1Hi : ℝ) / (2 : ℝ) ^ 20)]
              refine Real.sqrt_le_sqrt ?_
              rw [div_pow, le_div_iff₀ (by positivity)]
              have hnat : (((idx + 1) * (1 <<< 40) : ℕ) : ℝ) ≤ ((sqrtKp1Hi * sqrtKp1Hi : ℕ) : ℝ) := by exact_mod_cast h3
              push_cast [hsh224, hsh40, hsh2_40] at hnat ⊢; ring_nf at hnat ⊢; linarith only [hnat]
            · split_ifs with h36
              · simp only [h36, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h4
                constructor
                · rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20)]
                  refine Real.sqrt_le_sqrt ?_
                  rw [div_pow, le_div_iff₀ (by positivity)]
                  have hnat : ((idx * (1 <<< 40) : ℕ) : ℝ) ≤ ((aux1 * aux1 : ℕ) : ℝ) := by exact_mod_cast h4.1
                  push_cast [hsh224, hsh40, hsh2_40] at hnat ⊢; ring_nf at hnat ⊢; linarith only [hnat]
                · rw [one_div, ← Real.sqrt_inv,
                      ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (aux2 : ℝ) / (2 : ℝ) ^ 20)]
                  refine Real.sqrt_le_sqrt ?_
                  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ hkp1_pos (by positivity)]
                  have hnat : ((1 <<< 40 : ℕ) : ℝ) ≤ ((aux2 * aux2 * (idx + 1) : ℕ) : ℝ) := by exact_mod_cast h4.2
                  push_cast [hsh224, hsh40, hsh2_40] at hnat ⊢; ring_nf at hnat ⊢; linarith only [hnat]
              · simp only [h36, ↓reduceIte, decide_eq_true_eq] at h4
                rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_pow, div_le_div_iff₀ hkp1_pos (by positivity)]
                have hnat : ((2 <<< 40 : ℕ) : ℝ) ≤ ((aux1 * aux1 * (idx + 1) : ℕ) : ℝ) := by exact_mod_cast h4
                push_cast [hsh224, hsh40, hsh2_40] at hnat ⊢; ring_nf at hnat ⊢; linarith only [hnat]
        | succ i' =>
            simp only [List.length_cons] at hi_lt
            have h := ih (idx + 1) hver_xs.2 i' (by omega_step)
            simpa [List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1 i'] using h
  simpa using hmem 0 outerRecStepWitnesses hver k (by omega_step)

lemma list_drop_headD_eq_getD {α : Type} (xs : List α) (idx : ℕ) (d : α) :
    (xs.drop idx).headD d = xs.getD idx d := by
  induction xs generalizing idx with
  | nil => simp
  | cons x xs ih =>
      cases idx with
      | zero => rfl
      | succ idx => simp [List.drop_succ_cons, List.getD_cons_succ, ih idx]


lemma swarRoundOuter_sound {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx)
    (u : ℕ) (hu_lt : u < 2 ^ (1441 * 256))
    (hlimb_bd : ∀ i < 1441, |biasedLimbOuter u i| < (2 ^ 254 : ℤ)) :
    let sh := ((u + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
    let outTwos := (sh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
    let uOut := unbiasTwosOuter 720 outTwos
    uOut < 2 ^ (1441 * 256) ∧
    (∀ i < 1441,
      |(biasedLimbOuter uOut i : ℝ) - (biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112| ≤ 1 / 2) ∧
    (∀ s : ℝ,
      ‖evalLaurentOuterC 720 uOut s - evalLaurentOuterC 720 u s / ((2 : ℂ) ^ 112)‖ ≤
        721 / (2 : ℝ) ^ 112) ∧
    (∀ W : ℕ, (∑ i ∈ Finset.range 1441, (biasedLimbOuter u i).natAbs) ≤ W →
      (∑ i ∈ Finset.range 1441, (biasedLimbOuter uOut i).natAbs) ≤
        ((W + (1 <<< 112) - 1) >>> 112) + 721) := by
  intro sh outTwos uOut
  have hu_limbs_lt : ∀ i < 1441, natLimb 256 u i < 2 ^ 255 := by
    intro i hi
    have h := hlimb_bd i hi
    dsimp only [biasedLimbOuter] at h
    rw [abs_lt] at h
    omega_step
  have hd_lt : ∀ i < 1441, natLimb 256 u i + 2 ^ 111 < 2 ^ 256 := by
    intro i hi; have := hu_limbs_lt i hi; omega_step
  have hrHalf_eq : ctx.rHalfL = ∑ i ∈ Finset.range 1441, 2 ^ 111 * (2 ^ 256) ^ i := by
    simp_std_ctx hctx
    rw [repLimbMaskStrict_eq, show (1 <<< 111 : ℕ) = 2 ^ 111 by decide]
    exact repLimbMask_eq_sum 1441 256 (2 ^ 111) (by decide) (by decide)
  have hu_add : u + ctx.rHalfL =
      ∑ i ∈ Finset.range 1441, (natLimb 256 u i + 2 ^ 111) * (2 ^ 256) ^ i := by
    conv_lhs => rw [nat_eq_sum_natLimb 256 1441 u hu_lt, hrHalf_eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hkShift_eq : ctx.kShiftL = repLimbMask 1441 256 (2 ^ (256 - 112) - 1) := by
    simp_std_ctx hctx
    rw [repLimbMaskStrict_eq, show ((1 <<< 144) - 1 : ℕ) = 2 ^ (256 - 112) - 1 by decide]
  have hsh_eq : sh =
      ∑ i ∈ Finset.range 1441, ((natLimb 256 u i + 2 ^ 111) / 2 ^ 112) * (2 ^ 256) ^ i := by
    dsimp only [sh]
    rw [hu_add, hkShift_eq]
    exact swarParallelShr_eq_sum 1441 256 112 (by decide) (by decide) _ hd_lt
  set q : ℕ → ℕ := fun i => (natLimb 256 u i + 2 ^ 111) / 2 ^ 112
  have hq_lt : ∀ i < 1441, q i < 2 ^ 144 := by
    intro i hi
    dsimp only [q]
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    exact lt_of_lt_of_le (hd_lt i hi) (by decide)
  set cOut : ℕ → ℕ := fun i => q i + (2 ^ 254 - 2 ^ 142)
  have hcOut_lt : ∀ i < 1441, cOut i < 2 ^ 256 := by
    intro i hi; have := hq_lt i hi; dsimp only [cOut]; omega_step
  have htarget_lt : ∑ i ∈ Finset.range 1441, cOut i * (2 ^ 256) ^ i < 2 ^ (1441 * 256) :=
    sum_lt_pow_mul 256 1441 cOut hcOut_lt
  have hbAfter_eq : ctx.bAfterL = ∑ i ∈ Finset.range 1441, 2 ^ 142 * (2 ^ 256) ^ i := by
    simp_std_ctx hctx
    rw [repLimbMaskStrict_eq, show (1 <<< 142 : ℕ) = 2 ^ 142 by decide]
    exact repLimbMask_eq_sum 1441 256 (2 ^ 142) (by decide) (by decide)
  have hbiasL_eq : ctx.biasL = ∑ i ∈ Finset.range 1441, 2 ^ 254 * (2 ^ 256) ^ i := by
    simp_std_ctx hctx
    rw [repLimbMaskStrict_eq, show (1 <<< 254 : ℕ) = 2 ^ 254 by decide]
    exact repLimbMask_eq_sum 1441 256 (2 ^ 254) (by decide) (by decide)
  have hbAfter_lt : ctx.bAfterL < 2 ^ (1441 * 256) := by
    rw [hbAfter_eq]; exact sum_lt_pow_mul 256 1441 _ (fun _ _ => by decide)
  have huOut_eq : uOut = ∑ i ∈ Finset.range 1441, cOut i * (2 ^ 256) ^ i := by
    have hmodL : ctx.modL = 2 ^ (1441 * 256) := by
      simp_std_ctx hctx; rw [Nat.shiftLeft_eq, one_mul]
    have hmaskL : ctx.maskL = 2 ^ (1441 * 256) - 1 := by
      simp_std_ctx hctx; rw [Nat.shiftLeft_eq, one_mul]
    have huOut_def : uOut = (outTwos + ctx.biasL) % 2 ^ (1441 * 256) := by
      dsimp (config := { proj := false }) only [uOut, unbiasTwosOuter]
      rw [← hctx.biasL, show 2 * 720 + 1 = 1441 from rfl]
      simp (config := { zeta := false }) only [Nat.shiftLeft_eq, one_mul]
      rw [nat_and_two_pow_sub_one]
    have hout_def : outTwos = (sh + 2 ^ (1441 * 256) - ctx.bAfterL) % 2 ^ (1441 * 256) := by
      dsimp only [outTwos]; rw [hmodL, hmaskL, nat_and_two_pow_sub_one]
    have hbias_split : ctx.biasL = ctx.bAfterL +
        ∑ i ∈ Finset.range 1441, (2 ^ 254 - 2 ^ 142) * (2 ^ 256) ^ i := by
      rw [hbiasL_eq, hbAfter_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : (2 ^ 254 : ℕ) = 2 ^ 142 + (2 ^ 254 - 2 ^ 142) := by decide
      nth_rw 1 [this]; ring
    have hsum_cOut : sh + ∑ i ∈ Finset.range 1441, (2 ^ 254 - 2 ^ 142) * (2 ^ 256) ^ i =
        ∑ i ∈ Finset.range 1441, cOut i * (2 ^ 256) ^ i := by
      rw [hsh_eq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by dsimp only [cOut]; ring
    rw [huOut_def, hout_def, Nat.mod_add_mod]
    have hcancel : sh + 2 ^ (1441 * 256) - ctx.bAfterL + ctx.biasL =
        (∑ i ∈ Finset.range 1441, cOut i * (2 ^ 256) ^ i) + 2 ^ (1441 * 256) := by
      generalize 2 ^ (1441 * 256) = M at hbAfter_lt ⊢
      rw [hbias_split, ← hsum_cOut]; omega_step
    rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt htarget_lt]
  have huOut_lt : uOut < 2 ^ (1441 * 256) := huOut_eq ▸ htarget_lt
  have hlimb_err : ∀ i < 1441,
      |(biasedLimbOuter uOut i : ℝ) - (biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112| ≤ 1 / 2 := by
    intro i hi
    have hnat_i : natLimb 256 uOut i = cOut i := by
      rw [huOut_eq]; exact natLimb_sum_of_lt 256 1441 cOut hcOut_lt i hi
    have hbiased_out : (biasedLimbOuter uOut i : ℝ) = (q i : ℝ) - (2 : ℝ) ^ 142 := by
      dsimp only [biasedLimbOuter]; rw [hnat_i]; dsimp only [cOut]
      have hsub : (2 ^ 254 - 2 ^ 142 : ℕ) + 2 ^ 142 = 2 ^ 254 := by decide
      push_cast
      have hsub_r : (((2 ^ 254 - 2 ^ 142 : ℕ) : ℝ)) = (2 : ℝ) ^ 254 - (2 : ℝ) ^ 142 := by norm_num
      linarith
    set r := (natLimb 256 u i + 2 ^ 111) % 2 ^ 112
    have hr_lt : (r : ℝ) < (2 : ℝ) ^ 112 := by
      have : r < 2 ^ 112 := Nat.mod_lt _ (by positivity)
      exact_mod_cast this
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hdiv_mod : (2 : ℝ) ^ 112 * (q i : ℝ) + (r : ℝ) = (natLimb 256 u i : ℝ) + (2 : ℝ) ^ 111 := by
      have hdm := Nat.div_add_mod (natLimb 256 u i + 2 ^ 111) (2 ^ 112)
      have hdm_r : ((2 ^ 112 * q i + r : ℕ) : ℝ) = ((natLimb 256 u i + 2 ^ 111 : ℕ) : ℝ) := by
        exact_mod_cast hdm
      push_cast at hdm_r; linarith
    have hbiased_in : (biasedLimbOuter u i : ℝ) = (natLimb 256 u i : ℝ) - (2 : ℝ) ^ 254 := by
      dsimp only [biasedLimbOuter]; push_cast; ring
    have h254 : (2 : ℝ) ^ 254 = (2 : ℝ) ^ 142 * (2 : ℝ) ^ 112 := by norm_num
    have h112 : (2 : ℝ) ^ 112 = 2 * (2 : ℝ) ^ 111 := by norm_num
    have hdiff : ((q i : ℝ) - (2 : ℝ) ^ 142) -
        ((natLimb 256 u i : ℝ) - (2 : ℝ) ^ 254) / (2 : ℝ) ^ 112 =
        ((2 : ℝ) ^ 111 - (r : ℝ)) / (2 : ℝ) ^ 112 := by
      rw [eq_div_iff (by positivity : ((2 : ℝ) ^ 112) ≠ 0)]
      linarith
    rw [hbiased_out, hbiased_in, hdiff, abs_le]
    constructor
    · rw [le_div_iff₀ (by positivity)]; linarith
    · rw [div_le_iff₀ (by positivity)]; linarith
  refine ⟨huOut_lt, hlimb_err, ?_, ?_⟩
  · intro s
    unfold evalLaurentOuterC
    rw [show 2 * 720 + 1 = 1441 from rfl, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range 1441,
        ‖((biasedLimbOuter uOut i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - ((720 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) -
          ((biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - ((720 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) /
            ((2 : ℂ) ^ 112)‖ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ 112 := by
      intro i hi; rw [Finset.mem_range] at hi
      have hfactor :
          ((biasedLimbOuter uOut i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - ((720 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) -
          ((biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - ((720 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) /
            ((2 : ℂ) ^ 112) =
          ((((biasedLimbOuter uOut i : ℝ) - (biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112) /
            (2 : ℝ) ^ 112 : ℝ) : ℂ) *
            Complex.exp (((((i : ℤ) - ((720 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
        push_cast; ring
      rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 112)]
      exact div_le_div_of_nonneg_right (hlimb_err i hi) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    norm_num
  · intro W hW
    have hsum_r : ((∑ i ∈ Finset.range 1441, (biasedLimbOuter uOut i).natAbs : ℕ) : ℝ) ≤
        (((W + (1 <<< 112) - 1) >>> 112 + 721 : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      have hpt : ∀ i ∈ Finset.range 1441,
          ((biasedLimbOuter uOut i).natAbs : ℝ) ≤
            ((biasedLimbOuter u i).natAbs : ℝ) / (2 : ℝ) ^ 112 + 1 / 2 := by
        intro i hi; rw [Finset.mem_range] at hi
        have he := hlimb_err i hi
        have h1 : |(biasedLimbOuter uOut i : ℝ)| ≤
            |(biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112| + 1 / 2 := by
          have := abs_sub_abs_le_abs_sub (biasedLimbOuter uOut i : ℝ)
            ((biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112)
          linarith
        have hcast_abs : ∀ z : ℤ, |(z : ℝ)| = (z.natAbs : ℝ) := fun z => by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 112),
          hcast_abs, hcast_abs] at h1
        exact h1
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hW_r : (∑ i ∈ Finset.range 1441, ((biasedLimbOuter u i).natAbs : ℝ)) ≤ (W : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hW
      have hceil : (W : ℝ) / (2 : ℝ) ^ 112 ≤ (((W + (1 <<< 112) - 1) >>> 112 : ℕ) : ℝ) := by
        rw [Nat.shiftRight_eq_div_pow, div_le_iff₀ (by positivity)]
        have h2 : W ≤ ((W + (1 <<< 112) - 1) / 2 ^ 112) * 2 ^ 112 := le_div_ceil_shift112 W
        exact_mod_cast h2
      rw [Nat.cast_add, Nat.cast_ofNat]
      have hW_div : (∑ i ∈ Finset.range 1441, ((biasedLimbOuter u i).natAbs : ℝ)) / (2 : ℝ) ^ 112 ≤
          (W : ℝ) / (2 : ℝ) ^ 112 := div_le_div_of_nonneg_right hW_r (by positivity)
      have hhalf : (1441 : ℝ) * (1 / 2) ≤ (721 : ℝ) := by norm_num
      linarith
    exact_mod_cast hsum_r

attribute [local irreducible] outerRecStepWitnesses outerScaleBrackets64

private lemma turan_step_ceil_bound (k bT rk : ℕ) :
    (((k + 2 : ℝ)) / ((k + 1 : ℝ))) *
      ((bT : ℝ) / (2 : ℝ) ^ 112 + 3 * ((rk : ℝ) / (2 : ℝ) ^ 112)) ≤
    ((((k + 2) * (bT + 3 * rk) + k) / (k + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
  set bP := bT + 3 * rk
  have hceil : (k + 2) * bP ≤ (((k + 2) * bP + k) / (k + 1)) * (k + 1) := by
    have h0 := le_div_ceil_mul ((k + 2) * bP) (k + 1) (by positivity)
    have heq : (k + 2) * bP + (k + 1) - 1 = (k + 2) * bP + k := by omega
    rwa [heq] at h0
  have h1 : (((k + 2 : ℝ)) / ((k + 1 : ℝ))) *
      ((bT : ℝ) / (2 : ℝ) ^ 112 + 3 * ((rk : ℝ) / (2 : ℝ) ^ 112)) =
      (((k + 2) * bP : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 112) := by
    dsimp only [bP]; push_cast; field_simp
  rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (by nlinarith : ((k + 2) * bP) * 2 ^ 112 ≤
    (((k + 2) * bP + k) / (k + 1)) * ((k + 1) * 2 ^ 112))

private lemma uComb_limbs_of_std {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx)
    (uphiL prevL invKp1 cPrev uComb : ℕ)
    (huComb_def : uComb =
      ((((uphiL * invKp1 + (ctx.modL - ((prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL) +
        ctx.biasL) &&& ctx.maskL))
    (hcomb_bd : ∀ i < 1441,
      |biasedLimbOuter (unbiasTwosOuter 720 uphiL) i * (invKp1 : ℤ) -
        biasedLimbOuter (unbiasTwosOuter 720 prevL) i * (cPrev : ℤ)| < (2 ^ 254 : ℤ))
    (huComb_lt : uComb < 2 ^ (1441 * 256)) :
    ∀ i < 1441,
      biasedLimbOuter uComb i =
        biasedLimbOuter (unbiasTwosOuter 720 uphiL) i * (invKp1 : ℤ) -
          biasedLimbOuter (unbiasTwosOuter 720 prevL) i * (cPrev : ℤ) := by
  set combLimb : ℕ → ℤ := fun i =>
    biasedLimbOuter (unbiasTwosOuter 720 uphiL) i * (invKp1 : ℤ) -
      biasedLimbOuter (unbiasTwosOuter 720 prevL) i * (cPrev : ℤ)
  have hmodL_eq : ctx.modL = 2 ^ (1441 * 256) := by
    rw [hctx.modL, Nat.shiftLeft_eq, one_mul]
  have hmaskL_eq : ctx.maskL = 2 ^ (1441 * 256) - 1 := by
    rw [hctx.maskL, Nat.shiftLeft_eq, one_mul]
  have hbiasL_eq : ctx.biasL = ∑ i ∈ Finset.range 1441, (2 ^ 254) * (2 ^ 256) ^ i := by
    rw [hctx.biasL, repLimbMaskStrict_eq, show (1 <<< 254 : ℕ) = 2 ^ 254 by decide]
    exact repLimbMask_eq_sum 1441 256 (2 ^ 254) (by decide) (by decide)
  have huphi_mod := twosOuter_modEq_sum uphiL
  have hprev_mod := twosOuter_modEq_sum prevL
  have huComb_mod : ((uComb : ℤ)) ≡
      (∑ i ∈ Finset.range 1441, combLimb i * ((2 ^ 256 : ℕ) : ℤ) ^ i) + (ctx.biasL : ℤ)
      [ZMOD ((2 ^ (1441 * 256) : ℕ) : ℤ)] := by
    have h1 : uComb = ((uphiL * invKp1 + (2 ^ (1441 * 256) - (prevL * cPrev) % 2 ^ (1441 * 256))) %
        2 ^ (1441 * 256) + ctx.biasL) % 2 ^ (1441 * 256) := by
      rw [huComb_def, hmodL_eq, hmaskL_eq,
        nat_and_two_pow_sub_one, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
    have hM_pos : 0 < 2 ^ (1441 * 256) := pow_pos (by decide : 0 < 2) _
    generalize 2 ^ (1441 * 256) = M at h1 hM_pos huphi_mod hprev_mod ⊢
    generalize ((2 ^ 256 : ℕ) : ℤ) = B at huphi_mod hprev_mod ⊢
    have hlt_p : (prevL * cPrev) % M < M := Nat.mod_lt _ hM_pos
    rw [h1, Int.natCast_emod]
    refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
    rw [Nat.cast_add, Int.natCast_emod]
    refine Int.ModEq.trans (Int.ModEq.add_right _ (Int.mod_modEq _ _)) ?_
    rw [Nat.cast_add, Nat.cast_sub hlt_p.le, Int.natCast_emod]
    have hsub_p : ((M : ℤ) - (((prevL * cPrev : ℕ) : ℤ) % (M : ℤ))) ≡
        -((prevL : ℤ) * (cPrev : ℤ)) [ZMOD (M : ℤ)] := by
      refine Int.ModEq.trans (Int.ModEq.sub (Int.modEq_zero_iff_dvd.mpr dvd_rfl) (Int.mod_modEq _ _)) ?_
      rw [Nat.cast_mul]; exact int_modEq_of_eq (by ring)
    have hmul_u : (((uphiL * invKp1 : ℕ) : ℤ)) ≡
        (∑ i ∈ Finset.range 1441, biasedLimbOuter (unbiasTwosOuter 720 uphiL) i * B ^ i) * (invKp1 : ℤ)
        [ZMOD (M : ℤ)] := by
      rw [Nat.cast_mul]; exact Int.ModEq.mul_right _ huphi_mod
    have hmul_p : -((prevL : ℤ) * (cPrev : ℤ)) ≡
        -((∑ i ∈ Finset.range 1441, biasedLimbOuter (unbiasTwosOuter 720 prevL) i * B ^ i) * (cPrev : ℤ))
        [ZMOD (M : ℤ)] :=
      (Int.ModEq.mul_right _ hprev_mod).neg
    refine ((hmul_u.add (hsub_p.trans hmul_p)).add_right (ctx.biasL : ℤ)).trans (int_modEq_of_eq ?_)
    rw [Finset.sum_mul, Finset.sum_mul, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_; dsimp only [combLimb]; ring
  exact limbs_of_zmod_sum combLimb hbiasL_eq huComb_lt hcomb_bd huComb_mod


private lemma biasedLimbOuter_natAbs_eq_of_sum (u i j : ℕ)
    (h : natLimb 256 u i + natLimb 256 u j = 2 ^ 255) :
    (biasedLimbOuter u j).natAbs = (biasedLimbOuter u i).natAbs := by
  unfold biasedLimbOuter
  have h1 : ((natLimb 256 u j : ℤ) - (2 ^ 254 : ℤ)) = -((natLimb 256 u i : ℤ) - (2 ^ 254 : ℤ)) := by
    have hz : (natLimb 256 u i : ℤ) + (natLimb 256 u j : ℤ) = (2 ^ 255 : ℤ) := by exact_mod_cast h
    have h255 : (2 ^ 255 : ℤ) = 2 * (2 ^ 254 : ℤ) := by norm_num
    linarith only [hz, h255]
  rw [h1, Int.natAbs_neg]

private lemma laurent_cauchy_summand_eq (k i j : ℕ) (a b : ℤ) (s : ℝ) :
    (if k % 2 == 1 then (-1 : ℂ) else 1) *
      (((a : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
        Complex.exp (((((i : ℤ) - ((32 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
      (((b : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
        Complex.exp (((((j : ℤ) - ((720 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
        (2 : ℂ) ^ 112)) =
    ((((if k % 2 == 1 then -1 else 1) * a * b : ℤ) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
      Complex.exp ((((((i + j : ℕ) : ℤ) - ((752 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
  have hexp :
      Complex.exp (((((i : ℤ) - ((32 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
        Complex.exp (((((j : ℤ) - ((720 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) =
      Complex.exp ((((((i + j : ℕ) : ℤ) - ((752 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2c : ((2 : ℂ) ^ 112) ≠ 0 := pow_ne_zero 112 (by norm_num)
  push_cast at hexp
  by_cases hk : (k % 2 == 1) = true
  · simp only [hk, ite_true, ↓reduceIte]; push_cast; rw [← hexp]
    generalize ((2 : ℂ) ^ 112) = B at h2c ⊢
    field_simp [h2c]
  · have hkf : (k % 2 == 1) = false := Bool.eq_false_iff.mpr hk
    simp only [hkf, Bool.false_eq_true, ite_false, ↓reduceIte]; push_cast; rw [← hexp]
    generalize ((2 : ℂ) ^ 112) = B at h2c ⊢
    field_simp [h2c]

private lemma biasedLimbOuter_eq_of_natLimb {u v i j : ℕ}
    (h : natLimb 256 u i = natLimb 256 v j) :
    biasedLimbOuter u i = biasedLimbOuter v j := by
  unfold biasedLimbOuter; rw [h]

private lemma w1C_combine_arith (rawPosSum c0Abs S : ℕ)
    (hraw : rawPosSum = S + c0Abs) :
    S + c0Abs + S = 2 * rawPosSum - c0Abs := by
  omega

private lemma evalLaurentOuterC_cauchy_752 (k uP uDU65 uAll : ℕ) (s : ℝ)
    (huP_limbs : ∀ m < 1505,
      biasedLimbOuter uP m =
        ∑ ij ∈ (Finset.range 65 ×ˢ Finset.range 1441).filter (fun ij => ij.1 + ij.2 = m),
          ((if k % 2 == 1 then -1 else 1) * biasedLimbOuter uDU65 ij.1) * biasedLimbOuter uAll ij.2) :
    evalLaurentOuterC 752 uP s =
      ((if k % 2 == 1 then (-1 : ℂ) else 1) *
        evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s) * ((2 : ℂ) ^ 112) := by
  unfold evalLaurentOuterC
  rw [mul_assoc ((if k % 2 == 1 then (-1 : ℂ) else 1)),
      mul_assoc ((if k % 2 == 1 then (-1 : ℂ) else 1)),
      mul_assoc (∑ i ∈ Finset.range (2 * 32 + 1), _),
      Finset.sum_mul (Finset.range (2 * 720 + 1)),
      Finset.sum_mul (Finset.range (2 * 32 + 1)),
      Finset.mul_sum]
  have hprod_sum :
      (∑ i ∈ Finset.range (2 * 32 + 1),
        (if k % 2 == 1 then (-1 : ℂ) else 1) *
          (((biasedLimbOuter uDU65 i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - ((32 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
          (∑ j ∈ Finset.range (2 * 720 + 1),
            ((biasedLimbOuter uAll j : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
              Complex.exp (((((j : ℤ) - ((720 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
              (2 : ℂ) ^ 112))) =
      ∑ ij ∈ Finset.range 65 ×ˢ Finset.range 1441,
        ((((if k % 2 == 1 then -1 else 1) *
            biasedLimbOuter uDU65 ij.1 * biasedLimbOuter uAll ij.2 : ℤ) : ℝ) /
          (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp ((((((ij.1 + ij.2 : ℕ) : ℤ) - ((752 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
    rw [show 2 * 32 + 1 = 65 from rfl, show 2 * 720 + 1 = 1441 from rfl, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact laurent_cauchy_summand_eq k i j (biasedLimbOuter uDU65 i) (biasedLimbOuter uAll j) s
  rw [hprod_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range 1505)
    (g := fun ij : ℕ × ℕ => ij.1 + ij.2)
    (fun ij hij => by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
      rw [Finset.mem_range]; omega)]
  rw [show 2 * 752 + 1 = 1505 from rfl]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [huP_limbs m hm, Int.cast_sum, Complex.ofReal_sum, Finset.sum_div, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ij hij => ?_
  rw [Finset.mem_filter] at hij; rw [hij.2]

private lemma evalLaurentOuterC_tail_diff_720 (centralU uP uTailLo uTailHi sTL sTH : ℕ) (s : ℝ)
    (hcentralU_limb : ∀ i < 1441, biasedLimbOuter centralU i = biasedLimbOuter uP (32 + i))
    (huTailLo_limb : ∀ i < 32, biasedLimbOuter uTailLo i = biasedLimbOuter uP i)
    (huTailHi_limb : ∀ i < 32, biasedLimbOuter uTailHi i = biasedLimbOuter uP (1473 + i))
    (hsTL_sum : sTL = ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailLo i).natAbs)
    (hsTH_sum : sTH = ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailHi i).natAbs) :
    ‖evalLaurentOuterC 720 centralU s / ((2 : ℂ) ^ 112) -
      evalLaurentOuterC 752 uP s / ((2 : ℂ) ^ 112)‖ ≤
      (((sTL + sTH + (1 <<< 112) - 1) >>> 112 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
  have hsplit : evalLaurentOuterC 752 uP s - evalLaurentOuterC 720 centralU s =
      (∑ i ∈ Finset.range 32,
        ((biasedLimbOuter uP i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp (((((i : ℤ) - ((752 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) +
      (∑ i ∈ Finset.range 32,
        ((biasedLimbOuter uP (1473 + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp ((((((1473 + i : ℕ) : ℤ) - ((752 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) := by
    unfold evalLaurentOuterC
    rw [show 2 * 752 + 1 = (32 + 1441) + 32 from rfl, show 2 * 720 + 1 = 1441 from rfl,
      Finset.sum_range_add, Finset.sum_range_add]
    have hmid :
        (∑ i ∈ Finset.range 1441,
          ((biasedLimbOuter uP (32 + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp ((((((32 + i : ℕ) : ℤ) - ((752 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) =
        ∑ i ∈ Finset.range 1441,
          ((biasedLimbOuter centralU i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - ((720 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; rw [← hcentralU_limb i hi]
      refine congrArg (((biasedLimbOuter centralU i : ℝ) / (2 : ℝ) ^ 112 : ℂ) * ·) ?_
      refine congrArg Complex.exp (congrArg (· * Complex.I) ?_)
      push_cast; ring
    rw [hmid, show 32 + 1441 = 1473 from rfl]; ring
  have hsub_div : evalLaurentOuterC 720 centralU s / ((2 : ℂ) ^ 112) -
      evalLaurentOuterC 752 uP s / ((2 : ℂ) ^ 112) =
      -((evalLaurentOuterC 752 uP s - evalLaurentOuterC 720 centralU s) / ((2 : ℂ) ^ 112)) := by ring
  rw [hsub_div, norm_neg, norm_div, norm_pow, Complex.norm_ofNat, hsplit]
  have hlo :
      ‖∑ i ∈ Finset.range 32,
        ((biasedLimbOuter uP i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp (((((i : ℤ) - ((752 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)‖ ≤
      (sTL : ℝ) / (2 : ℝ) ^ 112 := by
    rw [hsTL_sum, Nat.cast_sum, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← huTailLo_limb i hi,
      norm_div, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, Complex.norm_real, Real.norm_ofNat]
    have habs : |(biasedLimbOuter uTailLo i : ℝ)| = ((biasedLimbOuter uTailLo i).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
  have hhi :
      ‖∑ i ∈ Finset.range 32,
        ((biasedLimbOuter uP (1473 + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp ((((((1473 + i : ℕ) : ℤ) - ((752 : ℕ) : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)‖ ≤
      (sTH : ℝ) / (2 : ℝ) ^ 112 := by
    rw [hsTH_sum, Nat.cast_sum, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [Finset.mem_range] at hi
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← huTailHi_limb i hi,
      norm_div, Complex.norm_real, Real.norm_eq_abs,
      norm_pow, Complex.norm_real, Real.norm_ofNat]
    have habs : |(biasedLimbOuter uTailHi i : ℝ)| = ((biasedLimbOuter uTailHi i).natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
  have hsum_lh := ((norm_add_le _ _).trans (add_le_add hlo hhi))
  refine (div_le_div_of_nonneg_right hsum_lh (by positivity)).trans ?_
  rw [Nat.shiftRight_eq_div_pow]
  have hceil : sTL + sTH ≤ ((sTL + sTH + (1 <<< 112) - 1) / 2 ^ 112) * 2 ^ 112 :=
    le_div_ceil_shift112 (sTL + sTH)
  rw [← add_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have hcast : ((sTL : ℝ) + (sTH : ℝ)) * (2 : ℝ) ^ 112 ≤
      (((sTL + sTH + (1 <<< 112) - 1) / 2 ^ 112 : ℕ) : ℝ) * ((2 : ℝ) ^ 112 * (2 : ℝ) ^ 112) := by
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hceil :
      (sTL + sTH) * 2 ^ 112 ≤ ((sTL + sTH + (1 <<< 112) - 1) / 2 ^ 112) * (2 ^ 112 * 2 ^ 112))
  linarith

private lemma complex_mul_div_reassoc (a z C E : ℂ) :
    ((a * z / C) * E) / C = (z / C) * (a / C * E) := by
  rw [div_eq_mul_inv (a * z) C, div_eq_mul_inv ((a * z * C⁻¹) * E) C,
    div_eq_mul_inv z C, div_eq_mul_inv a C]
  simp only [mul_assoc, mul_comm, mul_left_comm]

private lemma complex_comb_div_eq (x y z1 z2 C E : ℂ) :
    ((x * z1 - y * z2) / C * E) / C =
      (z1 / C) * (x / C * E) - (z2 / C) * (y / C * E) := by
  rw [sub_div, sub_mul, sub_div,
    complex_mul_div_reassoc x z1 C E,
    complex_mul_div_reassoc y z2 C E]

private lemma evalLaurentOuterC_comb_720 (uComb uUphi uPrev invKp1 cPrev : ℕ) (s : ℝ)
    (huComb_limbs : ∀ i < 1441,
      biasedLimbOuter uComb i =
        biasedLimbOuter uUphi i * (invKp1 : ℤ) - biasedLimbOuter uPrev i * (cPrev : ℤ)) :
    evalLaurentOuterC 720 uComb s / ((2 : ℂ) ^ 112) =
      (((invKp1 : ℝ) / (2 : ℝ) ^ 112 : ℝ) : ℂ) * evalLaurentOuterC 720 uUphi s -
        (((cPrev : ℝ) / (2 : ℝ) ^ 112 : ℝ) : ℂ) * evalLaurentOuterC 720 uPrev s := by
  unfold evalLaurentOuterC
  rw [show 2 * 720 + 1 = 1441 from rfl, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  generalize (112 : ℕ) = N
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [huComb_limbs i hi]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  exact complex_comb_div_eq _ _ _ _ ((2 : ℂ) ^ N) _

private lemma sum_pos_split_721 (g f : ℕ → ℕ) (rawPosSum c0Abs : ℕ)
    (hsum_pos : rawPosSum = ∑ j ∈ Finset.range 721, g j)
    (hg_eq : ∀ j < 721, g j = f (720 + j))
    (hf720 : f 720 = c0Abs) :
    rawPosSum = (∑ j ∈ Finset.range 720, f (721 + j)) + c0Abs := by
  rw [hsum_pos, Finset.sum_range_succ', hg_eq 0 (by decide), Nat.add_zero, hf720]
  refine congrArg (· + c0Abs) (Finset.sum_congr rfl fun j hj => ?_)
  rw [Finset.mem_range] at hj
  rw [hg_eq (j + 1) (by omega), show 720 + (j + 1) = 721 + j by omega]

private lemma sum_sym_1441 (f : ℕ → ℕ) (rawPosSum c0Abs w1C : ℕ)
    (hw1_def : w1C = 2 * rawPosSum - c0Abs)
    (hraw_split : rawPosSum = (∑ j ∈ Finset.range 720, f (721 + j)) + c0Abs)
    (hf720 : f 720 = c0Abs)
    (hsym : ∀ j < 720, f (719 - j) = f (721 + j)) :
    (∑ i ∈ Finset.range 1441, f i) = w1C := by
  rw [show (1441 : ℕ) = (720 + 1) + 720 from rfl, Finset.sum_range_add, Finset.sum_range_succ,
    hf720, ← Finset.sum_flip]
  have hflip_eq : (∑ j ∈ Finset.range 720, f (720 - 1 - j)) = ∑ j ∈ Finset.range 720, f (721 + j) :=
    Finset.sum_congr rfl fun j hj => hsym j (Finset.mem_range.mp hj)
  have hhi_eq : (∑ j ∈ Finset.range 720, f (720 + 1 + j)) = ∑ j ∈ Finset.range 720, f (721 + j) :=
    Finset.sum_congr rfl fun _ _ => rfl
  rw [hflip_eq, hhi_eq, hw1_def]
  exact w1C_combine_arith rawPosSum c0Abs (∑ j ∈ Finset.range 720, f (721 + j)) hraw_split

private lemma hw1_uAll_of_sym (k uAll uPos rawPosSum c0Abs w1C : ℕ)
    (hw1_def : w1C = 2 * rawPosSum - c0Abs)
    (huAll_lt : uAll < 2 ^ (1441 * 256))
    (hpos_limb : ∀ j < 721, biasedLimbOuter uPos j = biasedLimbOuter uAll (720 + j))
    (hsum_pos : rawPosSum = ∑ j ∈ Finset.range 721, (biasedLimbOuter uPos j).natAbs)
    (hc0_natAbs : (biasedLimbOuter uAll 720).natAbs = c0Abs)
    (hmask255 : (uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1) == uAll) = true)
    (hsym_c :
      (if k % 2 == 0 then applyRevSteps256 mkRev2048Steps256 uAll == uAll
       else (uAll + applyRevSteps256 mkRev2048Steps256 uAll) ==
         repLimbMaskStrict 1441 256 (1 <<< 255)) = true) :
    (∑ i ∈ Finset.range 1441, (biasedLimbOuter uAll i).natAbs) = w1C := by
  have hraw_split : rawPosSum =
      (∑ j ∈ Finset.range 720, (biasedLimbOuter uAll (721 + j)).natAbs) + c0Abs :=
    sum_pos_split_721 (fun j => (biasedLimbOuter uPos j).natAbs)
      (fun i => (biasedLimbOuter uAll i).natAbs) rawPosSum c0Abs hsum_pos
      (fun j hj => congrArg Int.natAbs (hpos_limb j hj)) hc0_natAbs
  have hsym_abs : ∀ j < 720,
      (biasedLimbOuter uAll (719 - j)).natAbs = (biasedLimbOuter uAll (721 + j)).natAbs := by
    intro j hj
    rcases Nat.mod_two_eq_zero_or_one k with hp | hp
    · simp only [hp, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsym_c
      have hrev := applyRevStepsOuter_mkRevSteps uAll (721 + j) huAll_lt (by omega_step)
      rw [hsym_c, show 1440 - (721 + j) = 719 - j by omega_step] at hrev
      dsimp only [biasedLimbOuter]; rw [hrev]
    · simp only [hp, Bool.false_eq_true, show (1 == 0) = false from rfl, ↓reduceIte, beq_iff_eq] at hsym_c
      have hlow_lt : ∀ m < 1441, natLimb 256 uAll m < 2 ^ 255 :=
        (and_repLimbMask_eq_self_imp 1441 256 255 uAll (by decide) (by decide) (by decide)
          (by
            have h1 : (uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)) = uAll :=
              beq_iff_eq.mp hmask255
            rwa [repLimbMaskStrict_eq, show ((1 <<< 255) - 1 : ℕ) = 2 ^ 255 - 1 by decide] at h1)).2
      have htwo_sum : repLimbMaskStrict 1441 256 (1 <<< 255) =
          ∑ m ∈ Finset.range 1441, (2 ^ 255 : ℕ) * (2 ^ 256) ^ m := by
        rw [repLimbMaskStrict_eq_sum 1441 256 (1 <<< 255) (by decide)
          (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))]
        simp only [Nat.shiftLeft_eq, one_mul]
      have htwo_lt : repLimbMaskStrict 1441 256 (1 <<< 255) < 2 ^ (1441 * 256) := by
        rw [htwo_sum]; exact sum_lt_pow_mul 256 1441 _ (fun _ _ => by decide)
      have hrev_lt : applyRevSteps256 mkRev2048Steps256 uAll < 2 ^ (1441 * 256) :=
        lt_of_le_of_lt (by rw [← hsym_c]; exact Nat.le_add_left _ _) htwo_lt
      have hsum_eq : uAll + applyRevSteps256 mkRev2048Steps256 uAll =
          ∑ m ∈ Finset.range 1441,
            (natLimb 256 uAll m + natLimb 256 (applyRevSteps256 mkRev2048Steps256 uAll) m) *
              (2 ^ 256) ^ m := by
        refine (congrArg₂ (· + ·) (nat_eq_sum_natLimb 256 1441 uAll huAll_lt)
          (nat_eq_sum_natLimb 256 1441 (applyRevSteps256 mkRev2048Steps256 uAll) hrev_lt)).trans ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      have hdigit_lt : ∀ m < 1441,
          natLimb 256 uAll m + natLimb 256 (applyRevSteps256 mkRev2048Steps256 uAll) m < 2 ^ 256 := by
        intro m hm
        rw [applyRevStepsOuter_mkRevSteps uAll m huAll_lt hm]
        have h1 := hlow_lt m hm
        have h2 := hlow_lt (1440 - m) (by omega_step)
        have : 2 ^ 255 + 2 ^ 255 = 2 ^ 256 := by norm_num
        omega_step
      have h_limb := natLimb_sum_of_lt 256 1441
        (fun m => natLimb 256 uAll m + natLimb 256 (applyRevSteps256 mkRev2048Steps256 uAll) m)
        hdigit_lt (721 + j) (by omega_step)
      have h_two := natLimb_sum_of_lt 256 1441 (fun _ => 2 ^ 255) (fun _ _ => by decide)
        (721 + j) (by omega_step)
      rw [← hsum_eq, hsym_c, htwo_sum] at h_limb
      rw [h_two, applyRevStepsOuter_mkRevSteps uAll (721 + j) huAll_lt (by omega_step),
        show 1440 - (721 + j) = 719 - j by omega_step] at h_limb
      exact biasedLimbOuter_natAbs_eq_of_sum uAll (721 + j) (719 - j) h_limb.symm
  exact sum_sym_1441 (fun i => (biasedLimbOuter uAll i).natAbs) rawPosSum c0Abs w1C
    hw1_def hraw_split hc0_natAbs hsym_abs

private lemma outerRecStep_wave_step {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx)
    (k : ℕ) (st : OuterRecState) (hinv : outerRecInvariant k st)
    (uAll uDU65 uP centralU uTailLo uTailHi sTL sTH uUphi uPrev uComb nxtL w1C
      invKp1 cPrev sqrtKp1Hi aux1 aux2 : ℕ)
    (huAll_lt : uAll < 2 ^ (1441 * 256))
    (huAll_def : unbiasTwosOuter 720 st.currL = uAll)
    (huPrev_def : unbiasTwosOuter 720 st.prevL = uPrev)
    (huDU65_def : unbiasTwosOuter 32 ctx.dU65 = uDU65)
    (hsym_mask_eq : (uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)) = uAll)
    (hsym_par_ok :
      (if k % 2 == 0 then applyRevSteps256 mkRev2048Steps256 uAll == uAll
       else (uAll + applyRevSteps256 mkRev2048Steps256 uAll) ==
         repLimbMaskStrict 1441 256 (1 <<< 255)) = true)
    (hnorm_uAll_w1C : ∀ s : ℝ, ‖evalLaurentOuterC 720 uAll s‖ ≤ (w1C : ℝ) / (2 : ℝ) ^ 112)
    (hwit_b :
      (invKp1 : ℝ) / (2 : ℝ) ^ 112 ≤ 1 / √((k + 1 : ℕ) : ℝ) ∧
      1 / √((k + 1 : ℕ) : ℝ) ≤ ((invKp1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112 ∧
      (cPrev : ℝ) / (2 : ℝ) ^ 112 ≤ √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ∧
      √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ ((cPrev + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112 ∧
      √((k + 1 : ℕ) : ℝ) ≤ (sqrtKp1Hi : ℝ) / (2 : ℝ) ^ 20 ∧
      (if k + 1 ≤ 36 then
        √(k : ℝ) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20 ∧ 1 / √((k + 1 : ℕ) : ℝ) ≤ (aux2 : ℝ) / (2 : ℝ) ^ 20
       else √(2 / ((k + 1 : ℕ) : ℝ)) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20))
    (hcPrev_zero_of_k0 : k = 0 → cPrev = 0)
    (huP_limbs : ∀ m < 1505,
      biasedLimbOuter uP m =
        ∑ ij ∈ (Finset.range 65 ×ˢ Finset.range 1441).filter (fun ij => ij.1 + ij.2 = m),
          (if k % 2 == 1 then -1 else 1) *
            biasedLimbOuter uDU65 ij.1 * biasedLimbOuter uAll ij.2)
    (hcentralU_limb : ∀ i < 1441, biasedLimbOuter centralU i = biasedLimbOuter uP (32 + i))
    (huTailLo_limb : ∀ i < 32, biasedLimbOuter uTailLo i = biasedLimbOuter uP i)
    (huTailHi_limb : ∀ i < 32, biasedLimbOuter uTailHi i = biasedLimbOuter uP (1473 + i))
    (hsTL_sum : sTL = ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailLo i).natAbs)
    (hsTH_sum : sTH = ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailHi i).natAbs)
    (hround_uphi : ∀ s : ℝ,
      ‖evalLaurentOuterC 720 uUphi s - evalLaurentOuterC 720 centralU s / ((2 : ℂ) ^ 112)‖ ≤
        721 / (2 : ℝ) ^ 112)
    (hw1Uphi_sum :
      (∑ i ∈ Finset.range 1441, (biasedLimbOuter uUphi i).natAbs) ≤
        ((ctx.w1DU * w1C + (1 <<< 112) - 1) >>> 112) + (((sTL + sTH + (1 <<< 112) - 1) >>> 112) + 721))
    (huComb_limbs : ∀ i < 1441,
      biasedLimbOuter uComb i =
        biasedLimbOuter uUphi i * (invKp1 : ℤ) - biasedLimbOuter uPrev i * (cPrev : ℤ))
    (hround_nxt : ∀ s : ℝ,
      ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 nxtL) s -
        evalLaurentOuterC 720 uComb s / ((2 : ℂ) ^ 112)‖ ≤
        721 / (2 : ℝ) ^ 112)
    (s : ℝ) :
    let sf : ℕ := 1 <<< 112
    let tailErrSf := (sTL + sTH + sf - 1) >>> 112
    let eMul := tailErrSf + 721
    let w1Uphi := ((ctx.w1DU * w1C + sf - 1) >>> 112) + eMul
    let eStepPhi := ((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul +
      ((w1Uphi + st.w1Prev + sf - 1) >>> 112) + 721
    let rk := (sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) >>> 20
    let dNext :=
      if k + 1 ≤ 36 then
        ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 + (1 <<< 20) - 1) >>> 20
      else
        (aux1 * (st.bTuran + 3 * rk) + (1 <<< 20) - 1) >>> 20
    let bTuran' :=
      if k + 1 ≤ 36 then
        if k + 1 == 36 then 7 * dNext + 6 * st.dCurr else st.bTuran
      else
        ((k + 2) * (st.bTuran + 3 * rk) + k) / (k + 1)
    |outerSignedErr (k + 1) nxtL s| ≤ (dNext : ℝ) / (2 : ℝ) ^ 112 ∧
    (k + 1 = 0 ∨
      |outerSignedErr ((k + 1) - 1) st.currL s| ≤ (st.dCurr : ℝ) / (2 : ℝ) ^ 112 ∧
      |outerWaveVal ((k + 1) - 1) st.currL s| ≤ (w1C : ℝ) / (2 : ℝ) ^ 112) ∧
    (k + 1 < 36 ∨
      turanHermiteEnergy (k + 1) (outerPeriodicShift s)
        (outerSignedErr (k + 1) nxtL s) (outerSignedErr ((k + 1) - 1) st.currL s) ≤
          ((bTuran' : ℝ) / (2 : ℝ) ^ 112) ^ 2) := by
  intro sf tailErrSf eMul w1Uphi eStepPhi rk dNext bTuran'
  have hinv_s := hinv.2.2.2.2 s
  have huP_eval : evalLaurentOuterC 752 uP s =
      ((if k % 2 == 1 then (-1 : ℂ) else 1) *
        evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s) * ((2 : ℂ) ^ 112) :=
    evalLaurentOuterC_cauchy_752 k uP uDU65 uAll s huP_limbs
  have htail_diff :
      ‖evalLaurentOuterC 720 centralU s / ((2 : ℂ) ^ 112) -
        evalLaurentOuterC 752 uP s / ((2 : ℂ) ^ 112)‖ ≤
        (tailErrSf : ℝ) / (2 : ℝ) ^ 112 :=
    evalLaurentOuterC_tail_diff_720 centralU uP uTailLo uTailHi sTL sTH s
      hcentralU_limb huTailLo_limb huTailHi_limb hsTL_sum hsTH_sum
  have huphi_prod_err :
      ‖evalLaurentOuterC 720 uUphi s -
        ((if k % 2 == 1 then (-1 : ℂ) else 1) *
          evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s)‖ ≤
        (eMul : ℝ) / (2 : ℝ) ^ 112 := by
    have h1 : evalLaurentOuterC 752 uP s / ((2 : ℂ) ^ 112) =
        (if k % 2 == 1 then (-1 : ℂ) else 1) *
          evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s := by
      rw [huP_eval]; exact mul_div_cancel_right₀ _ (pow_ne_zero 112 (by norm_num))
    rw [← h1]
    refine ((norm_sub_le_norm_sub_add_norm_sub _ (evalLaurentOuterC 720 centralU s / ((2 : ℂ) ^ 112)) _).trans
      (add_le_add (hround_uphi s) htail_diff)).trans ?_
    dsimp only [eMul]; push_cast; linarith
  have huUphi_norm : ‖evalLaurentOuterC 720 uUphi s‖ ≤ (w1Uphi : ℝ) / (2 : ℝ) ^ 112 := by
    refine (norm_evalLaurentOuterC_le 720 uUphi s).trans ?_
    rw [show 2 * 720 + 1 = 1441 from rfl, ← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1 : (∑ idx ∈ Finset.range 1441, |(biasedLimbOuter uUphi idx : ℝ)|) =
        ((∑ idx ∈ Finset.range 1441, (biasedLimbOuter uUphi idx).natAbs : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun idx _ => by
        rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
    rw [h1]; exact_mod_cast hw1Uphi_sum
  set Wk := outerWaveVal k st.currL s
  set Wprev := outerWaveVal (k - 1) st.prevL s
  set UphiR := projWave (k + 1) (evalLaurentOuterC 720 uUphi s)
  have huAll_symC : evalLaurentOuterC 720 uAll s =
      if k % 2 = 0 then (Wk : ℂ) else Complex.I * (Wk : ℂ) := by
    have hsym_c := hsym_par_ok
    dsimp only [Wk, outerWaveVal, projWave]
    rw [huAll_def]
    rcases Nat.mod_two_eq_zero_or_one k with hp | hp
    · simp only [hp, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsym_c ⊢
      have hev := symOk_even_evalLaurentOuterC (u := uAll)
        (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
        rfl huAll_lt hsym_mask_eq hsym_c s
      rw [hev]; exact congrArg Complex.ofReal (Complex.ofReal_re _).symm
    · simp only [hp, one_ne_zero, Bool.false_eq_true, show (1 == 0) = false from rfl, ↓reduceIte, beq_iff_eq] at hsym_c ⊢
      have hod := symOk_odd_evalLaurentOuterC (u := uAll)
        (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
        (twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255))
        rfl rfl huAll_lt hsym_mask_eq hsym_c s
      rw [hod]; congr 1; congr 1
      rw [Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, Complex.ofReal_re]
  set targetProdC : ℂ :=
    if (k + 1) % 2 = 0 then ((outerPeriodicShift s * Wk : ℝ) : ℂ)
    else Complex.I * ((outerPeriodicShift s * Wk : ℝ) : ℂ)
  have hprod_target_err :
      ‖((if k % 2 == 1 then (-1 : ℂ) else 1) *
          evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s) - targetProdC‖ ≤
        (((ctx.uQErr * w1C + sf - 1) >>> 112 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
    have hdu : ‖evalLaurentOuterC 32 uDU65 s - Complex.I * (outerPeriodicShift s : ℂ)‖ ≤
        (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 :=
      huDU65_def ▸ outerDUSpec_eval_ctx hctx s
    have hfactor :
        ((if k % 2 == 1 then (-1 : ℂ) else 1) *
          evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s) - targetProdC =
        (if k % 2 == 1 then (-1 : ℂ) else 1) *
          (evalLaurentOuterC 32 uDU65 s - Complex.I * (outerPeriodicShift s : ℂ)) *
          evalLaurentOuterC 720 uAll s := by
      rw [huAll_symC]; dsimp only [targetProdC]
      rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · have hkp1 : (k + 1) % 2 = 1 := by omega_step
        have hp_b : (k % 2 == 1) = false := by simp [hp]
        rw [hp_b, if_pos hp, if_neg (by omega : (k + 1) % 2 ≠ 0)]
        simp only [Bool.false_eq_true, ↓reduceIte]
        push_cast; ring
      · have hkp1 : (k + 1) % 2 = 0 := by omega_step
        have hp_b : (k % 2 == 1) = true := by simp [hp]
        rw [hp_b, if_neg (by omega : k % 2 ≠ 0), if_pos hkp1]
        simp only [↓reduceIte]
        push_cast
        have hI2 : Complex.I * Complex.I = -1 := by rw [← sq, Complex.I_sq]
        linear_combination (-(outerPeriodicShift s : ℂ) * (Wk : ℂ)) * hI2
    rw [hfactor, norm_mul, norm_mul,
      show ‖(if k % 2 == 1 then (-1 : ℂ) else 1)‖ = 1 by split_ifs <;> simp, one_mul]
    have hmul_le := mul_le_mul hdu (hnorm_uAll_w1C s) (norm_nonneg _) (by positivity)
    refine hmul_le.trans ?_
    rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hceil : ctx.uQErr * w1C ≤ ((ctx.uQErr * w1C + sf - 1) / 2 ^ 112) * 2 ^ 112 := by
      dsimp only [sf]; exact le_div_ceil_shift112 (ctx.uQErr * w1C)
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hceil :
      (ctx.uQErr * w1C) * 2 ^ 112 ≤ ((ctx.uQErr * w1C + sf - 1) / 2 ^ 112) * (2 ^ 112 * 2 ^ 112))
  have hproj_target : projWave (k + 1) targetProdC = outerPeriodicShift s * Wk := by
    dsimp only [projWave, targetProdC]; split_ifs <;> simp
  have hUphiR_err : |UphiR - outerPeriodicShift s * Wk| ≤
      ((((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
    rw [← hproj_target, ← projWave_sub]
    refine (abs_projWave_le (k + 1) _).trans ?_
    refine ((norm_sub_le_norm_sub_add_norm_sub _ ((if k % 2 == 1 then (-1 : ℂ) else 1) * evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s) _).trans (add_le_add huphi_prod_err hprod_target_err)).trans ?_
    push_cast; linarith
  have hUphiR_abs : |UphiR| ≤ (w1Uphi : ℝ) / (2 : ℝ) ^ 112 :=
    (abs_projWave_le (k + 1) _).trans huUphi_norm
  have huComb_eval : evalLaurentOuterC 720 uComb s / ((2 : ℂ) ^ 112) =
      (((invKp1 : ℝ) / (2 : ℝ) ^ 112 : ℝ) : ℂ) * evalLaurentOuterC 720 uUphi s -
        (((cPrev : ℝ) / (2 : ℝ) ^ 112 : ℝ) : ℂ) * evalLaurentOuterC 720 uPrev s :=
    evalLaurentOuterC_comb_720 uComb uUphi uPrev invKp1 cPrev s huComb_limbs
  have hproj_prev_mul : ((cPrev : ℝ) / (2 : ℝ) ^ 112) *
      projWave (k + 1) (evalLaurentOuterC 720 uPrev s) =
      ((cPrev : ℝ) / (2 : ℝ) ^ 112) * Wprev := by
    by_cases hk0 : k = 0
    · rw [hcPrev_zero_of_k0 hk0]; simp
    · congr 1
      dsimp only [Wprev, outerWaveVal, projWave]
      rw [huPrev_def]
      have hpar : (k + 1) % 2 = (k - 1) % 2 := by omega_step
      rw [hpar]
  have hnxt_comb_err :
      |outerWaveVal (k + 1) nxtL s -
        (((invKp1 : ℝ) / (2 : ℝ) ^ 112) * UphiR - ((cPrev : ℝ) / (2 : ℝ) ^ 112) * Wprev)| ≤
      721 / (2 : ℝ) ^ 112 := by
    have h1 : ((invKp1 : ℝ) / (2 : ℝ) ^ 112) * UphiR - ((cPrev : ℝ) / (2 : ℝ) ^ 112) * Wprev =
        projWave (k + 1) (evalLaurentOuterC 720 uComb s / ((2 : ℂ) ^ 112)) := by
      rw [huComb_eval, projWave_sub, projWave_ofReal_mul, projWave_ofReal_mul, hproj_prev_mul]
    rw [h1]; dsimp only [outerWaveVal]
    rw [← projWave_sub]
    exact (abs_projWave_le (k + 1) _).trans (hround_nxt s)
  have hinv_diff : |(invKp1 : ℝ) / (2 : ℝ) ^ 112 - 1 / √((k + 1 : ℕ) : ℝ)| ≤
      1 / (2 : ℝ) ^ 112 := by
    have h1 := hwit_b.1
    have h2 := hwit_b.2.1
    rw [show ((invKp1 + 1 : ℕ) : ℝ) = (invKp1 : ℝ) + 1 by push_cast; rfl, add_div] at h2
    rw [abs_le]; constructor <;> linarith
  have hcPrev_diff : |(cPrev : ℝ) / (2 : ℝ) ^ 112 - √((k : ℝ) / ((k + 1 : ℕ) : ℝ))| ≤
      1 / (2 : ℝ) ^ 112 := by
    have h1 := hwit_b.2.2.1
    have h2 := hwit_b.2.2.2.1
    rw [show ((cPrev + 1 : ℕ) : ℝ) = (cPrev : ℝ) + 1 by push_cast; rfl, add_div] at h2
    rw [abs_le]; constructor <;> linarith
  have hcoeff_err :
      |(((invKp1 : ℝ) / (2 : ℝ) ^ 112) * UphiR - ((cPrev : ℝ) / (2 : ℝ) ^ 112) * Wprev) -
        ((1 / √((k + 1 : ℕ) : ℝ)) * UphiR - √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Wprev)| ≤
      (((w1Uphi + st.w1Prev + sf - 1) >>> 112 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
    have hrew : (((invKp1 : ℝ) / (2 : ℝ) ^ 112) * UphiR - ((cPrev : ℝ) / (2 : ℝ) ^ 112) * Wprev) -
        ((1 / √((k + 1 : ℕ) : ℝ)) * UphiR - √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Wprev) =
        ((invKp1 : ℝ) / (2 : ℝ) ^ 112 - 1 / √((k + 1 : ℕ) : ℝ)) * UphiR -
        ((cPrev : ℝ) / (2 : ℝ) ^ 112 - √((k : ℝ) / ((k + 1 : ℕ) : ℝ))) * Wprev := by ring
    rw [hrew]
    have hterm1 : |((invKp1 : ℝ) / (2 : ℝ) ^ 112 - 1 / √((k + 1 : ℕ) : ℝ)) * UphiR| ≤
        (1 / (2 : ℝ) ^ 112) * ((w1Uphi : ℝ) / (2 : ℝ) ^ 112) := by
      rw [abs_mul]; exact mul_le_mul hinv_diff hUphiR_abs (abs_nonneg _) (by positivity)
    have hterm2 : |((cPrev : ℝ) / (2 : ℝ) ^ 112 - √((k : ℝ) / ((k + 1 : ℕ) : ℝ))) * Wprev| ≤
        (1 / (2 : ℝ) ^ 112) * ((st.w1Prev : ℝ) / (2 : ℝ) ^ 112) := by
      by_cases hk0 : k = 0
      · rw [hcPrev_zero_of_k0 hk0]; subst hk0; simp; positivity
      · have hwprev_bd := (hinv_s.2.1.resolve_left hk0).2
        rw [abs_mul]; exact mul_le_mul hcPrev_diff hwprev_bd (abs_nonneg _) (by positivity)
    refine ((abs_sub _ _).trans (add_le_add hterm1 hterm2)).trans ?_
    rw [Nat.shiftRight_eq_div_pow]
    have hceil : w1Uphi + st.w1Prev ≤ ((w1Uphi + st.w1Prev + sf - 1) / 2 ^ 112) * 2 ^ 112 := by
      dsimp only [sf]; exact le_div_ceil_shift112 (w1Uphi + st.w1Prev)
    have hsum_d : (1 / (2 : ℝ) ^ 112) * ((w1Uphi : ℝ) / (2 : ℝ) ^ 112) +
        (1 / (2 : ℝ) ^ 112) * ((st.w1Prev : ℝ) / (2 : ℝ) ^ 112) =
        ((w1Uphi + st.w1Prev : ℕ) : ℝ) / ((2 : ℝ) ^ 112 * (2 : ℝ) ^ 112) := by
      push_cast; ring
    rw [hsum_d, div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hceil :
      (w1Uphi + st.w1Prev) * 2 ^ 112 ≤ ((w1Uphi + st.w1Prev + sf - 1) / 2 ^ 112) * (2 ^ 112 * 2 ^ 112))
  have hinv_sqrt_le1 : 1 / √((k + 1 : ℕ) : ℝ) ≤ 1 := by
    rw [div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos k)
  have huphi_scaled_err :
      |((1 / √((k + 1 : ℕ) : ℝ)) * UphiR - √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Wprev) -
        ((1 / √((k + 1 : ℕ) : ℝ)) * (outerPeriodicShift s * Wk) -
          √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Wprev)| ≤
      ((((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
    have hrew : ((1 / √((k + 1 : ℕ) : ℝ)) * UphiR - √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Wprev) -
        ((1 / √((k + 1 : ℕ) : ℝ)) * (outerPeriodicShift s * Wk) -
          √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Wprev) =
        (1 / √((k + 1 : ℕ) : ℝ)) * (UphiR - outerPeriodicShift s * Wk) := by ring
    rw [hrew, abs_mul, abs_of_nonneg (by positivity)]
    calc (1 / √((k + 1 : ℕ) : ℝ)) * |UphiR - outerPeriodicShift s * Wk|
        ≤ 1 * |UphiR - outerPeriodicShift s * Wk| :=
          mul_le_mul_of_nonneg_right hinv_sqrt_le1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact hUphiR_err
  set eStep := outerWaveVal (k + 1) nxtL s -
    ((1 / √((k + 1 : ℕ) : ℝ)) * (outerPeriodicShift s * Wk) -
      √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Wprev)
  have heStep_bd : |eStep| ≤ (eStepPhi : ℝ) / (2 : ℝ) ^ 112 := by
    dsimp only [eStep]
    have h1 := (abs_sub_le (outerWaveVal (k + 1) nxtL s)
      (((invKp1 : ℝ) / (2 : ℝ) ^ 112) * UphiR - ((cPrev : ℝ) / (2 : ℝ) ^ 112) * Wprev) _).trans
      (add_le_add hnxt_comb_err
        ((abs_sub_le _ ((1 / √((k + 1 : ℕ) : ℝ)) * UphiR -
          √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Wprev) _).trans
          (add_le_add hcoeff_err huphi_scaled_err)))
    refine h1.trans ?_
    dsimp only [eStepPhi]; push_cast; linarith
  have hWk_abs : |Wk| ≤ (w1C : ℝ) / (2 : ℝ) ^ 112 := by
    dsimp only [Wk, outerWaveVal]
    rw [huAll_def]
    exact (abs_projWave_le k _).trans (hnorm_uAll_w1C s)
  have hdCurr_inv : 36 ≤ k ∨ 2 ≤ st.dCurr := hinv.2.2.1
  clear huphi_scaled_err hinv_sqrt_le1 hcoeff_err hcPrev_diff hinv_diff
    hnxt_comb_err hproj_prev_mul huComb_eval hUphiR_abs hUphiR_err hproj_target
    hprod_target_err targetProdC huAll_symC UphiR huUphi_norm huphi_prod_err
    htail_diff huP_eval hinv
    huAll_lt huAll_def huPrev_def huDU65_def hsym_mask_eq hsym_par_ok
    hnorm_uAll_w1C hcPrev_zero_of_k0 huP_limbs hcentralU_limb huTailLo_limb
    huTailHi_limb hsTL_sum hsTH_sum hround_uphi hw1Uphi_sum huComb_limbs hround_nxt
  set u := outerPeriodicShift s
  set dk := outerSignedErr k st.currL s
  set dprev := outerSignedErr (k - 1) st.prevL s
  set dnext := outerSignedErr (k + 1) nxtL s
  set rStep := √((k + 1 : ℕ) : ℝ) * eStep
  have hrec_err : √((k + 1 : ℕ) : ℝ) * dnext = u * dk - √(k : ℝ) * dprev + rStep := by
    have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hsqrt_ne : √((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hkp1_pos)
    have hsqrt_div : √((k + 1 : ℕ) : ℝ) * √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = √(k : ℝ) := by
      rw [Real.sqrt_div (Nat.cast_nonneg k)]; field_simp [hsqrt_ne]
    have hnorm_rec_all : √((k + 1 : ℕ) : ℝ) * normHermite (k + 1) u =
        u * normHermite k u - √(k : ℝ) * normHermite (k - 1) u := by
      cases k with
      | zero =>
          simp only [Nat.zero_add, Nat.cast_one, Real.sqrt_one, one_mul, Nat.cast_zero,
            Real.sqrt_zero, zero_mul, sub_zero]
          unfold normHermite; simp [realHermite_one, realHermite_zero]
      | succ m =>
          simpa [Nat.succ_sub_one, Nat.cast_succ, add_assoc, one_add_one_eq_two] using
            normHermite_rec m u
    have hexp_rec : √((k + 1 : ℕ) : ℝ) * (Real.exp (-u ^ 2 / 2) * normHermite (k + 1) u) =
        u * (Real.exp (-u ^ 2 / 2) * normHermite k u) -
          √(k : ℝ) * (Real.exp (-u ^ 2 / 2) * normHermite (k - 1) u) := by
      linear_combination Real.exp (-u ^ 2 / 2) * hnorm_rec_all
    have hwave_step : √((k + 1 : ℕ) : ℝ) * outerWaveVal (k + 1) nxtL s =
        u * Wk - √(k : ℝ) * Wprev + rStep := by
      have h1 : outerWaveVal (k + 1) nxtL s =
          (1 / √((k + 1 : ℕ) : ℝ)) * (u * Wk) -
            √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * Wprev + eStep := by
        dsimp only [eStep, u]; ring
      rw [h1, mul_add, mul_sub, ← mul_assoc, mul_one_div_cancel hsqrt_ne, one_mul,
        ← mul_assoc, hsqrt_div]
    dsimp only [dnext, dk, dprev, outerSignedErr, Wk, Wprev, u] at hwave_step hexp_rec ⊢
    linarith
  have hrStep_bd : |rStep| ≤ (rk : ℝ) / (2 : ℝ) ^ 112 := by
    dsimp only [rStep]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hmul := mul_le_mul hwit_b.2.2.2.2.1 heStep_bd (abs_nonneg _) (by positivity)
    refine hmul.trans ?_
    dsimp only [rk]; rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hceil : sqrtKp1Hi * eStepPhi ≤ ((sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) / 2 ^ 20) * 2 ^ 20 := by
      exact le_div_ceil_shift20 (sqrtKp1Hi * eStepPhi)
    exact_mod_cast (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hceil :
      (sqrtKp1Hi * eStepPhi) * 2 ^ 112 ≤ ((sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) / 2 ^ 20) * (2 ^ 20 * 2 ^ 112))
  have hdnext_all : |dnext| ≤ (dNext : ℝ) / (2 : ℝ) ^ 112 := by
    by_cases h36 : k + 1 ≤ 36
    · dsimp only [dNext]; rw [if_pos h36]
      have hdCurr2 : 2 ≤ st.dCurr := hdCurr_inv.resolve_left (by omega)
      have haux := hwit_b.2.2.2.2.2; rw [if_pos h36] at haux
      have hu_543 : |u| ≤ 543 / 100 := abs_outerPeriodicShift_le s
      have hdprev_bd : √(k : ℝ) * |dprev| ≤
          ((((aux1 * st.dPrev) >>> 20 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ 112 := by
        by_cases hk0 : k = 0
        · subst hk0; simp; positivity
        · have hdp := (hinv_s.2.1.resolve_left hk0).1
          have hm := mul_le_mul haux.1 hdp (abs_nonneg _) (by positivity)
          refine hm.trans ?_
          rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm,
            div_le_div_iff₀ (by positivity) (by positivity)]
          have hdiv : aux1 * st.dPrev < ((aux1 * st.dPrev) / 2 ^ 20 + 1) * 2 ^ 20 := by
            have hdm := Nat.div_add_mod (aux1 * st.dPrev) (2 ^ 20)
            have hlt := Nat.mod_lt (aux1 * st.dPrev) (by decide : 0 < 2 ^ 20)
            omega
          have hnat : (aux1 * st.dPrev) * 2 ^ 112 ≤ ((aux1 * st.dPrev) / 2 ^ 20 + 1) * (2 ^ 20 * 2 ^ 112) := by
            rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hdiv.le
          simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat] using
            (Nat.cast_le (α := ℝ)).mpr hnat
      have hnum_bd : |√((k + 1 : ℕ) : ℝ) * dnext| ≤
          ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
        rw [hrec_err]
        have hudk : |u * dk| ≤ (543 / 100 : ℝ) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) := by
          rw [abs_mul]; exact mul_le_mul hu_543 hinv_s.1 (abs_nonneg _) (by positivity)
        have hsqdp : |√(k : ℝ) * dprev| ≤
            ((((aux1 * st.dPrev) >>> 20 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ 112 := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hdprev_bd
        have h1 : |u * dk - √(k : ℝ) * dprev + rStep| ≤
            (543 / 100 : ℝ) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) +
              ((((aux1 * st.dPrev) >>> 20 : ℕ) : ℝ) + 1) / (2 : ℝ) ^ 112 +
              (rk : ℝ) / (2 : ℝ) ^ 112 :=
          (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hudk hsqdp)) hrStep_bd)
        have hd2_r : (2 : ℝ) ≤ (st.dCurr : ℝ) := by exact_mod_cast hdCurr2
        have hnum_lin :
            (543 / 100 : ℝ) * (st.dCurr : ℝ) + ((((aux1 * st.dPrev) >>> 20 : ℕ) : ℝ) + 1) + (rk : ℝ) ≤
              ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk : ℕ) : ℝ) := by
          push_cast; linarith
        refine (h1.trans_eq ?_).trans (div_le_div_of_nonneg_right hnum_lin (by positivity))
        set B : ℝ := (2 : ℝ) ^ 112; clear_value B
        simp only [div_eq_mul_inv]; ring
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hnum_bd
      have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hdnext_div : |dnext| ≤
          (((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk : ℕ) : ℝ) / (2 : ℝ) ^ 112) *
            (1 / √((k + 1 : ℕ) : ℝ)) := by
        rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hkp1_pos), mul_comm]
        exact hnum_bd
      refine (hdnext_div.trans (mul_le_mul_of_nonneg_left haux.2 (by positivity))).trans ?_
      set M := 6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk
      rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hceil : M * aux2 ≤ ((M * aux2 + (1 <<< 20) - 1) / 2 ^ 20) * 2 ^ 20 :=
        le_div_ceil_shift20 (M * aux2)
      have hnat : (M * aux2) * 2 ^ 112 ≤ ((M * aux2 + (1 <<< 20) - 1) / 2 ^ 20) * (2 ^ 112 * 2 ^ 20) := by
        rw [mul_comm (2 ^ 112) (2 ^ 20), ← mul_assoc]; exact Nat.mul_le_mul_right _ hceil
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr hnat
    · dsimp only [dNext]; rw [if_neg h36]
      have hk36 : 36 ≤ k := by omega
      have hW := (hinv_s.2.2).resolve_left (by omega)
      have haux := hwit_b.2.2.2.2.2; rw [if_neg h36] at haux
      have hturan := (turanHermiteEnergy_rational_step hk36 (abs_outerPeriodicShift_le_six s)
        (by positivity : (0 : ℝ) ≤ (st.bTuran : ℝ) / (2 : ℝ) ^ 112)
        (by positivity : (0 : ℝ) ≤ (rk : ℝ) / (2 : ℝ) ^ 112)
        (by simpa using hrec_err) hrStep_bd hW).1
      have hdnext_abs : |dnext| ≤
          √(2 / ((k + 1 : ℕ) : ℝ)) * (((st.bTuran + 3 * rk : ℕ) : ℝ) / (2 : ℝ) ^ 112) := by
        rw [← Real.sqrt_sq (abs_nonneg dnext), sq_abs,
          ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ((st.bTuran + 3 * rk : ℕ) : ℝ) / (2 : ℝ) ^ 112),
          ← Real.sqrt_mul (by positivity)]
        refine Real.sqrt_le_sqrt (hturan.trans_eq ?_)
        set B : ℝ := (2 : ℝ) ^ 112; clear_value B
        push_cast; simp only [div_eq_mul_inv]; ring
      refine (hdnext_abs.trans (mul_le_mul_of_nonneg_right haux (by positivity))).trans ?_
      set bP := st.bTuran + 3 * rk
      rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hceil : aux1 * bP ≤ ((aux1 * bP + (1 <<< 20) - 1) / 2 ^ 20) * 2 ^ 20 :=
        le_div_ceil_shift20 (aux1 * bP)
      have hnat : (aux1 * bP) * 2 ^ 112 ≤ ((aux1 * bP + (1 <<< 20) - 1) / 2 ^ 20) * (2 ^ 20 * 2 ^ 112) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hceil
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
        (Nat.cast_le (α := ℝ)).mpr hnat
  refine ⟨hdnext_all, Or.inr ⟨by simpa [Nat.add_sub_cancel] using hinv_s.1,
    by simpa [Nat.add_sub_cancel] using hWk_abs⟩, ?_⟩
  by_cases hlt36 : k + 1 < 36
  · exact Or.inl hlt36
  · right
    rw [Nat.add_sub_cancel]
    by_cases heq36 : k + 1 = 36
    · have hle36 : k + 1 ≤ 36 := le_of_eq heq36
      have heq36_b : (k + 1 == 36) = true := beq_iff_eq.mpr heq36
      dsimp only [bTuran']; rw [if_pos hle36, if_pos heq36_b]
      have hdk_eq : outerSignedErr k st.currL s = dk := rfl
      rw [hdk_eq, heq36]; unfold turanHermiteEnergy
      have hsqrt36 : √((36 : ℕ) : ℝ) = 6 := by
        rw [show ((36 : ℕ) : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hu6 : |u| ≤ 6 := abs_outerPeriodicShift_le_six s
      have hcross : -(u * √((36 : ℕ) : ℝ) * dnext * dk) ≤ 36 * |dnext| * |dk| := by
        calc -(u * √((36 : ℕ) : ℝ) * dnext * dk)
            ≤ |u * √((36 : ℕ) : ℝ) * dnext * dk| := neg_le_abs _
          _ = |u| * (√((36 : ℕ) : ℝ) * |dnext| * |dk|) := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; ring
          _ ≤ 6 * (6 * |dnext| * |dk|) := by
              rw [hsqrt36]
              exact mul_le_mul_of_nonneg_right hu6 (by positivity)
          _ = 36 * |dnext| * |dk| := by ring
      set X : ℝ := (dNext : ℝ) / (2 : ℝ) ^ 112
      set Y : ℝ := (st.dCurr : ℝ) / (2 : ℝ) ^ 112
      have hX_nn : 0 ≤ X := by positivity
      have hY_nn : 0 ≤ Y := by positivity
      have hsq1 : dnext ^ 2 ≤ X ^ 2 := by
        rw [← sq_abs dnext]; exact pow_le_pow_left₀ (abs_nonneg _) hdnext_all 2
      have hsq2 : dk ^ 2 ≤ Y ^ 2 := by
        rw [← sq_abs dk]; exact pow_le_pow_left₀ (abs_nonneg _) hinv_s.1 2
      have hprod12 : |dnext| * |dk| ≤ X * Y :=
        mul_le_mul hdnext_all hinv_s.1 (abs_nonneg _) hX_nn
      have hadd_div : ((7 * dNext + 6 * st.dCurr : ℕ) : ℝ) / (2 : ℝ) ^ 112 = 7 * X + 6 * Y := by
        dsimp only [X, Y]; push_cast
        set B : ℝ := (2 : ℝ) ^ 112; clear_value B
        simp only [div_eq_mul_inv]; ring
      rw [hadd_div]
      clear_value X Y dnext dk
      have h1 : (((36 : ℕ) : ℝ) + 1) * dnext ^ 2 - u * √((36 : ℕ) : ℝ) * dnext * dk +
          ((36 : ℕ) : ℝ) * dk ^ 2 ≤ 37 * X ^ 2 + 36 * X * Y + 36 * Y ^ 2 := by
        rw [show ((36 : ℕ) : ℝ) = 36 by norm_num] at hcross ⊢
        linarith
      have h2 : 37 * X ^ 2 + 36 * X * Y + 36 * Y ^ 2 ≤ (7 * X + 6 * Y) ^ 2 := by
        have : 0 ≤ 12 * X ^ 2 + 48 * X * Y := by positivity
        linarith [show (7 * X + 6 * Y) ^ 2 - (37 * X ^ 2 + 36 * X * Y + 36 * Y ^ 2) =
          12 * X ^ 2 + 48 * X * Y by ring]
      exact h1.trans h2
    · have hnot36 : ¬ (k + 1 ≤ 36) := by omega
      have hk36 : 36 ≤ k := by omega
      dsimp only [bTuran']; rw [if_neg hnot36]
      have hW := (hinv_s.2.2).resolve_left (by omega)
      have hturan2 := (turanHermiteEnergy_rational_step hk36 (abs_outerPeriodicShift_le_six s)
        (by positivity : (0 : ℝ) ≤ (st.bTuran : ℝ) / (2 : ℝ) ^ 112)
        (by positivity : (0 : ℝ) ≤ (rk : ℝ) / (2 : ℝ) ^ 112)
        (by simpa using hrec_err) hrStep_bd hW).2
      exact le_trans (by simpa using hturan2)
        (pow_le_pow_left₀ (by positivity) (turan_step_ceil_bound k st.bTuran rk) 2)

lemma outerRecStep_invariant_ctx {ctx : OuterRecContext} (hctx : IsStdOuterRecContext ctx)
    (k : ℕ) (hk : k < 2942)
    (st : OuterRecState) (hinv : outerRecInvariant k st)
    (hsym_ok :
      let uAll := (st.currL + ctx.biasL) &&& ctx.maskL
      let uPos := uAll >>> (720 * 256)
      let rawPosSum := swarSumAbsCPS ctx.spec721 uPos (fun _ s => s)
      (uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1) == uAll) = true ∧
      (swarSumAbsCPS ctx.spec721 uPos (fun g _ => g)) = true ∧
      (rawPosSum < 1 <<< 120) ∧
      (if k % 2 == 0 then applyRevSteps256 mkRev2048Steps256 uAll == uAll
       else (uAll + applyRevSteps256 mkRev2048Steps256 uAll) ==
         repLimbMaskStrict 1441 256 (1 <<< 255)) = true)
    (hnorm_uAll : ∀ s : ℝ,
      let uAll := (st.currL + ctx.biasL) &&& ctx.maskL
      let uPos := uAll >>> (720 * 256)
      let rawPosSum := swarSumAbsCPS ctx.spec721 uPos (fun _ s => s)
      let c0U := uPos &&& ((1 <<< 256) - 1)
      let c0Abs := if decide (c0U < 1 <<< 254) then (1 <<< 254) - c0U else c0U - (1 <<< 254)
      let w1C := 2 * rawPosSum - c0Abs
      ‖evalLaurentOuterC 720 uAll s‖ ≤ (w1C : ℝ) / (2 : ℝ) ^ 112)
    (sumSq' : ℕ) (gOkPos gDotOk gOkDiff : Bool)
    (st' : OuterRecState)
    (hst'_def :
      let sf := 1 <<< 112
      let uAll := (st.currL + ctx.biasL) &&& ctx.maskL
      let uPos := uAll >>> (720 * 256)
      let rawPosSum := swarSumAbsCPS ctx.spec721 uPos (fun _ s => s)
      let c0U := uPos &&& ((1 <<< 256) - 1)
      let c0Abs := if decide (c0U < 1 <<< 254) then (1 <<< 254) - c0U else c0U - (1 <<< 254)
      let w1C := 2 * rawPosSum - c0Abs
      let wit := (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0)
      let invKp1 := wit.1
      let cPrev := wit.2.1
      let sqrtKp1Hi := wit.2.2.1
      let aux1 := wit.2.2.2.1
      let aux2 := wit.2.2.2.2
      let currP := (uAll + ctx.modP - ctx.biasL) &&& ctx.maskP
      let multU := if k % 2 == 1 then ctx.negDUP else ctx.dUP
      let rawP := (multU * currP) &&& ctx.maskP
      let uP := (rawP + ctx.biasP) &&& ctx.maskP
      let uTailLo := uP &&& ctx.mask32
      let uTailHi := uP >>> ((32 + 1441) * 256)
      let gTL := swarSumAbsCPS ctx.spec32 uTailLo (fun g _ => g)
      let sTL := swarSumAbsCPS ctx.spec32 uTailLo (fun _ s => s)
      let gTH := swarSumAbsCPS ctx.spec32 uTailHi (fun g _ => g)
      let sTH := swarSumAbsCPS ctx.spec32 uTailHi (fun _ s => s)
      let tailErrSf := (sTL + sTH + sf - 1) >>> 112
      let centralU := (uP >>> (32 * 256)) &&& ctx.maskL
      let uphiSh := ((centralU + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
      let uphiL := (uphiSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
      let eMul := tailErrSf + 721
      let combMod := (uphiL * invKp1 + (ctx.modL - ((st.prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL
      let uComb := (combMod + ctx.biasL) &&& ctx.maskL
      let nxtSh := ((uComb + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
      let nxtL := (nxtSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
      let w1Uphi := ((ctx.w1DU * w1C + sf - 1) >>> 112) + eMul
      let eStepPhi := ((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul +
        ((w1Uphi + st.w1Prev + sf - 1) >>> 112) + 721
      let rk := (sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) >>> 20
      let dNext :=
        if k + 1 ≤ 36 then
          ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 + (1 <<< 20) - 1) >>> 20
        else
          (aux1 * (st.bTuran + 3 * rk) + (1 <<< 20) - 1) >>> 20
      let bTuran' :=
        if k + 1 ≤ 36 then
          if k + 1 == 36 then 7 * dNext + 6 * st.dCurr else st.bTuran
        else
          ((k + 2) * (st.bTuran + 3 * rk) + k) / (k + 1)
      st' = {
        currL   := nxtL
        prevL   := st.currL
        w1Prev  := w1C
        dCurr   := dNext
        dPrev   := st.dCurr
        bTuran  := bTuran'
        sumSq64 := sumSq'
        guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff && (gTL && gTH)
      })
    (hst'_guard : st'.guardOk = true) :
    outerRecInvariant (k + 1) st' := by
  set sf : ℕ := 1 <<< 112
  set uAll := (st.currL + ctx.biasL) &&& ctx.maskL
  set uPos := uAll >>> (720 * 256)
  set rawPosSum := swarSumAbsCPS ctx.spec721 uPos (fun _ s => s)
  set c0U := uPos &&& ((1 <<< 256) - 1)
  set c0Abs := if decide (c0U < 1 <<< 254) then (1 <<< 254) - c0U else c0U - (1 <<< 254)
  set w1C := 2 * rawPosSum - c0Abs
  set wit := (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0)
  set invKp1 := wit.1
  set cPrev := wit.2.1
  set sqrtKp1Hi := wit.2.2.1
  set aux1 := wit.2.2.2.1
  set aux2 := wit.2.2.2.2
  set currP := (uAll + ctx.modP - ctx.biasL) &&& ctx.maskP
  set multU := if k % 2 == 1 then ctx.negDUP else ctx.dUP
  set rawP := (multU * currP) &&& ctx.maskP
  set uP := (rawP + ctx.biasP) &&& ctx.maskP
  set uTailLo := uP &&& ctx.mask32
  set uTailHi := uP >>> ((32 + 1441) * 256)
  set gTL := swarSumAbsCPS ctx.spec32 uTailLo (fun g _ => g)
  set sTL := swarSumAbsCPS ctx.spec32 uTailLo (fun _ s => s)
  set gTH := swarSumAbsCPS ctx.spec32 uTailHi (fun g _ => g)
  set sTH := swarSumAbsCPS ctx.spec32 uTailHi (fun _ s => s)
  set tailErrSf := (sTL + sTH + sf - 1) >>> 112
  set centralU := (uP >>> (32 * 256)) &&& ctx.maskL
  set uphiSh := ((centralU + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
  set uphiL := (uphiSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
  set eMul := tailErrSf + 721
  set combMod := (uphiL * invKp1 + (ctx.modL - ((st.prevL * cPrev) &&& ctx.maskL))) &&& ctx.maskL
  set uComb := (combMod + ctx.biasL) &&& ctx.maskL
  set nxtSh := ((uComb + ctx.rHalfL) >>> 112) &&& ctx.kShiftL
  set nxtL := (nxtSh + ctx.modL - ctx.bAfterL) &&& ctx.maskL
  set w1Uphi := ((ctx.w1DU * w1C + sf - 1) >>> 112) + eMul
  set eStepPhi := ((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul +
    ((w1Uphi + st.w1Prev + sf - 1) >>> 112) + 721
  set rk := (sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) >>> 20
  set dNext :=
    if k + 1 ≤ 36 then
      ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 + (1 <<< 20) - 1) >>> 20
    else
      (aux1 * (st.bTuran + 3 * rk) + (1 <<< 20) - 1) >>> 20
  set bTuran' :=
    if k + 1 ≤ 36 then
      if k + 1 == 36 then 7 * dNext + 6 * st.dCurr else st.bTuran
    else
      ((k + 2) * (st.bTuran + 3 * rk) + k) / (k + 1)
  have hst'_eq : st' = {
      currL   := nxtL
      prevL   := st.currL
      w1Prev  := w1C
      dCurr   := dNext
      dPrev   := st.dCurr
      bTuran  := bTuran'
      sumSq64 := sumSq'
      guardOk := st.guardOk && gOkPos && gDotOk && gOkDiff && (gTL && gTH)
    } := hst'_def
  clear hst'_def
  have hg_tails : gTL = true ∧ gTH = true := by
    have hg := hst'_guard
    rw [hst'_eq] at hg
    simp only [Bool.and_eq_true] at hg
    exact hg.2
  have hw1C_lt : w1C < 2 ^ 121 := by
    have hraw : rawPosSum < 2 ^ 120 := by
      have h : rawPosSum < 1 <<< 120 := hsym_ok.2.2.1
      rwa [Nat.shiftLeft_eq, one_mul] at h
    dsimp only [w1C]; omega_step
  have huAll_lt : uAll < 2 ^ (1441 * 256) := by
    dsimp (config := { proj := false }) only [uAll]
    rw [hctx.maskL, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have huAll_def : unbiasTwosOuter 720 st.currL = uAll := by
    dsimp only [uAll, unbiasTwosOuter]
    rw [hctx.biasL, hctx.maskL, show 2 * 720 + 1 = 1441 from rfl]
  have hpos_limb : ∀ j < 721, biasedLimbOuter uPos j = biasedLimbOuter uAll (720 + j) := by
    intro j _
    dsimp only [biasedLimbOuter, uPos, natLimb]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, show 720 * 256 + j * 256 = (720 + j) * 256 by ring]
  obtain ⟨_, hsum_pos⟩ := swarSumAbsCPS_ctx721_sound hctx uPos hsym_ok.2.1
  have hc0_natAbs : (biasedLimbOuter uAll 720).natAbs = c0Abs := by
    have h720 : natLimb 256 uAll 720 = c0U := by
      dsimp only [c0U, uPos, natLimb]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    dsimp only [c0Abs, biasedLimbOuter]; rw [h720]
    split_ifs with hlt
    · simp only [decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hlt ⊢; omega_step
    · simp only [decide_eq_true_eq, not_lt, Nat.shiftLeft_eq, one_mul] at hlt ⊢; omega_step
  have hw1_uAll : (∑ i ∈ Finset.range 1441, (biasedLimbOuter uAll i).natAbs) = w1C :=
    hw1_uAll_of_sym k uAll uPos rawPosSum c0Abs w1C rfl huAll_lt hpos_limb hsum_pos hc0_natAbs
      hsym_ok.1 hsym_ok.2.2.2
  have hwit_b :
      (invKp1 : ℝ) / (2 : ℝ) ^ 112 ≤ 1 / √((k + 1 : ℕ) : ℝ) ∧
      1 / √((k + 1 : ℕ) : ℝ) ≤ ((invKp1 + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112 ∧
      (cPrev : ℝ) / (2 : ℝ) ^ 112 ≤ √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ∧
      √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ ((cPrev + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 112 ∧
      √((k + 1 : ℕ) : ℝ) ≤ (sqrtKp1Hi : ℝ) / (2 : ℝ) ^ 20 ∧
      (if k + 1 ≤ 36 then
        √(k : ℝ) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20 ∧ 1 / √((k + 1 : ℕ) : ℝ) ≤ (aux2 : ℝ) / (2 : ℝ) ^ 20
       else √(2 / ((k + 1 : ℕ) : ℝ)) ≤ (aux1 : ℝ) / (2 : ℝ) ^ 20) := by
    have hb := outerRecStepWitnesses_bounds hk
    rcases hw : (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0) with ⟨i1, c1, s1, a1, a2⟩
    have hi1 : invKp1 = i1 := by dsimp only [invKp1, wit]; rw [hw]
    have hc1 : cPrev = c1 := by dsimp only [cPrev, wit]; rw [hw]
    have hs1 : sqrtKp1Hi = s1 := by dsimp only [sqrtKp1Hi, wit]; rw [hw]
    have ha1 : aux1 = a1 := by dsimp only [aux1, wit]; rw [hw]
    have ha2 : aux2 = a2 := by dsimp only [aux2, wit]; rw [hw]
    rw [hw] at hb; simpa [hi1, hc1, hs1, ha1, ha2] using hb
  have hdNext_ge2 : 36 ≤ k + 1 ∨ 2 ≤ st'.dCurr := by
    by_cases h36 : 36 ≤ k + 1
    · exact Or.inl h36
    · right
      rw [hst'_eq]; dsimp only
      have hk_lt36 : k < 36 := by omega_step
      have hkp1_le36 : k + 1 ≤ 36 := by omega_step
      have hdCurr2 : 2 ≤ st.dCurr := (hinv.2.2.1).resolve_left (by omega_step)
      have haux2_bd : 1 / √((k + 1 : ℕ) : ℝ) ≤ (aux2 : ℝ) / (2 : ℝ) ^ 20 := by
        have h := hwit_b.2.2.2.2.2; rw [if_pos hkp1_le36] at h; exact h.2
      have hsqrt_le6 : √((k + 1 : ℕ) : ℝ) ≤ 6 := by
        have h6 : (6 : ℝ) = √36 := by
          rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h6]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hkp1_le36)
      have h6_aux2 : 2 ^ 20 ≤ 6 * aux2 := by
        have h1 : (1 / 6 : ℝ) ≤ 1 / √((k + 1 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le6
        have h2 : (2 : ℝ) ^ 20 ≤ 6 * (aux2 : ℝ) := by
          have := h1.trans haux2_bd
          rw [div_le_div_iff₀ (by norm_num) (by positivity)] at this; linarith
        exact_mod_cast h2
      dsimp only [dNext]; rw [if_pos hkp1_le36, Nat.shiftRight_eq_div_pow]
      have hmul_ge : 2 * 2 ^ 20 ≤
          (6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 + (1 <<< 20) - 1 := by
        have h1 : 2 * 2 ^ 20 ≤ 6 * st.dCurr * aux2 := by
          calc 2 * 2 ^ 20 ≤ 2 * (6 * aux2) := Nat.mul_le_mul_left 2 h6_aux2
            _ = (6 * 2) * aux2 := by ring
            _ ≤ (6 * st.dCurr) * aux2 := Nat.mul_le_mul_right aux2 (Nat.mul_le_mul_left 6 hdCurr2)
        have h2 : 6 * st.dCurr * aux2 ≤ (6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 :=
          Nat.mul_le_mul_right aux2 (by omega_step)
        omega_step
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul_ge
  -- Prove the 1505-limb Cauchy product & window truncation `uP -> uphiL` and linear combination `uComb -> nxtL`
  set uDU65 := unbiasTwosOuter 32 ctx.dU65
  have hw1DU_eq : (∑ i ∈ Finset.range 65, (biasedLimbOuter uDU65 i).natAbs) = ctx.w1DU := by
    have hsw : swarGuardOk (mkSwarSumSpec 65 256 254 11) uDU65 = true ∧
        swarSumAbs (mkSwarSumSpec 65 256 254 11) uDU65 = ctx.w1DU := by
      dsimp (config := { proj := false }) only [uDU65]
      rw [hctx.dU65, hctx.w1DU]
      exact ⟨outerDU_swar_ok.1, outerDU_swar_ok.2.1⟩
    obtain ⟨_, hsum⟩ := swarSumAbs_sound 65 256 254 11 uDU65
      (by decide) (by decide) (by decide) (by decide) (by decide) hsw.1
    rw [← hsw.2, hsum]; rfl
  have hw1DU_lt : ctx.w1DU < 2 ^ 116 := by
    rw [hctx.w1DU]; exact outerDU_w1_lt_2_116
  have hprod_bound : ctx.w1DU * w1C < 2 ^ 237 := by
    calc ctx.w1DU * w1C < 2 ^ 116 * 2 ^ 121 :=
        Nat.mul_lt_mul_of_lt_of_le hw1DU_lt (le_of_lt hw1C_lt) (by positivity)
      _ = 2 ^ 237 := by norm_num
  have huP_limbs : ∀ m < 1505,
      biasedLimbOuter uP m =
        ∑ ij ∈ (Finset.range 65 ×ˢ Finset.range 1441).filter (fun ij => ij.1 + ij.2 = m),
          (if k % 2 == 1 then -1 else 1) *
            biasedLimbOuter uDU65 ij.1 * biasedLimbOuter uAll ij.2 := by
    have hpa0_dvd := unbiasTwosOuter_sub_bias_dvd 32 1505 ctx.dU65 (by decide) (by decide)
    dsimp only at hpa0_dvd
    have hdUP_eq : ctx.dUP =
        (uDU65 + (1 <<< (1505 * 256)) - repLimbMaskStrict 65 256 (1 <<< 254)) &&&
          ((1 <<< (1505 * 256)) - 1) := by
      dsimp (config := { proj := false }) only [uDU65, unbiasTwosOuter]
      rw [hctx.dUP, hctx.dU65]
    rw [show 2 * 32 + 1 = 65 from rfl, show unbiasTwosOuter 32 ctx.dU65 = uDU65 from rfl,
      ← hdUP_eq] at hpa0_dvd
    have hmultU_dvd : (((2 ^ (1505 * 256) : ℕ) : ℤ)) ∣
        ((multU : ℤ) - ∑ i ∈ Finset.range 65,
          ((if k % 2 == 1 then -1 else 1) * biasedLimbOuter uDU65 i) * ((2 ^ 256 : ℕ) : ℤ) ^ i) := by
      dsimp only [multU]
      split_ifs with hodd
      · have hdUP_lt : ctx.dUP < 2 ^ (1505 * 256) := by
          rw [hdUP_eq]
          simp (config := { zeta := false }) only [Nat.shiftLeft_eq, one_mul]
          rw [nat_and_two_pow_sub_one]
          exact Nat.mod_lt _ (by positivity)
        have hneg_mod : ((ctx.negDUP : ℤ)) ≡ -(ctx.dUP : ℤ) [ZMOD ((2 ^ (1505 * 256) : ℕ) : ℤ)] := by
          rw [hctx.negDUP]
          simp (config := { zeta := false }) only [Nat.shiftLeft_eq, one_mul]
          rw [nat_and_two_pow_sub_one]
          generalize 2 ^ (1505 * 256) = MP at hdUP_lt ⊢
          rw [Int.natCast_emod, Nat.cast_sub hdUP_lt.le]
          exact (Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
        have hsum_neg :
            (∑ i ∈ Finset.range 65, ((-1 : ℤ) * biasedLimbOuter uDU65 i) *
              ((2 ^ 256 : ℕ) : ℤ) ^ i) =
            -(∑ i ∈ Finset.range 65, biasedLimbOuter uDU65 i * ((2 ^ 256 : ℕ) : ℤ) ^ i) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_neg, sub_neg_eq_add]
        have hcomb := dvd_sub (Int.modEq_iff_dvd.mp hneg_mod.symm) hpa0_dvd
        have heq_sub :
            ((ctx.negDUP : ℤ) - -(ctx.dUP : ℤ)) -
              ((ctx.dUP : ℤ) - ∑ i ∈ Finset.range 65, biasedLimbOuter uDU65 i * ((2 ^ 256 : ℕ) : ℤ) ^ i) =
            (ctx.negDUP : ℤ) + ∑ i ∈ Finset.range 65, biasedLimbOuter uDU65 i * ((2 ^ 256 : ℕ) : ℤ) ^ i := by
          ring
        rwa [heq_sub] at hcomb
      · have h1 :
            (∑ i ∈ Finset.range 65, (1 * biasedLimbOuter uDU65 i) * ((2 ^ 256 : ℕ) : ℤ) ^ i) =
            ∑ i ∈ Finset.range 65, biasedLimbOuter uDU65 i * ((2 ^ 256 : ℕ) : ℤ) ^ i :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [h1]; exact hpa0_dvd
    have hcurrP_dvd : (((2 ^ (1505 * 256) : ℕ) : ℤ)) ∣
        ((currP : ℤ) - ∑ j ∈ Finset.range 1441,
          biasedLimbOuter uAll j * ((2 ^ 256 : ℕ) : ℤ) ^ j) := by
      have hcurrP_eq : currP =
          (unbiasTwosOuter 720 st.currL + (1 <<< (1505 * 256)) -
            repLimbMaskStrict (2 * 720 + 1) 256 (1 <<< 254)) &&& ((1 <<< (1505 * 256)) - 1) := by
        dsimp only [currP]
        rw [← huAll_def, hctx.modP, hctx.biasL, hctx.maskP]
      have hdvd_c := unbiasTwosOuter_sub_bias_dvd 720 1505 st.currL (by decide) (by decide)
      try dsimp only at hdvd_c
      rw [← hcurrP_eq, huAll_def, show 2 * 720 + 1 = 1441 from rfl] at hdvd_c
      exact hdvd_c
    have hca_lt : ∀ m < 1505,
        |∑ ij ∈ (Finset.range 65 ×ˢ Finset.range 1441).filter (fun ij => ij.1 + ij.2 = m),
          ((if k % 2 == 1 then -1 else 1) * biasedLimbOuter uDU65 ij.1) *
            biasedLimbOuter uAll ij.2| < (2 ^ 254 : ℤ) := by
      intro m _
      refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
      have hle :
          (∑ ij ∈ (Finset.range 65 ×ˢ Finset.range 1441).filter (fun ij => ij.1 + ij.2 = m),
            |((if k % 2 == 1 then -1 else 1) * biasedLimbOuter uDU65 ij.1) *
              biasedLimbOuter uAll ij.2|) ≤
          ((ctx.w1DU * w1C : ℕ) : ℤ) := by
        rw [Nat.cast_mul, ← hw1DU_eq, ← hw1_uAll, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_product']
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => abs_nonneg _)).trans_eq ?_
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [abs_mul, abs_mul, show |(if k % 2 == 1 then (-1 : ℤ) else 1)| = 1 by split_ifs <;> simp,
          one_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      exact hle.trans_lt (by exact_mod_cast hprod_bound.trans (by decide : 2 ^ 237 < 2 ^ 254))
    intro m hm
    have hmul := biasedRadixMul_limb_eq 256 254 65 1441 (by decide) (by decide) (by decide)
      (by decide) (by decide) multU currP
      (fun i => (if k % 2 == 1 then -1 else 1) * biasedLimbOuter uDU65 i)
      (fun j => biasedLimbOuter uAll j) hmultU_dvd hcurrP_dvd hca_lt m hm
    have huP_def : uP = (((multU * currP) &&& (2 ^ ((65 + 1441 - 1) * 256) - 1)) +
        repLimbMask (65 + 1441 - 1) 256 (2 ^ 254)) &&& (2 ^ ((65 + 1441 - 1) * 256) - 1) := by
      dsimp (config := { proj := false }) only [uP, rawP]
      rw [hctx.biasP, hctx.maskP, repLimbMaskStrict_eq, show 65 + 1441 - 1 = 1505 from rfl]
      simp (config := { zeta := false }) only [Nat.shiftLeft_eq, one_mul]
    rw [biasedLimbOuter, huP_def, ← hmul]
    push_cast; rfl
  have huP_abs_le : ∀ m < 1505, (biasedLimbOuter uP m).natAbs ≤ ctx.w1DU * w1C := by
    intro m hm
    have h1 : ((biasedLimbOuter uP m).natAbs : ℤ) ≤ ((ctx.w1DU * w1C : ℕ) : ℤ) := by
      rw [← Int.abs_eq_natAbs, huP_limbs m hm]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      rw [Nat.cast_mul, ← hw1DU_eq, ← hw1_uAll, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun _ _ _ => abs_nonneg _)).trans_eq ?_
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [abs_mul, abs_mul, show |(if k % 2 == 1 then (-1 : ℤ) else 1)| = 1 by split_ifs <;> simp,
        one_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast h1
  have huP_sum_le : (∑ m ∈ Finset.range 1505, (biasedLimbOuter uP m).natAbs) ≤ ctx.w1DU * w1C := by
    have h1 : ((∑ m ∈ Finset.range 1505, (biasedLimbOuter uP m).natAbs : ℕ) : ℤ) ≤
        ((ctx.w1DU * w1C : ℕ) : ℤ) := by
      rw [Nat.cast_sum]
      have hterm : ∀ m ∈ Finset.range 1505,
          ((biasedLimbOuter uP m).natAbs : ℤ) ≤
          ∑ ij ∈ (Finset.range 65 ×ˢ Finset.range 1441).filter (fun ij => ij.1 + ij.2 = m),
            ((biasedLimbOuter uDU65 ij.1).natAbs : ℤ) *
              ((biasedLimbOuter uAll ij.2).natAbs : ℤ) := by
        intro m hm; rw [Finset.mem_range] at hm
        rw [← Int.abs_eq_natAbs, huP_limbs m hm]
        refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun ij _ => ?_
        rw [abs_mul, abs_mul, show |(if k % 2 == 1 then (-1 : ℤ) else 1)| = 1 by split_ifs <;> simp,
          one_mul, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
      refine (Finset.sum_le_sum hterm).trans_eq ?_
      rw [Finset.sum_fiberwise_of_maps_to (fun ij hij => by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
        rw [Finset.mem_range]; omega_step)]
      rw [Nat.cast_mul, ← hw1DU_eq, ← hw1_uAll, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    exact_mod_cast h1
  have hcentralU_lt : centralU < 2 ^ (1441 * 256) := by
    dsimp (config := { proj := false }) only [centralU]
    rw [hctx.maskL, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hcentralU_limb : ∀ i < 1441, biasedLimbOuter centralU i = biasedLimbOuter uP (32 + i) := by
    intro i hi
    dsimp (config := { proj := false }) only [biasedLimbOuter, centralU, natLimb]
    rw [hctx.maskL]
    simp (config := { zeta := false }) only [Nat.shiftLeft_eq, one_mul]
    rw [nat_and_two_pow_sub_one,
      mod_pow_div_mod_pow _ (i * 256) 256 (1441 * 256) (by omega_step),
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show 32 * 256 + i * 256 = (32 + i) * 256 by ring]
  have hcentralU_bd : ∀ i < 1441, |biasedLimbOuter centralU i| < (2 ^ 254 : ℤ) := by
    intro i hi
    rw [hcentralU_limb i hi, Int.abs_eq_natAbs]
    have := (huP_abs_le (32 + i) (by omega_step)).trans_lt hprod_bound
    exact_mod_cast this.trans (by decide : 2 ^ 237 < 2 ^ 254)
  have hcentralU_sum : (∑ i ∈ Finset.range 1441, (biasedLimbOuter centralU i).natAbs) ≤
      ctx.w1DU * w1C := by
    have h1 : (∑ i ∈ Finset.range 1441, (biasedLimbOuter centralU i).natAbs) =
        ∑ m ∈ Finset.Ico 32 (32 + 1441), (biasedLimbOuter uP m).natAbs := by
      rw [Finset.sum_Ico_eq_sum_range]
      exact Finset.sum_congr rfl fun i hi => by
        rw [Finset.mem_range] at hi; rw [hcentralU_limb i hi]
    rw [h1]
    refine (Finset.sum_le_sum_of_subset (fun m hm => ?_)).trans huP_sum_le
    rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega_step
  obtain ⟨huUphi_lt, _, hround_uphi, hw1_uphi_bd⟩ :=
    swarRoundOuter_sound hctx centralU hcentralU_lt hcentralU_bd
  set uUphi := unbiasTwosOuter 720 uphiL
  have hw1Uphi_sum : (∑ i ∈ Finset.range 1441, (biasedLimbOuter uUphi i).natAbs) ≤ w1Uphi := by
    have h1 := hw1_uphi_bd (ctx.w1DU * w1C) hcentralU_sum
    dsimp only [w1Uphi, eMul, sf]; omega_step
  obtain ⟨_, hsTL_eq⟩ := swarSumAbsCPS_ctx32_sound hctx uTailLo hg_tails.1
  obtain ⟨_, hsTH_eq⟩ := swarSumAbsCPS_ctx32_sound hctx uTailHi hg_tails.2
  have huTailLo_limb : ∀ i < 32, biasedLimbOuter uTailLo i = biasedLimbOuter uP i := by
    intro i hi
    refine biasedLimbOuter_eq_of_natLimb ?_
    have huTL : uTailLo = uP &&& ctx.mask32 := rfl
    rw [huTL, hctx.mask32]
    dsimp only [natLimb]
    simp (config := { zeta := false }) only [Nat.shiftLeft_eq, one_mul]
    rw [nat_and_two_pow_sub_one]
    exact mod_pow_div_mod_pow uP (i * 256) 256 (32 * 256) (by omega_step)
  have huTailHi_limb : ∀ i < 32, biasedLimbOuter uTailHi i = biasedLimbOuter uP (1473 + i) := by
    intro i _
    refine biasedLimbOuter_eq_of_natLimb ?_
    have huTH : uTailHi = uP >>> ((32 + 1441) * 256) := rfl
    rw [huTH]
    dsimp only [natLimb]
    rw [Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_add, show (32 + 1441) * 256 + i * 256 = (1473 + i) * 256 by ring]
  have hsTL_lt : sTL < 32 * 2 ^ 237 := by
    have hs : sTL = _ := hsTL_eq; rw [hs]
    calc ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailLo i).natAbs
        ≤ ∑ _i ∈ Finset.range 32, (ctx.w1DU * w1C) := Finset.sum_le_sum fun i hi => by
          rw [Finset.mem_range] at hi; rw [huTailLo_limb i hi]; exact huP_abs_le i (by omega_step)
      _ = 32 * (ctx.w1DU * w1C) := by simp
      _ < 32 * 2 ^ 237 := Nat.mul_lt_mul_of_pos_left hprod_bound (by decide)
  have hsTH_lt : sTH < 32 * 2 ^ 237 := by
    have hs : sTH = _ := hsTH_eq; rw [hs]
    calc ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailHi i).natAbs
        ≤ ∑ _i ∈ Finset.range 32, (ctx.w1DU * w1C) := Finset.sum_le_sum fun i hi => by
          rw [Finset.mem_range] at hi; rw [huTailHi_limb i hi]; exact huP_abs_le (1473 + i) (by omega_step)
      _ = 32 * (ctx.w1DU * w1C) := by simp
      _ < 32 * 2 ^ 237 := Nat.mul_lt_mul_of_pos_left hprod_bound (by decide)
  have hw1Uphi_lt : w1Uphi < 2 ^ 133 := by
    dsimp only [w1Uphi, eMul, tailErrSf, sf]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    have h1 : (ctx.w1DU * w1C + 2 ^ 112 - 1) / 2 ^ 112 < 2 ^ 126 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc ctx.w1DU * w1C + 2 ^ 112 - 1 < 2 ^ 237 + 2 ^ 112 := by omega_step
        _ < 2 ^ 126 * 2 ^ 112 := by decide
    have h2 : (sTL + sTH + 2 ^ 112 - 1) / 2 ^ 112 < 2 ^ 132 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc sTL + sTH + 2 ^ 112 - 1 < 64 * 2 ^ 237 + 2 ^ 112 := by omega_step
        _ < 2 ^ 132 * 2 ^ 112 := by decide
    omega_step
  -- Linear combination `uComb -> nxtL`
  set uPrev := unbiasTwosOuter 720 st.prevL
  have hinvKp1_le : invKp1 ≤ 2 ^ 112 := by
    have h1 := hwit_b.1
    have hle1 : 1 / √((k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity)), ← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos k)
    have hr : (invKp1 : ℝ) ≤ (2 : ℝ) ^ 112 := by
      have := h1.trans hle1; rw [div_le_one (by positivity)] at this; exact this
    exact_mod_cast hr
  have hcPrev_le : cPrev ≤ 2 ^ 112 := by
    have h1 := hwit_b.2.2.1
    have hle1 : √((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ 1 := by
      rw [← Real.sqrt_one]; refine Real.sqrt_le_sqrt ?_
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.le_succ k
    have hr : (cPrev : ℝ) ≤ (2 : ℝ) ^ 112 := by
      have := h1.trans hle1; rw [div_le_one (by positivity)] at this; exact this
    exact_mod_cast hr
  have hcPrev_zero_of_k0 : k = 0 → cPrev = 0 := by
    intro hk0; subst hk0
    have h1 := hwit_b.2.2.1
    simp only [Nat.cast_zero, zero_div, Real.sqrt_zero, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 112),
      zero_mul] at h1
    have : cPrev ≤ 0 := by exact_mod_cast h1
    omega_step
  set combLimb : ℕ → ℤ := fun i =>
    biasedLimbOuter uUphi i * (invKp1 : ℤ) - biasedLimbOuter uPrev i * (cPrev : ℤ)
  have hcomb_bd : ∀ i < 1441, |combLimb i| < (2 ^ 254 : ℤ) := by
    intro i hi
    have huphi_i : |biasedLimbOuter uUphi i| ≤ (w1Uphi : ℤ) := by
      rw [Int.abs_eq_natAbs]
      have := (Finset.single_le_sum (f := fun j => (biasedLimbOuter uUphi j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans hw1Uphi_sum
      exact_mod_cast this
    have hprev_i : |biasedLimbOuter uPrev i| ≤ (st.w1Prev : ℤ) := by
      rw [Int.abs_eq_natAbs]
      have := (Finset.single_le_sum (f := fun j => (biasedLimbOuter uPrev j).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans hinv.2.2.2.1
      exact_mod_cast this
    have h1 : |biasedLimbOuter uUphi i * (invKp1 : ℤ)| ≤ (2 ^ 133 : ℤ) * (2 ^ 112 : ℤ) :=
      abs_mul_natCast_le (huphi_i.trans (le_of_lt (by exact_mod_cast hw1Uphi_lt)))
        hinvKp1_le (by norm_num)
    have h2 : |biasedLimbOuter uPrev i * (cPrev : ℤ)| ≤ (2 ^ 121 : ℤ) * (2 ^ 112 : ℤ) :=
      abs_mul_natCast_le (hprev_i.trans (le_of_lt (by exact_mod_cast hinv.2.1)))
        hcPrev_le (by norm_num)
    dsimp only [combLimb]
    have hsub := abs_sub (biasedLimbOuter uUphi i * (invKp1 : ℤ))
      (biasedLimbOuter uPrev i * (cPrev : ℤ))
    linarith [show ((2 ^ 133 : ℤ) * 2 ^ 112 + (2 ^ 121 : ℤ) * 2 ^ 112) < 2 ^ 254 by norm_num]
  have huComb_lt : uComb < 2 ^ (1441 * 256) := by
    dsimp (config := { proj := false }) only [uComb]
    rw [hctx.maskL, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have huComb_limbs : ∀ i < 1441, biasedLimbOuter uComb i = combLimb i :=
    uComb_limbs_of_std hctx uphiL st.prevL invKp1 cPrev uComb rfl hcomb_bd huComb_lt
  have hround_nxt : ∀ s : ℝ,
      ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 nxtL) s -
        evalLaurentOuterC 720 uComb s / ((2 : ℂ) ^ 112)‖ ≤
      721 / (2 : ℝ) ^ 112 :=
    (swarRoundOuter_sound hctx uComb huComb_lt (fun i hi => huComb_limbs i hi ▸ hcomb_bd i hi)).2.2.1
  have hsTL_sum : sTL = ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailLo i).natAbs := hsTL_eq
  have hsTH_sum : sTH = ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailHi i).natAbs := hsTH_eq
  have huPrev_def : unbiasTwosOuter 720 st.prevL = uPrev := rfl
  have huDU65_def : unbiasTwosOuter 32 ctx.dU65 = uDU65 := rfl
  have hst'_currL : st'.currL = nxtL := by rw [hst'_eq]
  have hst'_prevL : st'.prevL = st.currL := by rw [hst'_eq]
  have hst'_w1Prev : st'.w1Prev = w1C := by rw [hst'_eq]
  have hst'_dCurr : st'.dCurr = dNext := by rw [hst'_eq]
  have hst'_dPrev : st'.dPrev = st.dCurr := by rw [hst'_eq]
  have hst'_bTuran : st'.bTuran = bTuran' := by rw [hst'_eq]
  have hsym_mask_eq : (uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)) = uAll :=
    beq_iff_eq.mp hsym_ok.1
  have hsym_par_ok :
      (if k % 2 == 0 then applyRevSteps256 mkRev2048Steps256 uAll == uAll
       else (uAll + applyRevSteps256 mkRev2048Steps256 uAll) ==
         repLimbMaskStrict 1441 256 (1 <<< 255)) = true := hsym_ok.2.2.2
  have hnorm_uAll_w1C : ∀ s : ℝ, ‖evalLaurentOuterC 720 uAll s‖ ≤ (w1C : ℝ) / (2 : ℝ) ^ 112 :=
    hnorm_uAll
  clear hst'_eq hsym_ok hnorm_uAll
  clear_lets [w1C, nxtL, nxtSh, uComb, combMod, uUphi, uphiL, uphiSh, centralU, sTH, gTH, sTL, gTL, uTailHi, uTailLo, uP, rawP, multU, currP, uDU65, uPrev, c0Abs, c0U, rawPosSum, uPos, uAll]
  -- Assemble `outerRecInvariant (k + 1) st'`
  refine ⟨hst'_guard, ?_, hdNext_ge2, ?_, ?_⟩
  · rw [hst'_w1Prev]; exact hw1C_lt
  · rw [hst'_prevL, hst'_w1Prev, huAll_def, hw1_uAll]
  · intro s
    rw [hst'_currL, hst'_prevL, hst'_w1Prev, hst'_dCurr, hst'_dPrev, hst'_bTuran]
    exact outerRecStep_wave_step hctx k st hinv
      uAll uDU65 uP centralU uTailLo uTailHi sTL sTH uUphi uPrev uComb nxtL w1C
      invKp1 cPrev sqrtKp1Hi aux1 aux2
      huAll_lt huAll_def huPrev_def huDU65_def hsym_mask_eq hsym_par_ok
      hnorm_uAll_w1C hwit_b hcPrev_zero_of_k0 huP_limbs
      hcentralU_limb huTailLo_limb huTailHi_limb hsTL_sum hsTH_sum
      hround_uphi hw1Uphi_sum huComb_limbs hround_nxt s

end

end TruthMines.RealGrothendieckConstant
