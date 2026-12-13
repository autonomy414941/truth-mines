import Lean
import TruthMines.RealGrothendieckConstant.OuterHermiteFactorSoundness
import TruthMines.RealGrothendieckConstant.OuterHermiteSymmetryChecker
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Soundness of the Outer Hermite–Fourier Recurrence and SVD Approximation

Connects the pure-kernel SWAR certificates in `OuterHermiteFundamentalChecker`,
`OuterHermiteLowDegreeChecker`, `OuterHermiteTransitionChecker`, `OuterHermiteHighDegreeChecker`,
`OuterHermiteSymmetryChecker`, and `OuterHermiteFactorSoundness` to prove
`exists_outerProfile_err_sq_le`:

`∃ err : ℕ → ℝ, (∀ j < 2944, 0 ≤ err j) ∧`
`  (∀ j < 2944, ∀ s : ℝ, |condHermiteProfile j (outerPeriodicShift s) - outerApproxProfile j s| ≤ err j) ∧`
`  (∑ j ∈ Finset.range 2944, (err j) ^ 2) ≤ (28 / 100000000 : ℝ) ^ 2`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000
set_option maxHeartbeats 1600000

open scoped BigOperators Real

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

private lemma nat_xor_cancel_right (a b : ℕ) : (a ^^^ b) ^^^ b = a := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> rfl

private lemma int_dvd_sub_of_emod_eq {a b n : ℤ} (h : a % n = b % n) : n ∣ a - b :=
  Int.modEq_iff_dvd.mp (show b ≡ a [ZMOD n] from h.symm)

private lemma nat_lor_eq_xor_of_and_eq_zero {a b : ℕ} (h : a &&& b = 0) : a ||| b = a ^^^ b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hi : (a &&& b).testBit i = false := by rw [h]; simp
  rw [Nat.testBit_and] at hi
  rw [Nat.testBit_or, Nat.testBit_xor]
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp_all

lemma nat_add_eq_or_of_and_eq_zero {a b : ℕ} : a &&& b = 0 → a + b = a ||| b := by
  induction a using Nat.strong_induction_on generalizing b with
  | h a ih =>
    intro hand
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have h0 : a % 2 = 0 ∨ b % 2 = 0 := by
        have htb := congrArg (fun x => x.testBit 0) hand
        simp [Nat.testBit_zero] at htb
        omega
      have hand2 : (a / 2) &&& (b / 2) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have htb := congrArg (fun x => x.testBit (i + 1)) hand
        simpa [Nat.testBit_and, Nat.testBit_div_two] using htb
      have ih2 := ih (a / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero ha0) (by decide)) hand2
      apply Nat.eq_of_testBit_eq; intro i
      cases i with
      | zero =>
        simp only [Nat.testBit_zero, Nat.testBit_or]
        rcases h0 with h | h <;> simp [Nat.add_mod, h]
      | succ i =>
        have hdiv : (a + b) / 2 = a / 2 + b / 2 := by rcases h0 with h | h <;> omega
        rw [Nat.testBit_succ, hdiv, ih2, Nat.testBit_or, Nat.testBit_div_two,
            Nat.testBit_div_two, ← Nat.testBit_or]

lemma nat_xor_two_pow_eq_add {x d : ℕ} (htb : x.testBit d = false) :
    x ^^^ 2 ^ d = x + 2 ^ d := by
  have hand : x &&& 2 ^ d = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.zero_testBit, Nat.testBit_two_pow]
    by_cases h : d = i
    · subst h; simp [htb]
    · simp [h]
  rw [nat_add_eq_or_of_and_eq_zero hand, nat_lor_eq_xor_of_and_eq_zero hand]

private lemma list_getD_drop {α : Type*} (l : List α) (k i : ℕ) (d : α) :
    (l.drop k).getD i d = l.getD (k + i) d := by
  induction k generalizing l with
  | zero => simp
  | succ k _ =>
    cases l with
    | nil => simp
    | cons _ _ => simp [List.drop_succ_cons, Nat.succ_add]

/-! ## 1. `256`-Bit Biased Laurent Polynomials and Window Rounding Soundness -/

private lemma mod_pow_div_mod_pow (u a b m : ℕ) (hle : a + b ≤ m) :
    ((u % 2 ^ m) / 2 ^ a) % 2 ^ b = (u / 2 ^ a) % 2 ^ b := by
  have hm : 2 ^ m = 2 ^ a * (2 ^ b * 2 ^ (m - (a + b))) := by
    rw [← pow_add, ← pow_add, ← add_assoc, Nat.add_sub_of_le hle]
  have hu : u = u % 2 ^ m + 2 ^ a * ((2 ^ b * 2 ^ (m - (a + b))) * (u / 2 ^ m)) := by
    calc u = u % 2 ^ m + 2 ^ m * (u / 2 ^ m) := (Nat.mod_add_div u (2 ^ m)).symm
      _ = _ := by rw [hm]; ring
  conv_rhs =>
    rw [hu, Nat.add_mul_div_left _ _ (by positivity),
      show (2 ^ b * 2 ^ (m - (a + b))) * (u / 2 ^ m) =
        2 ^ b * (2 ^ (m - (a + b)) * (u / 2 ^ m)) by ring,
      Nat.add_mul_mod_self_left]

private lemma natLimb_sum_of_lt (w L : ℕ) (d : ℕ → ℕ) (hd : ∀ i < L, d i < 2 ^ w)
    (k : ℕ) (hk : k < L) :
    natLimb w (∑ i ∈ Finset.range L, d i * (2 ^ w) ^ i) k = d k := by
  rcases Nat.eq_zero_or_pos w with rfl | hw
  · have h0 : ∀ i < L, d i = 0 := fun i hi => by have := hd i hi; omega
    have hsum0 : ∑ i ∈ Finset.range L, d i * (2 ^ 0) ^ i = 0 :=
      Finset.sum_eq_zero fun i hi => by simp [h0 i (Finset.mem_range.mp hi)]
    rw [hsum0]
    simp [natLimb, h0 k hk]
  · exact natLimb_sum_pow_eq w L hw d hd k hk

private lemma applyStrideSteps_mkExpandStrideSteps_natLimb
    (depth wLo wHi u : ℕ) (hdepth : depth ≤ 15) (hwLo : 0 < wLo) (hw : wLo ≤ wHi)
    (hu : u < 2 ^ (2 ^ depth * wLo)) :
    applyStrideSteps (mkExpandStrideSteps depth wLo wHi) u =
      ∑ i ∈ Finset.range (2 ^ depth), natLimb wLo u i * (2 ^ wHi) ^ i := by
  have hu_eq := nat_eq_sum_natLimb wLo (2 ^ depth) u hu
  conv_lhs => rw [hu_eq]
  exact applyStrideSteps_mkExpandStrideSteps_eq depth wLo wHi hdepth hwLo hw
    (fun i => natLimb wLo u i) (fun i _ => natLimb_lt wLo u i)

private lemma packedCoeff_eq_natLimb (packed idx : ℕ) :
    packed36Coeff packed idx = (natLimb 36 packed idx : ℤ) - (2 ^ 35 : ℤ) := by
  unfold packed36Coeff natLimb
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one,
    Nat.shiftRight_eq_div_pow, mul_comm 36 idx]
  push_cast; rfl

private lemma le_div_ceil_mul (n k : ℕ) (hk : 0 < k) :
    n ≤ ((n + k - 1) / k) * k := by
  have h1 := Nat.div_add_mod (n + k - 1) k
  have h2 := Nat.mod_lt (n + k - 1) hk
  have h3 : ((n + k - 1) / k) * k = k * ((n + k - 1) / k) := mul_comm _ _
  omega

private lemma nat_eq_of_zmodEq_lt {a b M : ℕ}
    (hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (M : ℤ)]) (ha : a < M) (hb : b < M) :
    a = b := by
  have h1 : (a : ℤ) % (M : ℤ) = (b : ℤ) % (M : ℤ) := hmod
  rw [Int.emod_eq_of_lt (Nat.cast_nonneg a) (by exact_mod_cast ha),
      Int.emod_eq_of_lt (Nat.cast_nonneg b) (by exact_mod_cast hb)] at h1
  exact Int.ofNat.inj h1

/-- Signed integer coefficient at limb `idx` of a `+ 2^254`-biased `256`-bit word `u`. -/
def biasedLimbOuter (u idx : ℕ) : ℤ :=
  (natLimb 256 u idx : ℤ) - (2 ^ 254 : ℤ)

/-- Complex `8π`-periodic Laurent evaluation of a `(2*m + 1)`-limb `+ 2^254`-biased `256`-bit
polynomial `u` scaled by `2^112`. -/
def evalLaurentOuterC (m u : ℕ) (s : ℝ) : ℂ :=
  ∑ idx ∈ Finset.range (2 * m + 1),
    ((biasedLimbOuter u idx : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
      Complex.exp (((((idx : ℤ) - (m : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)

/-- Unbiased `256`-bit two's-complement conversion: `u = (polyTwos + bias) &&& mask`. -/
def unbiasTwosOuter (m polyTwos : ℕ) : ℕ :=
  (polyTwos + repLimbMaskStrict (2 * m + 1) 256 (1 <<< 254)) &&& ((1 <<< ((2 * m + 1) * 256)) - 1)

lemma norm_evalLaurentOuterC_le (m u : ℕ) (s : ℝ) :
    ‖evalLaurentOuterC m u s‖ ≤
      ∑ idx ∈ Finset.range (2 * m + 1), |(biasedLimbOuter u idx : ℝ)| / (2 : ℝ) ^ 112 := by
  unfold evalLaurentOuterC
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun idx _ => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
    Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_ofNat]

lemma evalLaurentOuterC_sym_even {m u : ℕ}
    (hsym : ∀ n ≤ m, biasedLimbOuter u (m - n) = biasedLimbOuter u (m + n)) (s : ℝ) :
    evalLaurentOuterC m u s =
      ((evalCos8Pi (fun n =>
        if n = 0 then (biasedLimbOuter u m : ℝ) / (2 : ℝ) ^ 112
        else 2 * ((biasedLimbOuter u (m + n) : ℝ) / (2 : ℝ) ^ 112)) m s : ℝ) : ℂ) := by
  unfold evalLaurentOuterC evalCos8Pi
  have hsum :
      (∑ idx ∈ Finset.range (2 * m + 1),
        ((biasedLimbOuter u idx : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp (((((idx : ℤ) - (m : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) =
      ((biasedLimbOuter u m : ℝ) / (2 : ℝ) ^ 112 : ℂ) +
        ∑ n ∈ Finset.Icc 1 m,
          (2 * ((biasedLimbOuter u (m + n) : ℝ) / (2 : ℝ) ^ 112) *
            Real.cos ((n : ℝ) * (s / 4)) : ℂ) := by
    have hsplit : Finset.range (2 * m + 1) =
        insert m ((Finset.Icc 1 m).image (fun n => m - n) ∪
          (Finset.Icc 1 m).image (fun n => m + n)) := by
      ext idx
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · intro hidx
        rcases lt_trichotomy idx m with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨m - idx, ⟨by omega, by omega⟩, by omega⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨idx - m, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | ⟨n, ⟨_, _⟩, rfl⟩ | ⟨n, ⟨_, _⟩, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert]
    · have hdisj : Disjoint ((Finset.Icc 1 m).image (fun n => m - n))
          ((Finset.Icc 1 m).image (fun n => m + n)) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨n1, hn1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨n2, hn2, heq⟩
        rw [Finset.mem_Icc] at hn1 hn2
        omega
      rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
      · have h0 : (((((m : ℤ) - (m : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) = 0 := by simp
        rw [h0, Complex.exp_zero, mul_one, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        rw [hsym n hn.2]
        have hm_sub : (((((m - n : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) / 4 * s) = -((n : ℝ) * (s / 4)) := by
          rw [Nat.cast_sub hn.2]; push_cast; ring
        have hm_add : (((((m + n : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) / 4 * s) = (n : ℝ) * (s / 4) := by
          push_cast; ring
        rw [hm_sub, hm_add]
        have hcos : Complex.exp ((-((n : ℝ) * (s / 4)) : ℝ) * Complex.I) +
            Complex.exp (((n : ℝ) * (s / 4) : ℝ) * Complex.I) =
            ((2 * Real.cos ((n : ℝ) * (s / 4)) : ℝ) : ℂ) := by
          rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        have hmul := congrArg (((biasedLimbOuter u (m + n) : ℝ) / (2 : ℝ) ^ 112 : ℂ) * ·) hcos
        push_cast at hmul ⊢
        linear_combination hmul
      · intro a ha b hb hab
        dsimp only at hab; simp at ha hb; omega
      · intro a ha b hb hab
        dsimp only at hab; simp at ha hb; omega
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩) <;> omega
  rw [hsum]
  simp only [↓reduceIte]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp only [hn_ne, ↓reduceIte]
  push_cast; ring

lemma evalLaurentOuterC_sym_odd {m u : ℕ}
    (hsym : ∀ n ≤ m, biasedLimbOuter u (m - n) = -biasedLimbOuter u (m + n)) (s : ℝ) :
    evalLaurentOuterC m u s =
      Complex.I * ((evalSin8Pi (fun n =>
        if n = 0 then 0 else 2 * ((biasedLimbOuter u (m + n) : ℝ) / (2 : ℝ) ^ 112)) m s : ℝ) : ℂ) := by
  unfold evalLaurentOuterC evalSin8Pi
  have h0_zero : biasedLimbOuter u m = 0 := by
    have h := hsym 0 (Nat.zero_le m)
    simp only [Nat.sub_zero, Nat.add_zero] at h
    omega
  have hsum :
      (∑ idx ∈ Finset.range (2 * m + 1),
        ((biasedLimbOuter u idx : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp (((((idx : ℤ) - (m : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) =
      Complex.I * ∑ n ∈ Finset.Icc 1 m,
        (2 * ((biasedLimbOuter u (m + n) : ℝ) / (2 : ℝ) ^ 112) *
          Real.sin ((n : ℝ) * (s / 4)) : ℂ) := by
    have hsplit : Finset.range (2 * m + 1) =
        insert m ((Finset.Icc 1 m).image (fun n => m - n) ∪
          (Finset.Icc 1 m).image (fun n => m + n)) := by
      ext idx
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
        Finset.mem_Icc]
      constructor
      · intro hidx
        rcases lt_trichotomy idx m with hlt | rfl | hgt
        · exact Or.inr (Or.inl ⟨m - idx, ⟨by omega, by omega⟩, by omega⟩)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr ⟨idx - m, ⟨by omega, by omega⟩, by omega⟩)
      · rintro (rfl | ⟨n, ⟨_, _⟩, rfl⟩ | ⟨n, ⟨_, _⟩, rfl⟩) <;> omega
    rw [hsplit, Finset.sum_insert]
    · have hdisj : Disjoint ((Finset.Icc 1 m).image (fun n => m - n))
          ((Finset.Icc 1 m).image (fun n => m + n)) := by
        rw [Finset.disjoint_left]
        rintro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨n1, hn1, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨n2, hn2, heq⟩
        rw [Finset.mem_Icc] at hn1 hn2
        omega
      rw [Finset.sum_union hdisj, Finset.sum_image, Finset.sum_image]
      · simp only [h0_zero, Int.cast_zero, zero_div, Complex.ofReal_zero, zero_mul, zero_add]
        rw [← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [Finset.mem_Icc] at hn
        rw [hsym n hn.2]
        have hm_sub : (((((m - n : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) / 4 * s) = -((n : ℝ) * (s / 4)) := by
          rw [Nat.cast_sub hn.2]; push_cast; ring
        have hm_add : (((((m + n : ℕ) : ℤ) - (m : ℤ) : ℤ) : ℝ) / 4 * s) = (n : ℝ) * (s / 4) := by
          push_cast; ring
        rw [hm_sub, hm_add]
        have hsin : Complex.exp (((n : ℝ) * (s / 4) : ℝ) * Complex.I) -
            Complex.exp ((-((n : ℝ) * (s / 4)) : ℝ) * Complex.I) =
            Complex.I * ((2 * Real.sin ((n : ℝ) * (s / 4)) : ℝ) : ℂ) := by
          rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
          push_cast; ring
        have hmul := congrArg (((biasedLimbOuter u (m + n) : ℝ) / (2 : ℝ) ^ 112 : ℂ) * ·) hsin
        push_cast at hmul ⊢
        linear_combination hmul
      · intro a ha b hb hab
        dsimp only at hab; simp at ha hb; omega
      · intro a ha b hb hab
        dsimp only at hab; simp at ha hb; omega
    · simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
      rintro (⟨n, hn, h⟩ | ⟨n, hn, h⟩) <;> omega
  rw [hsum]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp only [hn_ne, ↓reduceIte]
  push_cast; ring

/-! ## 2. Window Rounding, SWAR `ℓ¹`, and Symmetric Seed Convolution Soundness -/

private lemma repLimbMaskStrict_eq_sum (count w val : ℕ) (hcnt : count < 65536)
    (hval : val < 2 ^ w) :
    repLimbMaskStrict count w val = ∑ i ∈ Finset.range count, val * (2 ^ w) ^ i := by
  rw [repLimbMaskStrict_eq]
  exact repLimbMask_eq_sum count w val hcnt hval

private lemma swarSumAbsCPS_eta {α : Type} (spec : SwarSumSpec) (u : ℕ) (k : Bool → ℕ → α) :
    swarSumAbsCPS spec u k =
      k (swarSumAbsCPS spec u (fun g _ => g)) (swarSumAbsCPS spec u (fun _ s => s)) := by
  simp only [swarSumAbsCPS_eq]

private lemma sumAbsTwosOuterCPS_eta {α : Type} (m polyTwos : ℕ) (k : Bool → ℕ → α) :
    sumAbsTwos256CPS m polyTwos k =
      k (sumAbsTwos256CPS m polyTwos (fun g _ => g))
        (sumAbsTwos256CPS m polyTwos (fun _ w => w)) := by
  unfold sumAbsTwos256CPS
  simp only [withStrictNat_eq, swarSumAbsCPS_eq]

private lemma addCenteredTwosOuterCPS_eta {α : Type} (fkeep mnt accTwos ntTwos : ℕ)
    (k : Bool → ℕ → α) :
    addCenteredTwos256CPS fkeep mnt accTwos ntTwos k =
      let p := addCenteredTwos256CPS fkeep mnt accTwos ntTwos (fun g r => (g, r))
      k p.1 p.2 := by
  unfold addCenteredTwos256CPS
  simp only [withStrictNat_eq, withStrictBool_eq]

private lemma convOuterSeedCPS_eta {α : Type}
    (aTwos ma bTwos mb mkeep : ℕ) (negate : Bool) (extraDiv : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    convOuterSeedCPS aTwos ma bTwos mb mkeep negate extraDiv k =
      let p := convOuterSeedCPS aTwos ma bTwos mb mkeep negate extraDiv (fun g o m e => (g, o, m, e))
      k p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold convOuterSeedCPS
  simp only [swarSumAbsCPS_eq, withStrictNat_eq, withStrictBool_eq]
  split_ifs <;> rfl

private lemma convOuterSeedCPS_mout_le
    (aTwos ma bTwos mb mkeep : ℕ) (negate : Bool) (extraDiv : ℕ) :
    (convOuterSeedCPS aTwos ma bTwos mb mkeep negate extraDiv
      (fun g o m e => (g, o, m, e))).2.2.1 ≤ mkeep := by
  unfold convOuterSeedCPS
  simp only [swarSumAbsCPS_eq, withStrictNat_eq, withStrictBool_eq]
  split_ifs <;> dsimp only <;> omega

lemma roundDivBiasedOuter_sound (uLimb denom : ℕ) (hdenom : 0 < denom) (hu : uLimb < 2 ^ 255) :
    let res := roundDivBiased256 uLimb denom
    res.1 < 2 ^ 255 ∧
      ((res.1 : ℤ) - (2 ^ 254 : ℤ)) * (denom : ℤ) - ((uLimb : ℤ) - (2 ^ 254 : ℤ)) ≤ (res.2 : ℤ) ∧
      ((uLimb : ℤ) - (2 ^ 254 : ℤ)) - ((res.1 : ℤ) - (2 ^ 254 : ℤ)) * (denom : ℤ) ≤ (res.2 : ℤ) ∧
      res.2 ≤ denom / 2 := by
  have hhalf_lt : denom / 2 < denom := Nat.div_lt_self hdenom (by decide)
  have hq_le_helper : ∀ m : ℕ, (m + denom / 2) / denom ≤ m := by
    intro m
    have hlt_mul : m + denom / 2 < (m + 1) * denom := by
      rw [Nat.add_one_mul]
      have hm_le : m ≤ m * denom := Nat.le_mul_of_pos_right m hdenom
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hdenom).mpr hlt_mul)
  try dsimp only
  unfold roundDivBiased256
  simp only [Nat.shiftLeft_eq, one_mul, withStrictNat_eq]
  by_cases hge : uLimb ≥ 2 ^ 254
  · rw [if_pos hge]
    try dsimp only
    set mag := uLimb - 2 ^ 254
    set qMag := (mag + denom / 2) / denom
    have hq_le : qMag ≤ mag := hq_le_helper mag
    have h1 : 2 ^ 254 + qMag < 2 ^ 255 := by
      have h255 : (2 : ℕ) ^ 255 = 2 ^ 254 + 2 ^ 254 := by norm_num
      omega
    have hdiv : qMag * denom ≤ mag + denom / 2 := Nat.div_mul_le_self _ denom
    have hlt : mag + denom / 2 < qMag * denom + denom := by
      have hdm := Nat.div_add_mod (mag + denom / 2) denom
      have hml := Nat.mod_lt (mag + denom / 2) hdenom
      have hmc : qMag * denom = denom * ((mag + denom / 2) / denom) := mul_comm _ _
      rw [hmc]
      omega
    have hcast : ((2 ^ 254 + qMag : ℕ) : ℤ) - (2 ^ 254 : ℤ) = (qMag : ℤ) := by push_cast; ring
    have hmcast : ((uLimb : ℤ) - (2 ^ 254 : ℤ)) = (mag : ℤ) := by
      dsimp only [mag]; rw [Nat.cast_sub hge]; push_cast; rfl
    by_cases hqm : mag ≥ qMag * denom
    · rw [if_pos hqm]; try dsimp only
      refine ⟨h1, ?_, ?_, by omega⟩
      · rw [hcast, hmcast]
        have : (qMag : ℤ) * (denom : ℤ) ≤ (mag : ℤ) := by exact_mod_cast hqm
        have : (0 : ℤ) ≤ ((mag - qMag * denom : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
      · rw [hcast, hmcast, Nat.cast_sub hqm]; push_cast; exact le_rfl
    · rw [if_neg hqm]; try dsimp only
      have hqm_le : mag ≤ qMag * denom := Nat.le_of_not_ge hqm
      refine ⟨h1, ?_, ?_, by omega⟩
      · rw [hcast, hmcast, Nat.cast_sub hqm_le]; push_cast; exact le_rfl
      · rw [hcast, hmcast]
        have : (mag : ℤ) ≤ (qMag : ℤ) * (denom : ℤ) := by exact_mod_cast hqm_le
        have : (0 : ℤ) ≤ ((qMag * denom - mag : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
  · rw [if_neg hge]
    try dsimp only
    have hle254 : uLimb ≤ 2 ^ 254 := Nat.le_of_not_ge hge
    set mag := 2 ^ 254 - uLimb
    set qMag := (mag + denom / 2) / denom
    have hq_le : qMag ≤ mag := hq_le_helper mag
    have hq_le254 : qMag ≤ 2 ^ 254 := le_trans hq_le (Nat.sub_le _ _)
    have h1 : 2 ^ 254 - qMag < 2 ^ 255 :=
      lt_of_le_of_lt (Nat.sub_le _ _) (by norm_num)
    have hdiv : qMag * denom ≤ mag + denom / 2 := Nat.div_mul_le_self _ denom
    have hlt : mag + denom / 2 < qMag * denom + denom := by
      have hdm := Nat.div_add_mod (mag + denom / 2) denom
      have hml := Nat.mod_lt (mag + denom / 2) hdenom
      have hmc : qMag * denom = denom * ((mag + denom / 2) / denom) := mul_comm _ _
      rw [hmc]
      omega
    have hcast : ((2 ^ 254 - qMag : ℕ) : ℤ) - (2 ^ 254 : ℤ) = -(qMag : ℤ) := by
      rw [Nat.cast_sub hq_le254]; push_cast; ring
    have hmcast : ((uLimb : ℤ) - (2 ^ 254 : ℤ)) = -(mag : ℤ) := by
      have : (mag : ℤ) = (2 ^ 254 : ℤ) - (uLimb : ℤ) := by
        dsimp only [mag]; rw [Nat.cast_sub hle254]; push_cast; rfl
      linarith
    by_cases hqm : mag ≥ qMag * denom
    · rw [if_pos hqm]; try dsimp only
      refine ⟨h1, ?_, ?_, by omega⟩
      · rw [hcast, hmcast, Nat.cast_sub hqm]; push_cast; linarith
      · rw [hcast, hmcast]
        have : (qMag : ℤ) * (denom : ℤ) ≤ (mag : ℤ) := by exact_mod_cast hqm
        have : (0 : ℤ) ≤ ((mag - qMag * denom : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
    · rw [if_neg hqm]; try dsimp only
      have hqm_le : mag ≤ qMag * denom := Nat.le_of_not_ge hqm
      refine ⟨h1, ?_, ?_, by omega⟩
      · rw [hcast, hmcast]
        have : (mag : ℤ) ≤ (qMag : ℤ) * (denom : ℤ) := by exact_mod_cast hqm_le
        have : (0 : ℤ) ≤ ((qMag * denom - mag : ℕ) : ℤ) := Nat.cast_nonneg _
        linarith
      · rw [hcast, hmcast, Nat.cast_sub hqm_le]; push_cast; linarith

lemma roundWindowOuter_sound (denom : ℕ) (hdenom : 0 < denom) :
    ∀ (d count u : ℕ), count ≤ 2 ^ d →
      (∀ i < count, natLimb 256 u i < 2 ^ 255) →
      let res := roundWindow256 denom ((1 <<< 256) - 1) d count u
      res.1 < 2 ^ (count * 256) ∧
      (∀ i < count, natLimb 256 res.1 i < 2 ^ 255) ∧
      (∀ i < count,
        (roundDivBiased256 (natLimb 256 u i) denom).1 = natLimb 256 res.1 i) ∧
      res.2 = ∑ i ∈ Finset.range count, (roundDivBiased256 (natLimb 256 u i) denom).2 := by
  have hm256 : (1 <<< 256) - 1 = 2 ^ 256 - 1 := by rw [Nat.shiftLeft_eq, one_mul]
  intro d
  induction d with
  | zero =>
      intro count u hcnt hlimbs
      try dsimp only
      rcases count with _ | _ | count
      · simp [roundWindow256]
      · simp only [roundWindow256]
        have hu0 : u &&& ((1 <<< 256) - 1) = natLimb 256 u 0 := by
          rw [hm256, nat_and_two_pow_sub_one]; simp [natLimb]
        rw [hu0]
        have hrb := roundDivBiasedOuter_sound (natLimb 256 u 0) denom hdenom (hlimbs 0 (by decide))
        dsimp only at hrb
        have hlt256 : (roundDivBiased256 (natLimb 256 u 0) denom).1 < 2 ^ (1 * 256) := by
          rw [one_mul]; exact lt_trans hrb.1 (by norm_num)
        refine ⟨hlt256, ?_, ?_, by simp⟩
        · intro i hi
          rcases Nat.lt_one_iff.mp hi with rfl
          rw [natLimb, Nat.zero_mul, pow_zero, Nat.div_one,
              Nat.mod_eq_of_lt (by simpa [one_mul] using hlt256)]
          exact hrb.1
        · intro i hi
          rcases Nat.lt_one_iff.mp hi with rfl
          conv_rhs =>
            rw [natLimb, Nat.zero_mul, pow_zero, Nat.div_one,
                Nat.mod_eq_of_lt (by simpa [one_mul] using hlt256)]
      · omega
  | succ d ih =>
      intro count u hcnt hlimbs
      try dsimp only
      rcases count with _ | count
      · simp [roundWindow256]
      · simp only [roundWindow256, withStrictNat_eq]
        set c := count + 1
        have hsh : (1 <<< d) = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
        by_cases hle : c ≤ 2 ^ d
        · simp only [hsh, hle, ↓reduceIte]
          exact ih c u hle hlimbs
        · have hgt : 2 ^ d < c := Nat.lt_of_not_le hle
          simp only [hsh, hle, ↓reduceIte]
          set half := 2 ^ d
          set halfBits := half * 256
          have hhb_mask : (1 <<< halfBits) - 1 = 2 ^ halfBits - 1 := by
            rw [Nat.shiftLeft_eq, one_mul]
          set uLo := u &&& ((1 <<< halfBits) - 1)
          set uHi := u >>> halfBits
          have huLo_eq : ∀ i < half, natLimb 256 uLo i = natLimb 256 u i := by
            intro i hi
            dsimp only [uLo, natLimb]
            rw [hhb_mask, nat_and_two_pow_sub_one]
            exact mod_pow_div_mod_pow u (i * 256) 256 halfBits (by dsimp only [halfBits]; omega)
          have huHi_eq : ∀ i, natLimb 256 uHi i = natLimb 256 u (half + i) := by
            intro i
            dsimp only [uHi, natLimb, halfBits]
            rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
            congr 2; ring
          have hlo_limbs : ∀ i < half, natLimb 256 uLo i < 2 ^ 255 := by
            intro i hi; rw [huLo_eq i hi]; exact hlimbs i (lt_trans hi hgt)
          have hhi_limbs : ∀ i < c - half, natLimb 256 uHi i < 2 ^ 255 := by
            intro i hi; rw [huHi_eq i]; exact hlimbs (half + i) (by omega)
          have ihLo := ih half uLo le_rfl hlo_limbs
          dsimp only at ihLo
          rcases ihLo with ⟨hlo_lt, hlo_l, hlo_eq, hlo_rem⟩
          have ihHi := ih (c - half) uHi (by rw [pow_succ] at hcnt; omega) hhi_limbs
          dsimp only at ihHi
          rcases ihHi with ⟨hhi_lt, hhi_l, hhi_eq, hhi_rem⟩
          set resLo := roundWindow256 denom ((1 <<< 256) - 1) d half uLo
          set resHi := roundWindow256 denom ((1 <<< 256) - 1) d (c - half) uHi
          rcases hresLo : resLo with ⟨outLo, errLo⟩
          rcases hresHi : resHi with ⟨outHi, errHi⟩
          rw [hresLo] at hlo_lt hlo_l hlo_eq hlo_rem
          rw [hresHi] at hhi_lt hhi_l hhi_eq hhi_rem
          dsimp only at hlo_lt hlo_l hlo_eq hlo_rem hhi_lt hhi_l hhi_eq hhi_rem ⊢
          have hmerged_lt : outLo + (outHi <<< halfBits) < 2 ^ (c * 256) := by
            rw [Nat.shiftLeft_eq]
            have hc : c * 256 = halfBits + (c - half) * 256 := by
              dsimp only [halfBits]; rw [← Nat.add_mul]; congr 1; omega
            rw [hc, pow_add, mul_comm outHi (2 ^ halfBits)]
            have h1 : 2 ^ halfBits * outHi + outLo < 2 ^ halfBits * outHi + 2 ^ halfBits :=
              Nat.add_lt_add_left hlo_lt _
            have h2 : 2 ^ halfBits * (outHi + 1) ≤ 2 ^ halfBits * 2 ^ ((c - half) * 256) :=
              Nat.mul_le_mul_left _ hhi_lt
            linarith
          have hmerged_limb : ∀ i < c,
              natLimb 256 (outLo + (outHi <<< halfBits)) i =
                if i < half then natLimb 256 outLo i else natLimb 256 outHi (i - half) := by
            intro i hi
            rw [Nat.shiftLeft_eq]
            by_cases hih : i < half
            · rw [if_pos hih]
              unfold natLimb
              have hhb : 2 ^ halfBits = 2 ^ (i * 256) * (2 ^ 256 * 2 ^ (halfBits - (i * 256 + 256))) := by
                rw [← pow_add, ← pow_add, ← add_assoc, Nat.add_sub_of_le (by dsimp only [halfBits]; omega)]
              rw [hhb, show outHi * (2 ^ (i * 256) * (2 ^ 256 * 2 ^ (halfBits - (i * 256 + 256)))) =
                  2 ^ (i * 256) * ((outHi * 2 ^ (halfBits - (i * 256 + 256))) * 2 ^ 256) by ring,
                Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_right]
            · rw [if_neg hih]
              unfold natLimb
              have hge : half ≤ i := Nat.le_of_not_lt hih
              have hi_eq : i * 256 = halfBits + (i - half) * 256 := by
                dsimp only [halfBits]; rw [← Nat.add_mul]; congr 1; omega
              rw [hi_eq, pow_add, ← Nat.div_div_eq_div_mul,
                Nat.add_mul_div_right _ _ (by positivity),
                Nat.div_eq_of_lt hlo_lt, zero_add]
          refine ⟨hmerged_lt, ?_, ?_, ?_⟩
          · intro i hi
            rw [hmerged_limb i hi]
            split_ifs with hih
            · exact hlo_l i hih
            · exact hhi_l (i - half) (by omega)
          · intro i hi
            rw [hmerged_limb i hi]
            split_ifs with hih
            · rw [← hlo_eq i hih, huLo_eq i hih]
            · rw [← hhi_eq (i - half) (by omega), huHi_eq (i - half),
                Nat.add_sub_of_le (by omega)]
          · rw [hlo_rem, hhi_rem]
            have hrange : c = half + (c - half) := by omega
            conv_rhs => rw [hrange, Finset.sum_range_add]
            congr 1
            · refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [huLo_eq j hj]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [huHi_eq j]

lemma sumAbsTwosOuter_sound {α : Type} (m polyTwos : ℕ) (_hm : 2 * m + 1 < 65536) (_hm_pow : 2 * m + 1 ≤ 2 ^ 11)
    (k : Bool → ℕ → α) :
    sumAbsTwos256CPS m polyTwos k = k (swarGuardOk (mkSwarSumSpec (2 * m + 1) 256 254 11) (unbiasTwosOuter m polyTwos))
      (swarSumAbs (mkSwarSumSpec (2 * m + 1) 256 254 11) (unbiasTwosOuter m polyTwos)) := by
  unfold sumAbsTwos256CPS swarSumAbsCPS swarGuardOk swarSumAbs unbiasTwosOuter
  simp only [withStrictNat_eq, withStrictBool_eq, mkSwarSumSpecStrict_eq,
    swarAbsPackedStrict_eq, swarFoldDownStrict_eq]

lemma sumAbsTwosOuter_norm_le {m polyTwos : ℕ} (hm : 2 * m + 1 < 65536) (hm_pow : 2 * m + 1 ≤ 2 ^ 11)
    (hguard : swarGuardOk (mkSwarSumSpec (2 * m + 1) 256 254 11) (unbiasTwosOuter m polyTwos) = true) :
    ∀ s : ℝ,
      ‖evalLaurentOuterC m (unbiasTwosOuter m polyTwos) s‖ ≤
        (swarSumAbs (mkSwarSumSpec (2 * m + 1) 256 254 11) (unbiasTwosOuter m polyTwos) : ℝ) / (2 : ℝ) ^ 112 := by
  intro s
  obtain ⟨_, hsum⟩ := swarSumAbs_sound (2 * m + 1) 256 254 11 (unbiasTwosOuter m polyTwos)
    (by decide) hm hm_pow (by decide) (by decide) hguard
  refine (norm_evalLaurentOuterC_le m (unbiasTwosOuter m polyTwos) s).trans ?_
  rw [← Finset.sum_div, hsum]
  gcongr
  push_cast
  refine Finset.sum_le_sum fun idx _ => ?_
  dsimp only [biasedLimbOuter]
  rw [← Int.cast_abs, Int.abs_eq_natAbs]
  exact le_rfl

lemma unbiasTwosOuter_sub_bias_dvd (m lc xTwos : ℕ) (hle : 2 * m + 1 ≤ lc) (hl : 2 * m + 1 < 65536) :
    let l := 2 * m + 1
    let modC := 1 <<< (lc * 256)
    let maskC := modC - 1
    let bias := repLimbMaskStrict l 256 (1 <<< 254)
    let p0 := (unbiasTwosOuter m xTwos + modC - bias) &&& maskC
    (((2 ^ (lc * 256) : ℕ) : ℤ)) ∣
      ((p0 : ℤ) - ∑ i ∈ Finset.range l, biasedLimbOuter (unbiasTwosOuter m xTwos) i * ((2 ^ 256 : ℕ) : ℤ) ^ i) := by
  intro l modC maskC bias p0
  have hu_lt : unbiasTwosOuter m xTwos < 2 ^ (l * 256) := by
    dsimp only [unbiasTwosOuter, l]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hpow_le : 2 ^ (l * 256) ≤ 2 ^ (lc * 256) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right 256 hle)
  have hu_eq : (unbiasTwosOuter m xTwos : ℤ) =
      ∑ i ∈ Finset.range l, (natLimb 256 (unbiasTwosOuter m xTwos) i : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ i :=
    by exact_mod_cast nat_eq_sum_natLimb 256 l (unbiasTwosOuter m xTwos) hu_lt
  have hbias_eq : bias = ∑ i ∈ Finset.range l, (2 ^ 254) * (2 ^ 256) ^ i := by
    have hsh254 : (1 <<< 254 : ℕ) = 2 ^ 254 := by rw [Nat.shiftLeft_eq, one_mul]
    change repLimbMaskStrict l 256 (1 <<< 254) = _
    rw [hsh254]
    exact repLimbMaskStrict_eq_sum l 256 (2 ^ 254) hl (by norm_num)
  have hbias_lt : bias < 2 ^ (l * 256) := by
    rw [hbias_eq]
    exact sum_lt_pow_mul 256 l (fun _ => 2 ^ 254) (fun _ _ => by decide)
  have hsub_le : bias ≤ unbiasTwosOuter m xTwos + 2 ^ (lc * 256) := by omega_safe
  have hp0_eq : p0 = (unbiasTwosOuter m xTwos + 2 ^ (lc * 256) - bias) % 2 ^ (lc * 256) := by
    dsimp only [p0, maskC, modC]
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
  rw [hp0_eq, Int.natCast_emod]
  have hcast_sub :
      ((unbiasTwosOuter m xTwos + 2 ^ (lc * 256) - bias : ℕ) : ℤ) =
      (unbiasTwosOuter m xTwos : ℤ) + ((2 ^ (lc * 256) : ℕ) : ℤ) - (bias : ℤ) := by omega_safe
  rw [hcast_sub]
  have hdiff_eq :
      (unbiasTwosOuter m xTwos : ℤ) - (bias : ℤ) =
        ∑ i ∈ Finset.range l, biasedLimbOuter (unbiasTwosOuter m xTwos) i * ((2 ^ 256 : ℕ) : ℤ) ^ i := by
    rw [hu_eq, hbias_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [biasedLimbOuter]; push_cast; ring
  rw [← hdiff_eq]
  have heq_mod :
      ((unbiasTwosOuter m xTwos : ℤ) + ((2 ^ (lc * 256) : ℕ) : ℤ) - (bias : ℤ)) % ((2 ^ (lc * 256) : ℕ) : ℤ) =
      ((unbiasTwosOuter m xTwos : ℤ) - (bias : ℤ)) % ((2 ^ (lc * 256) : ℕ) : ℤ) := by
    have h1 : (unbiasTwosOuter m xTwos : ℤ) + ((2 ^ (lc * 256) : ℕ) : ℤ) - (bias : ℤ) =
        ((unbiasTwosOuter m xTwos : ℤ) - (bias : ℤ)) + ((2 ^ (lc * 256) : ℕ) : ℤ) := by ring
    rw [h1, Int.add_emod_right]
  rw [heq_mod]
  exact int_dvd_sub_of_emod_eq (Int.emod_emod _ _)

lemma convOuterSeed_eval_bound (aTwos ma bTwos mb mkeep : ℕ) (negate : Bool) (extraDiv : ℕ)
    (hma : 2 * ma + 1 < 32768) (hmb : 2 * mb + 1 < 32768) (hdiv : 0 < extraDiv)
    (hmc_pow : 2 * (if ma + mb ≤ mkeep then ma + mb else mkeep) + 1 ≤ 2 ^ 11)
    (hlo_pow : (ma + mb - (if ma + mb ≤ mkeep then ma + mb else mkeep)) ≤ 2 ^ 10)
    (hca_bd : ∀ k < (2 * ma + 1) + (2 * mb + 1) - 1,
      |∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        (if negate then -1 else 1) *
          biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
          biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2| < ((2 ^ 254 : ℕ) : ℤ)) :
    let res := convOuterSeedCPS aTwos ma bTwos mb mkeep negate extraDiv (fun g out _ err => (g, out, err))
    let mout := if ma + mb ≤ mkeep then ma + mb else mkeep
    res.1 = true →
    ∀ s : ℝ,
      ‖evalLaurentOuterC mout (unbiasTwosOuter mout res.2.1) s -
        ((if negate then (-1 : ℂ) else 1) *
          evalLaurentOuterC ma (unbiasTwosOuter ma aTwos) s *
          evalLaurentOuterC mb (unbiasTwosOuter mb bTwos) s) / (extraDiv : ℂ)‖ ≤
        (res.2.2 : ℝ) / (2 : ℝ) ^ 112 := by
  intro res mout hg s
  set sf : ℕ := 1 <<< 112
  set la := 2 * ma + 1
  set lb := 2 * mb + 1
  set lc := la + lb - 1
  set mc := ma + mb
  set loIdx := mc - mout
  set winLen := 2 * mout + 1
  have hlc_eq : lc = 2 * mc + 1 := by dsimp only [lc, la, lb, mc]; omega
  have hlc_lt : lc < 65536 := by dsimp only [lc, la, lb]; omega
  have hla_pos : 0 < la := by dsimp only [la]; omega
  have hlb_pos : 0 < lb := by dsimp only [lb]; omega
  have hsf_pos : 0 < sf := by dsimp only [sf]; positivity
  have hdenom_pos : 0 < extraDiv * sf := Nat.mul_pos hdiv hsf_pos
  set modC := 1 <<< (lc * 256)
  set maskC := modC - 1
  set pa0 := (unbiasTwosOuter ma aTwos + modC - repLimbMaskStrict la 256 (1 <<< 254)) &&& maskC
  set pa := if negate then (modC - pa0) &&& maskC else pa0
  set pb := (unbiasTwosOuter mb bTwos + modC - repLimbMaskStrict lb 256 (1 <<< 254)) &&& maskC
  set uProd := (((pa * pb) &&& maskC) + repLimbMaskStrict lc 256 (1 <<< 254)) &&& maskC
  have hpa_dvd : (((2 ^ (lc * 256) : ℕ) : ℤ)) ∣
      ((pa : ℤ) - ∑ i ∈ Finset.range la,
        ((if negate then -1 else 1) * biasedLimbOuter (unbiasTwosOuter ma aTwos) i) *
          ((2 ^ 256 : ℕ) : ℤ) ^ i) := by
    have h0 := unbiasTwosOuter_sub_bias_dvd ma lc aTwos (by dsimp only [lc, lb]; omega_safe) (by omega_safe)
    dsimp only [pa]
    split_ifs with hneg
    · have hpa0_lt : pa0 < 2 ^ (lc * 256) := by
        dsimp only [pa0, maskC, modC]
        rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
        exact Nat.mod_lt _ (by positivity)
      have hneg_mod : (((modC - pa0) &&& maskC : ℕ) : ℤ) ≡ -(pa0 : ℤ) [ZMOD ((2 ^ (lc * 256) : ℕ) : ℤ)] := by
        dsimp only [maskC, modC]
        rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, Int.natCast_emod, Nat.cast_sub hpa0_lt.le]
        exact (Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
      have hsum_neg :
          (∑ i ∈ Finset.range la, (-1 * biasedLimbOuter (unbiasTwosOuter ma aTwos) i) *
            ((2 ^ 256 : ℕ) : ℤ) ^ i) =
            -(∑ i ∈ Finset.range la, biasedLimbOuter (unbiasTwosOuter ma aTwos) i *
              ((2 ^ 256 : ℕ) : ℤ) ^ i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hsum_neg, sub_neg_eq_add]
      have hdvd_pa0 : (((2 ^ (lc * 256) : ℕ) : ℤ)) ∣
          ((pa0 : ℤ) - ∑ i ∈ Finset.range la, biasedLimbOuter (unbiasTwosOuter ma aTwos) i * ((2 ^ 256 : ℕ) : ℤ) ^ i) := h0
      have hdvd_neg : (((2 ^ (lc * 256) : ℕ) : ℤ)) ∣ ((((modC - pa0) &&& maskC : ℕ) : ℤ) + (pa0 : ℤ)) := by
        have h1 := Int.modEq_iff_dvd.mp hneg_mod.symm
        convert h1 using 1; ring
      have hcomb := dvd_sub hdvd_neg hdvd_pa0
      convert hcomb using 1; ring
    · have h1 :
          (∑ i ∈ Finset.range la,
            (1 * biasedLimbOuter (unbiasTwosOuter ma aTwos) i) * ((2 ^ 256 : ℕ) : ℤ) ^ i) =
          ∑ i ∈ Finset.range la,
            biasedLimbOuter (unbiasTwosOuter ma aTwos) i * ((2 ^ 256 : ℕ) : ℤ) ^ i :=
        Finset.sum_congr rfl fun _ _ => by ring
      rw [h1]; exact h0
  have hpb_dvd : (((2 ^ (lc * 256) : ℕ) : ℤ)) ∣
      ((pb : ℤ) - ∑ j ∈ Finset.range lb,
        biasedLimbOuter (unbiasTwosOuter mb bTwos) j * ((2 ^ 256 : ℕ) : ℤ) ^ j) :=
    unbiasTwosOuter_sub_bias_dvd mb lc bTwos (by dsimp only [lc, la]; omega_safe) (by omega_safe)
  have huProd_limb : ∀ k < lc,
      biasedLimbOuter uProd k =
        ∑ ij ∈ (Finset.range la ×ˢ Finset.range lb).filter (fun ij => ij.1 + ij.2 = k),
          (if negate then -1 else 1) *
            biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
            biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2 := by
    intro k hk
    have hmul := biasedRadixMul_limb_eq 256 254 la lb (by decide) hla_pos hlb_pos hlc_lt
      (by decide) pa pb
      (fun i => (if negate then -1 else 1) * biasedLimbOuter (unbiasTwosOuter ma aTwos) i)
      (fun j => biasedLimbOuter (unbiasTwosOuter mb bTwos) j)
      hpa_dvd hpb_dvd hca_bd k hk
    have huProd_def : uProd = (((pa * pb) &&& (2 ^ (lc * 256) - 1)) +
        repLimbMask lc 256 (2 ^ 254)) &&& (2 ^ (lc * 256) - 1) := by
      dsimp only [uProd, maskC, modC]
      rw [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul]
    push_cast at hmul
    rw [biasedLimbOuter, huProd_def, hmul]
  have hprod_eq :
      evalLaurentOuterC mc uProd s =
        ((if negate then (-1 : ℂ) else 1) *
          evalLaurentOuterC ma (unbiasTwosOuter ma aTwos) s *
          evalLaurentOuterC mb (unbiasTwosOuter mb bTwos) s) * ((2 : ℂ) ^ 112) := by
    unfold evalLaurentOuterC
    change ∑ idx ∈ Finset.range (2 * mc + 1), _ =
      ((if negate then (-1 : ℂ) else 1) *
        (∑ i ∈ Finset.range la, _) * (∑ j ∈ Finset.range lb, _)) * ((2 : ℂ) ^ 112)
    rw [mul_assoc ((if negate then (-1 : ℂ) else 1)),
        mul_assoc ((if negate then (-1 : ℂ) else 1)),
        mul_assoc (∑ i ∈ Finset.range la, _),
        Finset.sum_mul (Finset.range lb),
        Finset.sum_mul (Finset.range la),
        Finset.mul_sum]
    have hprod_sum :
        (∑ i ∈ Finset.range la,
          (if negate then (-1 : ℂ) else 1) *
            (((biasedLimbOuter (unbiasTwosOuter ma aTwos) i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
              Complex.exp (((((i : ℤ) - (ma : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
            (∑ j ∈ Finset.range lb,
              ((biasedLimbOuter (unbiasTwosOuter mb bTwos) j : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp (((((j : ℤ) - (mb : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
                (2 : ℂ) ^ 112))) =
        ∑ ij ∈ Finset.range la ×ˢ Finset.range lb,
          ((((if negate then -1 else 1) *
              biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
              biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2 : ℤ) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp ((((((ij.1 + ij.2 : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hexp :
          Complex.exp (((((i : ℤ) - (ma : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
            Complex.exp (((((j : ℤ) - (mb : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) =
          Complex.exp ((((((i + j : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        have hmc_z : (mc : ℤ) = (ma : ℤ) + (mb : ℤ) := by dsimp only [mc]; push_cast; ring
        rw [hmc_z]; push_cast; ring
      have h2p : (2 : ℂ) ^ 112 ≠ 0 := by norm_num
      by_cases hneg : negate = true
      · simp only [hneg, ↓reduceIte]
        push_cast
        rw [← hexp]
        field_simp [h2p]; ring
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
        push_cast
        rw [← hexp]
        field_simp [h2p]; ring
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
  -- Now finish via `roundWindowOuter_sound` and `swarSumAbs_sound`:
  have hdiv_ne : (extraDiv : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hdiv.ne'
  have h2_112 : ((2 : ℂ) ^ 112) ≠ 0 := by norm_num
  rw [show ((if negate then (-1 : ℂ) else 1) *
      evalLaurentOuterC ma (unbiasTwosOuter ma aTwos) s *
      evalLaurentOuterC mb (unbiasTwosOuter mb bTwos) s) / (extraDiv : ℂ) =
      evalLaurentOuterC mc uProd s / ((extraDiv : ℂ) * (2 : ℂ) ^ 112) by
    rw [hprod_eq]; field_simp [hdiv_ne, h2_112]]
  have huProd_limbs_lt : ∀ k < lc, natLimb 256 uProd k < 2 ^ 255 := by
    intro k hk
    have hk_bd := huProd_limb k hk
    have hlt := hca_bd k hk
    rw [← hk_bd, abs_lt] at hlt
    dsimp only [biasedLimbOuter] at hlt
    omega_safe
  set uWin := (uProd >>> (loIdx * 256)) &&& ((1 <<< (winLen * 256)) - 1)
  have hmout_le_mc : mout ≤ mc := by dsimp only [mout, mc]; split_ifs with h <;> omega_safe
  have huWin_eq : ∀ i < winLen, natLimb 256 uWin i = natLimb 256 uProd (loIdx + i) := by
    intro i hi
    unfold natLimb
    change (((uProd >>> (loIdx * 256)) &&& ((1 <<< (winLen * 256)) - 1)) / 2 ^ (i * 256)) % 2 ^ 256 = _
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one,
      mod_pow_div_mod_pow _ (i * 256) 256 (winLen * 256) (by omega_safe),
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
    congr 2; ring
  have huWin_limbs : ∀ i < winLen, natLimb 256 uWin i < 2 ^ 255 := by
    intro i hi
    rw [huWin_eq i hi]
    exact huProd_limbs_lt (loIdx + i) (by dsimp only [loIdx, winLen] at hi ⊢; rw [hlc_eq]; omega_safe)
  have hrw_all := roundWindowOuter_sound (extraDiv * sf) hdenom_pos 11 winLen uWin hmc_pow huWin_limbs
  dsimp only at hrw_all
  rcases hrw_all with ⟨hwin_lt, hwin_limbs, hwin_eq, hwin_rem⟩
  set rWin := roundWindow256 (extraDiv * sf) ((1 <<< 256) - 1) 11 winLen uWin
  have hunbias_rWin : unbiasTwosOuter mout
      (((rWin.1 + (1 <<< (winLen * 256)) - repLimbMaskStrict winLen 256 (1 <<< 254)) &&&
        ((1 <<< (winLen * 256)) - 1))) = rWin.1 := by
    dsimp only [unbiasTwosOuter]
    rw [show 2 * mout + 1 = winLen from rfl]
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    have hbias_lt : repLimbMaskStrict winLen 256 (2 ^ 254) < 2 ^ (winLen * 256) := by
      rw [repLimbMaskStrict_eq_sum winLen 256 (2 ^ 254) (by dsimp only [winLen]; omega_safe) (by decide)]
      exact sum_lt_pow_mul 256 winLen (fun _ => 2 ^ 254) (fun _ _ => by decide)
    have hmod : (rWin.1 + 2 ^ (winLen * 256) - repLimbMaskStrict winLen 256 (2 ^ 254)) % 2 ^ (winLen * 256) +
        repLimbMaskStrict winLen 256 (2 ^ 254) ≡ rWin.1 [MOD 2 ^ (winLen * 256)] := by
      have hle : repLimbMaskStrict winLen 256 (2 ^ 254) ≤ rWin.1 + 2 ^ (winLen * 256) := by omega_safe
      rw [Nat.ModEq]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel hle,
        Nat.add_mod_right, Nat.mod_eq_of_lt hwin_lt]
    rw [Nat.ModEq] at hmod
    rwa [Nat.mod_eq_of_lt hwin_lt] at hmod
  have hres_eq : res =
      let gA := ((unbiasTwosOuter ma aTwos &&& repLimbMaskStrict la 256 ((1 <<< 255) - 1)) == unbiasTwosOuter ma aTwos)
      let gB := ((unbiasTwosOuter mb bTwos &&& repLimbMaskStrict lb 256 ((1 <<< 255) - 1)) == unbiasTwosOuter mb bTwos)
      let gC := ((uProd &&& repLimbMaskStrict lc 256 ((1 <<< 255) - 1)) == uProd)
      let outTwos := ((rWin.1 + (1 <<< (winLen * 256)) - repLimbMaskStrict winLen 256 (1 <<< 254)) &&& ((1 <<< (winLen * 256)) - 1))
      if loIdx == 0 then
        (gA && gB && gC && true, outTwos, (0 + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf))
      else
        let specT := mkSwarSumSpec loIdx 256 254 10
        let uLo := uProd &&& ((1 <<< (loIdx * 256)) - 1)
        let uHi := uProd >>> ((loIdx + winLen) * 256)
        (gA && gB && gC && (swarGuardOk specT uLo && swarGuardOk specT uHi), outTwos,
          ((swarSumAbs specT uLo + swarSumAbs specT uHi) + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) := by
    dsimp only [res]
    unfold convOuterSeedCPS
    simp only [withStrictNat_eq, withStrictBool_eq, swarSumAbsCPS_eq, mkSwarSumSpecStrict_eq]
    change (if loIdx == 0 then _ else _) = _
    by_cases hcond : (loIdx == 0) = true
    · simp only [hcond, ↓reduceIte]; rfl
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; rfl
  rw [hres_eq] at hg ⊢
  dsimp only at hg ⊢
  have hdenom_r : (0 : ℝ) < ((extraDiv * sf : ℕ) : ℝ) := by exact_mod_cast hdenom_pos
  have hsf_r : (sf : ℝ) = (2 : ℝ) ^ 112 := by dsimp only [sf]; norm_num [Nat.shiftLeft_eq]
  -- Window error bound:
  have hwin_err :
      (∑ i ∈ Finset.range winLen,
        |(biasedLimbOuter rWin.1 i : ℝ) -
          (biasedLimbOuter uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)|) ≤
        (rWin.2 : ℝ) / ((extraDiv * sf : ℕ) : ℝ) := by
    rw [hwin_rem, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hu_eq_i : natLimb 256 uWin i = natLimb 256 uProd (loIdx + i) := huWin_eq i hi
    have hrb := roundDivBiasedOuter_sound (natLimb 256 uWin i) (extraDiv * sf)
      hdenom_pos (huWin_limbs i hi)
    dsimp only at hrb
    rw [hwin_eq i hi] at hrb
    rcases hrb with ⟨_, h1, h2, _⟩
    rw [hu_eq_i] at h1 h2
    have hmul_abs :
        |(biasedLimbOuter rWin.1 i : ℝ) -
          (biasedLimbOuter uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)| *
          ((extraDiv * sf : ℕ) : ℝ) =
        |(biasedLimbOuter rWin.1 i : ℝ) * ((extraDiv * sf : ℕ) : ℝ) -
          (biasedLimbOuter uProd (loIdx + i) : ℝ)| := by
      calc |(biasedLimbOuter rWin.1 i : ℝ) -
              (biasedLimbOuter uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)| *
              ((extraDiv * sf : ℕ) : ℝ)
          = |(biasedLimbOuter rWin.1 i : ℝ) -
              (biasedLimbOuter uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)| *
              |((extraDiv * sf : ℕ) : ℝ)| := by rw [abs_of_pos hdenom_r]
        _ = |((biasedLimbOuter rWin.1 i : ℝ) -
              (biasedLimbOuter uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)) *
              ((extraDiv * sf : ℕ) : ℝ)| := (abs_mul _ _).symm
        _ = _ := by rw [sub_mul, div_mul_cancel₀ _ hdenom_r.ne']
    rw [div_le_iff₀ hdenom_r, hmul_abs, hu_eq_i, abs_le]
    have hd1 : ((biasedLimbOuter rWin.1 i : ℝ) * ((extraDiv * sf : ℕ) : ℝ) -
        (biasedLimbOuter uProd (loIdx + i) : ℝ)) ≤
        ((roundDivBiased256 (natLimb 256 uProd (loIdx + i)) (extraDiv * sf)).2 : ℝ) := by
      dsimp only [biasedLimbOuter]; exact_mod_cast h1
    have hd2 : ((biasedLimbOuter uProd (loIdx + i) : ℝ) -
        (biasedLimbOuter rWin.1 i : ℝ) * ((extraDiv * sf : ℕ) : ℝ)) ≤
        ((roundDivBiased256 (natLimb 256 uProd (loIdx + i)) (extraDiv * sf)).2 : ℝ) := by
      dsimp only [biasedLimbOuter]; exact_mod_cast h2
    constructor <;> linarith
  -- Finish both `loIdx == 0` and `loIdx ≠ 0` branches:
  by_cases hlo0 : (loIdx == 0) = true
  · simp only [hlo0, ↓reduceIte] at hg ⊢
    have hlo_z : loIdx = 0 := beq_iff_eq.mp hlo0
    have hm_eq : mout = mc := by have := hmout_le_mc; dsimp only [loIdx] at hlo_z; omega_safe
    rw [hunbias_rWin]
    have hsplit_0 :
        ‖evalLaurentOuterC mout rWin.1 s -
          evalLaurentOuterC mc uProd s / ((extraDiv : ℂ) * (2 : ℂ) ^ 112)‖ ≤
        (∑ i ∈ Finset.range winLen,
          |(biasedLimbOuter rWin.1 i : ℝ) -
            (biasedLimbOuter uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)|) / (2 : ℝ) ^ 112 := by
      unfold evalLaurentOuterC
      rw [hm_eq, hlo_z]
      simp only [zero_add, winLen, hm_eq]
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun i _ => ?_
      have heq_t :
          ((biasedLimbOuter rWin.1 i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) -
          ((biasedLimbOuter uProd i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) /
            ((extraDiv : ℂ) * (2 : ℂ) ^ 112) =
          (((((biasedLimbOuter rWin.1 i : ℝ) -
            (biasedLimbOuter uProd i : ℝ) / ((extraDiv * sf : ℕ) : ℝ)) : ℝ) : ℂ) /
            (((2 : ℝ) : ℂ) ^ 112)) *
            Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
        push_cast [hsf_r]; ring
      rw [heq_t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
        Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_ofNat]
    refine hsplit_0.trans (div_le_div_of_nonneg_right (hwin_err.trans ?_) (by positivity))
    rw [div_le_iff₀ hdenom_r]
    have hnat : rWin.2 ≤ ((0 + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) := by
      simpa [zero_add] using le_div_ceil_mul rWin.2 (extraDiv * sf) hdenom_pos
    exact_mod_cast hnat
  · simp only [hlo0, Bool.false_eq_true, ↓reduceIte] at hg ⊢
    simp only [Bool.and_eq_true] at hg
    rcases hg with ⟨⟨⟨_, _⟩, _⟩, hg1, hg2⟩
    have hlo_pos : 0 < loIdx := Nat.pos_of_ne_zero (fun h => hlo0 (beq_iff_eq.mpr h))
    have hlo_lt : loIdx < 65536 := by dsimp only [loIdx]; omega_safe
    obtain ⟨_, hs1⟩ := swarSumAbs_sound loIdx 256 254 10
      (uProd &&& ((1 <<< (loIdx * 256)) - 1)) (by decide) hlo_lt hlo_pow (by decide) (by decide) hg1
    obtain ⟨_, hs2⟩ := swarSumAbs_sound loIdx 256 254 10
      (uProd >>> ((loIdx + winLen) * 256)) (by decide) hlo_lt hlo_pow (by decide) (by decide) hg2
    rw [hunbias_rWin]
    -- Split `evalLaurentOuterC mc uProd s` into `[0..loIdx-1]`, `[loIdx..loIdx+winLen-1]`, `[loIdx+winLen..lc-1]`:
    have hmc_split : 2 * mc + 1 = (loIdx + winLen) + loIdx := by dsimp only [loIdx, winLen]; omega_safe
    have hsplit_all :
        ‖evalLaurentOuterC mout rWin.1 s -
          evalLaurentOuterC mc uProd s / ((extraDiv : ℂ) * (2 : ℂ) ^ 112)‖ ≤
        ((rWin.2 : ℝ) +
          (swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd &&& ((1 <<< (loIdx * 256)) - 1)) : ℝ) +
          (swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd >>> ((loIdx + winLen) * 256)) : ℝ)) /
          ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
      unfold evalLaurentOuterC
      rw [show 2 * mout + 1 = winLen from rfl, hmc_split, Finset.sum_range_add, Finset.sum_range_add,
        add_div, add_div]
      -- Triangle inequality across the 3 chunks:
      have hterm_win :
          ‖(∑ i ∈ Finset.range winLen,
              ((biasedLimbOuter rWin.1 i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) -
            (∑ i ∈ Finset.range winLen,
              ((biasedLimbOuter uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp ((((((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 112)‖ ≤
          (rWin.2 : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
        rw [Finset.sum_div, ← Finset.sum_sub_distrib]
        refine ((norm_sum_le _ _).trans ?_).trans (div_le_div_of_nonneg_right hwin_err (by positivity))
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun i _ => ?_
        have hsh : (((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) = (i : ℤ) - (mout : ℤ) := by
          dsimp only [loIdx]; omega_safe
        rw [hsh]
        have heq_t :
            ((biasedLimbOuter rWin.1 i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
              Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) -
            ((biasedLimbOuter uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
              Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 112) =
            (((((biasedLimbOuter rWin.1 i : ℝ) -
              (biasedLimbOuter uProd (loIdx + i) : ℝ) / ((extraDiv * sf : ℕ) : ℝ)) : ℝ) : ℂ) /
                (((2 : ℝ) : ℂ) ^ 112)) *
              Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
          push_cast [hsf_r]; ring
        rw [heq_t, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_ofNat]
      have hterm_lo :
          ‖(∑ i ∈ Finset.range loIdx,
              ((biasedLimbOuter uProd i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 112)‖ ≤
          (swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd &&& ((1 <<< (loIdx * 256)) - 1)) : ℝ) /
            ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
        rw [hs1, norm_div]
        have hnorm_den : ‖((extraDiv : ℂ) * (2 : ℂ) ^ 112)‖ = ((extraDiv * sf : ℕ) : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
          push_cast [hsf_r]; rfl
        rw [hnorm_den, div_le_div_iff₀ (by positivity) (by positivity)]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_ofNat]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hlimb : natLimb 256 (uProd &&& ((1 <<< (loIdx * 256)) - 1)) i = natLimb 256 uProd i := by
          dsimp only [natLimb]
          rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
          exact mod_pow_div_mod_pow uProd (i * 256) 256 (loIdx * 256) (by omega_safe)
        rw [hlimb]; dsimp only [biasedLimbOuter]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact le_rfl
      have hterm_hi :
          ‖(∑ i ∈ Finset.range loIdx,
              ((biasedLimbOuter uProd (loIdx + winLen + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp ((((((loIdx + winLen + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 112)‖ ≤
          (swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd >>> ((loIdx + winLen) * 256)) : ℝ) /
            ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
        rw [hs2, norm_div]
        have hnorm_den : ‖((extraDiv : ℂ) * (2 : ℂ) ^ 112)‖ = ((extraDiv * sf : ℕ) : ℝ) := by
          rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_ofNat]
          push_cast [hsf_r]; rfl
        rw [hnorm_den, div_le_div_iff₀ (by positivity) (by positivity)]
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
        rw [Nat.cast_sum, Finset.sum_div]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
          Real.norm_eq_abs, norm_pow, Complex.norm_real, Real.norm_ofNat]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hlimb : natLimb 256 (uProd >>> ((loIdx + winLen) * 256)) i =
            natLimb 256 uProd (loIdx + winLen + i) := by
          dsimp only [natLimb]
          rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
          congr 2; ring
        rw [hlimb]; dsimp only [biasedLimbOuter]; rw [← Int.cast_abs, Int.abs_eq_natAbs]; exact le_rfl
      have hrearr :
          (∑ i ∈ Finset.range winLen,
              ((biasedLimbOuter rWin.1 i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) -
            ((∑ i ∈ Finset.range loIdx,
                ((biasedLimbOuter uProd i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                  Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 112) +
              (∑ i ∈ Finset.range winLen,
                ((biasedLimbOuter uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                  Complex.exp ((((((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 112) +
              (∑ i ∈ Finset.range loIdx,
                ((biasedLimbOuter uProd (loIdx + winLen + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                  Complex.exp ((((((loIdx + winLen + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) /
                ((extraDiv : ℂ) * (2 : ℂ) ^ 112)) =
          ((∑ i ∈ Finset.range winLen,
              ((biasedLimbOuter rWin.1 i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp (((((i : ℤ) - (mout : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) -
            (∑ i ∈ Finset.range winLen,
              ((biasedLimbOuter uProd (loIdx + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp ((((((loIdx + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 112)) -
          ((∑ i ∈ Finset.range loIdx,
              ((biasedLimbOuter uProd i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp (((((i : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 112)) -
          ((∑ i ∈ Finset.range loIdx,
              ((biasedLimbOuter uProd (loIdx + winLen + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp ((((((loIdx + winLen + i : ℕ) : ℤ) - (mc : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) /
              ((extraDiv : ℂ) * (2 : ℂ) ^ 112)) := by ring
      rw [hrearr]
      refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
      have hsum_add :
          (rWin.2 : ℝ) / ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 +
            (swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd &&& ((1 <<< (loIdx * 256)) - 1)) : ℝ) /
              ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 +
            (swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd >>> ((loIdx + winLen) * 256)) : ℝ) /
              ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 =
          ((rWin.2 : ℝ) +
            (swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd &&& ((1 <<< (loIdx * 256)) - 1)) : ℝ) +
            (swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd >>> ((loIdx + winLen) * 256)) : ℝ)) /
            ((extraDiv * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by ring
      rw [← hsum_add]
      exact add_le_add (add_le_add hterm_win hterm_lo) hterm_hi
    refine hsplit_all.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [div_le_iff₀ hdenom_r]
    set s1 := swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd &&& ((1 <<< (loIdx * 256)) - 1))
    set s2 := swarSumAbs (mkSwarSumSpec loIdx 256 254 10) (uProd >>> ((loIdx + winLen) * 256))
    have hnat : (s1 + s2) + rWin.2 ≤
        (((s1 + s2) + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf) := by
      exact le_div_ceil_mul ((s1 + s2) + rWin.2) (extraDiv * sf) hdenom_pos
    exact_mod_cast (by linarith : rWin.2 + s1 + s2 ≤
      (((s1 + s2) + rWin.2 + extraDiv * sf - 1) / (extraDiv * sf)) * (extraDiv * sf))

/-! ## 3. Centered Addition, `80`-Bit SVD Dot Product, and `11`-Step Butterfly Reversal Soundness -/

lemma addCenteredTwosOuter_eval (fkeep mnt accTwos ntTwos : ℕ) (hle : mnt ≤ fkeep)
    (hkeep_lt : 2 * fkeep + 1 < 65536) (hnt_lt : 2 * mnt + 1 < 65536)
    (res : Bool × ℕ)
    (hres : addCenteredTwos256CPS fkeep mnt accTwos ntTwos (fun g r => (g, r)) = res)
    (hg : res.1 = true)
    (hsum_bd : ∀ i < 2 * mnt + 1,
      |biasedLimbOuter (unbiasTwosOuter fkeep accTwos) (fkeep - mnt + i) +
        biasedLimbOuter (unbiasTwosOuter mnt ntTwos) i| < ((2 ^ 254 : ℕ) : ℤ))
    (hacc_bd : ∀ idx < 2 * fkeep + 1, natLimb 256 (unbiasTwosOuter fkeep accTwos) idx < 2 ^ 255) :
    ∀ s : ℝ,
      evalLaurentOuterC fkeep (unbiasTwosOuter fkeep res.2) s =
        evalLaurentOuterC fkeep (unbiasTwosOuter fkeep accTwos) s +
          evalLaurentOuterC mnt (unbiasTwosOuter mnt ntTwos) s := by
  intro s
  set lnt := 2 * mnt + 1
  set lkeep := 2 * fkeep + 1
  set pad := fkeep - mnt
  have hacc_lt : unbiasTwosOuter fkeep accTwos < 2 ^ (lkeep * 256) := by
    dsimp only [unbiasTwosOuter, lkeep]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hacc_eq :
      (unbiasTwosOuter fkeep accTwos : ℤ) =
        ∑ idx ∈ Finset.range lkeep,
          (natLimb 256 (unbiasTwosOuter fkeep accTwos) idx : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ idx := by
    exact_mod_cast nat_eq_sum_natLimb 256 lkeep (unbiasTwosOuter fkeep accTwos) hacc_lt
  have hnt_lt_pow : unbiasTwosOuter mnt ntTwos < 2 ^ (lnt * 256) := by
    dsimp only [unbiasTwosOuter, lnt]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hlimb_res : ∀ idx < lkeep,
      biasedLimbOuter (unbiasTwosOuter fkeep res.2) idx =
        biasedLimbOuter (unbiasTwosOuter fkeep accTwos) idx +
          (if pad ≤ idx ∧ idx < pad + lnt then biasedLimbOuter (unbiasTwosOuter mnt ntTwos) (idx - pad) else 0) := by
    intro idx hidx
    -- By `nat_eq_sum_natLimb` and `repLimbMask_eq_sum`, `unbiasTwosOuter fkeep res.2` has exact
    -- radix-`2^256` limbs `(natLimb 256 uAcc idx) + (if pad ≤ idx < pad + lnt then biasedLimbOuter uNt (idx - pad) else 0)`.
    set cVal : ℕ → ℕ := fun k =>
      (biasedLimbOuter (unbiasTwosOuter fkeep accTwos) k + (2 ^ 254 : ℤ) +
        (if pad ≤ k ∧ k < pad + lnt then biasedLimbOuter (unbiasTwosOuter mnt ntTwos) (k - pad) else 0)).toNat
    have hc_cast : ∀ k < lkeep, (cVal k : ℤ) =
        (natLimb 256 (unbiasTwosOuter fkeep accTwos) k : ℤ) +
        (if pad ≤ k ∧ k < pad + lnt then biasedLimbOuter (unbiasTwosOuter mnt ntTwos) (k - pad) else 0) := by
      intro k hk
      dsimp only [cVal, biasedLimbOuter]
      split_ifs with hk_in
      · have hs1 := (abs_lt.mp (hsum_bd (k - pad) (by dsimp only [lnt]; omega_safe))).1
        have hk_eq : fkeep - mnt + (k - pad) = k := by dsimp only [pad]; omega_safe
        rw [hk_eq] at hs1
        dsimp only [biasedLimbOuter] at hs1
        have hnn : 0 ≤ (natLimb 256 (unbiasTwosOuter fkeep accTwos) k : ℤ) - (2 ^ 254 : ℤ) + (2 ^ 254 : ℤ) +
            ((natLimb 256 (unbiasTwosOuter mnt ntTwos) (k - pad) : ℤ) - (2 ^ 254 : ℤ)) := by
          push_cast at hs1 ⊢; linarith
        rw [Int.toNat_of_nonneg hnn]; ring
      · have hnn : 0 ≤ (natLimb 256 (unbiasTwosOuter fkeep accTwos) k : ℤ) - (2 ^ 254 : ℤ) + (2 ^ 254 : ℤ) := by
          linarith [Nat.cast_nonneg (α := ℤ) (natLimb 256 (unbiasTwosOuter fkeep accTwos) k)]
        rw [Int.toNat_of_nonneg hnn]; ring
    have hc_lt : ∀ k < lkeep, cVal k < 2 ^ 256 := by
      intro k hk
      have hc := hc_cast k hk
      by_cases hk_in : pad ≤ k ∧ k < pad + lnt
      · simp only [hk_in, and_self, ↓reduceIte] at hc
        have hs2 := (abs_lt.mp (hsum_bd (k - pad) (by dsimp only [lnt]; omega_safe))).2
        have hk_eq : fkeep - mnt + (k - pad) = k := by dsimp only [pad]; omega_safe
        rw [hk_eq] at hs2
        dsimp only [biasedLimbOuter] at hs2
        have hcz : (cVal k : ℤ) < ((2 ^ 256 : ℕ) : ℤ) := by
          have : (2 : ℤ) ^ 254 + (2 : ℤ) ^ 254 < ((2 ^ 256 : ℕ) : ℤ) := by norm_num
          push_cast at hs2 hc ⊢; linarith
        exact_mod_cast hcz
      · simp only [hk_in, ↓reduceIte, add_zero] at hc
        have hlt : (natLimb 256 (unbiasTwosOuter fkeep accTwos) k : ℤ) < ((2 ^ 255 : ℕ) : ℤ) := by
          exact_mod_cast hacc_bd k hk
        have hcz : (cVal k : ℤ) < ((2 ^ 256 : ℕ) : ℤ) := by
          have : ((2 ^ 255 : ℕ) : ℤ) < ((2 ^ 256 : ℕ) : ℤ) := by norm_num
          linarith
        exact_mod_cast hcz
    set target := ∑ k ∈ Finset.range lkeep, cVal k * (2 ^ 256) ^ k
    have htarget_lt : target < 2 ^ (lkeep * 256) := sum_lt_pow_mul 256 lkeep cVal hc_lt
    -- Show `unbiasTwosOuter fkeep res.2 ≡ target [MOD 2^(lkeep*256)]`, hence `= target`:
    have hu_res_lt : unbiasTwosOuter fkeep res.2 < 2 ^ (lkeep * 256) := by
      dsimp only [unbiasTwosOuter, lkeep]
      rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
      exact Nat.mod_lt _ (by positivity)
    have hmod_eq : (unbiasTwosOuter fkeep res.2 : ℤ) ≡ (target : ℤ) [ZMOD ((2 ^ (lkeep * 256) : ℕ) : ℤ)] := by
      rw [← hres]
      simp only [addCenteredTwos256CPS, withStrictNat_eq, withStrictBool_eq]
      dsimp only [unbiasTwosOuter]
      simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
      have hbias_keep : repLimbMaskStrict lkeep 256 (2 ^ 254) =
          ∑ k ∈ Finset.range lkeep, (2 ^ 254) * (2 ^ 256) ^ k :=
        repLimbMaskStrict_eq_sum lkeep 256 (2 ^ 254) hkeep_lt (by decide)
      have hbias_nt : repLimbMaskStrict lnt 256 (2 ^ 254) =
          ∑ k ∈ Finset.range lnt, (2 ^ 254) * (2 ^ 256) ^ k :=
        repLimbMaskStrict_eq_sum lnt 256 (2 ^ 254) hnt_lt (by decide)
      have hnt_eq : (unbiasTwosOuter mnt ntTwos : ℤ) =
          ∑ k ∈ Finset.range lnt, (natLimb 256 (unbiasTwosOuter mnt ntTwos) k : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ k := by
        exact_mod_cast nat_eq_sum_natLimb 256 lnt (unbiasTwosOuter mnt ntTwos) hnt_lt_pow
      have htarget_z : (target : ℤ) =
          (unbiasTwosOuter fkeep accTwos : ℤ) +
            ((unbiasTwosOuter mnt ntTwos : ℤ) - (repLimbMaskStrict lnt 256 (2 ^ 254) : ℤ)) *
              ((2 ^ (pad * 256) : ℕ) : ℤ) := by
        change (((∑ k ∈ Finset.range lkeep, cVal k * (2 ^ 256) ^ k : ℕ) : ℤ)) = _
        rw [Nat.cast_sum]
        rw [show (∑ k ∈ Finset.range lkeep, ((cVal k * (2 ^ 256) ^ k : ℕ) : ℤ)) =
            ∑ k ∈ Finset.range lkeep, (cVal k : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ k from
          Finset.sum_congr rfl fun k _ => by rw [Nat.cast_mul, Nat.cast_pow]]
        have h1 : (∑ k ∈ Finset.range lkeep, (cVal k : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ k) =
            (∑ k ∈ Finset.range lkeep,
              (natLimb 256 (unbiasTwosOuter fkeep accTwos) k : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ k) +
            ∑ k ∈ Finset.range lkeep,
              (if pad ≤ k ∧ k < pad + lnt then biasedLimbOuter (unbiasTwosOuter mnt ntTwos) (k - pad) else 0) *
                ((2 ^ 256 : ℕ) : ℤ) ^ k := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          rw [hc_cast k hk]; ring
        rw [h1, ← hacc_eq]
        congr 1
        have hpad_le : pad + lnt ≤ lkeep := by dsimp only [pad, lnt, lkeep]; omega_safe
        have hfilt :
            (∑ k ∈ Finset.range lkeep,
              (if pad ≤ k ∧ k < pad + lnt then biasedLimbOuter (unbiasTwosOuter mnt ntTwos) (k - pad) else 0) *
                ((2 ^ 256 : ℕ) : ℤ) ^ k) =
            ∑ i ∈ Finset.range lnt,
              biasedLimbOuter (unbiasTwosOuter mnt ntTwos) i * ((2 ^ 256 : ℕ) : ℤ) ^ (pad + i) := by
          rw [← Finset.sum_filter_of_ne (p := fun k => pad ≤ k ∧ k < pad + lnt)
            (fun k _ hk => by by_contra hnot; apply hk; simp [hnot])]
          refine Finset.sum_bij (fun k hk => k - pad)
            (fun k hk => by rw [Finset.mem_filter] at hk; rw [Finset.mem_range]; omega_safe)
            (fun a ha b hb hab => by
              rw [Finset.mem_filter] at ha hb; omega_safe)
            (fun i hi => ⟨pad + i, Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega_safe),
                by rw [Finset.mem_range] at hi; omega_safe⟩, by omega_safe⟩)
            (fun k hk => by
              rw [Finset.mem_filter] at hk
              simp only [hk.2, and_self, ↓reduceIte, Nat.add_sub_cancel' hk.2.1])
        rw [hfilt, hnt_eq, hbias_nt, Nat.cast_sum, ← Finset.sum_sub_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [biasedLimbOuter]
        have hpow_p : ((2 ^ (pad * 256) : ℕ) : ℤ) = ((2 ^ 256 : ℕ) : ℤ) ^ pad := by
          rw [mul_comm pad 256, pow_mul, Nat.cast_pow]
        rw [hpow_p, pow_add]; push_cast; ring
      set uAcc := unbiasTwosOuter fkeep accTwos
      set uNt := unbiasTwosOuter mnt ntTwos
      set M := 2 ^ (lkeep * 256)
      have hbias_nt_lt : repLimbMaskStrict lnt 256 (2 ^ 254) < 2 ^ (lnt * 256) := by
        rw [hbias_nt]
        exact sum_lt_pow_mul 256 lnt (fun _ => 2 ^ 254) (fun _ _ => by decide)
      have hpow_le_M : 2 ^ (lnt * 256) * 2 ^ (pad * 256) ≤ M := by
        rw [← pow_add, ← Nat.add_mul]
        refine Nat.pow_le_pow_right (by decide) ?_
        dsimp only [lnt, pad, lkeep]; omega_safe
      have hsub_le_acc : repLimbMaskStrict lnt 256 (2 ^ 254) * 2 ^ (pad * 256) ≤
          accTwos + uNt * 2 ^ (pad * 256) + M := by
        have hm1 : repLimbMaskStrict lnt 256 (2 ^ 254) * 2 ^ (pad * 256) ≤
            2 ^ (lnt * 256) * 2 ^ (pad * 256) :=
          Nat.mul_le_mul_right _ (le_of_lt hbias_nt_lt)
        exact le_trans (le_trans hm1 hpow_le_M) (Nat.le_add_left M _)
      -- Direct `Int.ModEq` without Nat-subtraction gymnastics:
      have hres_mod :
          ((((accTwos + uNt * 2 ^ (pad * 256) + M -
              repLimbMaskStrict lnt 256 (2 ^ 254) * 2 ^ (pad * 256)) % M +
              repLimbMaskStrict lkeep 256 (2 ^ 254)) % M : ℕ) : ℤ) ≡
            (target : ℤ) [ZMOD (M : ℤ)] := by
        rw [htarget_z]
        have huAcc_def : (uAcc : ℤ) ≡ (accTwos : ℤ) + (repLimbMaskStrict lkeep 256 (2 ^ 254) : ℤ) [ZMOD (M : ℤ)] := by
          dsimp only [uAcc, unbiasTwosOuter]
          simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, Int.natCast_emod]
          exact Int.mod_modEq _ _
        have h1 :
            ((((accTwos + uNt * 2 ^ (pad * 256) + M -
                repLimbMaskStrict lnt 256 (2 ^ 254) * 2 ^ (pad * 256)) % M +
                repLimbMaskStrict lkeep 256 (2 ^ 254)) % M : ℕ) : ℤ) ≡
              ((accTwos : ℤ) + (uNt : ℤ) * ((2 ^ (pad * 256) : ℕ) : ℤ) + (M : ℤ) -
                (repLimbMaskStrict lnt 256 (2 ^ 254) : ℤ) * ((2 ^ (pad * 256) : ℕ) : ℤ)) +
                (repLimbMaskStrict lkeep 256 (2 ^ 254) : ℤ) [ZMOD (M : ℤ)] := by
          rw [Int.natCast_emod, Nat.cast_add, Int.natCast_emod, Nat.cast_sub hsub_le_acc]
          push_cast
          exact (Int.mod_modEq _ _).trans ((Int.mod_modEq _ _).add_right _)
        refine h1.trans ?_
        have h2 :
            (uAcc : ℤ) + ((uNt : ℤ) - (repLimbMaskStrict lnt 256 (2 ^ 254) : ℤ)) *
              ((2 ^ (pad * 256) : ℕ) : ℤ) ≡
            ((accTwos : ℤ) + (repLimbMaskStrict lkeep 256 (2 ^ 254) : ℤ)) +
              ((uNt : ℤ) - (repLimbMaskStrict lnt 256 (2 ^ 254) : ℤ)) *
                ((2 ^ (pad * 256) : ℕ) : ℤ) [ZMOD (M : ℤ)] :=
          huAcc_def.add_right _
        refine (?_ : _ ≡ _ [ZMOD (M : ℤ)]).trans h2.symm
        rw [Int.modEq_iff_dvd]
        exact ⟨-1, by ring⟩
      have hsh254 : (1 <<< 254 : ℕ) = 2 ^ 254 := by rw [Nat.shiftLeft_eq, one_mul]
      dsimp only [M, pad, uNt] at hres_mod
      rw [hsh254]; exact hres_mod
    have hu_res_eq : unbiasTwosOuter fkeep res.2 = target :=
      nat_eq_of_zmodEq_lt hmod_eq hu_res_lt htarget_lt
    have hlimb_c : natLimb 256 (unbiasTwosOuter fkeep res.2) idx = cVal idx := by
      rw [hu_res_eq]
      exact natLimb_sum_of_lt 256 lkeep cVal hc_lt idx hidx
    rw [biasedLimbOuter, hlimb_c, hc_cast idx hidx, biasedLimbOuter]
    ring
  -- From `hlimb_res`, `evalLaurentOuterC` splits cleanly:
  unfold evalLaurentOuterC
  have h1 :
      (∑ idx ∈ Finset.range lkeep,
        ((biasedLimbOuter (unbiasTwosOuter fkeep res.2) idx : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp (((((idx : ℤ) - (fkeep : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) =
      (∑ idx ∈ Finset.range lkeep,
        ((biasedLimbOuter (unbiasTwosOuter fkeep accTwos) idx : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp (((((idx : ℤ) - (fkeep : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) +
      ∑ idx ∈ Finset.range lkeep,
        (((if pad ≤ idx ∧ idx < pad + lnt then
            biasedLimbOuter (unbiasTwosOuter mnt ntTwos) (idx - pad) else 0 : ℤ) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
          Complex.exp (((((idx : ℤ) - (fkeep : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx hidx => ?_
    rw [Finset.mem_range] at hidx
    rw [hlimb_res idx hidx]
    push_cast; ring
  rw [h1]
  congr 1
  have hpad_le : pad + lnt ≤ lkeep := by dsimp only [pad, lnt, lkeep]; omega_safe
  rw [← Finset.sum_filter_of_ne (p := fun k => pad ≤ k ∧ k < pad + lnt)
    (fun k _ hne => by
      by_cases hk : pad ≤ k ∧ k < pad + lnt
      · exact hk
      · exfalso; apply hne; simp only [hk, false_and, and_false, ↓reduceIte]; push_cast; simp)]
  refine Finset.sum_bij (fun k hk => k - pad)
    (fun k hk => by rw [Finset.mem_filter] at hk; rw [Finset.mem_range]; omega_safe)
    (fun a ha b hb hab => by rw [Finset.mem_filter] at ha hb; omega_safe)
    (fun i hi => ⟨pad + i, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by rw [Finset.mem_range] at hi; omega_safe),
        ⟨Nat.le_add_right _ _, by rw [Finset.mem_range] at hi; omega_safe⟩⟩,
      Nat.add_sub_cancel_left _ _⟩)
    (fun k hk => by
      rw [Finset.mem_filter] at hk
      rw [if_pos hk.2]
      have hidx_eq : ((k : ℤ) - (fkeep : ℤ)) = ((k - pad : ℕ) : ℤ) - (mnt : ℤ) := by
        dsimp only [pad] at hk ⊢; omega_safe
      rw [hidx_eq])


/-! ## 4. Butterfly Symmetry Reversal and SVD Dot-Product Soundness -/

private lemma natLimb_testBit (w u i r : ℕ) (hr : r < w) :
    (natLimb w u i).testBit r = u.testBit (i * w + r) := by
  unfold natLimb
  rw [Nat.testBit_mod_two_pow]
  have hlt : r < w := hr
  simp only [hlt, decide_true, Bool.true_and, Nat.testBit_div_two_pow, add_comm]


private lemma testBit_repLimbMaskStrict_outer (d b : ℕ) (hd : d ≤ 10) (hb : b < 2048 * 256) :
    (repLimbMaskStrict (1 <<< (10 - d)) (2 * ((1 <<< d) * 256))
      ((1 <<< ((1 <<< d) * 256)) - 1)).testBit b =
      !(b / 256).testBit d := by
  set numBlocks := 1 <<< (10 - d)
  set halfLimbs := 1 <<< d
  set hbBits := halfLimbs * 256
  set blockW := 2 * hbBits
  set mHalf := (1 <<< hbBits) - 1
  have hcnt : numBlocks < 65536 := by
    dsimp only [numBlocks]
    rw [Nat.shiftLeft_eq, one_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le 10 d)) (by decide)
  have hm_lt : mHalf < 2 ^ blockW := by
    dsimp only [mHalf, blockW]
    rw [Nat.shiftLeft_eq, one_mul]
    have h1 : 1 ≤ 2 ^ hbBits := Nat.one_le_pow _ _ (by decide)
    have hhb_pos : 0 < hbBits := by
      dsimp only [hbBits, halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]; positivity
    have h2 : 2 ^ hbBits < 2 ^ (2 * hbBits) :=
      Nat.pow_lt_pow_right (by decide) (by omega_safe)
    omega_safe
  have hbw_pos : 0 < blockW := by
    dsimp only [blockW, hbBits, halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]; positivity
  rw [repLimbMaskStrict_eq_sum numBlocks blockW mHalf hcnt hm_lt]
  have hdigit : ∀ i < numBlocks, mHalf < 2 ^ blockW := fun _ _ => hm_lt
  have hb_split : b = (b / blockW) * blockW + b % blockW := by
    rw [mul_comm, Nat.div_add_mod]
  conv_lhs => rw [hb_split]
  rw [sum_mul_pow_testBit blockW hbw_pos numBlocks _ hdigit (b / blockW) (b % blockW)
    (Nat.mod_lt b hbw_pos)]
  have hdiv_lt : b / blockW < numBlocks := by
    have hmul : numBlocks * blockW = 2048 * 256 := by
      dsimp only [numBlocks, blockW, hbBits, halfLimbs]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
      calc 2 ^ (10 - d) * (2 * (2 ^ d * 256))
          = (2 ^ (10 - d) * 2 ^ d * 2) * 256 := by ring
        _ = 2 ^ (10 - d + d + 1) * 256 := by rw [← pow_add, ← pow_succ]
        _ = 2 ^ 11 * 256 := by congr 2; omega
        _ = 2048 * 256 := by norm_num
    rw [Nat.div_lt_iff_lt_mul hbw_pos]
    linarith
  simp only [hdiv_lt, ↓reduceIte]
  have hm_tb : mHalf.testBit (b % blockW) = decide (b % blockW < hbBits) := by
    dsimp only [mHalf]
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  rw [hm_tb]
  -- Relate `b % blockW < hbBits` to `!(b / 256).testBit d`
  have hb_eq : b = (b / 256) * 256 + b % 256 := (Nat.div_add_mod b 256).symm
  have h256 : b % 256 < 256 := Nat.mod_lt b (by decide)
  have hbw_eq : blockW = (2 * halfLimbs) * 256 := by dsimp only [blockW, hbBits]; ring
  have hdiv_mod : b % blockW = ((b / 256) % (2 * halfLimbs)) * 256 + b % 256 := by
    have hhalf_pos' : 0 < 2 * halfLimbs := by
      dsimp only [halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]; positivity
    have hdm := (Nat.div_add_mod (b / 256) (2 * halfLimbs)).symm
    have hlt_mod : ((b / 256) % (2 * halfLimbs)) * 256 + b % 256 < (2 * halfLimbs) * 256 := by
      have := Nat.mod_lt (b / 256) hhalf_pos'; nlinarith
    conv_lhs => rw [hb_eq, hbw_eq, hdm]
    rw [show ((2 * halfLimbs) * ((b / 256) / (2 * halfLimbs)) + (b / 256) % (2 * halfLimbs)) * 256 + b % 256 =
        (((b / 256) % (2 * halfLimbs)) * 256 + b % 256) + ((b / 256) / (2 * halfLimbs)) * ((2 * halfLimbs) * 256) by ring,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt_mod]
  have hhalf_pos : 0 < halfLimbs := by dsimp only [halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hlt_iff : b % blockW < hbBits ↔ (b / 256) % (2 * halfLimbs) < halfLimbs := by
    rw [hdiv_mod]
    dsimp only [hbBits]
    omega_safe
  have htb_d : (b / 256).testBit d = decide (halfLimbs ≤ (b / 256) % (2 * halfLimbs)) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ d = halfLimbs from by
      dsimp only [halfLimbs]; rw [Nat.shiftLeft_eq, one_mul]]
    have hmod2 : (b / 256) % (2 * halfLimbs) =
        ((b / 256) / halfLimbs % 2) * halfLimbs + (b / 256) % halfLimbs := by
      calc (b / 256) % (2 * halfLimbs)
          = ((((b / 256) / halfLimbs / 2 * 2 + (b / 256) / halfLimbs % 2) * halfLimbs +
              (b / 256) % halfLimbs)) % (2 * halfLimbs) := by
                rw [Nat.div_add_mod ((b / 256) / halfLimbs) 2,
                    mul_comm ((b / 256) / halfLimbs) halfLimbs, Nat.div_add_mod]
        _ = (((b / 256) / halfLimbs % 2) * halfLimbs + (b / 256) % halfLimbs +
              ((b / 256) / halfLimbs / 2) * (2 * halfLimbs)) % (2 * halfLimbs) := by ring_nf
        _ = ((b / 256) / halfLimbs % 2) * halfLimbs + (b / 256) % halfLimbs := by
              rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
              have hm1 : (b / 256) / halfLimbs % 2 < 2 := Nat.mod_lt _ (by decide)
              have hm2 : (b / 256) % halfLimbs < halfLimbs := Nat.mod_lt _ hhalf_pos
              nlinarith
    have hm2 : (b / 256) % halfLimbs < halfLimbs := Nat.mod_lt _ hhalf_pos
    rcases Nat.mod_two_eq_zero_or_one ((b / 256) / halfLimbs) with h0 | h1
    · rw [hmod2, h0, zero_mul, zero_add]
      simp [not_le.mpr hm2]
    · rw [hmod2, h1, one_mul]
      simp
  by_cases hlt : b % blockW < hbBits
  · have hlt' : (b / 256) % (2 * halfLimbs) < halfLimbs := hlt_iff.mp hlt
    have htb : (b / 256).testBit d = false := by rw [htb_d]; simp [not_le.mpr hlt']
    simp [hlt, htb]
  · have hge' : halfLimbs ≤ (b / 256) % (2 * halfLimbs) := by
      have := hlt_iff.mt hlt; omega_safe
    have htb : (b / 256).testBit d = true := by rw [htb_d]; simp [hge']
    simp [hlt, htb]

private lemma testBit_sub_two_pow_self {x d : ℕ} (hx : 2 ^ d ≤ x) :
    (x - 2 ^ d).testBit d = !(x.testBit d) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hxd : x / 2 ^ d = (x - 2 ^ d) / 2 ^ d + 1 := by
    conv_lhs => rw [← Nat.sub_add_cancel hx]
    exact Nat.add_div_right _ (by positivity)
  rw [hxd]
  rcases Nat.mod_two_eq_zero_or_one ((x - 2 ^ d) / 2 ^ d) with hmod | hmod <;>
    simp [Nat.add_mod, hmod]

private def outerButterflyCap : ℕ := 2 ^ (2048 * 256)

private lemma applyRevStepOuter_one_cap (d u : ℕ) (hd : d ≤ 10) (hu : u < outerButterflyCap) :
    let hb := (1 <<< d) * 256
    let comb := repLimbMaskStrict (1 <<< (10 - d)) (2 * hb) ((1 <<< hb) - 1)
    let out := ((u &&& comb) <<< hb) + ((u >>> hb) &&& comb)
    out < outerButterflyCap ∧
      ∀ b < 2048 * 256,
        out.testBit b = u.testBit (((b / 256) ^^^ (1 <<< d)) * 256 + b % 256) := by
  intro hb comb out
  have hhb_pos : 0 < hb := by dsimp only [hb]; rw [Nat.shiftLeft_eq, one_mul]; positivity
  have hpow11 : 2 ^ (11 - d) * 2 ^ d = 2048 := by
    rw [← pow_add, show 11 - d + d = 11 by omega]; norm_num
  have hcomb_lt : comb < outerButterflyCap := by
    dsimp only [comb]
    have hcnt : 1 <<< (10 - d) < 65536 := by
      rw [Nat.shiftLeft_eq, one_mul]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.sub_le 10 d)) (by decide)
    have hval_lt : (1 <<< hb) - 1 < 2 ^ (2 * hb) := by
      rw [Nat.shiftLeft_eq, one_mul]
      have h1 : 1 ≤ 2 ^ hb := Nat.one_le_pow _ _ (by decide)
      have h2 : 2 ^ hb < 2 ^ (2 * hb) := Nat.pow_lt_pow_right (by decide) (by omega_safe)
      omega_safe
    rw [repLimbMaskStrict_eq_sum _ _ _ hcnt hval_lt]
    have hsum_lt := sum_lt_pow_mul (2 * hb) (1 <<< (10 - d)) (fun _ => (1 <<< hb) - 1)
      (fun _ _ => hval_lt)
    have hmul : (1 <<< (10 - d)) * (2 * hb) = 2048 * 256 := by
      dsimp only [hb]
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul]
      calc 2 ^ (10 - d) * (2 * (2 ^ d * 256))
          = (2 ^ (10 - d) * 2 ^ d * 2) * 256 := by ring
        _ = 2 ^ (10 - d + d + 1) * 256 := by rw [← pow_add, ← pow_succ]
        _ = 2 ^ 11 * 256 := by congr 2; omega
        _ = 2048 * 256 := by norm_num
    rw [hmul] at hsum_lt; exact hsum_lt
  have hdisj : ((u &&& comb) <<< hb) &&& ((u >>> hb) &&& comb) = 0 := by
    apply Nat.eq_of_testBit_eq
    intro b
    simp only [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_shiftLeft]
    by_cases hlt : b < 2048 * 256
    · by_cases hge : hb ≤ b
      · have h1 : comb.testBit b = !((b / 256).testBit d) :=
          testBit_repLimbMaskStrict_outer d b hd hlt
        have h2 : comb.testBit (b - hb) = !(((b - hb) / 256).testBit d) :=
          testBit_repLimbMaskStrict_outer d (b - hb) hd (by omega_safe)
        have hdiv : (b - hb) / 256 = b / 256 - (1 <<< d) := by
          dsimp only [hb]
          rw [mul_comm (1 <<< d) 256, Nat.sub_mul_div]
        have htb_sub : (b / 256 - (1 <<< d)).testBit d = !((b / 256).testBit d) := by
          have hpow : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
          rw [hpow]
          have hle : 2 ^ d ≤ b / 256 := by
            rw [Nat.le_div_iff_mul_le (by decide)]; dsimp only [hb] at hge; rwa [← hpow]
          exact testBit_sub_two_pow_self hle
        rw [h1, h2, hdiv, htb_sub]
        cases (b / 256).testBit d <;> simp
      · simp [hge]
    · have hb_ge : 2048 * 256 ≤ b := Nat.le_of_not_lt hlt
      have hcomb_b : comb.testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (show comb < 2 ^ (2048 * 256) from hcomb_lt) (Nat.pow_le_pow_right (by decide) hb_ge))
      simp [hcomb_b]
  have hout_eq : out = (((u &&& comb) <<< hb) ||| ((u >>> hb) &&& comb)) :=
    nat_add_eq_or_of_and_eq_zero hdisj
  have hbit_ge : ∀ b, 2048 * 256 ≤ b → out.testBit b = false := by
    intro b hb_ge
    rw [hout_eq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and]
    have hcomb_b : comb.testBit b = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (show comb < 2 ^ (2048 * 256) from hcomb_lt) (Nat.pow_le_pow_right (by decide) hb_ge))
    by_cases hge : hb ≤ b
    · have hle_sub : 2048 * 256 - hb ≤ b - hb := by omega_safe
      by_cases hsub_lt : b - hb < 2048 * 256
      · have hcomb_sub : comb.testBit (b - hb) = !(((b - hb) / 256).testBit d) :=
          testBit_repLimbMaskStrict_outer d (b - hb) hd hsub_lt
        have hdiv_ge : 2048 - (1 <<< d) ≤ (b - hb) / 256 := by
          dsimp only [hb] at hle_sub
          rw [← Nat.sub_mul] at hle_sub
          exact (Nat.le_div_iff_mul_le (by decide)).mpr hle_sub
        have hdiv_lt : (b - hb) / 256 < 2048 := by
          rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hsub_lt
        have htb_true : ((b - hb) / 256).testBit d = true := by
          have hpow : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
          rw [hpow] at hdiv_ge
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have hq : ((b - hb) / 256) / 2 ^ d = 2 ^ (11 - d) - 1 := by
            have h1 : 2048 - 2 ^ d = (2 ^ (11 - d) - 1) * 2 ^ d := by
              rw [Nat.sub_mul, one_mul, hpow11]
            have h2 : (2 ^ (11 - d) - 1) * 2 ^ d ≤ (b - hb) / 256 := by
              rw [← h1]; exact hdiv_ge
            have h3 : (b - hb) / 256 < 2 ^ (11 - d) * 2 ^ d := by
              rw [hpow11]; exact hdiv_lt
            have hq_ge := Nat.div_le_div_right h2 (c := 2 ^ d)
            rw [Nat.mul_div_cancel _ (by positivity)] at hq_ge
            have hq_lt : ((b - hb) / 256) / 2 ^ d < 2 ^ (11 - d) :=
              (Nat.div_lt_iff_lt_mul (by positivity)).mpr h3
            omega_safe
          rw [hq]
          have hpow_pos : 1 ≤ 2 ^ (11 - d) := Nat.one_le_pow _ _ (by decide)
          have heven : 2 ∣ 2 ^ (11 - d) := by
            have : 11 - d = (10 - d) + 1 := by omega
            rw [this, pow_succ]; exact dvd_mul_left 2 _
          obtain ⟨m, hm⟩ := heven
          have hm_pos : 1 ≤ m := by omega_safe
          have : 2 ^ (11 - d) - 1 = 2 * (m - 1) + 1 := by omega_safe
          rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt (by decide)]
          rfl
        simp [hge, hcomb_sub, htb_true, hcomb_b]
      · have hsub_ge : 2048 * 256 ≤ b - hb := Nat.le_of_not_lt hsub_lt
        have hcomb_sub : comb.testBit (b - hb) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show comb < 2 ^ (2048 * 256) from hcomb_lt) (Nat.pow_le_pow_right (by decide) hsub_ge))
        simp [hge, hcomb_sub, hcomb_b]
    · simp [hge, hcomb_b]
  have hout_lt : out < outerButterflyCap := by
    change out < 2 ^ (2048 * 256)
    have hmask : out = out &&& (2 ^ (2048 * 256) - 1) := by
      apply Nat.eq_of_testBit_eq
      intro b
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one]
      by_cases hlt : b < 2048 * 256
      · simp [hlt]
      · have hb_ge : 2048 * 256 ≤ b := Nat.le_of_not_lt hlt
        simp [hlt, hbit_ge b hb_ge]
    rw [hmask]
    exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (by positivity) (by decide))
  refine ⟨hout_lt, fun b hb_lt => ?_⟩
  rw [hout_eq, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_and,
      Nat.testBit_shiftRight]
  have hcomb_b : comb.testBit b = !((b / 256).testBit d) :=
    testBit_repLimbMaskStrict_outer d b hd hb_lt
  have hpow : 1 <<< d = 2 ^ d := by rw [Nat.shiftLeft_eq, one_mul]
  cases htb : (b / 256).testBit d
  · have hxor : (b / 256) ^^^ (1 <<< d) = b / 256 + (1 <<< d) := by
      rw [hpow, nat_xor_two_pow_eq_add htb]
    have hadd_lt : b + hb < 2048 * 256 := by
      have hdiv_lt : b / 256 < 2048 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hb_lt
      have : b / 256 + 2 ^ d < 2048 := by
        by_contra hge
        have h1 : 2048 - 2 ^ d ≤ b / 256 := by omega_safe
        have hq : (b / 256) / 2 ^ d = 2 ^ (11 - d) - 1 := by
          have h2 : (2 ^ (11 - d) - 1) * 2 ^ d ≤ b / 256 := by
            rw [Nat.sub_mul, one_mul, hpow11]; exact h1
          have h3 : b / 256 < 2 ^ (11 - d) * 2 ^ d := by
            rw [hpow11]; exact hdiv_lt
          have hge_q := Nat.div_le_div_right h2 (c := 2 ^ d)
          rw [Nat.mul_div_cancel _ (by positivity)] at hge_q
          have hlt := (Nat.div_lt_iff_lt_mul (by positivity)).mpr h3
          omega_safe
        have htb_t : (b / 256).testBit d = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, hq]
          have heven : 2 ∣ 2 ^ (11 - d) := by
            have : 11 - d = (10 - d) + 1 := by omega
            rw [this, pow_succ]; exact dvd_mul_left 2 _
          obtain ⟨m, hm⟩ := heven
          have hm_pos : 1 ≤ m := by
            have : 1 ≤ 2 ^ (11 - d) := Nat.one_le_pow _ _ (by decide); omega_safe
          rw [show 2 ^ (11 - d) - 1 = 2 * (m - 1) + 1 by omega_safe, Nat.mul_add_mod]
          rfl
        rw [htb_t] at htb; cases htb
      have hmod256 : b % 256 < 256 := Nat.mod_lt b (by decide)
      have hdm256 := Nat.div_add_mod b 256
      dsimp only [hb]; rw [hpow]; omega_safe
    have hidx_eq : (((b / 256) ^^^ (1 <<< d)) * 256 + b % 256) = b + hb := by
      rw [hxor, Nat.add_mul]
      have := Nat.div_add_mod b 256
      dsimp only [hb]; omega_safe
    rw [hidx_eq, hcomb_b, htb]
    simp only [Bool.not_false, Bool.and_true, decide_eq_true_eq]
    by_cases hge : hb ≤ b
    · have hcomb_sub : comb.testBit (b - hb) = !(((b - hb) / 256).testBit d) :=
        testBit_repLimbMaskStrict_outer d (b - hb) hd (by omega_safe)
      have hdiv_sub : (b - hb) / 256 = b / 256 - 2 ^ d := by
        dsimp only [hb]; rw [hpow, mul_comm (2 ^ d) 256, Nat.sub_mul_div]
      have htb_sub : (b / 256 - 2 ^ d).testBit d = true := by
        have hle : 2 ^ d ≤ b / 256 := by
          rw [Nat.le_div_iff_mul_le (by decide)]; dsimp only [hb] at hge; rwa [← hpow]
        rw [testBit_sub_two_pow_self hle, htb]; rfl
      rw [hcomb_sub, hdiv_sub, htb_sub]
      simp [hge, Nat.add_comm]
    · simp [hge, Nat.add_comm]
  · have hge_div : 2 ^ d ≤ b / 256 := by
      by_contra hlt
      have htb_f : (b / 256).testBit d = false := Nat.testBit_lt_two_pow (Nat.lt_of_not_ge hlt)
      rw [htb_f] at htb; cases htb
    have hge : hb ≤ b := by
      dsimp only [hb]; rw [hpow]; exact (Nat.le_div_iff_mul_le (by decide)).mp hge_div
    have htb_sub : (b / 256 - 2 ^ d).testBit d = false := by
      rw [testBit_sub_two_pow_self hge_div, htb]; rfl
    have hxor : (b / 256) ^^^ (1 <<< d) = b / 256 - (1 <<< d) := by
      rw [hpow]
      have hadd := nat_xor_two_pow_eq_add htb_sub
      have h1 : ((b / 256 - 2 ^ d) ^^^ 2 ^ d) ^^^ 2 ^ d = (b / 256 - 2 ^ d + 2 ^ d) ^^^ 2 ^ d := by
        rw [hadd]
      rw [nat_xor_cancel_right, Nat.sub_add_cancel hge_div] at h1
      exact h1.symm
    have hidx_eq : (((b / 256) ^^^ (1 <<< d)) * 256 + b % 256) = b - hb := by
      rw [hxor, Nat.sub_mul]
      have := Nat.div_add_mod b 256
      dsimp only [hb]; omega_safe
    have hcomb_sub : comb.testBit (b - hb) = !(((b - hb) / 256).testBit d) :=
      testBit_repLimbMaskStrict_outer d (b - hb) hd (by omega_safe)
    have hdiv_sub : (b - hb) / 256 = b / 256 - 2 ^ d := by
      dsimp only [hb]; rw [hpow, mul_comm (2 ^ d) 256, Nat.sub_mul_div]
    rw [hidx_eq, hcomb_b, htb, hcomb_sub, hdiv_sub, htb_sub]
    simp [hge]

private lemma applyRevStepsOuter_go (k u : ℕ) (hk : k ≤ 11) (hu : u < outerButterflyCap) :
    ∀ i < 1441,
      natLimb 256 (applyRevSteps256 (mkRev2048Steps256.go k) u) i =
        natLimb 256 u ((i + 607) ^^^ (2 ^ k - 1)) := by
  induction k generalizing u with
  | zero =>
      intro i _
      simp only [mkRev2048Steps256.go, applyRevSteps256, Nat.pow_zero, Nat.sub_self, Nat.xor_zero]
      rw [natLimb, natLimb, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      congr 1
      rw [← pow_add]
      congr 1
      ring
  | succ rem ih =>
      intro i hi
      have hrem : rem ≤ 10 := by omega
      have hstep := applyRevStepOuter_one_cap rem u hrem hu
      dsimp only at hstep
      have hdef : mkRev2048Steps256.go (rem + 1) =
          (repLimbMaskStrict (1 <<< (10 - rem)) (2 * ((1 <<< rem) * 256))
            ((1 <<< ((1 <<< rem) * 256)) - 1), (1 <<< rem) * 256) ::
            mkRev2048Steps256.go rem := by
        simp only [mkRev2048Steps256.go, withStrictNat_eq]
      rw [hdef, applyRevSteps256]
      simp only [withStrictNat_eq]
      rw [ih _ (by omega) hstep.1 i hi]
      apply Nat.eq_of_testBit_eq
      intro r
      by_cases hr : r < 256
      · rw [natLimb_testBit _ _ _ r hr, natLimb_testBit _ _ _ r hr]
        have hb_lt : (((i + 607) ^^^ (2 ^ rem - 1)) * 256 + r) < 2048 * 256 := by
          have hj_lt : (i + 607) ^^^ (2 ^ rem - 1) < 2048 := by
            change _ < 2 ^ 11
            refine Nat.xor_lt_two_pow (n := 11) (by omega) ?_
            exact lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by decide) (by omega))
          nlinarith
        rw [hstep.2 _ hb_lt]
        have hdiv : (((i + 607) ^^^ (2 ^ rem - 1)) * 256 + r) / 256 =
            (i + 607) ^^^ (2 ^ rem - 1) := by
          rw [mul_comm _ 256, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hr, add_zero]
        have hmod : (((i + 607) ^^^ (2 ^ rem - 1)) * 256 + r) % 256 = r := by
          rw [mul_comm _ 256, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        rw [hdiv, hmod]
        have hpow : 1 <<< rem = 2 ^ rem := by rw [Nat.shiftLeft_eq, one_mul]
        have hxor_eq : ((i + 607) ^^^ (2 ^ rem - 1)) ^^^ (2 ^ rem) =
            (i + 607) ^^^ (2 ^ (rem + 1) - 1) := by
          rw [Nat.xor_assoc]
          congr 1
          have hpos_rem : 0 < 2 ^ rem := Nat.two_pow_pos rem
          have h1 : 2 ^ rem - 1 + 2 ^ rem = 2 ^ (rem + 1) - 1 := by
            rw [pow_succ]; omega
          rw [← h1]
          exact (nat_xor_two_pow_eq_add
            (Nat.testBit_lt_two_pow (Nat.sub_lt hpos_rem (by decide)))).symm
        rw [hpow, hxor_eq]
      · have hr1 : natLimb 256 _ i < 2 ^ 256 := natLimb_lt _ _ _
        have hr2 : natLimb 256 u ((i + 607) ^^^ (2 ^ (rem + 1) - 1)) < 2 ^ 256 := natLimb_lt _ _ _
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hr1 (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hr2 (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))]

lemma applyRevStepsOuter_mkRevSteps (u i : ℕ) (hu : u < 2 ^ (1441 * 256)) (hi : i < 1441) :
    natLimb 256 (applyRevSteps256 mkRev2048Steps256 u) i = natLimb 256 u (1440 - i) := by
  have hu2 : u < outerButterflyCap :=
    lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by decide))
  clear hu
  rw [mkRev2048Steps256, applyRevStepsOuter_go 11 u (le_refl 11) hu2 i hi]
  clear hu2
  congr 1
  have h1 : 2 ^ 11 - 1 = 2047 := by norm_num
  rw [h1]
  have hx_lt : i + 607 < 2 ^ 11 := by omega
  have hxor : (i + 607) ^^^ 2047 = 2047 - (i + 607) := by
    apply Nat.eq_of_testBit_eq
    intro b
    by_cases hb : b < 11
    · rw [Nat.testBit_xor, show (2047 : ℕ) = 2 ^ 11 - 1 from by norm_num,
          Nat.testBit_two_pow_sub_one]
      simp only [hb, decide_true, Bool.xor_true]
      have hcomp : ∀ N x b : ℕ, x < 2 ^ N → b < N →
          (2 ^ N - 1 - x).testBit b = !(x.testBit b) := by
        intro N
        induction N with
        | zero => intro x b _ hb0; omega
        | succ N ih =>
            intro x b hx hbN
            have hpow_pos : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by decide)
            have h2N : 2 ^ (N + 1) - 1 - x = 2 * (2 ^ N - 1 - x / 2) + (1 - x % 2) := by
              rw [pow_succ]; omega
            cases b with
            | zero =>
                rw [h2N, Nat.testBit_zero, Nat.testBit_zero]
                rcases Nat.mod_two_eq_zero_or_one x with h | h <;>
                  simp [Nat.mul_add_mod, h]
            | succ b =>
                rw [h2N, Nat.testBit_succ, Nat.testBit_succ]
                have hdiv : (2 * (2 ^ N - 1 - x / 2) + (1 - x % 2)) / 2 = 2 ^ N - 1 - x / 2 := by
                  omega
                rw [hdiv]
                exact ih (x / 2) b (by rw [pow_succ] at hx; omega) (by omega)
      exact (hcomp 11 (i + 607) b hx_lt hb).symm
    · have hge : 11 ≤ b := Nat.le_of_not_lt hb
      have hpow_le : 2 ^ 11 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hge
      have h1' : ((i + 607) ^^^ 2047).testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le
          (Nat.xor_lt_two_pow (n := 11) hx_lt (by decide)) hpow_le)
      have h2' : (2047 - (i + 607)).testBit b = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by omega : 2047 - (i + 607) < 2 ^ 11) hpow_le)
      rw [h1', h2']
  rw [hxor]; omega

lemma symOk_even_evalLaurentOuterC {u low255L : ℕ}
    (_hlow_def : low255L = repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
    (hu_lt : u < 2 ^ (1441 * 256))
    (_hokLow : (u &&& low255L) = u)
    (hsym : applyRevSteps256 mkRev2048Steps256 u = u) (s : ℝ) :
    evalLaurentOuterC 720 u s =
      (((biasedLimbOuter u 720 : ℝ) / (2 : ℝ) ^ 112 +
        ∑ n ∈ Finset.Icc 1 720,
          (2 * (biasedLimbOuter u (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
            Real.cos ((n : ℝ) * (s / 4)) : ℝ) : ℂ) := by
  have hsym' : ∀ n ≤ 720, biasedLimbOuter u (720 - n) = biasedLimbOuter u (720 + n) := by
    intro n hn
    have h1 : natLimb 256 u (720 - n) = natLimb 256 u (720 + n) := by
      have hrev := applyRevStepsOuter_mkRevSteps u (720 + n) hu_lt (by omega)
      rw [hsym] at hrev
      have hsub : 1440 - (720 + n) = 720 - n := by omega
      rw [hsub] at hrev
      exact hrev.symm
    simp only [biasedLimbOuter, h1]
  rw [evalLaurentOuterC_sym_even hsym' s]
  unfold evalCos8Pi
  congr 1
  simp only [↓reduceIte]
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp only [hn_ne, ↓reduceIte, mul_div_assoc']

lemma symOk_odd_evalLaurentOuterC {u low255L twoBiasL : ℕ}
    (hlow_def : low255L = repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
    (htwo_def : twoBiasL = repLimbMaskStrict 1441 256 (1 <<< 255))
    (hu_lt : u < 2 ^ (1441 * 256))
    (hokLow : (u &&& low255L) = u)
    (hsym : u + applyRevSteps256 mkRev2048Steps256 u = twoBiasL) (s : ℝ) :
    evalLaurentOuterC 720 u s =
      Complex.I *
        ((∑ n ∈ Finset.Icc 1 720,
          (2 * (biasedLimbOuter u (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
            Real.sin ((n : ℝ) * (s / 4)) : ℝ) : ℂ) := by
  have hlimb_add : ∀ i < 1441, natLimb 256 u i + natLimb 256 u (1440 - i) = 2 ^ 255 := by
    intro i hi
    have hlow_lt : ∀ j < 1441, natLimb 256 u j < 2 ^ 255 := by
      have hmask_eq : low255L = repLimbMask 1441 256 (2 ^ 255 - 1) := by
        rw [hlow_def, repLimbMaskStrict_eq, show ((1 <<< 255) - 1 : ℕ) = 2 ^ 255 - 1 by decide]
      exact (and_repLimbMask_eq_self_imp 1441 256 255 u (by decide) (by decide) (by decide)
        (by rwa [← hmask_eq])).2
    have htwo_lt : twoBiasL < 2 ^ (1441 * 256) := by
      rw [htwo_def, repLimbMaskStrict_eq_sum 1441 256 (1 <<< 255) (by decide) (by decide)]
      exact sum_lt_pow_mul 256 1441 _ (fun _ _ => by decide)
    have hrev_lt : applyRevSteps256 mkRev2048Steps256 u < 2 ^ (1441 * 256) :=
      lt_of_le_of_lt (by rw [← hsym]; exact Nat.le_add_left _ _) htwo_lt
    have htwo_sum : twoBiasL = ∑ j ∈ Finset.range 1441, (2 ^ 255 : ℕ) * (2 ^ 256) ^ j := by
      rw [htwo_def, repLimbMaskStrict_eq_sum 1441 256 (1 <<< 255) (by decide)
        (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))]
      simp only [Nat.shiftLeft_eq, one_mul]
    have hsum_eq : u + applyRevSteps256 mkRev2048Steps256 u =
        ∑ j ∈ Finset.range 1441,
          (natLimb 256 u j + natLimb 256 (applyRevSteps256 mkRev2048Steps256 u) j) *
            (2 ^ 256) ^ j := by
      refine (congrArg₂ (· + ·) (nat_eq_sum_natLimb 256 1441 u hu_lt)
        (nat_eq_sum_natLimb 256 1441 (applyRevSteps256 mkRev2048Steps256 u) hrev_lt)).trans ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hdigit_lt : ∀ j < 1441,
        natLimb 256 u j + natLimb 256 (applyRevSteps256 mkRev2048Steps256 u) j < 2 ^ 256 := by
      intro j hj
      rw [applyRevStepsOuter_mkRevSteps u j hu_lt hj]
      have h1 := hlow_lt j hj
      have h2 := hlow_lt (1440 - j) (by omega_safe)
      have : 2 ^ 255 + 2 ^ 255 = 2 ^ 256 := by norm_num
      omega_safe
    have h_limb := natLimb_sum_of_lt 256 1441
      (fun j => natLimb 256 u j + natLimb 256 (applyRevSteps256 mkRev2048Steps256 u) j)
      hdigit_lt i hi
    have h_two := natLimb_sum_of_lt 256 1441 (fun _ => 2 ^ 255)
      (fun _ _ => Nat.pow_lt_pow_right (by decide) (by decide)) i hi
    rw [← hsum_eq, hsym, htwo_sum] at h_limb
    rw [h_two, applyRevStepsOuter_mkRevSteps u i hu_lt hi] at h_limb
    exact h_limb.symm
  have hsym' : ∀ n ≤ 720, biasedLimbOuter u (720 - n) = -biasedLimbOuter u (720 + n) := by
    intro n hn
    have h := hlimb_add (720 + n) (by omega_safe)
    have hsub : 1440 - (720 + n) = 720 - n := by omega_safe
    rw [hsub] at h
    simp only [biasedLimbOuter]
    have hpow : (2 ^ 255 : ℤ) = 2 * (2 ^ 254 : ℤ) := by norm_num
    omega_safe
  rw [evalLaurentOuterC_sym_odd hsym' s]
  unfold evalSin8Pi
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  simp only [hn_ne, ↓reduceIte, mul_div_assoc']

private lemma extractColSlots36_length (q0 mask : ℕ) (cs : List ℕ) :
    (extractColSlots36 q0 mask cs).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons _ _ ih => simp only [extractColSlots36, withStrictNat_eq, List.length_cons, ih]

private lemma extractColSlots36_mem_lt (q0 : ℕ) (cs : List ℕ) :
    ∀ x ∈ extractColSlots36 q0 ((1 <<< 36) - 1) cs, x < 2 ^ 36 := by
  induction cs with
  | nil => intro x hx; simp [extractColSlots36] at hx
  | cons c cs ih =>
      intro x hx
      simp only [extractColSlots36, withStrictNat_eq, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
        exact Nat.mod_lt _ (by positivity)
      · exact ih x hx

private lemma extractColSlots36_getD (q0 mask : ℕ) (cs : List ℕ) (j : ℕ) (hj : j < cs.length) :
    (extractColSlots36 q0 mask cs).getD j 0 = ((cs.getD j 0) >>> q0) &&& mask := by
  induction cs generalizing j with
  | nil => simp at hj
  | cons c cs ih =>
      cases j with
      | zero => simp only [extractColSlots36, withStrictNat_eq, List.getD_cons_zero]
      | succ j =>
          simp only [extractColSlots36, withStrictNat_eq, List.getD_cons_succ]
          exact ih j (by simp at hj; omega)

private lemma list_getD_mem {α : Type*} (xs : List α) (i : ℕ) (d : α) (hi : i < xs.length) :
    xs.getD i d ∈ xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => simp [List.getD_cons_zero]
      | succ i =>
          simp only [List.getD_cons_succ]
          exact List.mem_cons_of_mem x (ih i (by simp at hi; omega))

lemma checkRowsMatchCols_coeff (rows cols : List ℕ)
    (hok : checkRows36MatchCols rows cols = true) :
    rows.length = 104 ∧ cols.length = 633 ∧
      ∀ q < 104, ∀ n < 633,
        natLimb 36 (rows.getD q 0) n = natLimb 36 (cols.getD n 0) q := by
  simp only [checkRows36MatchCols, checkRows36MatchColsSlice, Bool.and_eq_true, beq_iff_eq] at hok
  rcases hok with ⟨⟨hr_len, hc_len⟩, hbuilt⟩
  refine ⟨hr_len, hc_len, fun q hq n hn => ?_⟩
  have haux : ∀ rem q0 qIdx cols',
      cols'.length = 633 →
      qIdx < rem →
      36 ∣ q0 →
      (buildPackedRows104Aux 36 10 ((1 <<< 36) - 1) rem q0 cols').getD qIdx 0 =
        ∑ m ∈ Finset.range 633, natLimb 36 (cols'.getD m 0) (q0 / 36 + qIdx) * (2 ^ 36) ^ m := by
    intro rem
    induction rem with
    | zero => intro _ qIdx _ _ hq0 _; omega
    | succ rem ih =>
        intro q0 qIdx cols' hc' hq' hdvd
        cases qIdx with
        | zero =>
            simp only [buildPackedRows104Aux, withStrictNat_eq, List.getD_cons_zero, Nat.add_zero]
            have hpack := packSlotsTree_eq_sum 36 11
              (extractColSlots36 q0 ((1 <<< 36) - 1) cols')
              (by rw [extractColSlots36_length, hc']; decide)
              (extractColSlots36_mem_lt q0 cols')
            rw [hpack, extractColSlots36_length, hc']
            refine Finset.sum_congr rfl fun m hm => ?_
            rw [Finset.mem_range] at hm
            congr 1
            rcases hdvd with ⟨k, rfl⟩
            rw [Nat.mul_div_right k (by decide),
                extractColSlots36_getD _ _ cols' m (by omega), natLimb,
                Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one,
                Nat.shiftRight_eq_div_pow, mul_comm 36 k]
        | succ qIdx =>
            simp only [buildPackedRows104Aux, withStrictNat_eq, List.getD_cons_succ]
            rw [ih (q0 + 36) qIdx cols' hc' (by omega) (dvd_add hdvd (dvd_refl 36))]
            have hdiv : (q0 + 36) / 36 = q0 / 36 + 1 := by
              rcases hdvd with ⟨k, rfl⟩
              rw [show 36 * k + 36 = 36 * (k + 1) from by ring,
                  Nat.mul_div_right _ (by decide), Nat.mul_div_right _ (by decide)]
            rw [hdiv, add_assoc, add_comm 1 qIdx]
  have hrow_eq : rows.getD q 0 =
      (buildPackedRows104Aux 36 10 ((1 <<< 36) - 1) 104 (0 * 36) cols).getD q 0 := by
    have htake : (rows.drop 0).take 104 = rows := by
      simp [List.drop_zero, List.take_of_length_le (le_of_eq hr_len)]
    rw [htake] at hbuilt
    rw [hbuilt]
  rw [hrow_eq, haux 104 0 q cols hc_len hq (dvd_zero 36)]
  simp only [Nat.zero_div, zero_add]
  exact natLimb_sum_of_lt 36 633 _ (fun _ _ => natLimb_lt _ _ _) n hn

lemma dotRowToScaledOuter_coeff (uRow36 : ℕ) (rows cols : List ℕ)
    (hrows : checkRows36MatchCols rows cols = true)
    (res : Bool × ℕ)
    (hres : dotRow80ToScaled721CPS mkOuterRecContext.mod721 mkOuterRecContext.mask721
      mkOuterRecContext.rep633_80_1 mkOuterRecContext.rep633_256_190
      mkOuterRecContext.exp80To256 uRow36 (buildPackedVRowsBiased80 rows)
      (fun g r => (g, r)) = res)
    (hg : res.1 = true) :
    ∀ n < 721,
      biasedLimbOuter ((res.2 + mkOuterRecContext.bias721) &&& mkOuterRecContext.mask721) n =
        if n < 633 then
          (∑ q ∈ Finset.range 104,
            packed36Coeff uRow36 q * packed36Coeff (cols.getD n 0) q) * (2 ^ 112 : ℤ)
        else 0 := by
  intro n hn
  obtain ⟨hr_len, hc_len, hcoeff⟩ := checkRowsMatchCols_coeff rows cols hrows
  have hrow_sum : ∀ r < 104,
      rows.getD r 0 = ∑ m ∈ Finset.range 633, natLimb 36 (cols.getD m 0) r * (2 ^ 36) ^ m := by
    intro r hr
    have hok := hrows
    simp only [checkRows36MatchCols, checkRows36MatchColsSlice, Bool.and_eq_true, beq_iff_eq] at hok
    have htake : (rows.drop 0).take 104 = rows := by
      simp [List.drop_zero, List.take_of_length_le (le_of_eq hr_len)]
    rw [htake] at hok
    have hpack_lt : ∀ (cols' : List ℕ) (rem q0 : ℕ), cols'.length = 633 →
        ∀ x ∈ buildPackedRows104Aux 36 10 ((1 <<< 36) - 1) rem q0 cols', x < 2 ^ (633 * 36) := by
      intro cols' rem
      induction rem with
      | zero => intro q0 _ x hx; simp [buildPackedRows104Aux] at hx
      | succ rem ihr =>
          intro q0 hc' x hx
          simp only [buildPackedRows104Aux, withStrictNat_eq, List.mem_cons] at hx
          rcases hx with rfl | hx
          · rw [packSlotsTree_eq_sum 36 11 (extractColSlots36 q0 ((1 <<< 36) - 1) cols')
                  (by rw [extractColSlots36_length, hc']; decide)
                  (extractColSlots36_mem_lt q0 cols'),
                extractColSlots36_length, hc']
            exact sum_lt_pow_mul 36 633 _ (fun j hj =>
              extractColSlots36_mem_lt q0 cols' _
                (list_getD_mem _ j 0 (by rw [extractColSlots36_length, hc']; exact hj)))
          · exact ihr (q0 + 36) hc' x hx
    have hmem : rows.getD r 0 ∈ buildPackedRows104Aux 36 10 ((1 <<< 36) - 1) 104 0 cols := by
      rw [hok.2]
      exact list_getD_mem _ r 0 (by rw [← hok.2, hr_len]; exact hr)
    have hrow_lt : rows.getD r 0 < 2 ^ (633 * 36) := hpack_lt cols 104 0 hc_len _ hmem
    rw [nat_eq_sum_natLimb 36 633 (rows.getD r 0) hrow_lt]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [hcoeff r hr m hm]
  have hv_len : (buildPackedVRowsBiased80 rows).length = 104 := by
    unfold buildPackedVRowsBiased80
    simp only [withStrictListNat_eq, id_eq]
    have hlen : ∀ (steps : List (ℕ × ℕ × ℕ)) (xs : List ℕ),
        (expandRows36To80Aux steps xs).length = xs.length := by
      intro steps xs
      induction xs with
      | nil => rfl
      | cons _ _ ih => simp only [expandRows36To80Aux, withStrictNat_eq, List.length_cons, ih]
    rw [hlen, hr_len]
  have hv_eq : ∀ q < 104,
      (buildPackedVRowsBiased80 rows).getD q 0 =
        ∑ m ∈ Finset.range 633,
          (packed36Coeff (cols.getD m 0) q + 2 ^ 35).toNat * (2 ^ 80) ^ m := by
    intro q hq
    have hq_exp : (buildPackedVRowsBiased80 rows).getD q 0 =
        applyStrideSteps (mkExpandStrideSteps 10 36 80) (rows.getD q 0) := by
      unfold buildPackedVRowsBiased80
      simp only [withStrictListNat_eq, id_eq]
      have hlen : ∀ (steps : List (ℕ × ℕ × ℕ)) (xs : List ℕ),
          q < xs.length →
          (expandRows36To80Aux steps xs).getD q 0 = applyStrideSteps steps (xs.getD q 0) := by
        intro steps xs; induction xs generalizing q with
        | nil => intro h; simp at h
        | cons x xs ih =>
            intro h
            cases q with
            | zero => simp only [expandRows36To80Aux, withStrictNat_eq, List.getD_cons_zero]
            | succ q =>
                simp only [expandRows36To80Aux, withStrictNat_eq, List.getD_cons_succ]
                exact ih q (by simp at h; omega)
      exact hlen _ rows (by omega)
    have hrow_lt : rows.getD q 0 < 2 ^ (2 ^ 10 * 36) := by
      rw [hrow_sum q hq]
      exact (sum_lt_pow_mul 36 633 _ (fun _ _ => natLimb_lt _ _ _)).trans_le
        (Nat.pow_le_pow_right (by decide) (by decide))
    rw [hq_exp, applyStrideSteps_mkExpandStrideSteps_natLimb 10 36 80 _ (by decide) (by decide) (by decide) hrow_lt]
    have hsum_split :
        (∑ m ∈ Finset.range (2 ^ 10),
          natLimb 36 (rows.getD q 0) m * (2 ^ 80) ^ m) =
        ∑ m ∈ Finset.range 633, natLimb 36 (rows.getD q 0) m * (2 ^ 80) ^ m := by
      rw [← Finset.sum_subset (Finset.range_mono (by decide : 633 ≤ 2 ^ 10))]
      intro m hm hnot
      rw [Finset.mem_range] at hm hnot
      have hlt : rows.getD q 0 < 2 ^ (633 * 36) := by
        rw [hrow_sum q hq]
        exact sum_lt_pow_mul 36 633 _ (fun _ _ => natLimb_lt _ _ _)
      have hlim_zero : natLimb 36 (rows.getD q 0) m = 0 := by
        rw [natLimb, Nat.div_eq_of_lt (hlt.trans_le
          (Nat.pow_le_pow_right (by decide) (by omega_safe))), Nat.zero_mod]
      simp only [hlim_zero, zero_mul]
    rw [hsum_split]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_range] at hm
    rw [hcoeff q hq m hm]
    rw [packedCoeff_eq_natLimb]
    have hlt36 : natLimb 36 (cols.getD m 0) q < 2 ^ 36 := natLimb_lt _ _ _
    have hto : (((natLimb 36 (cols.getD m 0) q : ℤ) - (2 ^ 35 : ℤ)) + 2 ^ 35).toNat =
        natLimb 36 (cols.getD m 0) q := by omega
    rw [hto]
  -- Unfold `dotRow80ToScaled721CPS.loop` to extract `posF, negF, sPosF, sNegF`
  let loopFn := dotRow80ToScaled721CPS.loop mkOuterRecContext.mod721 mkOuterRecContext.mask721
    mkOuterRecContext.rep633_80_1 mkOuterRecContext.rep633_256_190 mkOuterRecContext.exp80To256
    (fun g r => (g, r)) ((1 <<< 36) - 1) (1 <<< 35)
  have hloop_spec : ∀ (vs : List ℕ) (k0 : ℕ) (pA nA sP sN : ℕ),
      vs.length + k0 = 104 →
      vs = (buildPackedVRowsBiased80 rows).drop k0 →
      (loopFn (uRow36 >>> (k0 * 36)) vs pA nA sP sN).1 = true →
      ∃ pF nF sPF sNF : ℕ,
        pF = pA + ∑ q ∈ Finset.Ico k0 104,
          (if 0 < packed36Coeff uRow36 q then (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0) ∧
        nF = nA + ∑ q ∈ Finset.Ico k0 104,
          (if packed36Coeff uRow36 q < 0 then (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0) ∧
        sPF = sP + ∑ q ∈ Finset.Ico k0 104,
          (if 0 < packed36Coeff uRow36 q then (packed36Coeff uRow36 q).natAbs else 0) ∧
        sNF = sN + ∑ q ∈ Finset.Ico k0 104,
          (if packed36Coeff uRow36 q < 0 then (packed36Coeff uRow36 q).natAbs else 0) ∧
        sPF + sNF < 2 ^ 40 ∧
        (loopFn (uRow36 >>> (k0 * 36)) vs pA nA sP sN).2 =
          ((applyStrideSteps mkOuterRecContext.exp80To256
              ((pF + mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNF <<< 35))) -
               (nF + mkOuterRecContext.rep633_80_1 * (sPF <<< 35))) <<< 112) +
            mkOuterRecContext.mod721 - mkOuterRecContext.rep633_256_190) &&& mkOuterRecContext.mask721 := by
    intro vs
    induction vs with
    | nil =>
        intro k0 pA nA sP sN hlen _ hgL
        have hk104 : k0 = 104 := by simp at hlen; omega
        subst hk104
        simp only [Finset.Ico_self, Finset.sum_empty, add_zero]
        simp only [loopFn, dotRow80ToScaled721CPS.loop, withStrictNat_eq] at hgL ⊢
        by_cases hok : sP + sN < 1 <<< 40
        · have hnot : ¬ (1 <<< 40 ≤ sP + sN) := not_le.mpr hok
          simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte] at hgL ⊢
          exact ⟨pA, nA, sP, sN, rfl, rfl, rfl, rfl, by simpa [Nat.shiftLeft_eq] using hok, rfl⟩
        · have hge : 1 <<< 40 ≤ sP + sN := Nat.le_of_not_lt hok
          simp only [hge, decide_true, ↓reduceIte] at hgL
          cases hgL
    | cons vRow vs' ih =>
        intro k0 pA nA sP sN hlen hdrop hgL
        have hk_lt : k0 < 104 := by simp at hlen; omega
        have hvRow_eq : vRow = (buildPackedVRowsBiased80 rows).getD k0 0 := by
          have hget := congrArg (fun l => l.getD 0 0) hdrop
          simpa only [List.getD_cons_zero, list_getD_drop, Nat.add_zero] using hget
        have hdrop' : vs' = (buildPackedVRowsBiased80 rows).drop (k0 + 1) := by
          have htl := congrArg List.tail hdrop
          simpa [List.tail_drop] using htl
        have hu_next : (uRow36 >>> (k0 * 36)) >>> 36 = uRow36 >>> ((k0 + 1) * 36) := by
          rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
              Nat.div_div_eq_div_mul, ← pow_add, show k0 * 36 + 36 = (k0 + 1) * 36 by ring]
        have hslot : (uRow36 >>> (k0 * 36)) &&& ((1 <<< 36) - 1) = natLimb 36 uRow36 k0 := by
          rw [natLimb, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
        have hIco : Finset.Ico k0 104 = insert k0 (Finset.Ico (k0 + 1) 104) := by
          ext q; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hcoeff_k0 : packed36Coeff uRow36 k0 = (natLimb 36 uRow36 k0 : ℤ) - (2 ^ 35 : ℤ) := packedCoeff_eq_natLimb uRow36 k0
        simp only [loopFn, dotRow80ToScaled721CPS.loop, withStrictNat_eq] at hgL ⊢
        rw [hslot, hu_next] at hgL ⊢
        by_cases heq : natLimb 36 uRow36 k0 = 1 <<< 35
        · have hz : packed36Coeff uRow36 k0 = 0 := by rw [hcoeff_k0, heq]; decide
          simp only [heq, beq_self_eq_true, ↓reduceIte] at hgL ⊢
          rcases ih (k0 + 1) pA nA sP sN (by simp at hlen; omega) hdrop' hgL with
            ⟨pF, nF, sPF, sNF, hpF, hnF, hsPF, hsNF, hsum, hres2⟩
          refine ⟨pF, nF, sPF, sNF, ?_, ?_, ?_, ?_, hsum, hres2⟩ <;>
            · rw [hIco, Finset.sum_insert (by simp)]; simp [hz]; assumption
        · have hne : (natLimb 36 uRow36 k0 == 1 <<< 35) = false := beq_false_of_ne heq
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at hgL ⊢
          by_cases hgt : (1 <<< 35) < natLimb 36 uRow36 k0
          · have hpos_c : 0 < packed36Coeff uRow36 k0 := by
              rw [hcoeff_k0]; rw [Nat.shiftLeft_eq, one_mul] at hgt; omega
            have hmag : natLimb 36 uRow36 k0 - (1 <<< 35) = (packed36Coeff uRow36 k0).natAbs := by
              rw [hcoeff_k0]; rw [Nat.shiftLeft_eq, one_mul] at hgt ⊢; omega
            simp only [hgt, ↓reduceIte] at hgL ⊢
            rcases ih (k0 + 1) (pA + (natLimb 36 uRow36 k0 - (1 <<< 35)) * vRow) nA
                (sP + (natLimb 36 uRow36 k0 - (1 <<< 35))) sN
                (by simp at hlen; omega) hdrop' hgL with
              ⟨pF, nF, sPF, sNF, hpF, hnF, hsPF, hsNF, hsum, hres2⟩
            refine ⟨pF, nF, sPF, sNF, ?_, ?_, ?_, ?_, hsum, hres2⟩
            · rw [hIco, Finset.sum_insert (by simp), if_pos hpos_c, ← hvRow_eq, ← hmag]; omega
            · rw [hIco, Finset.sum_insert (by simp), if_neg (by omega), zero_add]; exact hnF
            · rw [hIco, Finset.sum_insert (by simp), if_pos hpos_c, ← hmag]; omega
            · rw [hIco, Finset.sum_insert (by simp), if_neg (by omega), zero_add]; exact hsNF
          · have hlt_c : packed36Coeff uRow36 k0 < 0 := by
              rw [hcoeff_k0]; rw [Nat.shiftLeft_eq, one_mul] at heq hgt; omega
            have hmag : (1 <<< 35) - natLimb 36 uRow36 k0 = (packed36Coeff uRow36 k0).natAbs := by
              rw [hcoeff_k0]; rw [Nat.shiftLeft_eq, one_mul] at heq hgt ⊢; omega
            simp only [hgt, ↓reduceIte] at hgL ⊢
            rcases ih (k0 + 1) pA (nA + ((1 <<< 35) - natLimb 36 uRow36 k0) * vRow) sP
                (sN + ((1 <<< 35) - natLimb 36 uRow36 k0))
                (by simp at hlen; omega) hdrop' hgL with
              ⟨pF, nF, sPF, sNF, hpF, hnF, hsPF, hsNF, hsum, hres2⟩
            refine ⟨pF, nF, sPF, sNF, ?_, ?_, ?_, ?_, hsum, hres2⟩
            · rw [hIco, Finset.sum_insert (by simp), if_neg (by omega), zero_add]; exact hpF
            · rw [hIco, Finset.sum_insert (by simp), if_pos hlt_c, ← hvRow_eq, ← hmag]; omega
            · rw [hIco, Finset.sum_insert (by simp), if_neg (by omega), zero_add]; exact hsPF
            · rw [hIco, Finset.sum_insert (by simp), if_pos hlt_c, ← hmag]; omega
  set posF := ∑ q ∈ Finset.range 104,
    if 0 < packed36Coeff uRow36 q then (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0
  set negF := ∑ q ∈ Finset.range 104,
    if packed36Coeff uRow36 q < 0 then (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0
  set sPosF := ∑ q ∈ Finset.range 104,
    if 0 < packed36Coeff uRow36 q then (packed36Coeff uRow36 q).natAbs else 0
  set sNegF := ∑ q ∈ Finset.range 104,
    if packed36Coeff uRow36 q < 0 then (packed36Coeff uRow36 q).natAbs else 0
  have hposF : posF = ∑ q ∈ Finset.range 104,
      if 0 < packed36Coeff uRow36 q then (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0 := rfl
  have hnegF : negF = ∑ q ∈ Finset.range 104,
      if packed36Coeff uRow36 q < 0 then (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0 := rfl
  have hsPosF : sPosF = ∑ q ∈ Finset.range 104,
      if 0 < packed36Coeff uRow36 q then (packed36Coeff uRow36 q).natAbs else 0 := rfl
  have hsNegF : sNegF = ∑ q ∈ Finset.range 104,
      if packed36Coeff uRow36 q < 0 then (packed36Coeff uRow36 q).natAbs else 0 := rfl
  have hres_start : loopFn (uRow36 >>> (0 * 36)) (buildPackedVRowsBiased80 rows) 0 0 0 0 = res := by
    rw [← hres]
    unfold dotRow80ToScaled721CPS
    simp only [loopFn, withStrictNat_eq, Nat.zero_mul, Nat.shiftRight_zero]
  have hloop0 := hloop_spec (buildPackedVRowsBiased80 rows) 0 0 0 0 0 hv_len rfl (by rw [hres_start]; exact hg)
  rcases hloop0 with ⟨pF, nF, sPF, sNF, hpF, hnF, hsPF, hsNF, hsum_lt, hres_eq⟩
  have hpF_eq : pF = posF := by simpa only [Nat.Ico_zero_eq_range, zero_add] using hpF
  have hnF_eq : nF = negF := by simpa only [Nat.Ico_zero_eq_range, zero_add] using hnF
  have hsPF_eq : sPF = sPosF := by simpa only [Nat.Ico_zero_eq_range, zero_add] using hsPF
  have hsNF_eq : sNF = sNegF := by simpa only [Nat.Ico_zero_eq_range, zero_add] using hsNF
  have hgScaled : res.2 =
      ((applyStrideSteps mkOuterRecContext.exp80To256
          ((posF + mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35))) -
           (negF + mkOuterRecContext.rep633_80_1 * (sPosF <<< 35))) <<< 112) +
        mkOuterRecContext.mod721 - mkOuterRecContext.rep633_256_190) &&& mkOuterRecContext.mask721 := by
    rw [← hres_start, hres_eq, hpF_eq, hnF_eq, hsPF_eq, hsNF_eq]
  set gScaled := res.2
  let D : ℕ → ℤ := fun m =>
    ∑ q ∈ Finset.range 104, packed36Coeff uRow36 q * packed36Coeff (cols.getD m 0) q + (2 ^ 78 : ℤ)
  have hD_bounds : ∀ m < 633, 0 ≤ D m ∧ D m < 2 ^ 80 := by
    intro m hm
    have hsum_abs : |∑ q ∈ Finset.range 104, packed36Coeff uRow36 q * packed36Coeff (cols.getD m 0) q| ≤
        (sPosF + sNegF : ℤ) * 2 ^ 35 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have h1 : ∀ q ∈ Finset.range 104,
          |packed36Coeff uRow36 q * packed36Coeff (cols.getD m 0) q| ≤
            ((if 0 < packed36Coeff uRow36 q then (packed36Coeff uRow36 q).natAbs else 0 : ℕ) +
             (if packed36Coeff uRow36 q < 0 then (packed36Coeff uRow36 q).natAbs else 0 : ℕ) : ℤ) * 2 ^ 35 := by
        intro q _
        rw [abs_mul]
        have hv : |packed36Coeff (cols.getD m 0) q| ≤ (2 ^ 35 : ℤ) := by
          rw [packedCoeff_eq_natLimb, abs_le]; have := natLimb_lt 36 (cols.getD m 0) q; omega_safe
        refine (mul_le_mul_of_nonneg_left hv (abs_nonneg _)).trans ?_
        gcongr
        rw [Int.abs_eq_natAbs]
        rcases lt_trichotomy (packed36Coeff uRow36 q) 0 with hlt | heq | hgt
        · have hn1 : ¬ 0 < packed36Coeff uRow36 q := by omega_safe
          simp only [hn1, hlt, ↓reduceIte, Nat.cast_zero, zero_add]; exact le_rfl
        · simp only [heq, lt_self_iff_false, ↓reduceIte, Int.natAbs_zero, Nat.cast_zero, add_zero]; exact le_rfl
        · have hn1 : ¬ packed36Coeff uRow36 q < 0 := by omega_safe
          simp only [hgt, hn1, ↓reduceIte, Nat.cast_zero, add_zero]; exact le_rfl
      refine (Finset.sum_le_sum h1).trans ?_
      rw [← Finset.sum_mul, Finset.sum_add_distrib]
      push_cast
      rw [← Nat.cast_sum, ← Nat.cast_sum, ← hsPosF, ← hsNegF]
    have hlt_pow : (sPosF + sNegF : ℤ) < 2 ^ 40 := by omega_safe
    have hbd : |∑ q ∈ Finset.range 104, packed36Coeff uRow36 q * packed36Coeff (cols.getD m 0) q| < 2 ^ 75 := by
      calc |∑ q ∈ Finset.range 104, packed36Coeff uRow36 q * packed36Coeff (cols.getD m 0) q|
          ≤ (sPosF + sNegF : ℤ) * 2 ^ 35 := hsum_abs
        _ < 2 ^ 40 * 2 ^ 35 := by gcongr
        _ = 2 ^ 75 := by norm_num
    dsimp only [D]
    have := abs_lt.mp hbd
    omega_safe
  let cVal : ℕ → ℕ := fun j =>
    if j < 633 then
      ((∑ q ∈ Finset.range 104, packed36Coeff uRow36 q * packed36Coeff (cols.getD j 0) q) * (2 ^ 112 : ℤ) +
        (2 ^ 254 : ℤ)).toNat
    else 2 ^ 254
  have hc_lt : ∀ j < 721, cVal j < 2 ^ 256 := by
    intro j _
    dsimp only [cVal]
    split_ifs with hj
    · have := hD_bounds j hj; dsimp only [D] at this; omega_safe
    · norm_num
  have hgBiased_eq :
      (posF + mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35))) -
        (negF + mkOuterRecContext.rep633_80_1 * (sPosF <<< 35)) =
      ∑ m ∈ Finset.range 633, (D m).toNat * (2 ^ 80) ^ m := by
    have hrep80 : mkOuterRecContext.rep633_80_1 = ∑ n ∈ Finset.range 633, (1 : ℕ) * (2 ^ 80) ^ n := by
      dsimp only [mkOuterRecContext]
      exact repLimbMaskStrict_eq_sum 633 80 1 (by decide) (by decide)
    have hz :
        ((posF : ℤ) + (mkOuterRecContext.rep633_80_1 : ℤ) * ((2 ^ 78 : ℤ) + (sNegF : ℤ) * 2 ^ 35)) -
        ((negF : ℤ) + (mkOuterRecContext.rep633_80_1 : ℤ) * ((sPosF : ℤ) * 2 ^ 35)) =
        ∑ n ∈ Finset.range 633, D n * ((2 ^ 80 : ℤ) ^ n) := by
      have hposZ : (posF : ℤ) =
          ∑ n ∈ Finset.range 633,
            (∑ q ∈ Finset.range 104,
              (if 0 < packed36Coeff uRow36 q then packed36Coeff uRow36 q *
                (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0)) * ((2 ^ 80 : ℤ) ^ n) := by
        rw [hposF]; push_cast
        have h1 : ∀ q ∈ Finset.range 104,
            ((if 0 < packed36Coeff uRow36 q then
                (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0 : ℕ) : ℤ) =
              ∑ n ∈ Finset.range 633,
                (if 0 < packed36Coeff uRow36 q then packed36Coeff uRow36 q *
                  (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0) * ((2 ^ 80 : ℤ) ^ n) := by
          intro q hq
          rw [Finset.mem_range] at hq
          split_ifs with hp
          · rw [Nat.cast_mul, hv_eq q hq]; push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            have hnat : ((packed36Coeff uRow36 q).natAbs : ℤ) = packed36Coeff uRow36 q :=
              Int.natAbs_of_nonneg (by omega)
            have hvnn : 0 ≤ packed36Coeff (cols.getD n 0) q + (2 ^ 35 : ℤ) := by
              rw [packedCoeff_eq_natLimb]; omega
            rw [hnat, Int.toNat_of_nonneg hvnn]; ring
          · simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
      have hnegZ : (negF : ℤ) =
          ∑ n ∈ Finset.range 633,
            (∑ q ∈ Finset.range 104,
              (if packed36Coeff uRow36 q < 0 then (-packed36Coeff uRow36 q) *
                (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0)) * ((2 ^ 80 : ℤ) ^ n) := by
        rw [hnegF]; push_cast
        have h1 : ∀ q ∈ Finset.range 104,
            ((if packed36Coeff uRow36 q < 0 then
                (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0 : ℕ) : ℤ) =
              ∑ n ∈ Finset.range 633,
                (if packed36Coeff uRow36 q < 0 then (-packed36Coeff uRow36 q) *
                  (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0) * ((2 ^ 80 : ℤ) ^ n) := by
          intro q hq
          rw [Finset.mem_range] at hq
          split_ifs with hp
          · rw [Nat.cast_mul, hv_eq q hq]; push_cast
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            have hnat : ((packed36Coeff uRow36 q).natAbs : ℤ) = -packed36Coeff uRow36 q := by
              omega
            have hvnn : 0 ≤ packed36Coeff (cols.getD n 0) q + (2 ^ 35 : ℤ) := by
              rw [packedCoeff_eq_natLimb]; omega
            rw [hnat, Int.toNat_of_nonneg hvnn]; ring
          · simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
      have hsPosZ : (sPosF : ℤ) =
          ∑ q ∈ Finset.range 104,
            (if 0 < packed36Coeff uRow36 q then packed36Coeff uRow36 q else 0) := by
        rw [hsPosF]; push_cast
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with hp <;> [exact Int.natAbs_of_nonneg (by omega); rfl]
      have hsNegZ : (sNegF : ℤ) =
          ∑ q ∈ Finset.range 104,
            (if packed36Coeff uRow36 q < 0 then -packed36Coeff uRow36 q else 0) := by
        rw [hsNegF]; push_cast
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with hp <;> [omega; rfl]
      rw [hposZ, hnegZ, hrep80]; push_cast
      simp_rw [one_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [← add_mul, ← sub_mul]
      congr 1
      dsimp only [D]
      rw [hsPosZ, hsNegZ, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      have hterm : (∑ q ∈ Finset.range 104,
          ((if 0 < packed36Coeff uRow36 q then packed36Coeff uRow36 q *
              (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0) +
           (if packed36Coeff uRow36 q < 0 then -packed36Coeff uRow36 q else 0) * 2 ^ 35 -
           ((if packed36Coeff uRow36 q < 0 then (-packed36Coeff uRow36 q) *
              (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0) +
            (if 0 < packed36Coeff uRow36 q then packed36Coeff uRow36 q else 0) * 2 ^ 35))) =
          ∑ q ∈ Finset.range 104, packed36Coeff uRow36 q * packed36Coeff (cols.getD n 0) q := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rcases lt_trichotomy (packed36Coeff uRow36 q) 0 with hlt | heq | hgt
        · have hn1 : ¬ 0 < packed36Coeff uRow36 q := by omega_safe
          simp only [hn1, hlt, ↓reduceIte]; ring
        · simp [heq]
        · have hn1 : ¬ packed36Coeff uRow36 q < 0 := by omega_safe
          simp only [hgt, hn1, ↓reduceIte]; ring
      linarith
    have hnn : 0 ≤ ∑ n ∈ Finset.range 633, D n * ((2 ^ 80 : ℤ) ^ n) :=
      Finset.sum_nonneg fun n hn => mul_nonneg (hD_bounds n (Finset.mem_range.mp hn)).1 (by positivity)
    have hsub_le : negF + mkOuterRecContext.rep633_80_1 * (sPosF <<< 35) ≤
        posF + mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35)) := by
      rw [← hz] at hnn
      have h1 : (mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35)) : ℕ) =
          mkOuterRecContext.rep633_80_1 * (2 ^ 78 + sNegF * 2 ^ 35) := by
        simp only [Nat.shiftLeft_eq, one_mul]
      have h2 : (mkOuterRecContext.rep633_80_1 * (sPosF <<< 35) : ℕ) =
          mkOuterRecContext.rep633_80_1 * (sPosF * 2 ^ 35) := by
        simp only [Nat.shiftLeft_eq]
      rw [h1, h2]; exact_mod_cast (by linarith : (negF : ℤ) + _ ≤ (posF : ℤ) + _)
    apply Int.ofNat.inj
    rw [Nat.cast_sub hsub_le]; push_cast
    have h1 : ((mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35)) : ℕ) : ℤ) =
        (mkOuterRecContext.rep633_80_1 : ℤ) * ((2 ^ 78 : ℤ) + (sNegF : ℤ) * 2 ^ 35) := by
      simp only [Nat.shiftLeft_eq, one_mul]; push_cast; ring
    have h2 : ((mkOuterRecContext.rep633_80_1 * (sPosF <<< 35) : ℕ) : ℤ) =
        (mkOuterRecContext.rep633_80_1 : ℤ) * ((sPosF : ℤ) * 2 ^ 35) := by
      simp only [Nat.shiftLeft_eq]; push_cast; ring
    rw [h1, h2, hz]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [Int.toNat_of_nonneg (hD_bounds n hn).1]
  have hgBiased_lt :
      (posF + mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35))) -
        (negF + mkOuterRecContext.rep633_80_1 * (sPosF <<< 35)) < 2 ^ (633 * 80) := by
    rw [hgBiased_eq]
    exact sum_lt_pow_mul 80 633 _ (fun n hn => by
      have := hD_bounds n hn; omega_safe)
  have hexp256 :
      applyStrideSteps mkOuterRecContext.exp80To256
        ((posF + mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35))) -
         (negF + mkOuterRecContext.rep633_80_1 * (sPosF <<< 35))) =
      ∑ n ∈ Finset.range 633, (D n).toNat * (2 ^ 256) ^ n := by
    dsimp only [mkOuterRecContext]
    rw [applyStrideSteps_mkExpandStrideSteps_natLimb 10 80 256 _ (by decide) (by decide) (by decide)
      (lt_of_lt_of_le hgBiased_lt (Nat.pow_le_pow_right (by decide) (by decide)))]
    rw [hgBiased_eq]
    have hsum_split :
        (∑ n ∈ Finset.range (2 ^ 10),
          natLimb 80 (∑ m ∈ Finset.range 633, (D m).toNat * (2 ^ 80) ^ m) n * (2 ^ 256) ^ n) =
        ∑ n ∈ Finset.range 633,
          natLimb 80 (∑ m ∈ Finset.range 633, (D m).toNat * (2 ^ 80) ^ m) n * (2 ^ 256) ^ n := by
      rw [← Finset.sum_subset (Finset.range_mono (by decide : 633 ≤ 2 ^ 10))]
      intro n hn hnot
      rw [Finset.mem_range] at hn hnot
      have hdiv0 : (∑ m ∈ Finset.range 633, (D m).toNat * (2 ^ 80) ^ m) / 2 ^ (n * 80) = 0 :=
        Nat.div_eq_of_lt (lt_of_lt_of_le (sum_lt_pow_mul 80 633 _ (fun m hm => by
          have := hD_bounds m hm; omega_safe)) (Nat.pow_le_pow_right (by decide) (by omega_safe)))
      simp only [natLimb, hdiv0, Nat.zero_mod, zero_mul]
    rw [hsum_split]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [natLimb_sum_of_lt 80 633 _ (fun m hm => by have := hD_bounds m hm; omega_safe) n hn]
  -- Now finish `biasedLimbOuter`
  have htarget_lt : (∑ j ∈ Finset.range 721, cVal j * (2 ^ 256) ^ j) < 2 ^ (721 * 256) :=
    sum_lt_pow_mul 256 721 cVal hc_lt
  have hrep190 : mkOuterRecContext.rep633_256_190 =
      ∑ j ∈ Finset.range 633, (2 ^ 190 : ℕ) * (2 ^ 256) ^ j := by
    dsimp only [mkOuterRecContext]
    simpa [Nat.shiftLeft_eq, one_mul] using
      repLimbMaskStrict_eq_sum 633 256 (1 <<< 190) (by decide)
        (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have hbias721 : mkOuterRecContext.bias721 =
      ∑ j ∈ Finset.range 721, (2 ^ 254 : ℕ) * (2 ^ 256) ^ j := by
    dsimp only [mkOuterRecContext]
    simpa [Nat.shiftLeft_eq, one_mul] using
      repLimbMaskStrict_eq_sum 721 256 (1 <<< 254) (by decide)
        (by rw [Nat.shiftLeft_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have hsub190_le : mkOuterRecContext.rep633_256_190 ≤
      (applyStrideSteps mkOuterRecContext.exp80To256
        ((posF + mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35))) -
         (negF + mkOuterRecContext.rep633_80_1 * (sPosF <<< 35))) <<< 112) +
        mkOuterRecContext.mod721 := by
    have h1 : mkOuterRecContext.rep633_256_190 < 2 ^ (633 * 256) := by
      rw [hrep190]
      exact sum_lt_pow_mul 256 633 _ (fun _ _ => Nat.pow_lt_pow_right (by decide) (by decide))
    have h2 : 2 ^ (633 * 256) ≤ mkOuterRecContext.mod721 := by
      dsimp only [mkOuterRecContext]
      rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    omega_safe
  have hmod_eq :
      ((((gScaled + mkOuterRecContext.bias721) &&& mkOuterRecContext.mask721 : ℕ) : ℤ)) ≡
        ((∑ j ∈ Finset.range 721, cVal j * (2 ^ 256) ^ j : ℕ) : ℤ) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
    have hmask : mkOuterRecContext.mask721 = 2 ^ (721 * 256) - 1 := by
      dsimp only [mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
    have hmodL : mkOuterRecContext.mod721 = 2 ^ (721 * 256) := by
      dsimp only [mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
    rw [hmask, nat_and_two_pow_sub_one, Int.natCast_emod]
    refine (Int.mod_modEq _ _).trans ?_
    rw [hgScaled, hmask, nat_and_two_pow_sub_one, Nat.cast_add, Int.natCast_emod,
        Nat.cast_sub hsub190_le, Nat.cast_add, hmodL]
    have hstep1 :
        ((((((applyStrideSteps mkOuterRecContext.exp80To256
              ((posF + mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35))) -
               (negF + mkOuterRecContext.rep633_80_1 * (sPosF <<< 35))) <<< 112 : ℕ) : ℤ) +
            ((2 ^ (721 * 256) : ℕ) : ℤ) - (mkOuterRecContext.rep633_256_190 : ℤ)) %
            ((2 ^ (721 * 256) : ℕ) : ℤ)) + (mkOuterRecContext.bias721 : ℤ)) : ℤ) ≡
          ((applyStrideSteps mkOuterRecContext.exp80To256
              ((posF + mkOuterRecContext.rep633_80_1 * ((1 <<< 78) + (sNegF <<< 35))) -
               (negF + mkOuterRecContext.rep633_80_1 * (sPosF <<< 35))) <<< 112 : ℕ) : ℤ) +
            ((2 ^ (721 * 256) : ℕ) : ℤ) - (mkOuterRecContext.rep633_256_190 : ℤ) +
            (mkOuterRecContext.bias721 : ℤ) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] :=
      (Int.mod_modEq _ _).add_right _
    refine hstep1.trans ?_
    rw [hexp256, Nat.shiftLeft_eq, hrep190, hbias721]
    push_cast
    have hsplit : (∑ j ∈ Finset.range 721, ((cVal j : ℤ) * ((2 ^ 256 : ℤ) ^ j))) =
        (∑ j ∈ Finset.range 633, ((cVal j : ℤ) * ((2 ^ 256 : ℤ) ^ j))) +
        ∑ j ∈ Finset.Ico 633 721, ((cVal j : ℤ) * ((2 ^ 256 : ℤ) ^ j)) :=
      (Finset.sum_range_add_sum_Ico _ (by decide : 633 ≤ 721)).symm
    have hbias_split : (∑ j ∈ Finset.range 721, ((2 ^ 254 : ℤ) * ((2 ^ 256 : ℤ) ^ j))) =
        (∑ j ∈ Finset.range 633, ((2 ^ 254 : ℤ) * ((2 ^ 256 : ℤ) ^ j))) +
        ∑ j ∈ Finset.Ico 633 721, ((2 ^ 254 : ℤ) * ((2 ^ 256 : ℤ) ^ j)) :=
      (Finset.sum_range_add_sum_Ico _ (by decide : 633 ≤ 721)).symm
    have hico : (∑ j ∈ Finset.Ico 633 721, ((cVal j : ℤ) * ((2 ^ 256 : ℤ) ^ j))) =
        ∑ j ∈ Finset.Ico 633 721, ((2 ^ 254 : ℤ) * ((2 ^ 256 : ℤ) ^ j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hnot : ¬ j < 633 := by omega_safe
      simp only [cVal, hnot, ↓reduceIte]; push_cast; rfl
    rw [hsplit, hbias_split, hico, Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have h633 :
        (∑ x ∈ Finset.range 633, ((D x).toNat : ℤ) * ((2 ^ 256 : ℤ) ^ x)) * (2 ^ 112 : ℤ) -
          (∑ j ∈ Finset.range 633, (2 ^ 190 : ℤ) * ((2 ^ 256 : ℤ) ^ j)) +
          (∑ j ∈ Finset.range 633, (2 ^ 254 : ℤ) * ((2 ^ 256 : ℤ) ^ j)) =
        ∑ j ∈ Finset.range 633, (cVal j : ℤ) * ((2 ^ 256 : ℤ) ^ j) := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hDnn := (hD_bounds j hj).1
      rw [Int.toNat_of_nonneg hDnn]
      have hcv : (cVal j : ℤ) =
          (∑ q ∈ Finset.range 104,
            packed36Coeff uRow36 q * packed36Coeff (cols.getD j 0) q) * (2 ^ 112 : ℤ) +
          (2 ^ 254 : ℤ) := by
        dsimp only [cVal]
        rw [if_pos hj, Int.toNat_of_nonneg]
        dsimp only [D] at hDnn; linarith
      rw [hcv]
      dsimp only [D]
      ring
    linarith
  have hval_eq : ((gScaled + mkOuterRecContext.bias721) &&& mkOuterRecContext.mask721) =
      ∑ j ∈ Finset.range 721, cVal j * (2 ^ 256) ^ j := by
    have h1 : (gScaled + mkOuterRecContext.bias721) &&& mkOuterRecContext.mask721 < 2 ^ (721 * 256) := by
      have hmask : mkOuterRecContext.mask721 = 2 ^ (721 * 256) - 1 := by
        dsimp only [mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
      rw [hmask, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
    exact nat_eq_of_zmodEq_lt hmod_eq h1 htarget_lt
  rw [biasedLimbOuter, hval_eq, natLimb_sum_of_lt 256 721 cVal hc_lt n hn]
  dsimp only [cVal]
  split_ifs with hlt
  · have hnn : 0 ≤ (∑ q ∈ Finset.range 104,
        packed36Coeff uRow36 q * packed36Coeff (cols.getD n 0) q) * (2 ^ 112 : ℤ) +
        (2 ^ 254 : ℤ) := by
      have := (hD_bounds n hlt).1; dsimp only [D] at this; linarith
    rw [Int.toNat_of_nonneg hnn]; ring
  · push_cast; ring

private lemma dotRowToScaledOuterCPS_lt (uRow36 : ℕ) (vRows80 : List ℕ) :
    let ctx := mkOuterRecContext
    (dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
      ctx.exp80To256 uRow36 vRows80 (fun g r => (g, r))).2 < 2 ^ (721 * 256) := by
  intro ctx
  have hmask : ctx.mask721 = 2 ^ (721 * 256) - 1 := by
    dsimp only [ctx, mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
  unfold dotRow80ToScaled721CPS
  simp only [withStrictNat_eq]
  suffices hloop : ∀ (uRem : ℕ) (vs : List ℕ) (pA nA sP sN : ℕ),
      (dotRow80ToScaled721CPS.loop ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
        ctx.exp80To256 (fun g r => (g, r)) ((1 <<< 36) - 1) (1 <<< 35) uRem vs pA nA sP sN).2 <
        2 ^ (721 * 256) from hloop uRow36 vRows80 0 0 0 0
  intro uRem vs
  induction vs generalizing uRem with
  | nil =>
      intro pA nA sP sN
      simp only [dotRow80ToScaled721CPS.loop, withStrictNat_eq]
      split_ifs
      · positivity
      · dsimp only; rw [hmask, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
  | cons vRow vs ih =>
      intro pA nA sP sN
      simp only [dotRow80ToScaled721CPS.loop, withStrictNat_eq]
      split_ifs
      · exact ih _ _ _ _ _
      · exact ih _ _ _ _ _
      · exact ih _ _ _ _ _

private lemma dotRowOuterCPS_eta {α : Type}
    (modM maskM rA rB : ℕ) (exp : List (ℕ × ℕ × ℕ)) (uR : ℕ) (vR : List ℕ)
    (f : Bool → ℕ → α) :
    dotRow80ToScaled721CPS modM maskM rA rB exp uR vR f =
      let p := dotRow80ToScaled721CPS modM maskM rA rB exp uR vR (fun g r => (g, r))
      f p.1 p.2 := by
  unfold dotRow80ToScaled721CPS
  simp only [withStrictNat_eq]
  suffices hl : ∀ (uRem : ℕ) (vs : List ℕ) (pA nA sP sN : ℕ),
      dotRow80ToScaled721CPS.loop modM maskM rA rB exp f ((1 <<< 36) - 1) (1 <<< 35) uRem vs pA nA sP sN =
      let p := dotRow80ToScaled721CPS.loop modM maskM rA rB exp (fun g r => (g, r))
        ((1 <<< 36) - 1) (1 <<< 35) uRem vs pA nA sP sN
      f p.1 p.2 from hl uR vR 0 0 0 0
  intro uRem vs
  induction vs generalizing uRem with
  | nil =>
      intro pA nA sP sN
      simp only [dotRow80ToScaled721CPS.loop, withStrictNat_eq]
      split_ifs <;> rfl
  | cons v vs ihv =>
      intro pA nA sP sN
      simp only [dotRow80ToScaled721CPS.loop, withStrictNat_eq]
      split_ifs <;> exact ihv _ _ _ _ _

/-! ## 5. Seed and Recurrence Step Soundness -/

lemma outerDUSpec_eval (s : ℝ) :
    let ctx := mkOuterRecContext
    let uDU65 := (ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1)
    ‖evalLaurentOuterC 32 uDU65 s - Complex.I * (outerPeriodicShift s : ℂ)‖ ≤
      (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 ∧
    ‖evalLaurentOuterC 32 uDU65 s‖ ≤ (ctx.w1DU : ℝ) / (2 : ℝ) ^ 112 := by
  intro ctx uDU65
  -- By `buildOuterDUSpec`, `ctx.dU65` is `packIntListPow2 256 (1 <<< 254) dUList` where `dUList`
  -- has length `65` and each mode `(m, num, den)` satisfies `|q / 2^112 - num / (2 * den)| ≤ 1 / (2 * 2^112)`
  -- (or `0` when `rem = 0`), and `e^{i m s / 4} - e^{-i m s / 4} = 2 I sin(m s / 4)`.
  have hw1 : ctx.w1DU = sumNatAbs buildOuterDUSpec.1 := rfl
  have hnorm_le : ‖evalLaurentOuterC 32 uDU65 s‖ ≤ (ctx.w1DU : ℝ) / (2 : ℝ) ^ 112 := by
    refine (norm_evalLaurentOuterC_le 32 uDU65 s).trans ?_
    rw [← Finset.sum_div, div_le_div_iff_of_pos_right (by positivity)]
    have hlim : ∀ idx < 65, biasedLimbOuter uDU65 idx = buildOuterDUSpec.1.getD idx 0 := by
      intro idx hidx
      -- `buildOuterDUSpec.1` is static (`decide` or `packIntListPow2_sub_dvd`)
      have : ∀ (i : ℕ), i < 65 →
          biasedLimbOuter ((packIntListPow2 256 (1 <<< 254) buildOuterDUSpec.1 +
            repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1)) i =
            buildOuterDUSpec.1.getD i 0 := by
        decide
      exact this idx hidx
    have hsum_eq : (∑ idx ∈ Finset.range (2 * 32 + 1), |(biasedLimbOuter uDU65 idx : ℝ)|) =
        (sumNatAbs buildOuterDUSpec.1 : ℝ) := by
      have h1 : ∀ idx ∈ Finset.range 65,
          |(biasedLimbOuter uDU65 idx : ℝ)| = ((buildOuterDUSpec.1.getD idx 0).natAbs : ℝ) := by
        intro idx hidx
        rw [Finset.mem_range] at hidx
        rw [hlim idx hidx, ← Int.cast_abs, Int.abs_eq_natAbs]
        rfl
      rw [show 2 * 32 + 1 = 65 from rfl, Finset.sum_congr rfl h1]
      decide
    exact le_of_eq hsum_eq
  refine ⟨?_, hnorm_le⟩
  -- For the approximation error `‖evalLaurentOuterC 32 uDU65 s - Complex.I * outerPeriodicShift s‖`:
  -- Decompose `outerPeriodicShift s` via `outerPeriodicShift_eq_ramp_add` and match the 8 modes!
  have hmodes :
      (outerPeriodicShift s : ℂ) =
        ((1225 / 256 : ℝ) * Real.sin (1 * (s / 4)) +
         (-245 / 768 : ℝ) * Real.sin (3 * (s / 4)) +
         (49 / 1280 : ℝ) * Real.sin (5 * (s / 4)) +
         (-5 / 1792 : ℝ) * Real.sin (7 * (s / 4)) +
         (-683664790512221 / 5000000000000000 : ℝ) * Real.sin (8 * (s / 4)) +
         (210251029030421 / 2500000000000000 : ℝ) * Real.sin (16 * (s / 4)) +
         (-2136926142618817 / 50000000000000000 : ℝ) * Real.sin (24 * (s / 4)) +
         (3815733882548219 / 250000000000000000 : ℝ) * Real.sin (32 * (s / 4)) : ℝ) := by
    rw [outerPeriodicShift_eq_ramp_add]
    unfold ramp8Pi
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    dsimp only [pengOuterAmp]
    push_cast
    congr 1
    ring_nf
    simp only [show (2 : ℝ) * s = 8 * (s / 4) by ring,
               show (4 : ℝ) * s = 16 * (s / 4) by ring,
               show (6 : ℝ) * s = 24 * (s / 4) by ring,
               show (8 : ℝ) * s = 32 * (s / 4) by ring]
    ring
  -- Check each of the `65` limbs of `uDU65` explicitly (`decide` on `ℤ`!), then triangle inequality:
  have hlim : ∀ idx < 65, biasedLimbOuter uDU65 idx = buildOuterDUSpec.1.getD idx 0 := by
    intro idx hidx
    have : ∀ i < 65,
        biasedLimbOuter ((packIntListPow2 256 (1 <<< 254) buildOuterDUSpec.1 +
          repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1)) i =
          buildOuterDUSpec.1.getD i 0 := by
      decide
    exact this idx hidx
  -- Pair `32 + m` and `32 - m` in `evalLaurentOuterC 32 uDU65 s`
  have hsym : ∀ m ≤ 32,
      biasedLimbOuter uDU65 (32 - m) = -biasedLimbOuter uDU65 (32 + m) := by
    intro m hm
    rw [hlim (32 - m) (by omega), hlim (32 + m) (by omega)]
    have : ∀ m ≤ 32,
        buildOuterDUSpec.1.getD (32 - m) 0 = -buildOuterDUSpec.1.getD (32 + m) 0 := by
      decide
    exact this m hm
  have heval_du : evalLaurentOuterC 32 uDU65 s =
      Complex.I * ((∑ n ∈ Finset.Icc 1 32,
        (2 * (biasedLimbOuter uDU65 (32 + n) : ℝ) / (2 : ℝ) ^ 112) *
          Real.sin ((n : ℝ) * (s / 4)) : ℝ) : ℂ) := by
    rw [evalLaurentOuterC_sym_odd hsym s]
    unfold evalSin8Pi
    congr 1; congr 1
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp only [hn_ne, ↓reduceIte, mul_div_assoc']
  rw [heval_du, hmodes, ← mul_sub]
  rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  -- Now compare `2 * biasedLimbOuter uDU65 (32 + m) / 2^112` against the exact rational coefficients!
  have heval_sum :
      (∑ n ∈ Finset.Icc 1 32,
        (2 * (biasedLimbOuter uDU65 (32 + n) : ℝ) / (2 : ℝ) ^ 112) * Real.sin ((n : ℝ) * (s / 4))) -
      ((1225 / 256 : ℝ) * Real.sin (1 * (s / 4)) +
       (-245 / 768 : ℝ) * Real.sin (3 * (s / 4)) +
       (49 / 1280 : ℝ) * Real.sin (5 * (s / 4)) +
       (-5 / 1792 : ℝ) * Real.sin (7 * (s / 4)) +
       (-683664790512221 / 5000000000000000 : ℝ) * Real.sin (8 * (s / 4)) +
       (210251029030421 / 2500000000000000 : ℝ) * Real.sin (16 * (s / 4)) +
       (-2136926142618817 / 50000000000000000 : ℝ) * Real.sin (24 * (s / 4)) +
       (3815733882548219 / 250000000000000000 : ℝ) * Real.sin (32 * (s / 4))) =
      ∑ n ∈ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ),
        ((2 * (biasedLimbOuter uDU65 (32 + n) : ℝ) / (2 : ℝ) ^ 112) -
          (if n = 1 then 1225 / 256
           else if n = 3 then -245 / 768
           else if n = 5 then 49 / 1280
           else if n = 7 then -5 / 1792
           else if n = 8 then -683664790512221 / 5000000000000000
           else if n = 16 then 210251029030421 / 2500000000000000
           else if n = 24 then -2136926142618817 / 50000000000000000
           else 3815733882548219 / 250000000000000000)) * Real.sin ((n : ℝ) * (s / 4)) := by
    have hzero : ∀ n ∈ Finset.Icc 1 32,
        n ∉ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ) →
        biasedLimbOuter uDU65 (32 + n) = 0 := by
      intro n hn hnot
      rw [Finset.mem_Icc] at hn
      rw [hlim (32 + n) (by omega)]
      have : ∀ n ∈ Finset.Icc 1 32, n ∉ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ) →
          buildOuterDUSpec.1.getD (32 + n) 0 = 0 := by
        decide
      exact this n hn hnot
    rw [← Finset.sum_subset (s₁ := ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ)) (by decide)
      (fun n hn hnot => by simp [hzero n hn hnot])]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      OfNat.one_ne_ofNat, or_self, not_false_eq_true, ↓reduceIte,
      Nat.reduceEqDiff, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [heval_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ n ∈ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ),
      |((2 * (biasedLimbOuter uDU65 (32 + n) : ℝ) / (2 : ℝ) ^ 112) -
          (if n = 1 then 1225 / 256
           else if n = 3 then -245 / 768
           else if n = 5 then 49 / 1280
           else if n = 7 then -5 / 1792
           else if n = 8 then -683664790512221 / 5000000000000000
           else if n = 16 then 210251029030421 / 2500000000000000
           else if n = 24 then -2136926142618817 / 50000000000000000
           else 3815733882548219 / 250000000000000000)) * Real.sin ((n : ℝ) * (s / 4))| ≤
        (if n = 1 then 1 else if n = 3 then 1 else if n = 5 then 1 else if n = 7 then 1
         else 1) / (2 : ℝ) ^ 112 := by
    intro n hn
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans ?_
    have hlimb_val : ∀ m ∈ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ),
        biasedLimbOuter uDU65 (32 + m) = buildOuterDUSpec.1.getD (32 + m) 0 := by
      intro m hm
      exact hlim (32 + m) (by fin_cases hm <;> decide)
    fin_cases hn <;> rw [hlimb_val _ (by simp)] <;> norm_num [buildOuterDUSpec]
  -- Wait: `ctx.uQErr = 12` (`6` of the `8` modes have `rem ≠ 0`, each contributing `2` to `uQErr`, and `2 * |q/2^112 - num/(2*den)| ≤ 1 / 2^112` per mode)!
  have h8 : (∑ n ∈ ({1, 3, 5, 7, 8, 16, 24, 32} : Finset ℕ),
      (if n = 1 then 1 else if n = 3 then 1 else if n = 5 then 1 else if n = 7 then 1
       else 1 : ℝ) / (2 : ℝ) ^ 112) = 8 / (2 : ℝ) ^ 112 := by norm_num
  have huQ : (ctx.uQErr : ℝ) = 12 := by
    have : ctx.uQErr = 12 := by decide
    rw [this]; norm_num
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [h8, huQ]
  norm_num

private lemma ca_bd_of_swar_sum (aTwos ma bTwos mb : ℕ) (negate : Bool)
    (ha_pow : 2 * ma + 1 ≤ 2 ^ 11) (hb_pow : 2 * mb + 1 ≤ 2 ^ 11)
    (ha_ok : swarGuardOk (mkSwarSumSpec (2 * ma + 1) 256 254 11) (unbiasTwosOuter ma aTwos) = true)
    (hb_ok : swarGuardOk (mkSwarSumSpec (2 * mb + 1) 256 254 11) (unbiasTwosOuter mb bTwos) = true)
    (hmul_lt :
      swarSumAbs (mkSwarSumSpec (2 * ma + 1) 256 254 11) (unbiasTwosOuter ma aTwos) *
      swarSumAbs (mkSwarSumSpec (2 * mb + 1) 256 254 11) (unbiasTwosOuter mb bTwos) < 2 ^ 254) :
    ∀ k < (2 * ma + 1) + (2 * mb + 1) - 1,
      |∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        (if negate then -1 else 1) *
          biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
          biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2| < ((2 ^ 254 : ℕ) : ℤ) := by
  intro k _
  obtain ⟨_, ha_sum⟩ := swarSumAbs_sound (2 * ma + 1) 256 254 11 (unbiasTwosOuter ma aTwos)
    (by decide) (by omega) ha_pow (by decide) (by decide) ha_ok
  obtain ⟨_, hb_sum⟩ := swarSumAbs_sound (2 * mb + 1) 256 254 11 (unbiasTwosOuter mb bTwos)
    (by decide) (by omega) hb_pow (by decide) (by decide) hb_ok
  refine (Finset.abs_sum_le_sum_abs _ _).trans_lt ?_
  have hle_prod :
      (∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
        |(if negate then -1 else 1) *
          biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
          biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2|) ≤
      (∑ i ∈ Finset.range (2 * ma + 1), |biasedLimbOuter (unbiasTwosOuter ma aTwos) i|) *
      (∑ j ∈ Finset.range (2 * mb + 1), |biasedLimbOuter (unbiasTwosOuter mb bTwos) j|) := by
    have hrew :
        (∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
          |(if negate then -1 else 1) *
            biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1 *
            biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2|) =
        ∑ ij ∈ (Finset.range (2 * ma + 1) ×ˢ Finset.range (2 * mb + 1)).filter (fun ij => ij.1 + ij.2 = k),
          |biasedLimbOuter (unbiasTwosOuter ma aTwos) ij.1| *
            |biasedLimbOuter (unbiasTwosOuter mb bTwos) ij.2| := by
      refine Finset.sum_congr rfl fun ij _ => ?_
      rw [abs_mul, abs_mul]
      have hsign : |(if negate then (-1 : ℤ) else 1)| = 1 := by cases negate <;> simp
      rw [hsign, one_mul]
    rw [hrew, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
  refine hle_prod.trans_lt ?_
  have ha_eq : (∑ i ∈ Finset.range (2 * ma + 1), |biasedLimbOuter (unbiasTwosOuter ma aTwos) i|) =
      (swarSumAbs (mkSwarSumSpec (2 * ma + 1) 256 254 11) (unbiasTwosOuter ma aTwos) : ℤ) := by
    rw [ha_sum]; push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [biasedLimbOuter]; rw [Int.abs_eq_natAbs]; push_cast; rfl
  have hb_eq : (∑ j ∈ Finset.range (2 * mb + 1), |biasedLimbOuter (unbiasTwosOuter mb bTwos) j|) =
      (swarSumAbs (mkSwarSumSpec (2 * mb + 1) 256 254 11) (unbiasTwosOuter mb bTwos) : ℤ) := by
    rw [hb_sum]; push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [biasedLimbOuter]; rw [Int.abs_eq_natAbs]; push_cast; rfl
  rw [ha_eq, hb_eq]
  exact_mod_cast hmul_lt

private def outerSeedSqCheck (sf : Nat) : Nat → Nat → Nat → Bool → Bool
  | 0, _, _, gSqAcc => gSqAcc
  | rem + 1, eCur, errCur, gSqAcc =>
      sumAbsTwos256CPS 720 eCur fun gE w1E =>
      convOuterSeedCPS eCur 720 eCur 720 720 false 1 fun gSq eNext _ eSq =>
      let errNext := (errCur * (2 * w1E + errCur) + sf - 1) / sf + eSq
      outerSeedSqCheck sf rem eNext errNext (gSqAcc && gE && gSq && (w1E < (1 <<< 120)))

private def outerSeedTaylorCheck (sf wTwos mw wAbs errW tayRem : Nat) :
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool → Bool
  | 0, _, _, _, acc, errTay, sumErrT, gAcc =>
      outerSeedSqCheck sf 10 acc (2 * errW + errTay + tayRem) (gAcc && (sumErrT <= errTay + tayRem / 2))
  | rem + 1, m, term, mTerm, acc, errT, sumErrT, gAcc =>
      sumAbsTwos256CPS mTerm term fun gTerm w1Term =>
      convOuterSeedCPS term mTerm wTwos mw 720 false m fun gC nt mNt eS =>
      let errT' := (errT * wAbs + m * sf - 1) / (m * sf) + eS
      sumAbsTwos256CPS 720 acc fun gA w1A =>
      sumAbsTwos256CPS mNt nt fun gN w1N =>
      addCenteredTwos256CPS 720 mNt acc nt fun gAdd acc' =>
      let okStep := gTerm && (w1Term * wAbs < (1 <<< 254)) && gC && gA && (w1A < (1 <<< 253)) &&
        gN && (w1N < (1 <<< 253)) && gAdd
      outerSeedTaylorCheck sf wTwos mw wAbs errW tayRem rem (m + 1) nt mNt acc' errT' (sumErrT + errT') (gAcc && okStep)

private def checkOuterSeedPhiSteps : Bool :=
  let ctx := mkOuterRecContext
  let sf := 1 <<< 112
  convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048 fun gW0 w0Twos mw0 ew0c =>
  let errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
  let errW0 := (errU2In + 2047) / 2048 + ew0c
  sumAbsTwos256CPS mw0 w0Twos fun gW0Abs w1W0 =>
  let tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
  let sfTwos0 := sf
  addCenteredTwos256CPS 720 0 0 sfTwos0 fun _ acc0Twos =>
  outerSeedTaylorCheck sf w0Twos mw0 w1W0 errW0 tayRem 10 1 sfTwos0 0 acc0Twos 0 0
    ((mw0 == 64) && gW0 && gW0Abs && (w1W0 * 100 <= 2 * sf))

private theorem outerSeedPhiSteps_ok : checkOuterSeedPhiSteps = true := by
  decide +kernel

private lemma sqLoop_eta {α : Type} (sf rem eCur errCur : ℕ) (gAcc : Bool)
    (k : Bool → ℕ → ℕ → α) :
    computeOuterSeedPhi.sqLoop sf rem eCur errCur gAcc k =
      let p := computeOuterSeedPhi.sqLoop sf rem eCur errCur gAcc (fun g p e => (g, p, e))
      k p.1 p.2.1 p.2.2 := by
  induction rem generalizing eCur errCur gAcc with
  | zero => simp [computeOuterSeedPhi.sqLoop]
  | succ rem ih =>
      simp only [computeOuterSeedPhi.sqLoop]
      rw [sumAbsTwosOuterCPS_eta]
      dsimp only
      rw [convOuterSeedCPS_eta]
      conv_rhs =>
        rw [sumAbsTwosOuterCPS_eta]
        dsimp only
        rw [convOuterSeedCPS_eta]
      simp only [withStrictNat_eq, withStrictBool_eq]
      exact ih _ _ _

private lemma taylorLoop_eta {α : Type} (sf w0Twos mw0 w1W0 rem m term mTerm acc errT : ℕ)
    (gAcc : Bool) (k : Bool → ℕ → ℕ → α) :
    computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0 rem m term mTerm acc errT gAcc k =
      let p := computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0 rem m term mTerm acc errT gAcc
        (fun g a e => (g, a, e))
      k p.1 p.2.1 p.2.2 := by
  induction rem generalizing m term mTerm acc errT gAcc with
  | zero => simp [computeOuterSeedPhi.taylorLoop]
  | succ rem ih =>
      simp only [computeOuterSeedPhi.taylorLoop]
      rw [convOuterSeedCPS_eta]
      dsimp only [withStrictNat_eq]
      rw [addCenteredTwosOuterCPS_eta]
      conv_rhs =>
        rw [convOuterSeedCPS_eta]
        dsimp only [withStrictNat_eq]
        rw [addCenteredTwosOuterCPS_eta]
      simp only [withStrictNat_eq, withStrictBool_eq]
      exact ih _ _ _ _ _ _

private lemma computeOuterSeedPhi_eq (ctx : OuterRecContext) :
    computeOuterSeedPhi ctx =
      let sf := 1 <<< 112
      let w0Res := convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048 (fun g o m e => (g, o, m, e))
      let errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
      let errW0 := (errU2In + 2047) / 2048 + w0Res.2.2.2
      let w0Abs := sumAbsTwos256CPS w0Res.2.2.1 w0Res.2.1 (fun g w => (g, w))
      let tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
      let acc0 := addCenteredTwos256CPS 720 0 0 sf (fun g r => (g, r))
      let phiRes := computeOuterSeedPhi.taylorLoop sf w0Res.2.1 w0Res.2.2.1 w0Abs.2
        10 1 sf 0 acc0.2 0 (w0Res.1 && w0Abs.1)
        (fun g e err =>
          computeOuterSeedPhi.sqLoop sf 10 e (2 * errW0 + err + tayRem) g
            (fun g2 p2 e2 => (g2, p2, e2)))
      let u2Res := convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 (fun g o m e => (g, o, m, e))
      let errU2 := errU2In + u2Res.2.2.2
      let u2Abs := sumAbsTwos256CPS u2Res.2.2.1 u2Res.2.1 (fun g w => (g, w))
      { phi0Twos := phiRes.2.1
        errPhi0 := phiRes.2.2
        u2Twos := u2Res.2.1
        mu2 := u2Res.2.2.1
        errU2 := errU2
        w1U2 := u2Abs.2
        guardOk := phiRes.1 && u2Res.1 && u2Abs.1 } := by
  unfold computeOuterSeedPhi
  rw [convOuterSeedCPS_eta]
  dsimp only
  rw [sumAbsTwosOuterCPS_eta]
  dsimp only
  rw [addCenteredTwosOuterCPS_eta]
  dsimp only
  rw [taylorLoop_eta]
  conv_rhs => dsimp only; rw [taylorLoop_eta]
  dsimp only
  rw [sqLoop_eta]
  dsimp only
  rw [convOuterSeedCPS_eta]
  dsimp only [withStrictNat_eq]
  rw [sumAbsTwosOuterCPS_eta]
  rfl

lemma computeOuterSeedPhi_sound (s : ℝ) :
    let ctx := mkOuterRecContext
    let ps := computeOuterSeedPhi ctx
    ps.guardOk = true ∧
    ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s -
      (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) : ℂ)‖ ≤
      (ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112 ∧
    ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 ps.u2Twos) s -
      ((outerPeriodicShift s) ^ 2 : ℂ)‖ ≤
      (ps.errU2 : ℝ) / (2 : ℝ) ^ 112 ∧
    ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 ps.u2Twos) s‖ ≤
      (ps.w1U2 : ℝ) / (2 : ℝ) ^ 112 := by
  have hps_eq : computeOuterSeedPhi mkOuterRecContext = outerSeedPhiCheckpoint := by
    have h := outerSeedPhi_ok
    simp only [checkOuterSeedPhi, withStrictOuterRecContext_eq, beq_iff_eq] at h
    exact h
  have hguard : outerSeedPhiCheckpoint.guardOk = true := rfl
  set ctx := mkOuterRecContext
  have hdu := outerDUSpec_eval s
  dsimp only at hdu
  have hdu_unbias : unbiasTwosOuter 32 ctx.dU65 =
      (ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1) := by
    rfl
  rw [← hdu_unbias] at hdu
  -- `u2Twos`: `convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1`
  have hu2_l1 : swarGuardOk (mkSwarSumSpec 65 256 254 11) (unbiasTwosOuter 32 ctx.dU65) = true ∧
      swarSumAbs (mkSwarSumSpec 65 256 254 11) (unbiasTwosOuter 32 ctx.dU65) ≤ 2 ^ 120 := by
    decide
  have hu2_conv := convOuterSeed_eval_bound ctx.dU65 32 ctx.dU65 32 64 true 1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (ca_bd_of_swar_sum ctx.dU65 32 ctx.dU65 32 true (by decide) (by decide) hu2_l1.1 hu2_l1.1
      (by have := hu2_l1.2; nlinarith))
    (by decide) s
  have hu2_err : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 outerSeedPhiCheckpoint.u2Twos) s -
      ((outerPeriodicShift s) ^ 2 : ℂ)‖ ≤
      (outerSeedPhiCheckpoint.errU2 : ℝ) / (2 : ℝ) ^ 112 := by
    set E := evalLaurentOuterC 32 (unbiasTwosOuter 32 ctx.dU65) s
    set Iu : ℂ := Complex.I * (outerPeriodicShift s : ℂ)
    have hmul_id : ((-1 : ℂ) * E * E) / (1 : ℂ) - ((outerPeriodicShift s) ^ 2 : ℂ) =
        -(E - Iu) * (E + Iu) := by
      dsimp only [Iu]; ring_nf; simp [Complex.I_sq]; ring
    have hprod_bd : ‖-(E - Iu) * (E + Iu)‖ ≤
        ((ctx.uQErr : ℝ) * (2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) / (2 : ℝ) ^ 112 := by
      rw [norm_mul, norm_neg]
      have h1 : ‖E - Iu‖ ≤ (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 := hdu.1
      have h2 : ‖E + Iu‖ ≤ (2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112 := by
        calc ‖E + Iu‖ = ‖(2 : ℂ) * E - (E - Iu)‖ := by congr 1; ring
          _ ≤ ‖(2 : ℂ) * E‖ + ‖E - Iu‖ := norm_sub_le _ _
          _ = 2 * ‖E‖ + ‖E - Iu‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * ((ctx.w1DU : ℝ) / (2 : ℝ) ^ 112) + (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 := by
              linarith [hdu.2, hdu.1]
          _ = _ := by ring
      calc ‖E - Iu‖ * ‖E + Iu‖
          ≤ ((ctx.uQErr : ℝ) / (2 : ℝ) ^ 112) * ((2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hu2_eq : outerSeedPhiCheckpoint.u2Twos =
        (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 (fun g out _ err => (g, out, err))).2.1 := by
      rw [← hps_eq, computeOuterSeedPhi_eq]
      dsimp only [ctx]
      conv_rhs => rw [convOuterSeedCPS_eta]
    have heu2_eq : outerSeedPhiCheckpoint.errU2 =
        (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + (1 <<< 112) - 1) / (1 <<< 112) +
          (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 (fun g out _ err => (g, out, err))).2.2 := by
      rw [← hps_eq, computeOuterSeedPhi_eq]
      dsimp only [ctx]
      conv_rhs => rw [convOuterSeedCPS_eta]
    rw [hu2_eq, heu2_eq]
    have hsub_eq : evalLaurentOuterC 64 (unbiasTwosOuter 64 (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 (fun g out _ err => (g, out, err))).2.1) s -
        ((outerPeriodicShift s) ^ 2 : ℂ) =
        (evalLaurentOuterC 64 (unbiasTwosOuter 64 (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 true 1 (fun g out _ err => (g, out, err))).2.1) s -
          ((-1 : ℂ) * E * E) / (1 : ℂ)) +
        (((-1 : ℂ) * E * E) / (1 : ℂ) - ((outerPeriodicShift s) ^ 2 : ℂ)) := by ring
    rw [hsub_eq]
    refine ((norm_add_le _ _).trans (add_le_add hu2_conv (by rw [hmul_id]; exact hprod_bd))).trans ?_
    push_cast
    rw [add_div, add_comm]
    refine add_le_add_left ?_ _
    rw [div_le_div_iff_of_pos_right (by positivity)]
    have hceil : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
      intro a b hb
      rw [div_le_iff₀ (Nat.cast_pos.mpr hb)]
      have hdiv := Nat.div_add_mod (a + b - 1) b
      have hmod := Nat.mod_lt (a + b - 1) hb
      have : a ≤ (a + b - 1) / b * b := by
        rw [mul_comm]; omega
      exact_mod_cast this
    simpa [Nat.shiftLeft_eq] using hceil (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr)) (2 ^ 112) (by positivity)
  have hw1U2_le : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 outerSeedPhiCheckpoint.u2Twos) s‖ ≤
      (outerSeedPhiCheckpoint.w1U2 : ℝ) / (2 : ℝ) ^ 112 := by
    have hsum_eq :
        sumAbsTwos256CPS 64 outerSeedPhiCheckpoint.u2Twos (fun g w => (g, w)) =
          (true, outerSeedPhiCheckpoint.w1U2) := by
      decide
    rw [sumAbsTwosOuter_sound 64 _ (by decide) (by decide)] at hsum_eq
    simp only [Prod.mk.injEq] at hsum_eq
    simpa [hsum_eq.2] using sumAbsTwosOuter_norm_le (m := 64) (polyTwos := outerSeedPhiCheckpoint.u2Twos)
      (by decide) (by decide) hsum_eq.1 s
  refine ⟨by rw [hps_eq]; exact hguard, ?_, by rw [hps_eq]; exact hu2_err, by rw [hps_eq]; exact hw1U2_le⟩
  -- `phi0Twos`: degree-10 Taylor + 10 iterated squarings of `exp(-(outerPeriodicShift s)^2 / 2048)`
  have hsteps := outerSeedPhiSteps_ok
  unfold checkOuterSeedPhiSteps at hsteps
  rw [convOuterSeedCPS_eta] at hsteps
  dsimp only at hsteps
  rw [sumAbsTwosOuterCPS_eta] at hsteps
  dsimp only at hsteps
  rw [addCenteredTwosOuterCPS_eta] at hsteps
  dsimp only at hsteps
  set sf : ℕ := 1 <<< 112
  have hsf_eq : (sf : ℝ) = (2 : ℝ) ^ 112 := by norm_num [sf, Nat.shiftLeft_eq]
  set w0Res := convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048 (fun g out m e => (g, out, m, e))
  set gW0 := w0Res.1
  set w0Twos := w0Res.2.1
  set mw0 := w0Res.2.2.1
  set ew0c := w0Res.2.2.2
  set errU2In := (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf
  set errW0 := (errU2In + 2047) / 2048 + ew0c
  set w0Abs := sumAbsTwos256CPS mw0 w0Twos (fun g w => (g, w))
  set gW0Abs := w0Abs.1
  set w1W0 := w0Abs.2
  set tayRem := (sf + 1000000000000000000000000 - 1) / 1000000000000000000000000
  set acc0Twos := (addCenteredTwos256CPS 720 0 0 sf (fun g r => (g, r))).2
  have hmw0 : mw0 = 64 := by decide
  have hgW0_ok : gW0 = true := by decide
  have hgW0Abs_ok : gW0Abs = true := by decide
  have hw1W0_le : w1W0 * 100 ≤ 2 * sf := by decide
  have hw0_conv := convOuterSeed_eval_bound ctx.dU65 32 ctx.dU65 32 64 false 2048
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (ca_bd_of_swar_sum ctx.dU65 32 ctx.dU65 32 false (by decide) (by decide) hu2_l1.1 hu2_l1.1
      (by have := hu2_l1.2; nlinarith))
    (by
      have hg : gW0 = (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048
        (fun g out _ e => (g, out, e))).1 := by
        dsimp only [gW0, w0Res]
        rw [convOuterSeedCPS_eta]
        conv_rhs => rw [convOuterSeedCPS_eta]
      rwa [← hg]) s
  have hw0_norm : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s‖ ≤ (w1W0 : ℝ) / (2 : ℝ) ^ 112 := by
    have hsum : sumAbsTwos256CPS 64 w0Twos (fun g w => (g, w)) = (true, w1W0) := by
      have : w0Abs = (gW0Abs, w1W0) := rfl
      rw [← hmw0, hgW0Abs_ok] at this
      exact this
    rw [sumAbsTwosOuter_sound 64 _ (by decide) (by decide)] at hsum
    simp only [Prod.mk.injEq] at hsum
    simpa [hsum.2] using sumAbsTwosOuter_norm_le (m := 64) (polyTwos := w0Twos)
      (by decide) (by decide) hsum.1 s
  have hw0_err : ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s -
      (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ)‖ ≤ (errW0 : ℝ) / (2 : ℝ) ^ 112 := by
    set E := evalLaurentOuterC 32 (unbiasTwosOuter 32 ctx.dU65) s
    set Iu : ℂ := Complex.I * (outerPeriodicShift s : ℂ)
    have hmul_id : ((1 : ℂ) * E * E) / (2048 : ℂ) - (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ) =
        ((E - Iu) * (E + Iu)) / (2048 : ℂ) := by
      dsimp only [Iu]; ring_nf; simp [Complex.I_sq]; ring
    have hprod_bd : ‖((E - Iu) * (E + Iu)) / (2048 : ℂ)‖ ≤
        (((errU2In + 2047) / 2048 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
      rw [norm_div, norm_mul, show ‖(2048 : ℂ)‖ = (2048 : ℝ) by norm_num]
      have h1 : ‖E - Iu‖ ≤ (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 := hdu.1
      have h2 : ‖E + Iu‖ ≤ (2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112 := by
        calc ‖E + Iu‖ = ‖(2 : ℂ) * E - (E - Iu)‖ := by congr 1; ring
          _ ≤ ‖(2 : ℂ) * E‖ + ‖E - Iu‖ := norm_sub_le _ _
          _ = 2 * ‖E‖ + ‖E - Iu‖ := by rw [norm_mul, Complex.norm_ofNat]
          _ ≤ 2 * ((ctx.w1DU : ℝ) / (2 : ℝ) ^ 112) + (ctx.uQErr : ℝ) / (2 : ℝ) ^ 112 := by
              linarith [hdu.2, hdu.1]
          _ = _ := by ring
      have hnum : ‖E - Iu‖ * ‖E + Iu‖ ≤ (errU2In : ℝ) / (2 : ℝ) ^ 112 := by
        calc ‖E - Iu‖ * ‖E + Iu‖
            ≤ ((ctx.uQErr : ℝ) / (2 : ℝ) ^ 112) * ((2 * (ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) :=
              mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = ((ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) : ℕ) : ℝ) / (2 : ℝ) ^ 112 / (2 : ℝ) ^ 112 := by
              push_cast; ring
          _ ≤ (errU2In : ℝ) / (2 : ℝ) ^ 112 := by
              gcongr
              dsimp only [errU2In]
              rw [div_le_iff₀ (by positivity)]
              have hle := le_div_ceil_mul (ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr)) sf (by positivity : 0 < sf)
              have : ((ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) : ℕ) : ℝ) ≤
                  (((ctx.uQErr * (2 * ctx.w1DU + ctx.uQErr) + sf - 1) / sf : ℕ) : ℝ) * (sf : ℝ) := by
                exact_mod_cast hle
              linarith [hsf_eq]
      calc ‖E - Iu‖ * ‖E + Iu‖ / 2048
          ≤ ((errU2In : ℝ) / (2 : ℝ) ^ 112) / 2048 := by gcongr
        _ = (errU2In : ℝ) / 2048 / (2 : ℝ) ^ 112 := by ring
        _ ≤ (((errU2In + 2047) / 2048 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
            gcongr
            rw [div_le_iff₀ (by positivity)]
            have hle : errU2In ≤ ((errU2In + 2047) / 2048) * 2048 := by omega
            exact_mod_cast hle
    have hw0_conv' :
        ‖evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s - ((1 : ℂ) * E * E) / (2048 : ℂ)‖ ≤
          (ew0c : ℝ) / (2 : ℝ) ^ 112 := by
      have ho : w0Twos = (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048
          (fun g out _ e => (g, out, e))).2.1 := by
        dsimp only [w0Twos, w0Res]; rw [convOuterSeedCPS_eta]; conv_rhs => rw [convOuterSeedCPS_eta]
      have he : ew0c = (convOuterSeedCPS ctx.dU65 32 ctx.dU65 32 64 false 2048
          (fun g out _ e => (g, out, e))).2.2 := by
        dsimp only [ew0c, w0Res]; rw [convOuterSeedCPS_eta]; conv_rhs => rw [convOuterSeedCPS_eta]
      rw [ho, he]; exact hw0_conv
    have htri := (norm_add_le
      (evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s - ((1 : ℂ) * E * E) / (2048 : ℂ))
      (((1 : ℂ) * E * E) / (2048 : ℂ) - (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ))).trans
      (add_le_add hw0_conv' (by rw [hmul_id]; exact hprod_bd))
    have hsub : evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s - (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ) =
        (evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s - ((1 : ℂ) * E * E) / (2048 : ℂ)) +
        (((1 : ℂ) * E * E) / (2048 : ℂ) - (-(outerPeriodicShift s) ^ 2 / 2048 : ℂ)) := by ring
    rw [← hsub] at htri
    refine htri.trans ?_
    dsimp only [errW0]
    push_cast
    rw [add_div, add_comm]
  -- Induction on `taylorCheck` and `sqCheck`
  set W0 : ℂ := evalLaurentOuterC 64 (unbiasTwosOuter 64 w0Twos) s
  have htay_inv : ∀ (rem m term mTerm acc errT sumErrT : ℕ) (gChk gRun : Bool),
      rem + m = 11 → 1 ≤ m →
      mTerm ≤ 720 →
      outerSeedTaylorCheck sf w0Twos mw0 w1W0 errW0 tayRem
        rem m term mTerm acc errT sumErrT gChk = true →
      ‖evalLaurentOuterC mTerm (unbiasTwosOuter mTerm term) s - W0 ^ (m - 1) / ((m - 1).factorial : ℂ)‖ ≤
        (errT : ℝ) / (2 : ℝ) ^ 112 →
      ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s -
        ∑ j ∈ Finset.range m, W0 ^ j / (j.factorial : ℂ)‖ ≤
        (sumErrT : ℝ) / (2 : ℝ) ^ 112 →
      let res := computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0
        rem m term mTerm acc errT gRun
        (fun g e err =>
          computeOuterSeedPhi.sqLoop sf 10 e (2 * errW0 + err + tayRem) g (fun g2 p2 e2 => (g2, p2, e2)))
      ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 res.2.1) s -
        (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) : ℂ)‖ ≤
        (res.2.2 : ℝ) / (2 : ℝ) ^ 112 := by
    intro rem
    induction rem with
    | zero =>
        intro m term mTerm acc errTay sumErrT gChk gRun hm_sum hm1 hmTerm hchk hterm hacc
        have hm11 : m = 11 := by omega
        subst hm11
        simp only [outerSeedTaylorCheck] at hchk
        have hsum_le : sumErrT ≤ errTay + tayRem / 2 := by
          have : ∀ (r eC errC : ℕ) (gS : Bool),
              outerSeedSqCheck sf r eC errC gS = true → gS = true := by
            intro r; induction r with
            | zero => intro _ _ gS hg; exact hg
            | succ r ih =>
                intro eC errC gS hg
                simp only [outerSeedSqCheck] at hg
                rw [sumAbsTwosOuterCPS_eta] at hg; dsimp only at hg
                rw [convOuterSeedCPS_eta] at hg; dsimp only at hg
                have := ih _ _ _ hg
                simp only [Bool.and_eq_true] at this
                exact this.1.1.1
          have hboth := this 10 acc (2 * errW0 + errTay + tayRem)
            (gChk && decide (sumErrT ≤ errTay + tayRem / 2)) hchk
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hboth
          exact hboth.2
        have hacc_exp : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s -
            (Real.exp (-(outerPeriodicShift s) ^ 2 / 2048) : ℂ)‖ ≤
            ((2 * errW0 + errTay + tayRem : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
          set w : ℝ := -(outerPeriodicShift s) ^ 2 / 2048
          have hw_abs : |w| ≤ 15 / 1000 := by
            dsimp only [w]
            rw [abs_div, abs_neg, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 2048)]
            have hu := abs_outerPeriodicShift_le s
            nlinarith [abs_nonneg (outerPeriodicShift s)]
          have hexp_tay : |Real.exp w - ∑ j ∈ Finset.range 11, w ^ j / (j.factorial : ℝ)| ≤
              (tayRem : ℝ) / 2 / (2 : ℝ) ^ 112 := by
            have hb := Real.exp_bound (hw_abs.trans (by norm_num)) (n := 11) (by decide)
            refine hb.trans ?_
            have hpow : |w| ^ 11 ≤ (15 / 1000 : ℝ) ^ 11 := pow_le_pow_left₀ (abs_nonneg w) hw_abs 11
            have htay_ge : ((5192296858 : ℕ) : ℝ) ≤ (tayRem : ℝ) := by
              have : (5192296858 : ℕ) ≤ tayRem := by decide
              exact_mod_cast this
            calc |w| ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * (11 : ℝ)))
                ≤ (15 / 1000 : ℝ) ^ 11 * ((Nat.succ 11 : ℝ) / ((Nat.factorial 11 : ℝ) * (11 : ℝ))) :=
                  mul_le_mul_of_nonneg_right hpow (by positivity)
              _ ≤ ((5192296858 : ℕ) : ℝ) / 2 / (2 : ℝ) ^ 112 := by norm_num [Nat.factorial]
              _ ≤ (tayRem : ℝ) / 2 / (2 : ℝ) ^ 112 := by gcongr
          have hpoly_diff : ‖∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ) -
              ∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ)‖ ≤
              (2 * (errW0 : ℝ)) / (2 : ℝ) ^ 112 := by
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans ?_
            have hW0_bd : ‖W0‖ ≤ 2 / 100 := by
              refine hw0_norm.trans ?_
              rw [div_le_iff₀ (by positivity)]
              have : (w1W0 : ℝ) * 100 ≤ 2 * (sf : ℝ) := by exact_mod_cast hw1W0_le
              linarith [hsf_eq]
            have hw_bd2 : ‖(w : ℂ)‖ ≤ 2 / 100 := by
              rw [Complex.norm_real, Real.norm_eq_abs]; exact hw_abs.trans (by norm_num)
            have hterm_le : ∀ j ∈ Finset.range 11,
                ‖W0 ^ j / (j.factorial : ℂ) - (w : ℂ) ^ j / (j.factorial : ℂ)‖ ≤
                  (if j = 0 then 0 else ((2 / 100 : ℝ) ^ (j - 1)) / ((j - 1).factorial : ℝ)) *
                    ((errW0 : ℝ) / (2 : ℝ) ^ 112) := by
              intro j _
              cases j with
              | zero => simp
              | succ j =>
                  rw [← sub_div, norm_div, Complex.norm_natCast]
                  have hpow_sub : ‖W0 ^ (j + 1) - (w : ℂ) ^ (j + 1)‖ ≤
                      ((j + 1 : ℕ) : ℝ) * (2 / 100 : ℝ) ^ j * ‖W0 - (w : ℂ)‖ := by
                    have hid : W0 ^ (j + 1) - (w : ℂ) ^ (j + 1) =
                        (W0 - (w : ℂ)) * ∑ i ∈ Finset.range (j + 1), W0 ^ i * (w : ℂ) ^ (j - i) :=
                      (geom_sum₂_mul W0 (w : ℂ) (j + 1)).symm
                    rw [hid, norm_mul, mul_comm ‖W0 - (w : ℂ)‖]
                    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
                    refine (norm_sum_le _ _).trans ?_
                    have h1 : ∀ i ∈ Finset.range (j + 1), ‖W0 ^ i * (w : ℂ) ^ (j - i)‖ ≤ (2 / 100 : ℝ) ^ j := by
                      intro i hi
                      rw [Finset.mem_range] at hi
                      rw [norm_mul, norm_pow, norm_pow]
                      calc ‖W0‖ ^ i * ‖(w : ℂ)‖ ^ (j - i)
                          ≤ (2 / 100 : ℝ) ^ i * (2 / 100 : ℝ) ^ (j - i) :=
                            mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hW0_bd i)
                              (pow_le_pow_left₀ (norm_nonneg _) hw_bd2 (j - i)) (by positivity) (by positivity)
                        _ = (2 / 100 : ℝ) ^ (i + (j - i)) := (pow_add _ _ _).symm
                        _ = (2 / 100 : ℝ) ^ j := by rw [Nat.add_sub_of_le (by omega)]
                    refine (Finset.sum_le_sum h1).trans ?_
                    simp [Finset.sum_const, nsmul_eq_mul]
                  calc ‖W0 ^ (j + 1) - (w : ℂ) ^ (j + 1)‖ / ((j + 1).factorial : ℝ)
                      ≤ (((j + 1 : ℕ) : ℝ) * (2 / 100 : ℝ) ^ j * ‖W0 - (w : ℂ)‖) / ((j + 1).factorial : ℝ) := by
                        gcongr
                    _ = ((2 / 100 : ℝ) ^ j / (j.factorial : ℝ)) * ‖W0 - (w : ℂ)‖ := by
                        rw [Nat.factorial_succ]; push_cast; field_simp
                    _ ≤ ((2 / 100 : ℝ) ^ j / (j.factorial : ℝ)) * ((errW0 : ℝ) / (2 : ℝ) ^ 112) := by
                        gcongr; exact hw0_err
            refine (Finset.sum_le_sum hterm_le).trans ?_
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            norm_num [Finset.sum_range_succ, Nat.factorial]
          have hcast_sum : (∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ)) =
              ((∑ j ∈ Finset.range 11, w ^ j / (j.factorial : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
          have htri2 := (norm_add_le
              (evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s - ∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ))
              ((∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ) - ∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ)) +
               (∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ) - (Real.exp w : ℂ)))).trans
            (add_le_add hacc
              ((norm_add_le _ _).trans (add_le_add hpoly_diff (by
                rw [hcast_sum, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
                exact hexp_tay))))
          have hsub_eq : evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s - (Real.exp w : ℂ) =
              (evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s - ∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ)) +
              ((∑ j ∈ Finset.range 11, W0 ^ j / (j.factorial : ℂ) - ∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ)) +
               (∑ j ∈ Finset.range 11, (w : ℂ) ^ j / (j.factorial : ℂ) - (Real.exp w : ℂ))) := by ring
          rw [← hsub_eq] at htri2
          refine htri2.trans ?_
          have hsum_real : (sumErrT : ℝ) ≤ (errTay : ℝ) + (tayRem : ℝ) / 2 := by
            have : sumErrT * 2 ≤ errTay * 2 + tayRem := by omega_safe
            have : (sumErrT : ℝ) * 2 ≤ (errTay : ℝ) * 2 + (tayRem : ℝ) := by exact_mod_cast this
            linarith
          push_cast
          linarith
        -- Now prove `sqLoop` invariant by induction on `r`!
        have hsq_inv : ∀ (r eC errC : ℕ) (gSc gSr : Bool) (x : ℝ),
            outerSeedSqCheck sf r eC errC gSc = true →
            ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 eC) s - (x : ℂ)‖ ≤ (errC : ℝ) / (2 : ℝ) ^ 112 →
            let sq := computeOuterSeedPhi.sqLoop sf r eC errC gSr (fun g2 p2 e2 => (g2, p2, e2))
            ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 sq.2.1) s - ((x ^ (2 ^ r) : ℝ) : ℂ)‖ ≤
              (sq.2.2 : ℝ) / (2 : ℝ) ^ 112 := by
          intro r
          induction r with
          | zero =>
              intro eC errC gSc gSr x _ heC
              simpa [pow_zero, pow_one, computeOuterSeedPhi.sqLoop] using heC
          | succ r ih =>
              intro eC errC gSc gSr x hsq_chk heC
              simp only [outerSeedSqCheck] at hsq_chk
              rw [sumAbsTwosOuterCPS_eta] at hsq_chk; dsimp only at hsq_chk
              rw [convOuterSeedCPS_eta] at hsq_chk; dsimp only at hsq_chk
              set eSum := sumAbsTwos256CPS 720 eC (fun g w => (g, w))
              set gE := eSum.1; set w1E := eSum.2
              set sqRes := convOuterSeedCPS eC 720 eC 720 720 false 1 (fun g o m e => (g, o, m, e))
              set gSq := sqRes.1; set eNext := sqRes.2.1; set eSq := sqRes.2.2.2
              set errNext := (errC * (2 * w1E + errC) + sf - 1) / sf + eSq
              have hrest_true : ∀ (r' eC' errC' : ℕ) (gS' : Bool),
                  outerSeedSqCheck sf r' eC' errC' gS' = true → gS' = true := by
                intro r'; induction r' with
                | zero => intro _ _ g' h; exact h
                | succ r' ihr' =>
                    intro _ _ g' h
                    simp only [outerSeedSqCheck] at h
                    rw [sumAbsTwosOuterCPS_eta] at h; dsimp only at h
                    rw [convOuterSeedCPS_eta] at h; dsimp only at h
                    have := ihr' _ _ _ h
                    simp only [Bool.and_eq_true] at this
                    exact this.1.1.1
              have hflags := hrest_true r eNext errNext (gSc && gE && gSq && decide (w1E < 1 <<< 120)) hsq_chk
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hflags
              rcases hflags with ⟨⟨⟨_, hgE⟩, hgSq⟩, hw1E_lt⟩
              have he_norm : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 eC) s‖ ≤ (w1E : ℝ) / (2 : ℝ) ^ 112 := by
                have hsum : sumAbsTwos256CPS 720 eC (fun g w => (g, w)) = (true, w1E) := by
                  have : eSum = (gE, w1E) := rfl
                  rw [hgE] at this; exact this
                rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsum
                simp only [Prod.mk.injEq] at hsum
                simpa [hsum.2] using sumAbsTwosOuter_norm_le (m := 720) (polyTwos := eC)
                  (by decide) (by decide) hsum.1 s
              have hgE_guard : swarGuardOk (mkSwarSumSpec 1441 256 254 11) (unbiasTwosOuter 720 eC) = true := by
                have hsum : sumAbsTwos256CPS 720 eC (fun g w => (g, w)) = (true, w1E) := by
                  have : eSum = (gE, w1E) := rfl; rw [hgE] at this; exact this
                rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsum
                exact (Prod.mk.injEq _ _ _ _ |>.mp hsum).1
              have hw1E_sum : swarSumAbs (mkSwarSumSpec 1441 256 254 11) (unbiasTwosOuter 720 eC) = w1E := by
                have hsum : sumAbsTwos256CPS 720 eC (fun g w => (g, w)) = (true, w1E) := by
                  have : eSum = (gE, w1E) := rfl; rw [hgE] at this; exact this
                rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsum
                exact (Prod.mk.injEq _ _ _ _ |>.mp hsum).2
              have hgSq3 : (convOuterSeedCPS eC 720 eC 720 720 false 1 (fun g o _ e => (g, o, e))).1 = true := by
                rw [convOuterSeedCPS_eta]; exact hgSq
              have hconv := convOuterSeed_eval_bound eC 720 eC 720 720 false 1
                (by decide) (by decide) (by decide) (by decide) (by decide)
                (ca_bd_of_swar_sum eC 720 eC 720 false (by decide) (by decide) hgE_guard hgE_guard
                  (by rw [hw1E_sum]; have := hw1E_lt; rw [Nat.shiftLeft_eq, one_mul] at this; nlinarith))
                hgSq3 s
              have heNext_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 eNext) s - ((x ^ 2 : ℝ) : ℂ)‖ ≤
                  (errNext : ℝ) / (2 : ℝ) ^ 112 := by
                set F := evalLaurentOuterC 720 (unbiasTwosOuter 720 eC) s
                have hsq_id : ((1 : ℂ) * F * F) / (1 : ℂ) - ((x ^ 2 : ℝ) : ℂ) =
                    (F - (x : ℂ)) * (F + (x : ℂ)) := by push_cast; ring
                have hprod_bd : ‖(F - (x : ℂ)) * (F + (x : ℂ))‖ ≤
                    (((errC * (2 * w1E + errC) + sf - 1) / sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
                  rw [norm_mul]
                  have hFplus : ‖F + (x : ℂ)‖ ≤ (2 * (w1E : ℝ) + (errC : ℝ)) / (2 : ℝ) ^ 112 := by
                    calc ‖F + (x : ℂ)‖ = ‖(2 : ℂ) * F - (F - (x : ℂ))‖ := by congr 1; ring
                      _ ≤ ‖(2 : ℂ) * F‖ + ‖F - (x : ℂ)‖ := norm_sub_le _ _
                      _ = 2 * ‖F‖ + ‖F - (x : ℂ)‖ := by rw [norm_mul, Complex.norm_ofNat]
                      _ ≤ 2 * ((w1E : ℝ) / (2 : ℝ) ^ 112) + (errC : ℝ) / (2 : ℝ) ^ 112 := by
                          linarith [he_norm, heC]
                      _ = _ := by ring
                  calc ‖F - (x : ℂ)‖ * ‖F + (x : ℂ)‖
                      ≤ ((errC : ℝ) / (2 : ℝ) ^ 112) * ((2 * (w1E : ℝ) + (errC : ℝ)) / (2 : ℝ) ^ 112) :=
                        mul_le_mul heC hFplus (norm_nonneg _) (by positivity)
                    _ = ((errC * (2 * w1E + errC) : ℕ) : ℝ) / (2 : ℝ) ^ 112 / (2 : ℝ) ^ 112 := by
                        push_cast; ring
                    _ ≤ (((errC * (2 * w1E + errC) + sf - 1) / sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
                        gcongr
                        rw [div_le_iff₀ (by positivity)]
                        have hle := le_div_ceil_mul (errC * (2 * w1E + errC)) sf (by positivity : 0 < sf)
                        have : ((errC * (2 * w1E + errC) : ℕ) : ℝ) ≤
                            (((errC * (2 * w1E + errC) + sf - 1) / sf : ℕ) : ℝ) * (sf : ℝ) := by
                          exact_mod_cast hle
                        linarith [hsf_eq]
                have hconv' :
                    ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 eNext) s - ((1 : ℂ) * F * F) / (1 : ℂ)‖ ≤
                      (eSq : ℝ) / (2 : ℝ) ^ 112 := by
                  have ho : eNext = (convOuterSeedCPS eC 720 eC 720 720 false 1 (fun g o _ e => (g, o, e))).2.1 := by
                    dsimp only [eNext, sqRes]; conv_rhs => rw [convOuterSeedCPS_eta]
                  have he : eSq = (convOuterSeedCPS eC 720 eC 720 720 false 1 (fun g o _ e => (g, o, e))).2.2 := by
                    dsimp only [eSq, sqRes]; conv_rhs => rw [convOuterSeedCPS_eta]
                  rw [ho, he]; exact hconv
                have htri := (norm_add_le
                  (evalLaurentOuterC 720 (unbiasTwosOuter 720 eNext) s - ((1 : ℂ) * F * F) / (1 : ℂ))
                  (((1 : ℂ) * F * F) / (1 : ℂ) - ((x ^ 2 : ℝ) : ℂ))).trans
                  (add_le_add hconv' (by rw [hsq_id]; exact hprod_bd))
                have hsub : evalLaurentOuterC 720 (unbiasTwosOuter 720 eNext) s - ((x ^ 2 : ℝ) : ℂ) =
                    (evalLaurentOuterC 720 (unbiasTwosOuter 720 eNext) s - ((1 : ℂ) * F * F) / (1 : ℂ)) +
                    (((1 : ℂ) * F * F) / (1 : ℂ) - ((x ^ 2 : ℝ) : ℂ)) := by ring
                rw [← hsub] at htri
                refine htri.trans ?_
                dsimp only [errNext]
                push_cast
                rw [add_div, add_comm]
              have hres := ih eNext errNext (gSc && gE && gSq && decide (w1E < 1 <<< 120))
                (gSr && gE && gSq) (x ^ 2) hsq_chk heNext_err
              have hxpow : (x ^ 2) ^ (2 ^ r) = x ^ (2 ^ (r + 1)) := by
                rw [← pow_mul, pow_succ]
              rw [hxpow] at hres
              have hsq_step :
                  computeOuterSeedPhi.sqLoop sf (r + 1) eC errC gSr (fun g2 p2 e2 => (g2, p2, e2)) =
                  computeOuterSeedPhi.sqLoop sf r eNext errNext (gSr && gE && gSq)
                    (fun g2 p2 e2 => (g2, p2, e2)) := by
                simp only [computeOuterSeedPhi.sqLoop]
                rw [sumAbsTwosOuterCPS_eta]
                dsimp only
                rw [convOuterSeedCPS_eta]
                simp only [withStrictNat_eq, withStrictBool_eq]
                rfl
              dsimp only at hres ⊢
              rw [hsq_step]
              exact hres
        have hsq10 := hsq_inv 10 acc (2 * errW0 + errTay + tayRem)
          (gChk && decide (sumErrT ≤ errTay + tayRem / 2)) gRun
          (Real.exp (-(outerPeriodicShift s) ^ 2 / 2048)) hchk hacc_exp
        have hexp_pow : (Real.exp (-(outerPeriodicShift s) ^ 2 / 2048)) ^ (2 ^ 10) =
            Real.exp (-(outerPeriodicShift s) ^ 2 / 2) := by
          rw [← Real.exp_nat_mul]
          congr 1; norm_num; ring
        rw [hexp_pow] at hsq10
        simpa [computeOuterSeedPhi.taylorLoop] using hsq10
    | succ rem ih =>
        intro m term mTerm acc errT sumErrT gChk gRun hm_sum hm1 hmTerm hchk hterm hacc
        simp only [outerSeedTaylorCheck] at hchk
        rw [sumAbsTwosOuterCPS_eta] at hchk; dsimp only at hchk
        rw [convOuterSeedCPS_eta] at hchk; dsimp only at hchk
        rw [sumAbsTwosOuterCPS_eta] at hchk; dsimp only at hchk
        rw [sumAbsTwosOuterCPS_eta] at hchk; dsimp only at hchk
        rw [addCenteredTwosOuterCPS_eta] at hchk; dsimp only at hchk
        set tSum := sumAbsTwos256CPS mTerm term (fun g w => (g, w))
        set gTerm := tSum.1; set w1Term := tSum.2
        set cRes := convOuterSeedCPS term mTerm w0Twos mw0 720 false m (fun g o mO e => (g, o, mO, e))
        set gC := cRes.1; set nt := cRes.2.1; set mNt := cRes.2.2.1; set eS := cRes.2.2.2
        set errT' := (errT * w1W0 + m * sf - 1) / (m * sf) + eS
        set aSum := sumAbsTwos256CPS 720 acc (fun g w => (g, w))
        set gA := aSum.1; set w1A := aSum.2
        set nSum := sumAbsTwos256CPS mNt nt (fun g w => (g, w))
        set gN := nSum.1; set w1N := nSum.2
        set addRes := addCenteredTwos256CPS 720 mNt acc nt (fun g r => (g, r))
        set gAdd := addRes.1; set acc' := addRes.2
        have hrest_true : ∀ (r' m' t' mt' a' e' se' : ℕ) (g' : Bool),
            outerSeedTaylorCheck sf w0Twos mw0 w1W0 errW0 tayRem
              r' m' t' mt' a' e' se' g' = true → g' = true := by
          intro r'; induction r' with
          | zero =>
              intro _ _ _ a' e' _ g' h
              simp only [outerSeedTaylorCheck] at h
              have : ∀ (r2 e2 err2 : ℕ) (g2 : Bool),
                  outerSeedSqCheck sf r2 e2 err2 g2 = true → g2 = true := by
                intro r2; induction r2 with
                | zero => intro _ _ g2 h2; exact h2
                | succ r2 ihr2 =>
                    intro _ _ g2 h2
                    simp only [outerSeedSqCheck] at h2
                    rw [sumAbsTwosOuterCPS_eta] at h2; dsimp only at h2
                    rw [convOuterSeedCPS_eta] at h2; dsimp only at h2
                    have := ihr2 _ _ _ h2
                    simp only [Bool.and_eq_true] at this
                    exact this.1.1.1
              have h2 := this 10 a' (2 * errW0 + e' + tayRem) (g' && _) h
              simp only [Bool.and_eq_true] at h2
              exact h2.1
          | succ r' ihr' =>
              intro _ _ _ _ _ _ g' h
              simp only [outerSeedTaylorCheck] at h
              rw [sumAbsTwosOuterCPS_eta] at h; dsimp only at h
              rw [convOuterSeedCPS_eta] at h; dsimp only at h
              rw [sumAbsTwosOuterCPS_eta] at h; dsimp only at h
              rw [sumAbsTwosOuterCPS_eta] at h; dsimp only at h
              rw [addCenteredTwosOuterCPS_eta] at h; dsimp only at h
              have h2 := ihr' _ _ _ _ _ _ _ h
              simp only [Bool.and_eq_true] at h2
              exact h2.1
        have hflags := hrest_true rem (m + 1) nt mNt acc' errT' (sumErrT + errT') _ hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hflags
        rcases hflags with ⟨_, ⟨⟨⟨⟨⟨⟨⟨hgTerm, hw1_lt⟩, hgC⟩, hgA⟩, hw1A_lt⟩, hgN⟩, hw1N_lt⟩, hgAdd⟩
        have hmNt_le : mNt ≤ 720 :=
          convOuterSeedCPS_mout_le term mTerm w0Twos mw0 720 false m
        have hmTerm_pow : 2 * mTerm + 1 ≤ 2 ^ 11 := by omega
        have hmTerm_lt : 2 * mTerm + 1 < 32768 := by omega
        have hgTerm_guard : swarGuardOk (mkSwarSumSpec (2 * mTerm + 1) 256 254 11)
            (unbiasTwosOuter mTerm term) = true := by
          have hsum : sumAbsTwos256CPS mTerm term (fun g w => (g, w)) = (true, w1Term) := by
            have : tSum = (gTerm, w1Term) := rfl; rw [hgTerm] at this; exact this
          rw [sumAbsTwosOuter_sound mTerm _ (by omega) hmTerm_pow] at hsum
          exact (Prod.mk.injEq _ _ _ _ |>.mp hsum).1
        have hw1Term_sum : swarSumAbs (mkSwarSumSpec (2 * mTerm + 1) 256 254 11)
            (unbiasTwosOuter mTerm term) = w1Term := by
          have hsum : sumAbsTwos256CPS mTerm term (fun g w => (g, w)) = (true, w1Term) := by
            have : tSum = (gTerm, w1Term) := rfl; rw [hgTerm] at this; exact this
          rw [sumAbsTwosOuter_sound mTerm _ (by omega) hmTerm_pow] at hsum
          exact (Prod.mk.injEq _ _ _ _ |>.mp hsum).2
        have hgW0_guard : swarGuardOk (mkSwarSumSpec (2 * mw0 + 1) 256 254 11)
            (unbiasTwosOuter mw0 w0Twos) = true := by
          have hsum : sumAbsTwos256CPS mw0 w0Twos (fun g w => (g, w)) = (true, w1W0) := by
            have : w0Abs = (gW0Abs, w1W0) := rfl; rw [hgW0Abs_ok] at this; exact this
          rw [sumAbsTwosOuter_sound mw0 _ (by omega) (by rw [hmw0]; decide)] at hsum
          exact (Prod.mk.injEq _ _ _ _ |>.mp hsum).1
        have hw1W0_sum : swarSumAbs (mkSwarSumSpec (2 * mw0 + 1) 256 254 11)
            (unbiasTwosOuter mw0 w0Twos) = w1W0 := by
          have hsum : sumAbsTwos256CPS mw0 w0Twos (fun g w => (g, w)) = (true, w1W0) := by
            have : w0Abs = (gW0Abs, w1W0) := rfl; rw [hgW0Abs_ok] at this; exact this
          rw [sumAbsTwosOuter_sound mw0 _ (by omega) (by rw [hmw0]; decide)] at hsum
          exact (Prod.mk.injEq _ _ _ _ |>.mp hsum).2
        have hgC3 : (convOuterSeedCPS term mTerm w0Twos mw0 720 false m (fun g o _ e => (g, o, e))).1 = true := by
          rw [convOuterSeedCPS_eta]; exact hgC
        have hconv := convOuterSeed_eval_bound term mTerm w0Twos mw0 720 false m
          hmTerm_lt (by rw [hmw0]; decide) (by omega)
          (by split_ifs <;> omega) (by rw [hmw0]; split_ifs <;> omega)
          (ca_bd_of_swar_sum term mTerm w0Twos mw0 false hmTerm_pow (by rw [hmw0]; decide)
            hgTerm_guard hgW0_guard (by rw [hw1Term_sum, hw1W0_sum]; rw [Nat.shiftLeft_eq, one_mul] at hw1_lt; exact hw1_lt))
          hgC3 s
        have hnt_err : ‖evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - W0 ^ m / (m.factorial : ℂ)‖ ≤
            (errT' : ℝ) / (2 : ℝ) ^ 112 := by
          set T := evalLaurentOuterC mTerm (unbiasTwosOuter mTerm term) s
          have hmul_id : ((1 : ℂ) * T * W0) / (m : ℂ) - W0 ^ m / (m.factorial : ℂ) =
              ((T - W0 ^ (m - 1) / ((m - 1).factorial : ℂ)) * W0) / (m : ℂ) := by
            have hm_eq : m = (m - 1) + 1 := by omega
            conv_rhs => rw [hm_eq]
            rw [Nat.factorial_succ, pow_succ]
            push_cast
            have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hfac_ne : (((m - 1).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
            field_simp [hm_ne, hfac_ne]
            rw [← hm_eq]
          have hprod_bd : ‖((T - W0 ^ (m - 1) / ((m - 1).factorial : ℂ)) * W0) / (m : ℂ)‖ ≤
              (((errT * w1W0 + m * sf - 1) / (m * sf) : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
            rw [norm_div, norm_mul, Complex.norm_natCast]
            calc ‖T - W0 ^ (m - 1) / ((m - 1).factorial : ℂ)‖ * ‖W0‖ / (m : ℝ)
                ≤ ((errT : ℝ) / (2 : ℝ) ^ 112) * ((w1W0 : ℝ) / (2 : ℝ) ^ 112) / (m : ℝ) := by
                  gcongr; exact hw0_norm
              _ = ((errT * w1W0 : ℕ) : ℝ) / ((m * sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
                  push_cast; rw [hsf_eq]; ring
              _ ≤ (((errT * w1W0 + m * sf - 1) / (m * sf) : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
                  gcongr
                  have hpos : 0 < m * sf := Nat.mul_pos (by omega_safe) (by positivity)
                  rw [div_le_iff₀ (Nat.cast_pos.mpr hpos)]
                  exact_mod_cast le_div_ceil_mul (errT * w1W0) (m * sf) hpos
          have hmNt_eq : mNt = if mTerm + mw0 ≤ 720 then mTerm + mw0 else 720 := by
            dsimp only [mNt, cRes]
            unfold convOuterSeedCPS
            simp only [swarSumAbsCPS_eq, withStrictNat_eq, withStrictBool_eq]
            split_ifs <;> rfl
          have hconv' :
              ‖evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - ((1 : ℂ) * T * W0) / (m : ℂ)‖ ≤
                (eS : ℝ) / (2 : ℝ) ^ 112 := by
            have ho : nt = (convOuterSeedCPS term mTerm w0Twos mw0 720 false m (fun g o _ e => (g, o, e))).2.1 := by
              dsimp only [nt, cRes]; conv_rhs => rw [convOuterSeedCPS_eta]
            have he : eS = (convOuterSeedCPS term mTerm w0Twos mw0 720 false m (fun g o _ e => (g, o, e))).2.2 := by
              dsimp only [eS, cRes]; conv_rhs => rw [convOuterSeedCPS_eta]
            have hW0_eq : evalLaurentOuterC mw0 (unbiasTwosOuter mw0 w0Twos) s = W0 := by
              dsimp only [W0]; rw [hmw0]
            rw [hmNt_eq, ho, he, ← hW0_eq]
            exact hconv
          have htri := (norm_add_le
            (evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - ((1 : ℂ) * T * W0) / (m : ℂ))
            (((1 : ℂ) * T * W0) / (m : ℂ) - W0 ^ m / (m.factorial : ℂ))).trans
            (add_le_add hconv' (by rw [hmul_id]; exact hprod_bd))
          have hsub : evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - W0 ^ m / (m.factorial : ℂ) =
              (evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - ((1 : ℂ) * T * W0) / (m : ℂ)) +
              (((1 : ℂ) * T * W0) / (m : ℂ) - W0 ^ m / (m.factorial : ℂ)) := by ring
          rw [← hsub] at htri
          refine htri.trans ?_
          dsimp only [errT']
          push_cast
          rw [add_div, add_comm]
        -- Now `addCenteredTwosOuter_eval` for `acc'`:
        have hacc_limbs : ∀ idx < 1441,
            |biasedLimbOuter (unbiasTwosOuter 720 acc) idx| < (2 ^ 253 : ℤ) := by
          have hsumA : sumAbsTwos256CPS 720 acc (fun g w => (g, w)) = (true, w1A) := by
            have : aSum = (gA, w1A) := rfl; rw [hgA] at this; exact this
          rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsumA
          obtain ⟨hgA_ok, hw1A_eq⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsumA
          obtain ⟨_, hsumA_eq⟩ := swarSumAbs_sound 1441 256 254 11 (unbiasTwosOuter 720 acc)
            (by decide) (by decide) (by decide) (by decide) (by decide) hgA_ok
          intro idx hidx
          have hle_w1 : (biasedLimbOuter (unbiasTwosOuter 720 acc) idx).natAbs ≤ w1A := by
            rw [← hw1A_eq, hsumA_eq]
            exact Finset.single_le_sum (f := fun j => (biasedLimbOuter (unbiasTwosOuter 720 acc) j).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hidx)
          have : (biasedLimbOuter (unbiasTwosOuter 720 acc) idx).natAbs < 2 ^ 253 := by
            have := hw1A_lt; rw [Nat.shiftLeft_eq, one_mul] at this; omega_safe
          rw [Int.abs_eq_natAbs]; exact_mod_cast this
        have hnt_limbs : ∀ idx < 2 * mNt + 1,
            |biasedLimbOuter (unbiasTwosOuter mNt nt) idx| < (2 ^ 253 : ℤ) := by
          have hsumN : sumAbsTwos256CPS mNt nt (fun g w => (g, w)) = (true, w1N) := by
            have : nSum = (gN, w1N) := rfl; rw [hgN] at this; exact this
          rw [sumAbsTwosOuter_sound mNt _ (by omega_safe) (by omega_safe)] at hsumN
          obtain ⟨hgN_ok, hw1N_eq⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsumN
          obtain ⟨_, hsumN_eq⟩ := swarSumAbs_sound (2 * mNt + 1) 256 254 11 (unbiasTwosOuter mNt nt)
            (by decide) (by omega_safe) (by omega_safe) (by decide) (by decide) hgN_ok
          intro idx hidx
          have hle_w1 : (biasedLimbOuter (unbiasTwosOuter mNt nt) idx).natAbs ≤ w1N := by
            rw [← hw1N_eq, hsumN_eq]
            exact Finset.single_le_sum (f := fun j => (biasedLimbOuter (unbiasTwosOuter mNt nt) j).natAbs)
              (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hidx)
          have : (biasedLimbOuter (unbiasTwosOuter mNt nt) idx).natAbs < 2 ^ 253 := by
            have := hw1N_lt; rw [Nat.shiftLeft_eq, one_mul] at this; omega_safe
          rw [Int.abs_eq_natAbs]; exact_mod_cast this
        have hadd_eval := addCenteredTwosOuter_eval 720 mNt acc nt hmNt_le (by decide) (by omega_safe)
          (gAdd, acc') rfl hgAdd
          (fun i hi => by
            have h1 := abs_lt.mp (hacc_limbs (720 - mNt + i) (by omega_safe))
            have h2 := abs_lt.mp (hnt_limbs i hi)
            rw [abs_lt]
            have : (2 ^ 253 : ℤ) + 2 ^ 253 = 2 ^ 254 := by norm_num
            omega_safe)
          (fun idx hidx => by
            have h1 := abs_lt.mp (hacc_limbs idx hidx)
            dsimp only [biasedLimbOuter] at h1
            have : (2 ^ 254 : ℤ) + 2 ^ 253 < 2 ^ 255 := by norm_num
            omega_safe)
          s
        have hacc'_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 acc') s -
            ∑ j ∈ Finset.range (m + 1), W0 ^ j / (j.factorial : ℂ)‖ ≤
            ((sumErrT + errT' : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
          rw [show acc' = (gAdd, acc').2 from rfl, hadd_eval, Finset.sum_range_succ]
          have hsub_eq : (evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s +
              evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s) -
              (∑ j ∈ Finset.range m, W0 ^ j / (j.factorial : ℂ) + W0 ^ m / (m.factorial : ℂ)) =
              (evalLaurentOuterC 720 (unbiasTwosOuter 720 acc) s - ∑ j ∈ Finset.range m, W0 ^ j / (j.factorial : ℂ)) +
              (evalLaurentOuterC mNt (unbiasTwosOuter mNt nt) s - W0 ^ m / (m.factorial : ℂ)) := by ring
          rw [hsub_eq]
          refine (norm_add_le _ _).trans ?_
          push_cast
          rw [add_div]
          exact add_le_add hacc hnt_err
        have hnext := ih (m + 1) nt mNt acc' errT' (sumErrT + errT') _ (gRun && gC && gAdd)
          (by omega_safe) (by omega_safe) hmNt_le hchk (by simpa [Nat.add_sub_cancel] using hnt_err) hacc'_err
        have htay_step :
            computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0 (rem + 1) m term mTerm acc errT gRun
              (fun g e err =>
                computeOuterSeedPhi.sqLoop sf 10 e (2 * errW0 + err + tayRem) g
                  (fun g2 p2 e2 => (g2, p2, e2))) =
            computeOuterSeedPhi.taylorLoop sf w0Twos mw0 w1W0 rem (m + 1) nt mNt acc' errT'
              (gRun && gC && gAdd)
              (fun g e err =>
                computeOuterSeedPhi.sqLoop sf 10 e (2 * errW0 + err + tayRem) g
                  (fun g2 p2 e2 => (g2, p2, e2))) := by
          simp only [computeOuterSeedPhi.taylorLoop]
          rw [convOuterSeedCPS_eta]
          dsimp only [withStrictNat_eq]
          rw [addCenteredTwosOuterCPS_eta]
          simp only [withStrictNat_eq, withStrictBool_eq]
          rfl
        dsimp only at hnext ⊢
        rw [htay_step]
        exact hnext
  -- Instantiate `htay_inv` at `rem = 10, m = 1, term = sf, mTerm = 0, acc = acc0Twos, errT = 0, sumErrT = 0`!
  have hterm0 : ‖evalLaurentOuterC 0 (unbiasTwosOuter 0 sf) s - W0 ^ (1 - 1) / (((1 - 1).factorial : ℕ) : ℂ)‖ ≤
      (0 : ℝ) / (2 : ℝ) ^ 112 := by
    have h1 : evalLaurentOuterC 0 (unbiasTwosOuter 0 sf) s = 1 := by
      unfold evalLaurentOuterC unbiasTwosOuter biasedLimbOuter
      simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
        Nat.cast_zero, sub_self, zero_div, zero_mul, Complex.exp_zero, mul_one]
      have hmask : repLimbMaskStrict 1 256 (1 <<< 254) = 2 ^ 254 := by decide
      have hm1 : (1 <<< (1 * 256)) - 1 = 2 ^ 256 - 1 := by decide
      rw [hmask, hm1, nat_and_two_pow_sub_one]; dsimp only [natLimb]; simp only [Nat.zero_mul, pow_zero, Nat.div_one]
      have hlt256 : sf + 2 ^ 254 < 2 ^ 256 := by dsimp only [sf]; decide
      rw [Nat.mod_eq_of_lt hlt256, Nat.mod_eq_of_lt hlt256]
      push_cast; rw [show (sf : ℂ) = (2 : ℂ) ^ 112 by dsimp only [sf]; norm_num [Nat.shiftLeft_eq]]
      simp
    rw [h1]; simp
  have hacc0 : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 acc0Twos) s -
      ∑ j ∈ Finset.range 1, W0 ^ j / (j.factorial : ℂ)‖ ≤ (0 : ℝ) / (2 : ℝ) ^ 112 := by
    have hu0_limb : ∀ j < 1441, natLimb 256 (unbiasTwosOuter 720 0) j = 2 ^ 254 := by
      intro j hj
      have hrep : repLimbMaskStrict 1441 256 (1 <<< 254) =
          ∑ m ∈ Finset.range 1441, (2 ^ 254 : ℕ) * (2 ^ 256) ^ m := by
        simpa [Nat.shiftLeft_eq, one_mul] using repLimbMaskStrict_eq_sum 1441 256 (1 <<< 254)
          (by decide) (by rw [Nat.shiftLeft_eq, one_mul]; decide)
      have hlt_pow : repLimbMaskStrict 1441 256 (1 <<< 254) < 2 ^ (1441 * 256) := by
        rw [hrep]
        exact sum_lt_pow_mul 256 1441 _ (fun _ _ => by decide)
      have hu0_eq : unbiasTwosOuter 720 0 =
          ∑ m ∈ Finset.range 1441, (2 ^ 254 : ℕ) * (2 ^ 256) ^ m := by
        unfold unbiasTwosOuter
        rw [zero_add, show (2 * 720 + 1) = 1441 by decide,
            Nat.shiftLeft_eq (1 : ℕ) (1441 * 256), one_mul, nat_and_two_pow_sub_one,
            Nat.mod_eq_of_lt hlt_pow, hrep]
      rw [hu0_eq]
      exact natLimb_sum_of_lt 256 1441 (fun _ => 2 ^ 254) (fun _ _ => by decide) j hj
    have hadd0 := addCenteredTwosOuter_eval 720 0 0 sf (by decide) (by decide) (by decide)
      (addCenteredTwos256CPS 720 0 0 sf (fun g r => (g, r))) rfl (by decide)
      (fun i hi => by
        have hi0 : i = 0 := by omega
        subst hi0
        have hb0 : biasedLimbOuter (unbiasTwosOuter 720 0) 720 = 0 := by
          simp [biasedLimbOuter, hu0_limb 720 (by decide)]
        rw [hb0, zero_add]
        decide)
      (fun idx hidx => by rw [hu0_limb idx hidx]; decide)
      s
    have h0_zero : evalLaurentOuterC 720 (unbiasTwosOuter 720 0) s = 0 := by
      unfold evalLaurentOuterC
      refine Finset.sum_eq_zero fun idx hidx => ?_
      rw [Finset.mem_range] at hidx
      have hb0 : biasedLimbOuter (unbiasTwosOuter 720 0) idx = 0 := by
        simp [biasedLimbOuter, hu0_limb idx hidx]
      simp [hb0]
    rw [hadd0, h0_zero, zero_add]
    simpa using hterm0
  have hfin_phi := htay_inv 10 1 sf 0 acc0Twos 0 0
    ((mw0 == 64) && gW0 && gW0Abs && decide (w1W0 * 100 ≤ 2 * sf)) (gW0 && gW0Abs)
    (by decide) (by decide) (by decide) hsteps hterm0 hacc0
  dsimp only at hfin_phi ⊢
  rw [show computeOuterSeedPhi mkOuterRecContext = computeOuterSeedPhi ctx from rfl,
      computeOuterSeedPhi_eq]
  exact hfin_phi

/-! ## 5b. Kummer Horner Loop and Seed Finalization Soundness -/

/-- Exact Horner Kummer polynomial `H_k(u)` satisfying `H_{60}(u) = 1` and
`H_k(u) = 1 + (u^2 / (2k + 3)) * H_{k+1}(u)`, so `u * H_0(u) = kummerErfPoly 60 u`. -/
def kummerHornerTail (u : ℝ) : ℕ → ℝ
  | 0 => 1
  | rem + 1 => 1 + (u ^ 2 / (2 * (60 - (rem + 1)) + 3 : ℝ)) * kummerHornerTail u rem

lemma kummerHornerTail_60_eq (u : ℝ) :
    u * kummerHornerTail u 60 = kummerErfPoly 60 u := by
  have hsum : ∀ (r : ℕ), r ≤ 60 →
      kummerHornerTail u r =
        ∑ m ∈ Finset.range (r + 1),
          u ^ (2 * m) * ((oddDoubleFac (60 - r) : ℝ) / (oddDoubleFac (60 - r + m) : ℝ)) := by
    intro r
    induction r with
    | zero =>
        intro _
        have hne : (oddDoubleFac 60 : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (oddDoubleFac_pos 60))
        simp [kummerHornerTail, Finset.range_one, div_self hne]
    | succ r ih =>
        intro hr
        rw [kummerHornerTail, ih (by omega)]
        conv_rhs => rw [Finset.sum_range_succ']
        have h60 : 60 - (r + 1) + 1 = 60 - r := by omega
        have hfac0 : (oddDoubleFac (60 - (r + 1)) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (oddDoubleFac_pos _))
        simp only [pow_zero, mul_zero, add_zero, one_mul, div_self hfac0]
        rw [add_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        have hfac_step : (oddDoubleFac (60 - (r + 1) + (m + 1)) : ℝ) =
            (2 * (60 - (r + 1) + m) + 3 : ℝ) * (oddDoubleFac (60 - (r + 1) + m) : ℝ) := by
          rw [show 60 - (r + 1) + (m + 1) = (60 - (r + 1) + m) + 1 by omega]
          unfold oddDoubleFac; push_cast; ring
        have hidx : 60 - (r + 1) + 1 + m = 60 - (r + 1) + (m + 1) := by omega
        have hidx2 : 60 - r + m = 60 - (r + 1) + (m + 1) := by omega
        rw [hidx2]
        have hfac_rec : (oddDoubleFac (60 - r) : ℝ) =
            (2 * (60 - (r + 1)) + 3 : ℝ) * (oddDoubleFac (60 - (r + 1)) : ℝ) := by
          rw [← h60]; unfold oddDoubleFac; push_cast; ring
        rw [hfac_rec]
        have hdiv0 : (2 * (60 - (r + 1)) + 3 : ℝ) ≠ 0 := by positivity
        rw [show 2 * (m + 1) = 2 + 2 * m by ring, pow_add]
        field_simp [hdiv0, hfac0]
  rw [hsum 60 (le_refl 60), Nat.sub_self, Finset.mul_sum]
  unfold kummerErfPoly
  refine Finset.sum_congr rfl fun m _ => ?_
  have hfac0 : (oddDoubleFac 0 : ℝ) = 1 := by simp [oddDoubleFac]
  rw [zero_add, hfac0, one_div, pow_add, pow_one]
  ring

private def outerSeedKummerCheck (sf : Nat) (ps : OuterSeedPhiState) :
    Nat → Nat → OuterSeedKummerState → Bool → Bool
  | 0, _, _, gAcc => gAcc
  | kRem + 1, kOffset, st, gAcc =>
      let divD := 2 * (kRem + kOffset) + 3
      sumAbsTwos256CPS st.mHh st.hhTwos fun gHhA w1Hh =>
      convOuterSeedCPS st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD fun gNh nh mNh eS =>
      sumAbsTwos256CPS mNh nh fun gNhA w1Nh =>
      addCenteredTwos256CPS mNh 0 nh sf fun gAdd nhPlus =>
      let errHh' := ((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf +
        divD - 1) / divD + eS
      let okStep := gHhA && (w1Hh * ps.w1U2 < (1 <<< 254)) && gNh && gNhA &&
        (w1Nh < (1 <<< 253)) && gAdd
      outerSeedKummerCheck sf ps kRem kOffset
        { hhTwos := nhPlus, mHh := mNh, errHh := errHh',
          guardOk := st.guardOk && gHhA && gNh && gAdd } (gAcc && okStep)

private def checkOuterKummerAndSeedSteps : Bool :=
  let ctx := mkOuterRecContext
  let sf := 1 <<< 112
  let ps := outerSeedPhiCheckpoint
  let ks0 : OuterSeedKummerState := { hhTwos := sf, mHh := 0, errHh := 0, guardOk := ps.guardOk }
  let okMid := outerSeedKummerCheck sf ps 30 30 ks0 true
  let okEnd := outerSeedKummerCheck sf ps 30 0 outerSeedKummerMidCheckpoint okMid
  let ksEnd := runOuterKummerChunk ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 0 30 outerSeedKummerMidCheckpoint
  sumAbsTwos256CPS 720 ksEnd.hhTwos fun gHhTot w1HhFinal =>
  sumAbsTwos256CPS 720 ps.phi0Twos fun gPhiTot w1Phi0 =>
  convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 fun gPH pHTwos mpH _ =>
  sumAbsTwos256CPS mpH pHTwos fun gPHTot w1PH =>
  convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1 fun gQ0 q0Twos _ _ =>
  let uQ0All := (q0Twos + ctx.biasL) &&& ctx.maskL
  let low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)
  let twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255)
  let revSteps := mkRev2048Steps256
  let uQ0Rev := applyRevSteps256 revSteps uQ0All
  let okQ0Sym := ((uQ0All &&& low255L) == uQ0All) && ((uQ0All + uQ0Rev) == twoBiasL)
  let uQ0From1 := uQ0All >>> (721 * 256)
  let uQ0Pos := (1 <<< 254) + (uQ0From1 <<< 256)
  swarSumAbsCPS ctx.spec721 uQ0Pos fun gQ0Pos sumQ0Pos =>
  okEnd && gHhTot && gPhiTot && gPH && gPHTot && (w1Phi0 * w1HhFinal < (1 <<< 254)) &&
    gQ0 && (ctx.w1DU * w1PH < (1 <<< 254)) && okQ0Sym && gQ0Pos && (sumQ0Pos < (1 <<< 120)) &&
    checkRows36MatchCols vePackedRows36 vePackedCols36 &&
    checkRows36MatchCols voPackedRows36 voPackedCols36

private theorem outerKummerAndSeedSteps_ok : checkOuterKummerAndSeedSteps = true := by
  decide +kernel

lemma runOuterKummerChunk_sound (kOffset kRem : ℕ) (hk_le : kRem + kOffset ≤ 60)
    (st : OuterSeedKummerState) (hm_le : st.mHh ≤ 720)
    (hchk : outerSeedKummerCheck (1 <<< 112) outerSeedPhiCheckpoint kRem kOffset st true = true)
    (s : ℝ)
    (hst : ‖evalLaurentOuterC st.mHh (unbiasTwosOuter st.mHh st.hhTwos) s -
        (kummerHornerTail (outerPeriodicShift s) (60 - (kRem + kOffset)) : ℂ)‖ ≤
      (st.errHh : ℝ) / (2 : ℝ) ^ 112) :
    let stEnd := runOuterKummerChunk outerSeedPhiCheckpoint.u2Twos outerSeedPhiCheckpoint.mu2
      outerSeedPhiCheckpoint.errU2 outerSeedPhiCheckpoint.w1U2 kOffset kRem st
    ‖evalLaurentOuterC stEnd.mHh (unbiasTwosOuter stEnd.mHh stEnd.hhTwos) s -
        (kummerHornerTail (outerPeriodicShift s) (60 - kOffset) : ℂ)‖ ≤
      (stEnd.errHh : ℝ) / (2 : ℝ) ^ 112 := by
  induction kRem generalizing st with
  | zero => simpa [runOuterKummerChunk] using hst
  | succ kRem ih =>
      set ps := outerSeedPhiCheckpoint
      set sf : ℕ := 1 <<< 112
      set divD := 2 * (kRem + kOffset) + 3
      set hhSum := sumAbsTwos256CPS st.mHh st.hhTwos (fun g w => (g, w))
      set gHhA := hhSum.1; set w1Hh := hhSum.2
      set nhRes := convOuterSeedCPS st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD (fun g o m e => (g, o, m, e))
      set gNh := nhRes.1; set nh := nhRes.2.1; set mNh := nhRes.2.2.1; set eS := nhRes.2.2.2
      set nhSum := sumAbsTwos256CPS mNh nh (fun g w => (g, w))
      set gNhA := nhSum.1; set w1Nh := nhSum.2
      set addRes := addCenteredTwos256CPS mNh 0 nh sf (fun g r => (g, r))
      set gAdd := addRes.1; set nhPlus := addRes.2
      set errHh' := ((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf +
        divD - 1) / divD + eS
      have hrest_true : ∀ (r kO : ℕ) (s0 : OuterSeedKummerState) (g : Bool),
          outerSeedKummerCheck sf ps r kO s0 g = true → g = true := by
        intro r; induction r with
        | zero => intro _ _ g h; exact h
        | succ r ihr =>
            intro kO s0 g h
            simp only [outerSeedKummerCheck] at h
            rw [sumAbsTwosOuterCPS_eta] at h; dsimp only at h
            rw [convOuterSeedCPS_eta] at h; dsimp only at h
            rw [sumAbsTwosOuterCPS_eta] at h; dsimp only at h
            rw [addCenteredTwosOuterCPS_eta] at h; dsimp only at h
            have := ihr kO _ _ h
            simp only [Bool.and_eq_true] at this
            exact this.1
      simp only [outerSeedKummerCheck] at hchk
      rw [sumAbsTwosOuterCPS_eta] at hchk; dsimp only at hchk
      rw [convOuterSeedCPS_eta] at hchk; dsimp only at hchk
      rw [sumAbsTwosOuterCPS_eta] at hchk; dsimp only at hchk
      rw [addCenteredTwosOuterCPS_eta] at hchk; dsimp only at hchk
      have hflags_raw := hrest_true kRem kOffset
        { hhTwos := nhPlus, mHh := mNh, errHh := errHh',
          guardOk := st.guardOk && gHhA && gNh && gAdd } _ hchk
      have hnext_chk : outerSeedKummerCheck sf ps kRem kOffset
          { hhTwos := nhPlus, mHh := mNh, errHh := errHh',
            guardOk := st.guardOk && gHhA && gNh && gAdd } true = true := by
        simpa only [hflags_raw] using hchk
      have hflags := hflags_raw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hflags
      rcases hflags with ⟨_, ⟨⟨⟨⟨⟨hgHhA, hw1_lt⟩, hgNh⟩, hgNhA⟩, hw1Nh_lt⟩, hgAdd⟩⟩
      have hmNh_le : mNh ≤ 720 :=
        convOuterSeedCPS_mout_le st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD
      have hps_sound := computeOuterSeedPhi_sound s
      have hps_eq : computeOuterSeedPhi mkOuterRecContext = ps := by
        have h := outerSeedPhi_ok
        simp only [checkOuterSeedPhi, withStrictOuterRecContext_eq, beq_iff_eq] at h
        exact h
      rw [hps_eq] at hps_sound
      have hmu2 : ps.mu2 = 64 := by decide
      have hh_norm : ‖evalLaurentOuterC st.mHh (unbiasTwosOuter st.mHh st.hhTwos) s‖ ≤ (w1Hh : ℝ) / (2 : ℝ) ^ 112 := by
        have hsum : sumAbsTwos256CPS st.mHh st.hhTwos (fun g w => (g, w)) = (true, w1Hh) := by
          have : hhSum = (gHhA, w1Hh) := rfl; rw [hgHhA] at this; exact this
        rw [sumAbsTwosOuter_sound st.mHh _ (by omega_safe) (by omega_safe)] at hsum
        simp only [Prod.mk.injEq] at hsum
        simpa [hsum.2] using sumAbsTwosOuter_norm_le (m := st.mHh) (polyTwos := st.hhTwos)
          (by omega_safe) (by omega_safe) hsum.1 s
      have hgHh_guard : swarGuardOk (mkSwarSumSpec (2 * st.mHh + 1) 256 254 11)
          (unbiasTwosOuter st.mHh st.hhTwos) = true := by
        have hsum : sumAbsTwos256CPS st.mHh st.hhTwos (fun g w => (g, w)) = (true, w1Hh) := by
          have : hhSum = (gHhA, w1Hh) := rfl; rw [hgHhA] at this; exact this
        rw [sumAbsTwosOuter_sound st.mHh _ (by omega_safe) (by omega_safe)] at hsum
        exact (Prod.mk.injEq _ _ _ _ |>.mp hsum).1
      have hw1Hh_sum : swarSumAbs (mkSwarSumSpec (2 * st.mHh + 1) 256 254 11)
          (unbiasTwosOuter st.mHh st.hhTwos) = w1Hh := by
        have hsum : sumAbsTwos256CPS st.mHh st.hhTwos (fun g w => (g, w)) = (true, w1Hh) := by
          have : hhSum = (gHhA, w1Hh) := rfl; rw [hgHhA] at this; exact this
        rw [sumAbsTwosOuter_sound st.mHh _ (by omega_safe) (by omega_safe)] at hsum
        exact (Prod.mk.injEq _ _ _ _ |>.mp hsum).2
      have hsum_u2 : sumAbsTwos256CPS ps.mu2 ps.u2Twos (fun g w => (g, w)) = (true, ps.w1U2) := by
        rw [hmu2]; decide
      rw [sumAbsTwosOuter_sound ps.mu2 _ (by rw [hmu2]; decide) (by rw [hmu2]; decide)] at hsum_u2
      obtain ⟨hgU2_guard, hw1U2_sum⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsum_u2
      have hgNh3 : (convOuterSeedCPS st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD (fun g o _ e => (g, o, e))).1 = true := by
        rw [convOuterSeedCPS_eta]; exact hgNh
      have hconv := convOuterSeed_eval_bound st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD
        (by omega_safe) (by rw [hmu2]; decide) (by positivity)
        (by split_ifs <;> omega_safe) (by rw [hmu2]; split_ifs <;> omega_safe)
        (ca_bd_of_swar_sum st.hhTwos st.mHh ps.u2Twos ps.mu2 false (by omega_safe) (by rw [hmu2]; decide)
          hgHh_guard hgU2_guard (by rw [hw1Hh_sum, hw1U2_sum]; rw [Nat.shiftLeft_eq, one_mul] at hw1_lt; exact hw1_lt))
        hgNh3 s
      have hnh_err : ‖evalLaurentOuterC mNh (unbiasTwosOuter mNh nh) s -
          (((outerPeriodicShift s) ^ 2 / (divD : ℝ)) *
            kummerHornerTail (outerPeriodicShift s) (60 - (kRem + 1 + kOffset)) : ℂ)‖ ≤
          (errHh' : ℝ) / (2 : ℝ) ^ 112 := by
        set Hh := evalLaurentOuterC st.mHh (unbiasTwosOuter st.mHh st.hhTwos) s
        set U2 := evalLaurentOuterC ps.mu2 (unbiasTwosOuter ps.mu2 ps.u2Twos) s
        set Htail : ℂ := (kummerHornerTail (outerPeriodicShift s) (60 - (kRem + 1 + kOffset)) : ℂ)
        set u2C : ℂ := ((outerPeriodicShift s) ^ 2 : ℂ)
        have hmul_id : ((1 : ℂ) * Hh * U2) / (divD : ℂ) - (u2C / (divD : ℂ)) * Htail =
            (Hh * (U2 - u2C) + (Hh - Htail) * u2C) / (divD : ℂ) := by ring
        have hu2_norm : ‖u2C‖ ≤ ((ps.w1U2 + ps.errU2 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
          have h1 : ‖U2 - u2C‖ ≤ (ps.errU2 : ℝ) / (2 : ℝ) ^ 112 := by
            simpa [U2, hmu2, u2C] using hps_sound.2.2.1
          have h2 : ‖U2‖ ≤ (ps.w1U2 : ℝ) / (2 : ℝ) ^ 112 := by
            simpa [U2, hmu2] using hps_sound.2.2.2
          have hsub : u2C = U2 - (U2 - u2C) := by ring
          rw [hsub]
          refine (norm_sub_le _ _).trans ?_
          push_cast; rw [add_div]; exact add_le_add h2 h1
        have hprod_bd : ‖(Hh * (U2 - u2C) + (Hh - Htail) * u2C) / (divD : ℂ)‖ ≤
            ((((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf + divD - 1) / divD : ℕ) : ℝ) /
              (2 : ℝ) ^ 112 := by
          rw [norm_div, Complex.norm_natCast]
          have hnum1 : ‖Hh * (U2 - u2C)‖ ≤ ((ps.errU2 * w1Hh : ℕ) : ℝ) / (2 : ℝ) ^ 112 / (2 : ℝ) ^ 112 := by
            rw [norm_mul]
            calc ‖Hh‖ * ‖U2 - u2C‖
                ≤ ((w1Hh : ℝ) / (2 : ℝ) ^ 112) * ((ps.errU2 : ℝ) / (2 : ℝ) ^ 112) :=
                  mul_le_mul hh_norm (by simpa [U2, hmu2, u2C] using hps_sound.2.2.1) (norm_nonneg _) (by positivity)
              _ = _ := by push_cast; ring
          have hnum2 : ‖(Hh - Htail) * u2C‖ ≤ (((ps.w1U2 + ps.errU2) * st.errHh : ℕ) : ℝ) / (2 : ℝ) ^ 112 / (2 : ℝ) ^ 112 := by
            rw [norm_mul]
            calc ‖Hh - Htail‖ * ‖u2C‖
                ≤ ((st.errHh : ℝ) / (2 : ℝ) ^ 112) * (((ps.w1U2 + ps.errU2 : ℕ) : ℝ) / (2 : ℝ) ^ 112) :=
                  mul_le_mul hst hu2_norm (norm_nonneg _) (by positivity)
              _ = _ := by push_cast; ring
          have hnum_tot : ‖Hh * (U2 - u2C) + (Hh - Htail) * u2C‖ ≤
              (((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
            refine (norm_add_le _ _).trans ((add_le_add hnum1 hnum2).trans ?_)
            have hsf_eq : (sf : ℝ) = (2 : ℝ) ^ 112 := by norm_num [sf, Nat.shiftLeft_eq]
            rw [← add_div, ← add_div]
            gcongr
            rw [div_le_iff₀ (by positivity)]
            have hle := le_div_ceil_mul (ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh) sf (by positivity : 0 < sf)
            have hleR : ((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh : ℕ) : ℝ) ≤
                (((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf : ℕ) : ℝ) * (sf : ℝ) := by
              exact_mod_cast hle
            push_cast at hleR ⊢
            linarith [hsf_eq]
          calc ‖Hh * (U2 - u2C) + (Hh - Htail) * u2C‖ / (divD : ℝ)
              ≤ ((((ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf : ℕ) : ℝ) / (2 : ℝ) ^ 112) / (divD : ℝ) := by
                gcongr
            _ = _ := by
                rw [div_div, mul_comm ((2 : ℝ) ^ 112) (divD : ℝ), ← div_div]
                gcongr
                rw [div_le_iff₀ (by positivity)]
                set A := (ps.errU2 * w1Hh + (ps.w1U2 + ps.errU2) * st.errHh + sf - 1) / sf
                exact_mod_cast le_div_ceil_mul A divD (by positivity : 0 < divD)
        have hmNh_eq : mNh = if st.mHh + ps.mu2 ≤ 720 then st.mHh + ps.mu2 else 720 := by
          dsimp only [mNh, nhRes]
          unfold convOuterSeedCPS
          simp only [swarSumAbsCPS_eq, withStrictNat_eq, withStrictBool_eq]
          split_ifs <;> rfl
        have hconv' :
            ‖evalLaurentOuterC mNh (unbiasTwosOuter mNh nh) s - ((1 : ℂ) * Hh * U2) / (divD : ℂ)‖ ≤
              (eS : ℝ) / (2 : ℝ) ^ 112 := by
          have ho : nh = (convOuterSeedCPS st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD (fun g o _ e => (g, o, e))).2.1 := by
            dsimp only [nh, nhRes]; conv_rhs => rw [convOuterSeedCPS_eta]
          have he : eS = (convOuterSeedCPS st.hhTwos st.mHh ps.u2Twos ps.mu2 720 false divD (fun g o _ e => (g, o, e))).2.2 := by
            dsimp only [eS, nhRes]; conv_rhs => rw [convOuterSeedCPS_eta]
          rw [hmNh_eq, ho, he]; exact hconv
        have htri := (norm_add_le
          (evalLaurentOuterC mNh (unbiasTwosOuter mNh nh) s - ((1 : ℂ) * Hh * U2) / (divD : ℂ))
          (((1 : ℂ) * Hh * U2) / (divD : ℂ) - (u2C / (divD : ℂ)) * Htail)).trans
          (add_le_add hconv' (by rw [hmul_id]; exact hprod_bd))
        have hsub : evalLaurentOuterC mNh (unbiasTwosOuter mNh nh) s -
            (((outerPeriodicShift s) ^ 2 / (divD : ℝ)) *
              kummerHornerTail (outerPeriodicShift s) (60 - (kRem + 1 + kOffset)) : ℂ) =
            (evalLaurentOuterC mNh (unbiasTwosOuter mNh nh) s - ((1 : ℂ) * Hh * U2) / (divD : ℂ)) +
            (((1 : ℂ) * Hh * U2) / (divD : ℂ) - (u2C / (divD : ℂ)) * Htail) := by
          dsimp only [u2C, Htail]; push_cast; ring
        rw [← hsub] at htri
        refine htri.trans ?_
        dsimp only [errHh']
        push_cast
        rw [add_div, add_comm]
      have hnh_limbs : ∀ idx < 2 * mNh + 1,
          |biasedLimbOuter (unbiasTwosOuter mNh nh) idx| < (2 ^ 253 : ℤ) := by
        have hsumN : sumAbsTwos256CPS mNh nh (fun g w => (g, w)) = (true, w1Nh) := by
          have : nhSum = (gNhA, w1Nh) := rfl; rw [hgNhA] at this; exact this
        rw [sumAbsTwosOuter_sound mNh _ (by omega_safe) (by omega_safe)] at hsumN
        obtain ⟨hgN_ok, hw1N_eq⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsumN
        obtain ⟨_, hsumN_eq⟩ := swarSumAbs_sound (2 * mNh + 1) 256 254 11 (unbiasTwosOuter mNh nh)
          (by decide) (by omega_safe) (by omega_safe) (by decide) (by decide) hgN_ok
        intro idx hidx
        have hle_w1 : (biasedLimbOuter (unbiasTwosOuter mNh nh) idx).natAbs ≤ w1Nh := by
          rw [← hw1N_eq, hsumN_eq]
          exact Finset.single_le_sum (f := fun j => (biasedLimbOuter (unbiasTwosOuter mNh nh) j).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hidx)
        have : (biasedLimbOuter (unbiasTwosOuter mNh nh) idx).natAbs < 2 ^ 253 := by
          have := hw1Nh_lt; rw [Nat.shiftLeft_eq, one_mul] at this; omega_safe
        rw [Int.abs_eq_natAbs]; exact_mod_cast this
      have hadd_eval := addCenteredTwosOuter_eval mNh 0 nh sf (by omega_safe) (by omega_safe) (by decide)
        (gAdd, nhPlus) rfl hgAdd
        (fun i hi => by
          have hi0 : i = 0 := by omega_safe
          subst hi0
          have h1 := abs_lt.mp (hnh_limbs (mNh - 0 + 0) (by omega_safe))
          have hsf : biasedLimbOuter (unbiasTwosOuter 0 sf) 0 = (sf : ℤ) := by decide
          rw [hsf, abs_lt]
          have : (2 ^ 253 : ℤ) + (sf : ℤ) < 2 ^ 254 := by dsimp only [sf]; decide
          omega_safe)
        (fun idx hidx => by
          have h1 := abs_lt.mp (hnh_limbs idx hidx)
          dsimp only [biasedLimbOuter] at h1
          have : (2 ^ 254 : ℤ) + 2 ^ 253 < 2 ^ 255 := by norm_num
          omega_safe)
        s
      have h1_eval : evalLaurentOuterC 0 (unbiasTwosOuter 0 sf) s = 1 := by
        unfold evalLaurentOuterC unbiasTwosOuter biasedLimbOuter
        simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, sub_self, zero_div, zero_mul, Complex.exp_zero, mul_one]
        have hmask : repLimbMaskStrict 1 256 (1 <<< 254) = 2 ^ 254 := by decide
        have hm1 : (1 <<< (1 * 256)) - 1 = 2 ^ 256 - 1 := by decide
        rw [hmask, hm1, nat_and_two_pow_sub_one]; dsimp only [natLimb]; simp only [Nat.zero_mul, pow_zero, Nat.div_one]
        have hlt256 : sf + 2 ^ 254 < 2 ^ 256 := by dsimp only [sf]; decide
        rw [Nat.mod_eq_of_lt hlt256, Nat.mod_eq_of_lt hlt256]
        push_cast; rw [show (sf : ℂ) = (2 : ℂ) ^ 112 by dsimp only [sf]; norm_num [Nat.shiftLeft_eq]]
        simp
      have hnhPlus_err : ‖evalLaurentOuterC mNh (unbiasTwosOuter mNh nhPlus) s -
          (kummerHornerTail (outerPeriodicShift s) (60 - (kRem + kOffset)) : ℂ)‖ ≤
          (errHh' : ℝ) / (2 : ℝ) ^ 112 := by
        have hidx_eq : 60 - (kRem + kOffset) = (60 - (kRem + 1 + kOffset)) + 1 := by omega_safe
        have htail_eq : kummerHornerTail (outerPeriodicShift s) (60 - (kRem + kOffset)) =
            1 + ((outerPeriodicShift s) ^ 2 / (divD : ℝ)) *
              kummerHornerTail (outerPeriodicShift s) (60 - (kRem + 1 + kOffset)) := by
          rw [hidx_eq, kummerHornerTail]
          congr 2; dsimp only [divD]; push_cast; congr 2; omega_safe
        rw [show nhPlus = (gAdd, nhPlus).2 from rfl, hadd_eval, h1_eval, htail_eq]
        push_cast
        simpa [add_sub_add_left_eq_sub, add_comm (1 : ℂ)] using hnh_err
      have hchunk_step :
          runOuterKummerChunk ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 kOffset (kRem + 1) st =
          runOuterKummerChunk ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 kOffset kRem
            { hhTwos := nhPlus, mHh := mNh, errHh := errHh',
              guardOk := st.guardOk && gHhA && gNh && gAdd } := by
        simp only [runOuterKummerChunk]
        rw [sumAbsTwosOuterCPS_eta]; dsimp only
        rw [convOuterSeedCPS_eta]; dsimp only
        rw [addCenteredTwosOuterCPS_eta]
        simp only [withStrictNat_eq, withStrictBool_eq]
        rfl
      have hrec := ih (by omega_safe)
        { hhTwos := nhPlus, mHh := mNh, errHh := errHh',
          guardOk := st.guardOk && gHhA && gNh && gAdd }
        hmNh_le hnext_chk hnhPlus_err
      dsimp only at hrec ⊢
      rw [show outerSeedPhiCheckpoint = ps from rfl, hchunk_step]
      exact hrec

private lemma finalizeOuterSeedFromKummer_eq
    (ctx : OuterRecContext) (ps : OuterSeedPhiState) (ks : OuterSeedKummerState) :
    finalizeOuterSeedFromKummer ctx ps ks =
      (let sf := 1 <<< 112
       let hhAbs := sumAbsTwos256CPS 720 ks.hhTwos (fun g w => (g, w))
       let phiAbs := sumAbsTwos256CPS 720 ps.phi0Twos (fun g w => (g, w))
       let pHRes := convOuterSeedCPS ps.phi0Twos 720 ks.hhTwos 720 720 false 1
         (fun g r m e => (g, r, m, e))
       let pHTwos := pHRes.2.1
       let mpH := pHRes.2.2.1
       let epH := pHRes.2.2.2
       let pHAbs := sumAbsTwos256CPS mpH pHTwos (fun g w => (g, w))
       let errPH := (ps.errPhi0 * hhAbs.2 + (phiAbs.2 + ps.errPhi0) * ks.errHh + sf - 1) / sf + epH
       let qRes := convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
         (fun g r m e => (g, r, m, e))
       let qTwos := qRes.2.1
       let eq0 := qRes.2.2.2
       let errQ0U := (ctx.uQErr * pHAbs.2 + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf + eq0
       let uQAll := (qTwos + ctx.biasL) &&& ctx.maskL
       let uQPos := (1 <<< 254) + ((uQAll >>> (721 * 256)) <<< 256)
       let qPosSum := swarSumAbsCPS ctx.spec721 uQPos (fun g s => (g, s))
       let w1Q0Pos := 2 * qPosSum.2
       let qPosTwos := (uQPos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
       let sc0 := outerScaleBrackets64.headD (0, 0)
       let scaledQ := (qPosTwos * (2 * sc0.1)) &&& ctx.mask721
       let gDot := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
         ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun g r => (g, r))
       let diff := (scaledQ + (ctx.mod721 - gDot.2)) &&& ctx.mask721
       let uDiff := (diff + ctx.bias721) &&& ctx.mask721
       let diffSum := swarSumAbsCPS ctx.spec721 uDiff (fun g s => (g, s))
       let err0_64 := ((errQ0U * sc0.2 + w1Q0Pos * (sc0.2 - sc0.1) + diffSum.2 + sf - 1) >>> 112) + 20000
       { currL := ps.phi0Twos
         prevL := 0
         w1Prev := 0
         dCurr := ps.errPhi0
         dPrev := 0
         bTuran := 0
         sumSq64 := err0_64 * err0_64
         guardOk := ks.guardOk && hhAbs.1 && phiAbs.1 && pHRes.1 && pHAbs.1 &&
           qRes.1 && qPosSum.1 && gDot.1 && diffSum.1 }) := by
  unfold finalizeOuterSeedFromKummer
  rcases hsc : outerScaleBrackets64.headD (0, 0) with ⟨scLo, scHi⟩
  rw [sumAbsTwosOuterCPS_eta]
  rw [sumAbsTwosOuterCPS_eta]
  rw [convOuterSeedCPS_eta]
  rw [sumAbsTwosOuterCPS_eta]
  simp only [withStrictNat_eq]
  rw [convOuterSeedCPS_eta]
  simp only [withStrictNat_eq, hsc]
  rw [swarSumAbsCPS_eta]
  simp only [withStrictNat_eq]
  rw [dotRowOuterCPS_eta]
  simp only [withStrictNat_eq]
  rw [swarSumAbsCPS_eta]
  simp only [withStrictNat_eq, withStrictOuterRecState_eq, id_eq]
  rfl

lemma finalizeOuterSeedFromKummer_sound (s : ℝ) :
    let st0 := outerCheckpointState0
    st0.guardOk = true ∧
    ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 st0.currL) s -
      (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite 0 (outerPeriodicShift s) : ℂ)‖ ≤
      (st0.dCurr : ℝ) / (2 : ℝ) ^ 112 ∧
    |condHermiteProfile 0 (outerPeriodicShift s) - outerApproxProfile 0 s| ≤
      (st0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 +
        (543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ) := by
  have hst0_eq : finalizeOuterSeedFromKummer mkOuterRecContext outerSeedPhiCheckpoint
      (runOuterKummerChunk outerSeedPhiCheckpoint.u2Twos outerSeedPhiCheckpoint.mu2
        outerSeedPhiCheckpoint.errU2 outerSeedPhiCheckpoint.w1U2 0 30
        outerSeedKummerMidCheckpoint) = outerCheckpointState0 := by
    have h := outerSeedState_ok
    simp only [checkOuterSeedState, withStrictOuterRecContext_eq, beq_iff_eq] at h
    exact h
  have hguard : outerCheckpointState0.guardOk = true := rfl
  set ctx := mkOuterRecContext
  set ps := outerSeedPhiCheckpoint
  set sf : ℕ := 1 <<< 112
  have hsf_eq : (sf : ℝ) = (2 : ℝ) ^ 112 := by norm_num [sf, Nat.shiftLeft_eq]
  have hps_eq : computeOuterSeedPhi mkOuterRecContext = ps := by
    have h := outerSeedPhi_ok
    simp only [checkOuterSeedPhi, withStrictOuterRecContext_eq, beq_iff_eq] at h
    exact h
  have hps_sound := computeOuterSeedPhi_sound s
  rw [hps_eq] at hps_sound
  have hcurr_eq : outerCheckpointState0.currL = ps.phi0Twos := by
    rw [← hst0_eq, finalizeOuterSeedFromKummer_eq]
  have hdCurr_eq : outerCheckpointState0.dCurr = ps.errPhi0 := by
    rw [← hst0_eq, finalizeOuterSeedFromKummer_eq]
  refine ⟨hguard, ?_, ?_⟩
  · rw [hcurr_eq, hdCurr_eq]
    simpa [normHermite, realHermite_zero] using hps_sound.2.1
  · -- Bound `|kummerErfApprox 60 u - outerApproxProfile 0 s| ≤ err0_64 / 2^64`
    -- and combine with `abs_condHermiteProfile_zero_sub_kummerErfApprox_le 60 u`!
    have hchk := outerKummerAndSeedSteps_ok
    unfold checkOuterKummerAndSeedSteps at hchk
    dsimp only at hchk
    rw [sumAbsTwosOuterCPS_eta] at hchk; dsimp only at hchk
    rw [sumAbsTwosOuterCPS_eta] at hchk; dsimp only at hchk
    rw [convOuterSeedCPS_eta] at hchk; dsimp only at hchk
    rw [sumAbsTwosOuterCPS_eta] at hchk; dsimp only at hchk
    rw [convOuterSeedCPS_eta] at hchk; dsimp only at hchk
    rw [swarSumAbsCPS_eta] at hchk; dsimp only at hchk
    set ks0 : OuterSeedKummerState := { hhTwos := sf, mHh := 0, errHh := 0, guardOk := ps.guardOk }
    have hmid_eq : runOuterKummerChunk ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 30 30 ks0 =
        outerSeedKummerMidCheckpoint := by
      have h := outerSeedKummerMid_ok
      simp only [checkOuterSeedKummerMid, beq_iff_eq] at h
      exact h
    set ksEnd := runOuterKummerChunk ps.u2Twos ps.mu2 ps.errU2 ps.w1U2 0 30 outerSeedKummerMidCheckpoint
    have hks0_err : ‖evalLaurentOuterC ks0.mHh (unbiasTwosOuter ks0.mHh ks0.hhTwos) s -
        (kummerHornerTail (outerPeriodicShift s) (60 - (30 + 30)) : ℂ)‖ ≤
        (ks0.errHh : ℝ) / (2 : ℝ) ^ 112 := by
      have h1 : evalLaurentOuterC 0 (unbiasTwosOuter 0 sf) s = 1 := by
        unfold evalLaurentOuterC unbiasTwosOuter biasedLimbOuter
        simp only [Nat.mul_zero, zero_add, Finset.range_one, Finset.sum_singleton,
          Nat.cast_zero, sub_self, zero_div, zero_mul, Complex.exp_zero, mul_one]
        have hmask : repLimbMaskStrict 1 256 (1 <<< 254) = 2 ^ 254 := by decide
        have hm1 : (1 <<< (1 * 256)) - 1 = 2 ^ 256 - 1 := by decide
        rw [hmask, hm1, nat_and_two_pow_sub_one]; dsimp only [natLimb]; simp only [Nat.zero_mul, pow_zero, Nat.div_one]
        have hlt256 : sf + 2 ^ 254 < 2 ^ 256 := by dsimp only [sf]; decide
        rw [Nat.mod_eq_of_lt hlt256, Nat.mod_eq_of_lt hlt256]
        push_cast; rw [show (sf : ℂ) = (2 : ℂ) ^ 112 by dsimp only [sf]; norm_num [Nat.shiftLeft_eq]]
        simp
      simp [ks0, kummerHornerTail, h1]
    have hrest_k : ∀ (r kO : ℕ) (s0 : OuterSeedKummerState) (g : Bool),
        outerSeedKummerCheck sf ps r kO s0 g = true → g = true := by
      intro r; induction r with
      | zero => intro _ _ g h; exact h
      | succ r ihr =>
          intro kO s0 g h
          simp only [outerSeedKummerCheck] at h
          rw [sumAbsTwosOuterCPS_eta] at h; dsimp only at h
          rw [convOuterSeedCPS_eta] at h; dsimp only at h
          rw [sumAbsTwosOuterCPS_eta] at h; dsimp only at h
          rw [addCenteredTwosOuterCPS_eta] at h; dsimp only at h
          have := ihr kO _ _ h
          simp only [Bool.and_eq_true] at this
          exact this.1
    have hokEnd_all : outerSeedKummerCheck sf ps 30 0 outerSeedKummerMidCheckpoint
        (outerSeedKummerCheck sf ps 30 30 ks0 true) = true := by
      have h1 := hchk
      simp only [Bool.and_eq_true] at h1
      exact h1.1.1.1.1.1.1.1.1.1.1.1.1.1
    have hokMid : outerSeedKummerCheck sf ps 30 30 ks0 true = true :=
      hrest_k 30 0 outerSeedKummerMidCheckpoint _ hokEnd_all
    have hksMid_sound := runOuterKummerChunk_sound 30 30 (by decide) ks0 (by decide) hokMid s hks0_err
    dsimp only at hksMid_sound
    rw [show outerSeedPhiCheckpoint = ps from rfl, hmid_eq] at hksMid_sound
    have hokEnd : outerSeedKummerCheck sf ps 30 0 outerSeedKummerMidCheckpoint true = true := by
      simpa only [hokMid] using hokEnd_all
    have hm_mid : outerSeedKummerMidCheckpoint.mHh ≤ 720 := by decide
    have hksEnd_sound := runOuterKummerChunk_sound 0 30 (by decide) outerSeedKummerMidCheckpoint
      hm_mid hokEnd s hksMid_sound
    dsimp only at hksEnd_sound
    have hm_end : ksEnd.mHh = 720 := by decide
    rw [show outerSeedPhiCheckpoint = ps from rfl] at hksEnd_sound
    change ‖evalLaurentOuterC ksEnd.mHh (unbiasTwosOuter ksEnd.mHh ksEnd.hhTwos) s - _‖ ≤ _ at hksEnd_sound
    rw [hm_end] at hksEnd_sound
    have h0_bound : |kummerErfApprox 60 (outerPeriodicShift s) - outerApproxProfile 0 s| ≤
        (outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 := by
      have hsc := outerScaleAndWitnesses_ok
      simp only [checkOuterScaleAndWitnesses, Bool.and_eq_true] at hsc
      have hbr0 : (outerScaleBrackets64.headD (0, 0)).1 * (outerScaleBrackets64.headD (0, 0)).1 *
            314159265358979323847 ≤ 2 * 100000000000000000000 * (1 <<< 128) ∧
          2 * 100000000000000000000 * (1 <<< 128) ≤
            (outerScaleBrackets64.headD (0, 0)).2 * (outerScaleBrackets64.headD (0, 0)).2 *
            314159265358979323846 := by
        decide
      have hpi_lo : (314159265358979323846 : ℝ) / 100000000000000000000 ≤ π := by
        linarith [Real.pi_gt_d20]
      have hpi_hi : π ≤ (314159265358979323847 : ℝ) / 100000000000000000000 := by
        linarith [Real.pi_lt_d20]
      set sc0Lo := (outerScaleBrackets64.headD (0, 0)).1
      set sc0Hi := (outerScaleBrackets64.headD (0, 0)).2
      have hsc_lo : (sc0Lo : ℝ) / (2 : ℝ) ^ 64 ≤ √(2 / π) := by
        rw [div_le_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (sc0Lo : ℝ)),
            ← Real.sqrt_mul (by positivity) ((2 : ℝ) ^ 64 ^ 2)]
        refine Real.sqrt_le_sqrt ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
        have h1 : ((sc0Lo * sc0Lo : ℕ) : ℝ) * π ≤
            ((sc0Lo * sc0Lo : ℕ) : ℝ) * ((314159265358979323847 : ℝ) / 100000000000000000000) := by
          gcongr
        have h2 : ((sc0Lo * sc0Lo * 314159265358979323847 : ℕ) : ℝ) ≤
            ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) := by
          exact_mod_cast hbr0.1
        push_cast at h2; rw [Nat.shiftLeft_eq, one_mul] at h2
        linarith
      have hsc_hi : √(2 / π) ≤ (sc0Hi : ℝ) / (2 : ℝ) ^ 64 := by
        rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (sc0Hi : ℝ)),
            ← Real.sqrt_mul (by positivity) ((2 : ℝ) ^ 64 ^ 2)]
        refine Real.sqrt_le_sqrt ?_
        rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
        have h1 : ((sc0Hi * sc0Hi : ℕ) : ℝ) * ((314159265358979323846 : ℝ) / 100000000000000000000) ≤
            ((sc0Hi * sc0Hi : ℕ) : ℝ) * π := by
          gcongr
        have h2 : ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) ≤
            ((sc0Hi * sc0Hi * 314159265358979323846 : ℕ) : ℝ) := by
          exact_mod_cast hbr0.2
        push_cast at h2; rw [Nat.shiftLeft_eq, one_mul] at h2
        linarith
      have hkummer_eq : kummerErfApprox 60 (outerPeriodicShift s) =
          √(2 / π) * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
            ((outerPeriodicShift s) * kummerHornerTail (outerPeriodicShift s) 60)) := by
        unfold kummerErfApprox gaussianPDFReal
        rw [kummerHornerTail_60_eq]
        have hsq : √(2 / π) = 2 * (√(2 * π))⁻¹ := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), mul_inv,
              show (2 : ℝ) = √2 * √2 from (Real.mul_self_sqrt (by norm_num)).symm]
          field_simp [ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos),
            ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
        rw [hsq]
        ring
      have hrows_ve : checkRows36MatchCols vePackedRows36 vePackedCols36 = true := by
        have h1 := hchk
        simp only [Bool.and_eq_true] at h1; exact h1.1.2
      have hdot_coeff := dotRowToScaledOuter_coeff (uePackedRows36.headD 0) vePackedRows36 vePackedCols36
        hrows_ve (dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
          ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun g r => (g, r))) rfl
        (by
          have hfg := hguard
          rw [← hst0_eq, finalizeOuterSeedFromKummer_eq] at hfg
          dsimp only at hfg
          simp only [Bool.and_eq_true] at hfg
          exact hfg.1.2)
      set pHTwos := (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
        (fun g r m e => (g, r, m, e))).2.1
      set mpH := (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
        (fun g r m e => (g, r, m, e))).2.2.1
      set epH := (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
        (fun g r m e => (g, r, m, e))).2.2.2
      set q0Twos := (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
        (fun g r m e => (g, r, m, e))).2.1
      set eq0 := (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
        (fun g r m e => (g, r, m, e))).2.2.2
      set uQ0All := (q0Twos + ctx.biasL) &&& ctx.maskL
      have hq0_sym_chk :
          ((uQ0All &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)) == uQ0All) &&
          ((uQ0All + applyRevSteps256 mkRev2048Steps256 uQ0All) ==
            repLimbMaskStrict 1441 256 (1 <<< 255)) &&
          (mpH == 720) &&
          ((convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
            (fun g r m e => (g, r, m, e))).2.2.1 == 720) = true := by
        decide +kernel
      simp only [Bool.and_eq_true, beq_iff_eq] at hq0_sym_chk
      have hmpH_eq : mpH = 720 := hq0_sym_chk.1.2
      have hmq0_eq : (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1
          (fun g r m e => (g, r, m, e))).2.2.1 = 720 := hq0_sym_chk.2
      have huQ0All_lt : uQ0All < 2 ^ (1441 * 256) := by
        dsimp only [uQ0All, ctx, mkOuterRecContext]
        rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
        exact Nat.mod_lt _ (by positivity)
      have hq0_sym := symOk_odd_evalLaurentOuterC
        (u := uQ0All)
        (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
        (twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255))
        rfl rfl huQ0All_lt hq0_sym_chk.1.1.1 hq0_sym_chk.1.1.2 s
      have hgKum_ok :
          (sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g _ => g)) = true ∧
          (sumAbsTwos256CPS 720 ps.phi0Twos (fun g _ => g)) = true ∧
          (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g _ _ _ => g)) = true ∧
          (sumAbsTwos256CPS mpH pHTwos (fun g _ => g)) = true ∧
          (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1 (fun g _ _ _ => g)) = true ∧
          (swarSumAbsCPS ctx.spec721 ((1 <<< 254) + ((uQ0All >>> (721 * 256)) <<< 256)) (fun g _ => g)) = true ∧
          (let uQ0Pos := (1 <<< 254) + ((uQ0All >>> (721 * 256)) <<< 256)
           let q0PosTwos := (uQ0Pos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
           let scaledQ0 := (q0PosTwos * (2 * sc0Lo)) &&& ctx.mask721
           let g0Scaled := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
             ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r)
           let diff0 := (scaledQ0 + (ctx.mod721 - g0Scaled)) &&& ctx.mask721
           let uDiff0 := (diff0 + ctx.bias721) &&& ctx.mask721
           swarSumAbsCPS ctx.spec721 uDiff0 (fun g _ => g)) = true := by
        have hfg := hguard
        rw [← hst0_eq, finalizeOuterSeedFromKummer_eq] at hfg
        dsimp only at hfg
        simp only [Bool.and_eq_true] at hfg
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [sumAbsTwosOuterCPS_eta]; exact hfg.1.1.1.1.1.1.1.2
        · rw [sumAbsTwosOuterCPS_eta]; exact hfg.1.1.1.1.1.1.2
        · rw [convOuterSeedCPS_eta]; exact hfg.1.1.1.1.1.2
        · rw [sumAbsTwosOuterCPS_eta]; exact hfg.1.1.1.1.2
        · rw [convOuterSeedCPS_eta]; exact hfg.1.1.1.2
        · rw [swarSumAbsCPS_eta]; exact hfg.1.1.2
        · dsimp only
          have hdot_r : dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
              ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r) =
              (dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
                ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun g r => (g, r))).2 := by
            rw [dotRowOuterCPS_eta]
          rw [hdot_r, swarSumAbsCPS_eta]
          exact hfg.2
      set w1HhFinal := sumAbsTwos256CPS 720 ksEnd.hhTwos (fun _ w => w)
      set w1Phi0 := sumAbsTwos256CPS 720 ps.phi0Twos (fun _ w => w)
      set w1PH := sumAbsTwos256CPS mpH pHTwos (fun _ w => w)
      have hsum_hh : sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g w => (g, w)) = (true, w1HhFinal) := by
        have h := hgKum_ok.1
        have : sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g w => (g, w)) =
            (sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g _ => g), w1HhFinal) := by
          rw [sumAbsTwosOuterCPS_eta]
        rw [h] at this; exact this
      rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsum_hh
      obtain ⟨hgHh_tot, hw1Hh_tot⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsum_hh
      have hw1Hh : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s‖ ≤
          (w1HhFinal : ℝ) / (2 : ℝ) ^ 112 := by
        simpa [hw1Hh_tot] using sumAbsTwosOuter_norm_le (m := 720) (polyTwos := ksEnd.hhTwos)
          (by decide) (by decide) hgHh_tot s
      have hsum_phi0 : sumAbsTwos256CPS 720 ps.phi0Twos (fun g w => (g, w)) = (true, w1Phi0) := by
        have h := hgKum_ok.2.1
        have : sumAbsTwos256CPS 720 ps.phi0Twos (fun g w => (g, w)) =
            (sumAbsTwos256CPS 720 ps.phi0Twos (fun g _ => g), w1Phi0) := by
          rw [sumAbsTwosOuterCPS_eta]
        rw [h] at this; exact this
      rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsum_phi0
      obtain ⟨hgPhi0_tot, hw1Phi0_tot⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsum_phi0
      have hw1Phi0 : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s‖ ≤
          (w1Phi0 : ℝ) / (2 : ℝ) ^ 112 := by
        simpa [hw1Phi0_tot] using sumAbsTwosOuter_norm_le (m := 720) (polyTwos := ps.phi0Twos)
          (by decide) (by decide) hgPhi0_tot s
      have hw1PH_prod_lt : w1Phi0 * w1HhFinal < 2 ^ 254 := by
        have h1 := hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have h2 := h1.1.1.1.1.1.1.1.2
        have hw1Phi0_eq : (sumAbsTwos256CPS 720 ps.phi0Twos (fun g w => (g, w))).2 = w1Phi0 := by
          dsimp only [w1Phi0]; rw [sumAbsTwosOuterCPS_eta]
        have hw1Hh_eq : (sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g w => (g, w))).2 = w1HhFinal := by
          dsimp only [w1HhFinal]; rw [sumAbsTwosOuterCPS_eta]
        rw [hw1Phi0_eq, hw1Hh_eq, Nat.shiftLeft_eq, one_mul] at h2
        exact h2
      have hconvPH := convOuterSeed_eval_bound ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (ca_bd_of_swar_sum ps.phi0Twos 720 ksEnd.hhTwos 720 false (by decide) (by decide)
          hgPhi0_tot hgHh_tot (by rwa [hw1Phi0_tot, hw1Hh_tot]))
        (by
          have h := hgKum_ok.2.2.1
          rw [convOuterSeedCPS_eta] at h ⊢; exact h) s
      have hphi_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s -
            (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) : ℂ)‖ ≤ (ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112 :=
        hps_sound.2.1
      set errPH := (ps.errPhi0 * w1HhFinal + (w1Phi0 + ps.errPhi0) * ksEnd.errHh + sf - 1) / sf + epH
      have hpH_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
            ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ)‖ ≤
            (errPH : ℝ) / (2 : ℝ) ^ 112 := by
        have hconv_err : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
              evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s *
                evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s‖ ≤ (epH : ℝ) / (2 : ℝ) ^ 112 := by
          have ho : pHTwos = (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g o _ e => (g, o, e))).2.1 := by
            dsimp only [pHTwos]; conv_rhs => rw [convOuterSeedCPS_eta]
          have he : epH = (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1 (fun g o _ e => (g, o, e))).2.2 := by
            dsimp only [epH]; conv_rhs => rw [convOuterSeedCPS_eta]
          rw [ho, he]
          simpa using hconvPH
        have hprod : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s *
              evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s -
              ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ)‖ ≤
              ((ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112) * ((w1HhFinal : ℝ) / (2 : ℝ) ^ 112) +
              (((w1Phi0 : ℝ) + (ps.errPhi0 : ℝ)) / (2 : ℝ) ^ 112) * ((ksEnd.errHh : ℝ) / (2 : ℝ) ^ 112) := by
          set A := evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s
          set B := evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s
          set a : ℂ := (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) : ℂ)
          set b : ℂ := (kummerHornerTail (outerPeriodicShift s) 60 : ℂ)
          have ha_le : ‖a‖ ≤ ((w1Phi0 : ℝ) + (ps.errPhi0 : ℝ)) / (2 : ℝ) ^ 112 := by
            have h1 : ‖a‖ ≤ ‖A‖ + ‖A - a‖ := by
              have := norm_sub_le A (A - a)
              simpa using this
            have h2 := add_le_add hw1Phi0 hphi_err
            linarith
          have hsub : A * B - a * b = (A - a) * B + a * (B - b) := by ring
          rw [show ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ) = a * b by push_cast; rfl, hsub]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul hphi_err hw1Hh (norm_nonneg _) (by positivity)
          · rw [norm_mul]
            exact mul_le_mul ha_le hksEnd_sound (norm_nonneg _) (by positivity)
        have htri : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
            ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ)‖ ≤ _ := by
          calc ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
                ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                  kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ)‖
              = ‖(evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
                  evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s *
                    evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s) +
                 (evalLaurentOuterC 720 (unbiasTwosOuter 720 ps.phi0Twos) s *
                    evalLaurentOuterC 720 (unbiasTwosOuter 720 ksEnd.hhTwos) s -
                  ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                    kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ))‖ := by ring_nf
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add hconv_err hprod)
        have hceil : (((ps.errPhi0 : ℝ) / (2 : ℝ) ^ 112) * ((w1HhFinal : ℝ) / (2 : ℝ) ^ 112) +
              (((w1Phi0 : ℝ) + (ps.errPhi0 : ℝ)) / (2 : ℝ) ^ 112) * ((ksEnd.errHh : ℝ) / (2 : ℝ) ^ 112)) +
              (epH : ℝ) / (2 : ℝ) ^ 112 ≤ (errPH : ℝ) / (2 : ℝ) ^ 112 := by
          have hdiv : ((ps.errPhi0 * w1HhFinal + (w1Phi0 + ps.errPhi0) * ksEnd.errHh : ℕ) : ℝ) / (sf : ℝ) ≤
              (((ps.errPhi0 * w1HhFinal + (w1Phi0 + ps.errPhi0) * ksEnd.errHh + sf - 1) / sf : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < (sf : ℝ))]
            exact_mod_cast le_div_ceil_mul _ sf (by dsimp only [sf]; positivity)
          dsimp only [errPH]
          push_cast at hdiv ⊢
          rw [← hsf_eq]
          linarith
        linarith
      -- Now `q0Twos` from `dU65 * pHTwos`:
      have hsum_ph : sumAbsTwos256CPS 720 pHTwos (fun g w => (g, w)) = (true, w1PH) := by
        have h := hgKum_ok.2.2.2.1
        have : sumAbsTwos256CPS 720 pHTwos (fun g w => (g, w)) =
            (sumAbsTwos256CPS mpH pHTwos (fun g _ => g), w1PH) := by
          dsimp only [w1PH]; rw [← hmpH_eq, sumAbsTwosOuterCPS_eta]
        rw [h] at this; exact this
      rw [sumAbsTwosOuter_sound 720 _ (by decide) (by decide)] at hsum_ph
      obtain ⟨hgPH_tot, hw1PH_tot⟩ := Prod.mk.injEq _ _ _ _ |>.mp hsum_ph
      have hw1PH : ‖evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s‖ ≤
          (w1PH : ℝ) / (2 : ℝ) ^ 112 := by
        simpa [hw1PH_tot] using sumAbsTwosOuter_norm_le (m := 720) (polyTwos := pHTwos)
          (by decide) (by decide) hgPH_tot s
      have hdu_guard : swarGuardOk (mkSwarSumSpec 65 256 254 11) (unbiasTwosOuter 32 ctx.dU65) = true ∧
          swarSumAbs (mkSwarSumSpec 65 256 254 11) (unbiasTwosOuter 32 ctx.dU65) = ctx.w1DU := by
        decide
      have hw1Q0_prod_lt : ctx.w1DU * w1PH < 2 ^ 254 := by
        have h1 := hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        have h2 := h1.1.1.1.1.1.2
        have hw1PH_eq : (sumAbsTwos256CPS mpH pHTwos (fun g w => (g, w))).2 = w1PH := by
          dsimp only [w1PH]; rw [sumAbsTwosOuterCPS_eta]
        rw [hw1PH_eq, Nat.shiftLeft_eq, one_mul] at h2
        exact h2
      have hconvQ0 := convOuterSeed_eval_bound ctx.dU65 32 pHTwos mpH 720 false 1
        (by decide) (by rw [hmpH_eq]; decide) (by decide)
        (by rw [hmpH_eq]; decide) (by rw [hmpH_eq]; decide)
        (ca_bd_of_swar_sum ctx.dU65 32 pHTwos mpH false (by decide) (by rw [hmpH_eq]; decide)
          hdu_guard.1 (by simpa [hmpH_eq] using hgPH_tot)
          (by rw [hdu_guard.2]; simpa [hmpH_eq, hw1PH_tot] using hw1Q0_prod_lt))
        (by
          have h := hgKum_ok.2.2.2.2.1
          rw [convOuterSeedCPS_eta] at h ⊢; exact h) s
      have hdu := outerDUSpec_eval s
      set errQ0U := (ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf + eq0
      have hq0_err : ‖evalLaurentOuterC 720 uQ0All s -
            Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ)‖ ≤
            (errQ0U : ℝ) / (2 : ℝ) ^ 112 := by
        have hconv_err : ‖evalLaurentOuterC 720 uQ0All s -
              evalLaurentOuterC 32 (unbiasTwosOuter 32 ctx.dU65) s *
                evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s‖ ≤ (eq0 : ℝ) / (2 : ℝ) ^ 112 := by
          have ho : q0Twos = (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1 (fun g o _ e => (g, o, e))).2.1 := by
            dsimp only [q0Twos]; conv_rhs => rw [convOuterSeedCPS_eta]
          have he : eq0 = (convOuterSeedCPS ctx.dU65 32 pHTwos mpH 720 false 1 (fun g o _ e => (g, o, e))).2.2 := by
            dsimp only [eq0]; conv_rhs => rw [convOuterSeedCPS_eta]
          have huQ_eq : uQ0All = unbiasTwosOuter 720 q0Twos := by
            dsimp only [uQ0All, unbiasTwosOuter, ctx, mkOuterRecContext]; rfl
          rw [huQ_eq, ho, he]
          simpa [hmpH_eq] using hconvQ0
        have hdu_unb : unbiasTwosOuter 32 ctx.dU65 =
            (ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1) := rfl
        rw [hdu_unb] at hconv_err
        have hprod : ‖evalLaurentOuterC 32 ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&&
                ((1 <<< (65 * 256)) - 1)) s *
              evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
              Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ)‖ ≤
              ((ctx.uQErr : ℝ) / (2 : ℝ) ^ 112) * ((w1PH : ℝ) / (2 : ℝ) ^ 112) +
              (((ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) * ((errPH : ℝ) / (2 : ℝ) ^ 112) := by
          set A := evalLaurentOuterC 32 ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&&
            ((1 <<< (65 * 256)) - 1)) s
          set B := evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s
          set a : ℂ := Complex.I * (outerPeriodicShift s : ℂ)
          set b : ℂ := ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
            kummerHornerTail (outerPeriodicShift s) 60 : ℝ) : ℂ)
          have ha_le : ‖a‖ ≤ ((ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112 := by
            have h1 : ‖a‖ ≤ ‖A‖ + ‖A - a‖ := by simpa using norm_sub_le A (A - a)
            linarith [hdu.1, hdu.2]
          have hsub : A * B - a * b = (A - a) * B + a * (B - b) := by ring
          have hab_eq : Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ) = a * b := by
            dsimp only [a, b]; push_cast; ring
          rw [hab_eq, hsub]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul]
            exact mul_le_mul hdu.1 (by simpa [hmpH_eq] using hw1PH) (norm_nonneg _) (by positivity)
          · rw [norm_mul]
            exact mul_le_mul ha_le hpH_err (norm_nonneg _) (by positivity)
        have htri : ‖evalLaurentOuterC 720 uQ0All s -
            Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ)‖ ≤ _ := by
          calc ‖evalLaurentOuterC 720 uQ0All s -
                Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                  kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ)‖
              = ‖(evalLaurentOuterC 720 uQ0All s -
                  evalLaurentOuterC 32 ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&&
                    ((1 <<< (65 * 256)) - 1)) s *
                    evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s) +
                 (evalLaurentOuterC 32 ((ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&&
                    ((1 <<< (65 * 256)) - 1)) s *
                    evalLaurentOuterC 720 (unbiasTwosOuter 720 pHTwos) s -
                  Complex.I * ((outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                    kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ))‖ := by ring_nf
            _ ≤ _ := (norm_add_le _ _).trans (add_le_add hconv_err hprod)
        have hceil : (((ctx.uQErr : ℝ) / (2 : ℝ) ^ 112) * ((w1PH : ℝ) / (2 : ℝ) ^ 112) +
              (((ctx.w1DU : ℝ) + (ctx.uQErr : ℝ)) / (2 : ℝ) ^ 112) * ((errPH : ℝ) / (2 : ℝ) ^ 112)) +
              (eq0 : ℝ) / (2 : ℝ) ^ 112 ≤ (errQ0U : ℝ) / (2 : ℝ) ^ 112 := by
          have hdiv : ((ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH : ℕ) : ℝ) / (sf : ℝ) ≤
              (((ctx.uQErr * w1PH + (ctx.w1DU + ctx.uQErr) * errPH + sf - 1) / sf : ℕ) : ℝ) := by
            rw [div_le_iff₀ (by rw [hsf_eq]; positivity : (0 : ℝ) < (sf : ℝ))]
            exact_mod_cast le_div_ceil_mul _ sf (by dsimp only [sf]; decide)
          dsimp only [errQ0U]
          push_cast at hdiv ⊢
          rw [← hsf_eq]
          linarith
        linarith
      -- Extract imaginary part bound and relate to `uQ0Pos` / `svdTail0` / `outerApproxProfile 0 s`
      set Q0Sin : ℝ := ∑ n ∈ Finset.Icc 1 720,
        (2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) * Real.sin ((n : ℝ) * (s / 4))
      have hq0_im_err : |Q0Sin - outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
            kummerHornerTail (outerPeriodicShift s) 60)| ≤ (errQ0U : ℝ) / (2 : ℝ) ^ 112 := by
        have him : (evalLaurentOuterC 720 uQ0All s - Complex.I * ((outerPeriodicShift s *
            (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60) : ℝ) : ℂ)).im =
            Q0Sin - outerPeriodicShift s * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              kummerHornerTail (outerPeriodicShift s) 60) := by
          rw [hq0_sym]; simp [Q0Sin]
        rw [← him, Real.norm_eq_abs.symm]
        exact (Complex.abs_im_le_norm _).trans hq0_err
      -- `uQ0Pos` has limb `0` = `0` (`natLimb = 2^254`), limb `n` (`1 ≤ n ≤ 720`) = `uQ0All` limb `720 + n`
      set uQ0Pos := (1 <<< 254) + ((uQ0All >>> (721 * 256)) <<< 256)
      set sumQ0Pos := swarSumAbsCPS ctx.spec721 uQ0Pos (fun _ s => s)
      set w1Q0Pos := 2 * sumQ0Pos
      have hsumQ0Pos_eq : sumQ0Pos = ∑ n ∈ Finset.range 721, (biasedLimbOuter uQ0Pos n).natAbs ∧
          (∀ n < 721, biasedLimbOuter uQ0Pos n =
            if n = 0 then 0 else biasedLimbOuter uQ0All (720 + n)) := by
        obtain ⟨_, hsum_eq⟩ := swarSumAbs_sound 721 256 254 10 uQ0Pos (by decide) (by decide)
          (by decide) (by decide) (by decide) (by
            have h := hgKum_ok.2.2.2.2.2.1
            change (swarSumAbsCPS ctx.spec721 uQ0Pos (fun g s => (g, s))).1 = true at h
            exact h)
        refine ⟨hsum_eq.symm, fun n hn => ?_⟩
        unfold biasedLimbOuter natLimb
        cases n with
        | zero =>
            simp only [↓reduceIte, Nat.zero_mul, pow_zero, Nat.div_one, uQ0Pos]
            rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq,
              show (2 ^ 254 + (uQ0All >>> (721 * 256)) * 2 ^ 256) % 2 ^ 256 = 2 ^ 254 by
                rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by decide)]]
            simp
        | succ m =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, uQ0Pos]
            rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq,
              show 2 ^ 254 + (uQ0All >>> (721 * 256)) * 2 ^ 256 =
                2 ^ 254 + 2 ^ 256 * (uQ0All / 2 ^ (721 * 256)) by
                rw [Nat.shiftRight_eq_div_pow]; ring,
              show (2 ^ 254 + 2 ^ 256 * (uQ0All / 2 ^ (721 * 256))) / 2 ^ ((m + 1) * 256) =
                (uQ0All / 2 ^ (721 * 256)) / 2 ^ (m * 256) by
                rw [show (m + 1) * 256 = 256 + m * 256 by ring, pow_add,
                  ← Nat.div_div_eq_div_mul,
                  show (2 ^ 254 + 2 ^ 256 * (uQ0All / 2 ^ (721 * 256))) / 2 ^ 256 =
                    uQ0All / 2 ^ (721 * 256) by
                    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (by decide), zero_add]],
              Nat.div_div_eq_div_mul, ← pow_add,
              show 721 * 256 + m * 256 = (720 + (m + 1)) * 256 by ring]
      have hQ0Sin_le : |Q0Sin| ≤ (w1Q0Pos : ℝ) / (2 : ℝ) ^ 112 := by
        dsimp only [Q0Sin, w1Q0Pos]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have h1 : ∀ n ∈ Finset.Icc 1 720,
            |(2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) * Real.sin ((n : ℝ) * (s / 4))| ≤
              2 * ((biasedLimbOuter uQ0Pos n).natAbs : ℝ) / (2 : ℝ) ^ 112 := by
          intro n hn
          rw [Finset.mem_Icc] at hn
          rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 112),
            abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          have hsin : |Real.sin ((n : ℝ) * (s / 4))| ≤ 1 := Real.abs_sin_le_one _
          have hlimb := hsumQ0Pos_eq.2 n (by omega_safe)
          rw [if_neg (by omega_safe)] at hlimb
          rw [← hlimb, ← Int.cast_abs, Int.abs_eq_natAbs]
          exact mul_le_of_le_one_right (by positivity) hsin
        refine (Finset.sum_le_sum h1).trans ?_
        rw [← Finset.sum_div, ← Finset.mul_sum]
        have hsub : Finset.Icc 1 720 ⊆ Finset.range 721 := by
          intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega_safe
        have hsum_le : (∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uQ0Pos n).natAbs : ℝ)) ≤
            (sumQ0Pos : ℝ) := by
          rw [hsumQ0Pos_eq.1, Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        push_cast
        gcongr
      -- `svdTail0` bound between `(sc0Lo / 2^64) * Q0Sin` and `outerApproxProfile 0 s`
      set q0PosTwos := (uQ0Pos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
      set scaledQ0 := (q0PosTwos * (2 * sc0Lo)) &&& ctx.mask721
      set g0Scaled := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
        ctx.exp80To256 (uePackedRows36.headD 0) ctx.veRows80 (fun _ r => r)
      set diff0 := (scaledQ0 + (ctx.mod721 - g0Scaled)) &&& ctx.mask721
      set uDiff0 := (diff0 + ctx.bias721) &&& ctx.mask721
      set svdTail0 := swarSumAbsCPS ctx.spec721 uDiff0 (fun _ s => s)
      have hsv_ok : sumQ0Pos < 1 <<< 120 ∧ sc0Lo < 1 <<< 65 := by
        have hsum_sym : sumQ0Pos < 1 <<< 120 := by decide
        have hsc_lt : sc0Lo < 1 <<< 65 := by decide
        exact ⟨hsum_sym, hsc_lt⟩
      have hsvd_diff : |(sc0Lo : ℝ) / (2 : ℝ) ^ 64 * Q0Sin - outerApproxProfile 0 s| ≤
          (svdTail0 : ℝ) / (2 : ℝ) ^ 176 := by
        -- Limb-by-limb congruence mod `2^(721*256)` for `uDiff0`!
        obtain ⟨_, hsvd_sum⟩ := swarSumAbs_sound 721 256 254 10 uDiff0 (by decide) (by decide)
          (by decide) (by decide) (by decide) (by
            have h := hgKum_ok.2.2.2.2.2.2
            change (swarSumAbsCPS ctx.spec721 uDiff0 (fun g s => (g, s))).1 = true at h
            exact h)
        -- `uQ0Pos < 2^(721*256)`
        have huQ0Pos_lt : uQ0Pos < 2 ^ (721 * 256) := by
          dsimp only [uQ0Pos]
          have h1 : uQ0All >>> (721 * 256) < 2 ^ (720 * 256) := by
            rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
            exact lt_of_lt_of_le huQ0All_lt (by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega_safe))
          rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq]
          calc 2 ^ 254 + (uQ0All >>> (721 * 256)) * 2 ^ 256
              < 2 ^ 256 + (2 ^ (720 * 256) - 1) * 2 ^ 256 := by
                have := Nat.le_sub_one_of_lt h1
                nlinarith [show (2 ^ 254 : ℕ) < 2 ^ 256 by decide]
            _ = 2 ^ (721 * 256) := by
                rw [Nat.sub_mul, one_mul, ← pow_add, show 720 * 256 + 256 = 721 * 256 by ring]
                exact Nat.add_sub_of_le (Nat.pow_le_pow_right (by decide) (by decide))
        have huQ0Pos_eq : (uQ0Pos : ℤ) =
            ∑ n ∈ Finset.range 721, (natLimb 256 uQ0Pos n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
          exact_mod_cast nat_eq_sum_natLimb 256 721 uQ0Pos huQ0Pos_lt
        have hbias721_eq : ctx.bias721 = ∑ n ∈ Finset.range 721, (2 ^ 254) * (2 ^ 256) ^ n := by
          dsimp only [ctx, mkOuterRecContext]
          rw [show (1 <<< 254 : ℕ) = 2 ^ 254 by decide]
          exact repLimbMaskStrict_eq_sum 721 256 (2 ^ 254) (by decide) (by decide)
        have hbias721_lt : ctx.bias721 < 2 ^ (721 * 256) := by
          rw [hbias721_eq]
          exact sum_lt_pow_mul 256 721 _ (fun _ _ => by decide)
        have hmod721_eq : ctx.mod721 = 2 ^ (721 * 256) := by
          dsimp only [ctx, mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
        have hmask721_eq : ctx.mask721 = 2 ^ (721 * 256) - 1 := by
          dsimp only [ctx, mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
        have hq0Pos_dvd : ((2 ^ (721 * 256) : ℕ) : ℤ) ∣
            ((q0PosTwos : ℤ) - ∑ n ∈ Finset.range 721,
              biasedLimbOuter uQ0Pos n * ((2 ^ 256 : ℕ) : ℤ) ^ n) := by
          have hsub : q0PosTwos = (uQ0Pos + 2 ^ (721 * 256) - ctx.bias721) % 2 ^ (721 * 256) := by
            dsimp only [q0PosTwos]; rw [hmod721_eq, hmask721_eq, nat_and_two_pow_sub_one]
          rw [hsub, Int.natCast_emod]
          have h1 : ((uQ0Pos + 2 ^ (721 * 256) - ctx.bias721 : ℕ) : ℤ) =
              (uQ0Pos : ℤ) + ((2 ^ (721 * 256) : ℕ) : ℤ) - (ctx.bias721 : ℤ) := by
            rw [Nat.cast_sub (le_trans (le_of_lt hbias721_lt) (Nat.le_add_left _ _)), Nat.cast_add]
          rw [h1]
          have h2 : (uQ0Pos : ℤ) - (ctx.bias721 : ℤ) =
              ∑ n ∈ Finset.range 721, biasedLimbOuter uQ0Pos n * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
            rw [huQ0Pos_eq, hbias721_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n _ => ?_
            dsimp only [biasedLimbOuter]; push_cast; ring
          rw [← h2]
          refine int_dvd_sub_of_emod_eq ?_
          rw [show (uQ0Pos : ℤ) + ((2 ^ (721 * 256) : ℕ) : ℤ) - (ctx.bias721 : ℤ) =
              ((uQ0Pos : ℤ) - (ctx.bias721 : ℤ)) + ((2 ^ (721 * 256) : ℕ) : ℤ) by ring,
            Int.add_emod_right]
        -- Define target signed limbs `dLimb n` of `uDiff0`
        set gCoeff : ℕ → ℤ := fun n =>
          if n < 633 then (∑ q ∈ Finset.range 104,
            packed36Coeff (uePackedRows36.headD 0) q *
              packed36Coeff (vePackedCols36.getD n 0) q) * (2 ^ 112 : ℤ)
          else 0
        set dLimb : ℕ → ℤ := fun n => (2 * (sc0Lo : ℤ)) * biasedLimbOuter uQ0Pos n - gCoeff n
        have hg0_dvd : ((2 ^ (721 * 256) : ℕ) : ℤ) ∣
            ((g0Scaled : ℤ) - ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n) := by
          have hg0_unb : ((2 ^ (721 * 256) : ℕ) : ℤ) ∣
              (((g0Scaled + ctx.bias721) &&& ctx.mask721 : ℤ) - (g0Scaled : ℤ) - (ctx.bias721 : ℤ)) := by
            have hlt : (g0Scaled + ctx.bias721) &&& ctx.mask721 < 2 ^ (721 * 256) := by
              rw [hmask721_eq, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
            have hmod : ((g0Scaled + ctx.bias721) &&& ctx.mask721) =
                (g0Scaled + ctx.bias721) % 2 ^ (721 * 256) := by
              rw [hmask721_eq, nat_and_two_pow_sub_one]
            rw [hmod, Int.natCast_emod, sub_sub, ← Nat.cast_add]
            exact int_dvd_sub_of_emod_eq (Int.emod_emod _ _)
          have hg0_sum : (((g0Scaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) - (ctx.bias721 : ℤ) =
              ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
            have hlt : (g0Scaled + ctx.bias721) &&& ctx.mask721 < 2 ^ (721 * 256) := by
              rw [hmask721_eq, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
            have h1 : (((g0Scaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) =
                ∑ n ∈ Finset.range 721,
                  (natLimb 256 ((g0Scaled + ctx.bias721) &&& ctx.mask721) n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
              exact_mod_cast nat_eq_sum_natLimb 256 721 _ hlt
            rw [h1, hbias721_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [Finset.mem_range] at hn
            have hc := hdot_coeff n hn
            dsimp only [biasedLimbOuter, gCoeff] at hc ⊢
            push_cast at hc ⊢
            linear_combination ((2 ^ 256 : ℕ) : ℤ) ^ n * hc
          have hsub_eq : (g0Scaled : ℤ) - ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n =
              -((((g0Scaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) - (g0Scaled : ℤ) - (ctx.bias721 : ℤ)) := by
            linarith
          rw [hsub_eq]
          exact dvd_neg.mpr hg0_unb
        have hd_bound : ∀ n < 721, |dLimb n| < (2 ^ 254 : ℤ) := by
          intro n hn
          have hq_le : |biasedLimbOuter uQ0Pos n| ≤ (sumQ0Pos : ℤ) := by
            rw [hsumQ0Pos_eq.1, Nat.cast_sum]
            have h1 : (biasedLimbOuter uQ0Pos n).natAbs ≤
                ∑ j ∈ Finset.range 721, (biasedLimbOuter uQ0Pos j).natAbs :=
              Finset.single_le_sum (f := fun j => (biasedLimbOuter uQ0Pos j).natAbs)
                (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
            rw [Int.abs_eq_natAbs]; exact_mod_cast h1
          have hg_le : |gCoeff n| ≤ 104 * (2 ^ 35 * 2 ^ 35) * 2 ^ 112 := by
            dsimp only [gCoeff]
            split_ifs
            · rw [abs_mul, abs_of_nonneg (by positivity)]
              have hsum : |∑ q ∈ Finset.range 104,
                  packed36Coeff (uePackedRows36.headD 0) q *
                    packed36Coeff (vePackedCols36.getD n 0) q| ≤ 104 * (2 ^ 35 * 2 ^ 35) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                have hterm : ∀ q ∈ Finset.range 104,
                    |packed36Coeff (uePackedRows36.headD 0) q *
                      packed36Coeff (vePackedCols36.getD n 0) q| ≤ (2 ^ 35 * 2 ^ 35 : ℤ) := by
                  intro q _
                  rw [abs_mul]
                  have hb1 : |packed36Coeff (uePackedRows36.headD 0) q| ≤ (2 ^ 35 : ℤ) := by
                    rw [packedCoeff_eq_natLimb, abs_le]
                    have := natLimb_lt 36 (uePackedRows36.headD 0) q
                    omega_safe
                  have hb2 : |packed36Coeff (vePackedCols36.getD n 0) q| ≤ (2 ^ 35 : ℤ) := by
                    rw [packedCoeff_eq_natLimb, abs_le]
                    have := natLimb_lt 36 (vePackedCols36.getD n 0) q
                    omega_safe
                  exact mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
                exact (Finset.sum_le_sum hterm).trans (by simp)
              gcongr
            · simp; positivity
          have h1 : |2 * (sc0Lo : ℤ) * biasedLimbOuter uQ0Pos n| ≤ 2 * (2 ^ 65 : ℤ) * (2 ^ 120 : ℤ) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
            have hs1 : (sumQ0Pos : ℤ) < 2 ^ 120 := by
              have := hsv_ok.1; rw [Nat.shiftLeft_eq, one_mul] at this; exact_mod_cast this
            have hs2 : (sc0Lo : ℤ) < 2 ^ 65 := by
              have := hsv_ok.2; rw [Nat.shiftLeft_eq, one_mul] at this; exact_mod_cast this
            nlinarith
          have h2 := abs_sub (2 * (sc0Lo : ℤ) * biasedLimbOuter uQ0Pos n) (gCoeff n)
          dsimp only [dLimb]
          linarith [show (2 * (2 ^ 65 : ℤ) * 2 ^ 120 + 104 * (2 ^ 35 * 2 ^ 35) * 2 ^ 112 : ℤ) < 2 ^ 254 by norm_num]
        -- Hence `uDiff0` has exact limbs `dLimb n + 2^254`
        have huDiff0_limbs : ∀ n < 721, biasedLimbOuter uDiff0 n = dLimb n := by
          set cVal : ℕ → ℕ := fun n => (dLimb n + (2 ^ 254 : ℤ)).toNat
          have hc_lt : ∀ n < 721, cVal n < 2 ^ 256 := by
            intro n hn; have := abs_lt.mp (hd_bound n hn); dsimp only [cVal]; omega_safe
          have htarget_lt : ∑ n ∈ Finset.range 721, cVal n * (2 ^ 256) ^ n < 2 ^ (721 * 256) :=
            sum_lt_pow_mul 256 721 cVal hc_lt
          have hsum_eq : (∑ n ∈ Finset.range 721, (cVal n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n) =
              (∑ n ∈ Finset.range 721, dLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (ctx.bias721 : ℤ) := by
            rw [hbias721_eq, Nat.cast_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun n hn => ?_
            rw [Finset.mem_range] at hn
            have := abs_lt.mp (hd_bound n hn)
            dsimp only [cVal]
            rw [Int.toNat_of_nonneg (by omega_safe)]
            push_cast; ring
          have huDiff0_mod : ((uDiff0 : ℤ)) ≡
              ∑ n ∈ Finset.range 721, (cVal n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n
              [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
            have hu_eq : (uDiff0 : ℤ) ≡
                ((scaledQ0 : ℤ) + (ctx.mod721 : ℤ) - (g0Scaled : ℤ) + (ctx.bias721 : ℤ))
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              have h1 : uDiff0 = ((scaledQ0 + (ctx.mod721 - g0Scaled)) % 2 ^ (721 * 256) + ctx.bias721) % 2 ^ (721 * 256) := by
                dsimp only [uDiff0, diff0]; rw [hmask721_eq, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
              have hg_lt : g0Scaled ≤ ctx.mod721 := by
                rw [hmod721_eq]
                exact le_of_lt (dotRowToScaledOuterCPS_lt (uePackedRows36.headD 0) ctx.veRows80)
              rw [h1, Int.natCast_emod, Nat.cast_add, Int.natCast_emod, Nat.cast_add, Nat.cast_sub hg_lt]
              exact Int.ModEq.trans (Int.mod_modEq _ _)
                ((Int.ModEq.add_right _ (Int.mod_modEq _ _)).trans (by rfl))
            have hsc_mod : (scaledQ0 : ℤ) ≡
                (2 * (sc0Lo : ℤ)) * ∑ n ∈ Finset.range 721,
                  biasedLimbOuter uQ0Pos n * ((2 ^ 256 : ℕ) : ℤ) ^ n
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              have h1 : scaledQ0 = (q0PosTwos * (2 * sc0Lo)) % 2 ^ (721 * 256) := by
                dsimp only [scaledQ0]; rw [hmask721_eq, nat_and_two_pow_sub_one]
              rw [h1, Int.natCast_emod]
              refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
              push_cast
              rw [mul_comm _ (2 * (sc0Lo : ℤ))]
              exact Int.ModEq.mul_left _ (Int.modEq_iff_dvd.mpr hq0Pos_dvd).symm
            have hg_mod : (g0Scaled : ℤ) ≡
                ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] :=
              (Int.modEq_iff_dvd.mpr hg0_dvd).symm
            have hcomb := hsc_mod.sub hg_mod
            have hadd := hcomb.add_right (ctx.bias721 : ℤ)
            have hmod_zero : ((ctx.mod721 : ℤ)) ≡ 0 [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              rw [hmod721_eq]; exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
            have h0 : (scaledQ0 : ℤ) + (ctx.mod721 : ℤ) - (g0Scaled : ℤ) + (ctx.bias721 : ℤ) ≡
                ((2 * (sc0Lo : ℤ)) * ∑ n ∈ Finset.range 721,
                  biasedLimbOuter uQ0Pos n * ((2 ^ 256 : ℕ) : ℤ) ^ n) -
                (∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (ctx.bias721 : ℤ)
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              have := hadd
              simpa [sub_eq_add_neg, add_assoc] using ((hsc_mod.add hmod_zero).sub hg_mod).add_right (ctx.bias721 : ℤ)
            refine hu_eq.trans (h0.trans ?_)
            rw [hsum_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
            refine Int.ModEq.of_eq ?_
            congr 1; refine Finset.sum_congr rfl fun n _ => ?_; dsimp only [dLimb]; ring
          have huDiff0_lt : uDiff0 < 2 ^ (721 * 256) := by
            dsimp only [uDiff0]; rw [hmask721_eq, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
          have huDiff0_eq : uDiff0 = ∑ n ∈ Finset.range 721, cVal n * (2 ^ 256) ^ n :=
            nat_eq_of_zmodEq_lt huDiff0_mod huDiff0_lt htarget_lt
          intro n hn
          rw [biasedLimbOuter, huDiff0_eq, natLimb_sum_of_lt 256 721 cVal hc_lt n hn]
          have := abs_lt.mp (hd_bound n hn)
          dsimp only [cVal]; rw [Int.toNat_of_nonneg (by omega_safe)]; ring
        -- Now compute `(sc0Lo / 2^64) * Q0Sin - outerApproxProfile 0 s`
        have houter0 : outerApproxProfile 0 s =
            ∑ n ∈ Finset.Icc 1 632, outerEvenMatrix 0 n * Real.sin ((n : ℝ) * (s / 4)) := by
          unfold outerApproxProfile evalSin8Pi
          simp
        have hgCoeff_eq : ∀ n < 633, (gCoeff n : ℝ) / (2 : ℝ) ^ 176 = outerEvenMatrix 0 n := by
          intro n hn
          dsimp only [gCoeff, outerEvenMatrix, outerUeCoeff, outerVeCoeff]
          rw [if_pos hn]
          have hhead : uePackedRows36.getD 0 0 = uePackedRows36.headD 0 := by cases uePackedRows36 <;> rfl
          rw [hhead]
          push_cast
          rw [Finset.sum_mul, Finset.sum_div]
          refine Finset.sum_congr rfl fun q _ => ?_
          have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 112 := by norm_num
          rw [h176]; ring
        have hdiff_sum : (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * Q0Sin - outerApproxProfile 0 s =
            ∑ n ∈ Finset.Icc 1 720, ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
          rw [houter0]
          have hsplit : Finset.Icc 1 720 = Finset.Icc 1 632 ∪ Finset.Icc 633 720 := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega_safe
          have hdisj : Disjoint (Finset.Icc 1 632) (Finset.Icc 633 720) := by
            rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega_safe
          rw [hsplit, Finset.sum_union hdisj]
          dsimp only [Q0Sin]
          rw [Finset.mul_sum, hsplit, Finset.sum_union hdisj]
          have h1 : ∀ n ∈ Finset.Icc 1 632,
              (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * ((2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4))) - outerEvenMatrix 0 n * Real.sin ((n : ℝ) * (s / 4)) =
              ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
            intro n hn; rw [Finset.mem_Icc] at hn
            have hlimb := hsumQ0Pos_eq.2 n (by omega_safe)
            rw [if_neg (by omega_safe)] at hlimb
            rw [← hlimb, ← hgCoeff_eq n (by omega_safe)]
            dsimp only [dLimb]; push_cast
            have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
            rw [h176]; ring
          have h2 : ∀ n ∈ Finset.Icc 633 720,
              (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * ((2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4))) =
              ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
            intro n hn; rw [Finset.mem_Icc] at hn
            have hlimb := hsumQ0Pos_eq.2 n (by omega_safe)
            rw [if_neg (by omega_safe)] at hlimb
            rw [← hlimb]
            dsimp only [dLimb, gCoeff]; rw [if_neg (by omega_safe)]; push_cast
            have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
            rw [h176]; ring
          have heq1 : (∑ n ∈ Finset.Icc 1 632,
              (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * ((2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4)))) -
              ∑ n ∈ Finset.Icc 1 632, outerEvenMatrix 0 n * Real.sin ((n : ℝ) * (s / 4)) =
              ∑ n ∈ Finset.Icc 1 632, ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl h1
          have heq2 : ∑ n ∈ Finset.Icc 633 720,
              (sc0Lo : ℝ) / (2 : ℝ) ^ 64 * ((2 * (biasedLimbOuter uQ0All (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4))) =
              ∑ n ∈ Finset.Icc 633 720, ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) :=
            Finset.sum_congr rfl h2
          linarith
        rw [hdiff_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        have hterm : ∀ n ∈ Finset.Icc 1 720,
            |((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4))| ≤
              ((biasedLimbOuter uDiff0 n).natAbs : ℝ) / (2 : ℝ) ^ 176 := by
          intro n hn; rw [Finset.mem_Icc] at hn
          rw [abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 176)]
          rw [huDiff0_limbs n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs]
          exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
        refine (Finset.sum_le_sum hterm).trans ?_
        rw [← Finset.sum_div]
        have hsub : Finset.Icc 1 720 ⊆ Finset.range 721 := by
          intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega_safe
        have hsum_le : (∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uDiff0 n).natAbs : ℝ)) ≤
            (svdTail0 : ℝ) := by
          rw [← hsvd_sum, Nat.cast_sum]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        gcongr
      -- Assemble `|kummerErfApprox 60 u - outerApproxProfile 0 s|`
      have hsc_diff : |√(2 / π) - (sc0Lo : ℝ) / (2 : ℝ) ^ 64| ≤ ((sc0Hi - sc0Lo : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
        have hle : sc0Lo ≤ sc0Hi := by decide
        rw [Nat.cast_sub hle, abs_of_nonneg (by linarith)]
        linarith
      have hmain_tri : |kummerErfApprox 60 (outerPeriodicShift s) - outerApproxProfile 0 s| ≤
          √(2 / π) * ((errQ0U : ℝ) / (2 : ℝ) ^ 112) +
            (((sc0Hi - sc0Lo : ℕ) : ℝ) / (2 : ℝ) ^ 64) * ((w1Q0Pos : ℝ) / (2 : ℝ) ^ 112) +
            (svdTail0 : ℝ) / (2 : ℝ) ^ 176 := by
        rw [hkummer_eq]
        set u := outerPeriodicShift s
        set target := u * (Real.exp (-u ^ 2 / 2) * kummerHornerTail u 60)
        have hdecomp : √(2 / π) * target - outerApproxProfile 0 s =
            √(2 / π) * (target - Q0Sin) +
            (√(2 / π) - (sc0Lo : ℝ) / (2 : ℝ) ^ 64) * Q0Sin +
            ((sc0Lo : ℝ) / (2 : ℝ) ^ 64 * Q0Sin - outerApproxProfile 0 s) := by ring
        rw [hdecomp]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hsvd_diff)
        · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]
          exact mul_le_mul_of_nonneg_left hq0_im_err (Real.sqrt_nonneg _)
        · rw [abs_mul]
          exact mul_le_mul hsc_diff hQ0Sin_le (abs_nonneg _) (by positivity)
      have hstep1 : √(2 / π) * ((errQ0U : ℝ) / (2 : ℝ) ^ 112) ≤
          ((sc0Hi : ℝ) / (2 : ℝ) ^ 64) * ((errQ0U : ℝ) / (2 : ℝ) ^ 112) :=
        mul_le_mul_of_nonneg_right hsc_hi (by positivity)
      have herr0_eq : outerCheckpointState0.sumSq64.sqrt =
          ((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000 := by
        have h1 : outerCheckpointState0.sumSq64 =
            (((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000) *
            (((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000) := by
          rw [← hst0_eq, finalizeOuterSeedFromKummer_eq]
          dsimp only [errQ0U, w1PH, errPH, w1HhFinal, w1Phi0, epH, eq0, w1Q0Pos, sumQ0Pos,
            uQ0Pos, uQ0All, q0Twos, pHTwos, mpH, svdTail0, uDiff0, diff0, scaledQ0, q0PosTwos,
            g0Scaled, sc0Lo, sc0Hi, sf, ctx, ps, ksEnd]
          have h1' : (sumAbsTwos256CPS 720 ksEnd.hhTwos (fun g w => (g, w))).2 =
              sumAbsTwos256CPS 720 ksEnd.hhTwos (fun _ w => w) := by rw [sumAbsTwosOuterCPS_eta]
          have h2' : (sumAbsTwos256CPS 720 ps.phi0Twos (fun g w => (g, w))).2 =
              sumAbsTwos256CPS 720 ps.phi0Twos (fun _ w => w) := by rw [sumAbsTwosOuterCPS_eta]
          have h3' : (sumAbsTwos256CPS (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
              (fun g r m e => (g, r, m, e))).2.2.1
              (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
              (fun g r m e => (g, r, m, e))).2.1 (fun g w => (g, w))).2 =
              sumAbsTwos256CPS (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
              (fun g r m e => (g, r, m, e))).2.2.1
              (convOuterSeedCPS ps.phi0Twos 720 ksEnd.hhTwos 720 720 false 1
              (fun g r m e => (g, r, m, e))).2.1 (fun _ w => w) := by rw [sumAbsTwosOuterCPS_eta]
          have h4' : ∀ sp u, (swarSumAbsCPS sp u (fun g s => (g, s))).2 =
              swarSumAbsCPS sp u (fun _ s => s) := fun sp u => by rw [swarSumAbsCPS_eta]
          have h5' : (dotRow80ToScaled721CPS mkOuterRecContext.mod721 mkOuterRecContext.mask721
              mkOuterRecContext.rep633_80_1 mkOuterRecContext.rep633_256_190
              mkOuterRecContext.exp80To256 (uePackedRows36.headD 0) mkOuterRecContext.veRows80
              (fun g r => (g, r))).2 =
              dotRow80ToScaled721CPS mkOuterRecContext.mod721 mkOuterRecContext.mask721
              mkOuterRecContext.rep633_80_1 mkOuterRecContext.rep633_256_190
              mkOuterRecContext.exp80To256 (uePackedRows36.headD 0) mkOuterRecContext.veRows80
              (fun _ r => r) := by rw [dotRowOuterCPS_eta]
          rw [h1', h2', h3', h4', h5', h4']
        rw [h1, Nat.sqrt_eq]
      rw [herr0_eq]
      have hdiv_le : ((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 : ℕ) : ℝ) / (2 : ℝ) ^ 176 ≤
          ((((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) >>> 112) + 20000 : ℕ) : ℝ) /
            (2 : ℝ) ^ 64 := by
        rw [Nat.shiftRight_eq_div_pow]
        have h1 : errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 ≤
            ((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) / 2 ^ 112) * 2 ^ 112 := by
          have := le_div_ceil_mul (errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0) (2 ^ 112) (by positivity)
          simpa [sf, Nat.shiftLeft_eq, one_mul, mul_comm] using this
        have h2 : ((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 : ℕ) : ℝ) ≤
            ((((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 + sf - 1) / 2 ^ 112 + 20000 : ℕ) : ℝ)) *
              (2 : ℝ) ^ 112 := by
          exact_mod_cast h1.trans (by nlinarith)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
        rw [h176]
        linarith
      calc |kummerErfApprox 60 (outerPeriodicShift s) - outerApproxProfile 0 s|
          ≤ ((sc0Hi : ℝ) / (2 : ℝ) ^ 64) * ((errQ0U : ℝ) / (2 : ℝ) ^ 112) +
              (((sc0Hi - sc0Lo : ℕ) : ℝ) / (2 : ℝ) ^ 64) * ((w1Q0Pos : ℝ) / (2 : ℝ) ^ 112) +
              (svdTail0 : ℝ) / (2 : ℝ) ^ 176 := by linarith
        _ = ((errQ0U * sc0Hi + w1Q0Pos * (sc0Hi - sc0Lo) + svdTail0 : ℕ) : ℝ) / (2 : ℝ) ^ 176 := by
            push_cast; have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num; rw [h176]; ring
        _ ≤ _ := hdiv_le
    have hrem_bd : |condHermiteProfile 0 (outerPeriodicShift s) -
          kummerErfApprox 60 (outerPeriodicShift s)| ≤
        (543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ) := by
      refine (abs_condHermiteProfile_zero_sub_kummerErfApprox_le 60 (outerPeriodicShift s)).trans ?_
      gcongr
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_outerPeriodicShift_le s) 122
    have htri := (abs_sub_le _ (kummerErfApprox 60 (outerPeriodicShift s)) _).trans
      (add_le_add hrem_bd h0_bound)
    linarith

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
        simp only [verifyOuterScaleBrackets, Bool.and_eq_true, decide_eq_true_eq] at hver_xs
        cases i with
        | zero =>
            simp only [List.drop_zero, List.headD_cons, Nat.add_zero]
            have hpi_lo : (314159265358979323846 : ℝ) / 100000000000000000000 ≤ π := by
              linarith [Real.pi_gt_d20]
            have hpi_hi : π ≤ (314159265358979323847 : ℝ) / 100000000000000000000 := by
              linarith [Real.pi_lt_d20]
            split_ifs with h0
            · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hver_xs
              refine ⟨hver_xs.1.1, ?_, ?_⟩
              · rw [div_le_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (lo : ℝ)),
                    ← Real.sqrt_mul (by positivity)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
                have h1 : ((lo * lo : ℕ) : ℝ) * π ≤
                    ((lo * lo : ℕ) : ℝ) * ((314159265358979323847 : ℝ) / 100000000000000000000) := by gcongr
                have h2 : ((lo * lo * 314159265358979323847 : ℕ) : ℝ) ≤
                    ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) := by exact_mod_cast hver_xs.1.2
                push_cast at h2; rw [Nat.shiftLeft_eq, one_mul] at h2; linarith
              · rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (hi : ℝ)),
                    ← Real.sqrt_mul (by positivity)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos]
                have h1 : ((hi * hi : ℕ) : ℝ) * ((314159265358979323846 : ℝ) / 100000000000000000000) ≤
                    ((hi * hi : ℕ) : ℝ) * π := by gcongr
                have h2 : ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) ≤
                    ((hi * hi * 314159265358979323846 : ℕ) : ℝ) := by exact_mod_cast hver_xs.2
                push_cast at h2; rw [Nat.shiftLeft_eq, one_mul] at h2; linarith
            · simp only [h0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hver_xs
              have hidx_pos : (0 : ℝ) < (idx : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
              refine ⟨hver_xs.1.1, ?_, ?_⟩
              · rw [div_le_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (lo : ℝ)),
                    ← Real.sqrt_mul (by positivity)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos Real.pi_pos hidx_pos)]
                have h1 : ((lo * lo * idx : ℕ) : ℝ) * π ≤
                    ((lo * lo * idx : ℕ) : ℝ) * ((314159265358979323847 : ℝ) / 100000000000000000000) := by gcongr
                have h2 : ((lo * lo * idx * 314159265358979323847 : ℕ) : ℝ) ≤
                    ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) := by exact_mod_cast hver_xs.1.2
                push_cast at h2; rw [Nat.shiftLeft_eq, one_mul] at h2; linarith
              · rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (hi : ℝ)),
                    ← Real.sqrt_mul (by positivity)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos Real.pi_pos hidx_pos)]
                have h1 : ((hi * hi * idx : ℕ) : ℝ) * ((314159265358979323846 : ℝ) / 100000000000000000000) ≤
                    ((hi * hi * idx : ℕ) : ℝ) * π := by gcongr
                have h2 : ((2 * 100000000000000000000 * (1 <<< 128) : ℕ) : ℝ) ≤
                    ((hi * hi * idx * 314159265358979323846 : ℕ) : ℝ) := by exact_mod_cast hver_xs.2
                push_cast at h2; rw [Nat.shiftLeft_eq, one_mul] at h2; linarith
        | succ i' =>
            simp only [List.length_cons] at hi_lt
            have h := ih (idx + 1) hver_xs.2 i' (by omega_safe)
            simpa [List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1 i'] using h
  simpa using hmem 0 outerScaleBrackets64 hver j (by omega_safe)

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
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3
            have hkp1_pos : (0 : ℝ) < ((idx + 1 : ℕ) : ℝ) := by positivity
            refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [div_le_div_iff₀ (by positivity) (Real.sqrt_pos.mpr hkp1_pos), one_mul,
                  ← Real.sqrt_sq (by positivity : 0 ≤ (invKp1 : ℝ)), ← Real.sqrt_mul (by positivity)]
              refine Real.sqrt_le_sqrt ?_
              have hnat : ((invKp1 * invKp1 * (idx + 1) : ℕ) : ℝ) ≤ ((1 <<< 224 : ℕ) : ℝ) := by exact_mod_cast h1.1
              push_cast at hnat; rw [Nat.shiftLeft_eq, one_mul] at hnat
              nlinarith [show (2 : ℝ) ^ 224 = ((2 : ℝ) ^ 112) ^ 2 by norm_num]
            · rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hkp1_pos) (by positivity), one_mul,
                  ← Real.sqrt_sq (by positivity : 0 ≤ ((invKp1 + 1 : ℕ) : ℝ)), ← Real.sqrt_mul (by positivity)]
              refine Real.sqrt_le_sqrt ?_
              have hnat : ((1 <<< 224 : ℕ) : ℝ) ≤ (((invKp1 + 1) * (invKp1 + 1) * (idx + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_of_lt h1.2
              push_cast at hnat; rw [Nat.shiftLeft_eq, one_mul] at hnat
              nlinarith [show (2 : ℝ) ^ 224 = ((2 : ℝ) ^ 112) ^ 2 by norm_num]
            · rw [div_le_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (cPrev : ℝ)),
                  ← Real.sqrt_mul (by positivity)]
              refine Real.sqrt_le_sqrt ?_
              rw [div_mul_eq_mul_div, le_div_iff₀ hkp1_pos]
              have hnat : ((cPrev * cPrev * (idx + 1) : ℕ) : ℝ) ≤ ((1 <<< 224 * idx : ℕ) : ℝ) := by exact_mod_cast h2.1
              push_cast at hnat; rw [Nat.shiftLeft_eq, one_mul] at hnat
              nlinarith [show (2 : ℝ) ^ 224 = ((2 : ℝ) ^ 112) ^ 2 by norm_num]
            · rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ ((cPrev + 1 : ℕ) : ℝ)),
                  ← Real.sqrt_mul (by positivity)]
              refine Real.sqrt_le_sqrt ?_
              rw [div_mul_eq_mul_div, div_le_iff₀ hkp1_pos]
              have hnat : ((1 <<< 224 * idx : ℕ) : ℝ) ≤ (((cPrev + 1) * (cPrev + 1) * (idx + 1) : ℕ) : ℝ) := by
                exact_mod_cast Nat.le_of_lt h2.2
              push_cast at hnat; rw [Nat.shiftLeft_eq, one_mul] at hnat
              nlinarith [show (2 : ℝ) ^ 224 = ((2 : ℝ) ^ 112) ^ 2 by norm_num]
            · rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (sqrtKp1Hi : ℝ)),
                  ← Real.sqrt_mul (by positivity)]
              refine Real.sqrt_le_sqrt ?_
              have hnat : (((idx + 1) * (1 <<< 40) : ℕ) : ℝ) ≤ ((sqrtKp1Hi * sqrtKp1Hi : ℕ) : ℝ) := by exact_mod_cast h3
              push_cast at hnat; rw [Nat.shiftLeft_eq, one_mul] at hnat
              nlinarith [show (2 : ℝ) ^ 40 = ((2 : ℝ) ^ 20) ^ 2 by norm_num]
            · split_ifs with h36
              · simp only [h36, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h4
                constructor
                · rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (aux1 : ℝ)),
                      ← Real.sqrt_mul (by positivity)]
                  refine Real.sqrt_le_sqrt ?_
                  have hnat : ((idx * (1 <<< 40) : ℕ) : ℝ) ≤ ((aux1 * aux1 : ℕ) : ℝ) := by exact_mod_cast h4.1
                  push_cast at hnat; rw [Nat.shiftLeft_eq, one_mul] at hnat
                  nlinarith [show (2 : ℝ) ^ 40 = ((2 : ℝ) ^ 20) ^ 2 by norm_num]
                · rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hkp1_pos) (by positivity), one_mul,
                      ← Real.sqrt_sq (by positivity : 0 ≤ (aux2 : ℝ)), ← Real.sqrt_mul (by positivity)]
                  refine Real.sqrt_le_sqrt ?_
                  have hnat : ((1 <<< 40 : ℕ) : ℝ) ≤ ((aux2 * aux2 * (idx + 1) : ℕ) : ℝ) := by exact_mod_cast h4.2
                  push_cast at hnat; rw [Nat.shiftLeft_eq, one_mul] at hnat
                  nlinarith [show (2 : ℝ) ^ 40 = ((2 : ℝ) ^ 20) ^ 2 by norm_num]
              · simp only [h36, ↓reduceIte, decide_eq_true_eq] at h4
                rw [le_div_iff₀ (by positivity), ← Real.sqrt_sq (by positivity : 0 ≤ (aux1 : ℝ)),
                    ← Real.sqrt_mul (by positivity)]
                refine Real.sqrt_le_sqrt ?_
                rw [div_mul_eq_mul_div, div_le_iff₀ hkp1_pos]
                have hnat : ((2 <<< 40 : ℕ) : ℝ) ≤ ((aux1 * aux1 * (idx + 1) : ℕ) : ℝ) := by exact_mod_cast h4
                push_cast at hnat; rw [Nat.shiftLeft_eq] at hnat
                nlinarith [show (2 : ℝ) ^ 40 = ((2 : ℝ) ^ 20) ^ 2 by norm_num]
        | succ i' =>
            simp only [List.length_cons] at hi_lt
            have h := ih (idx + 1) hver_xs.2 i' (by omega_safe)
            simpa [List.drop_succ_cons, Nat.add_assoc, Nat.add_comm 1 i'] using h
  simpa using hmem 0 outerRecStepWitnesses hver k (by omega_safe)

private lemma list_drop_headD_eq_getD {α : Type} (xs : List α) (idx : ℕ) (d : α) :
    (xs.drop idx).headD d = xs.getD idx d := by
  induction xs generalizing idx with
  | nil => simp
  | cons x xs ih =>
      cases idx with
      | zero => rfl
      | succ idx => simpa [List.drop_succ_cons, List.getD_cons_succ] using ih idx


private lemma swarRoundOuter_sound (u : ℕ) (hu_lt : u < 2 ^ (1441 * 256))
    (hlimb_bd : ∀ i < 1441, |biasedLimbOuter u i| < (2 ^ 254 : ℤ)) :
    let ctx := mkOuterRecContext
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
  intro ctx sh outTwos uOut
  have hu_limbs_lt : ∀ i < 1441, natLimb 256 u i < 2 ^ 255 := by
    intro i hi
    have h := hlimb_bd i hi
    dsimp only [biasedLimbOuter] at h
    rw [abs_lt] at h
    omega_safe
  have hd_lt : ∀ i < 1441, natLimb 256 u i + 2 ^ 111 < 2 ^ 256 := by
    intro i hi; have := hu_limbs_lt i hi; omega_safe
  have hrHalf_eq : ctx.rHalfL = ∑ i ∈ Finset.range 1441, 2 ^ 111 * (2 ^ 256) ^ i := by
    dsimp only [ctx, mkOuterRecContext]
    rw [repLimbMaskStrict_eq, show (1 <<< 111 : ℕ) = 2 ^ 111 by decide]
    exact repLimbMask_eq_sum 1441 256 (2 ^ 111) (by decide) (by decide)
  have hu_add : u + ctx.rHalfL =
      ∑ i ∈ Finset.range 1441, (natLimb 256 u i + 2 ^ 111) * (2 ^ 256) ^ i := by
    rw [nat_eq_sum_natLimb 256 1441 u hu_lt, hrHalf_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hkShift_eq : ctx.kShiftL = repLimbMask 1441 256 (2 ^ (256 - 112) - 1) := by
    dsimp only [ctx, mkOuterRecContext]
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
    intro i hi; have := hq_lt i hi; dsimp only [cOut]; omega_safe
  have htarget_lt : ∑ i ∈ Finset.range 1441, cOut i * (2 ^ 256) ^ i < 2 ^ (1441 * 256) :=
    sum_lt_pow_mul 256 1441 cOut hcOut_lt
  have hbAfter_eq : ctx.bAfterL = ∑ i ∈ Finset.range 1441, 2 ^ 142 * (2 ^ 256) ^ i := by
    dsimp only [ctx, mkOuterRecContext]
    rw [repLimbMaskStrict_eq, show (1 <<< 142 : ℕ) = 2 ^ 142 by decide]
    exact repLimbMask_eq_sum 1441 256 (2 ^ 142) (by decide) (by decide)
  have hbiasL_eq : ctx.biasL = ∑ i ∈ Finset.range 1441, 2 ^ 254 * (2 ^ 256) ^ i := by
    dsimp only [ctx, mkOuterRecContext]
    rw [repLimbMaskStrict_eq, show (1 <<< 254 : ℕ) = 2 ^ 254 by decide]
    exact repLimbMask_eq_sum 1441 256 (2 ^ 254) (by decide) (by decide)
  have hbAfter_lt : ctx.bAfterL < 2 ^ (1441 * 256) := by
    rw [hbAfter_eq]; exact sum_lt_pow_mul 256 1441 _ (fun _ _ => by decide)
  have huOut_eq : uOut = ∑ i ∈ Finset.range 1441, cOut i * (2 ^ 256) ^ i := by
    have hmodL : ctx.modL = 2 ^ (1441 * 256) := by
      dsimp only [ctx, mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
    have hmaskL : ctx.maskL = 2 ^ (1441 * 256) - 1 := by
      dsimp only [ctx, mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
    have huOut_def : uOut = (outTwos + ctx.biasL) % 2 ^ (1441 * 256) := by
      dsimp only [uOut, unbiasTwosOuter, ctx, mkOuterRecContext]
      rw [show 2 * 720 + 1 = 1441 from rfl, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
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
      rw [hbias_split, ← hsum_cOut]; omega_safe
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
    rw [hbiased_out, hbiased_in, abs_le]
    have h254 : (2 : ℝ) ^ 254 = (2 : ℝ) ^ 142 * (2 : ℝ) ^ 112 := by norm_num
    have h112 : (2 : ℝ) ^ 112 = 2 * (2 : ℝ) ^ 111 := by norm_num
    constructor <;> rw [le_sub_iff_add_le, sub_le_iff_le_add] <;> field_simp <;> linarith
  refine ⟨huOut_lt, hlimb_err, ?_, ?_⟩
  · intro s
    unfold evalLaurentOuterC
    rw [show 2 * 720 + 1 = 1441 from rfl, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range 1441,
        ‖((biasedLimbOuter uOut i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - (720 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) -
          ((biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - (720 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) /
            ((2 : ℂ) ^ 112)‖ ≤ (1 / 2 : ℝ) / (2 : ℝ) ^ 112 := by
      intro i hi; rw [Finset.mem_range] at hi
      have hfactor :
          ((biasedLimbOuter uOut i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - (720 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) -
          ((biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
            Complex.exp (((((i : ℤ) - (720 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) /
            ((2 : ℂ) ^ 112) =
          ((((biasedLimbOuter uOut i : ℝ) - (biasedLimbOuter u i : ℝ) / (2 : ℝ) ^ 112) /
            (2 : ℝ) ^ 112 : ℝ) : ℂ) *
            Complex.exp (((((i : ℤ) - (720 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
        push_cast; ring
      rw [hfactor, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 112)]
      exact div_le_div_of_nonneg_right (hlimb_err i hi) (by positivity)
    refine (Finset.sum_le_sum hterm).trans ?_
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [mul_div_assoc]; gcongr; norm_num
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
        rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 112),
          ← Int.cast_abs, Int.abs_eq_natAbs, ← Int.cast_abs, Int.abs_eq_natAbs] at h1
        exact_mod_cast h1
      refine (Finset.sum_le_sum hpt).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_div]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hW_r : (∑ i ∈ Finset.range 1441, ((biasedLimbOuter u i).natAbs : ℝ)) ≤ (W : ℝ) := by
        rw [← Nat.cast_sum]; exact_mod_cast hW
      have hceil : (W : ℝ) / (2 : ℝ) ^ 112 ≤ (((W + (1 <<< 112) - 1) >>> 112 : ℕ) : ℝ) := by
        rw [Nat.shiftRight_eq_div_pow, div_le_iff₀ (by positivity)]
        have h1 := le_div_ceil_mul (W) (2 ^ 112) (by positivity)
        have h2 : W ≤ ((W + (1 <<< 112) - 1) / 2 ^ 112) * 2 ^ 112 := by
          simpa [Nat.shiftLeft_eq, one_mul, mul_comm] using h1
        exact_mod_cast h2
      push_cast
      have hW_div : (∑ i ∈ Finset.range 1441, ((biasedLimbOuter u i).natAbs : ℝ)) / (2 : ℝ) ^ 112 ≤
          (W : ℝ) / (2 : ℝ) ^ 112 := div_le_div_of_nonneg_right hW_r (by positivity)
      linarith
    exact_mod_cast hsum_r

private lemma outerRecStep_invariant (k : ℕ) (hk : k < 2942)
    (st : OuterRecState) (hinv : outerRecInvariant k st)
    (hsym_ok :
      let ctx := mkOuterRecContext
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
      let ctx := mkOuterRecContext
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
      let ctx := mkOuterRecContext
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
  set ctx := mkOuterRecContext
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
  have hg_tails : gTL = true ∧ gTH = true := by
    have hg := hst'_guard
    rw [hst'_def] at hg
    simp only [Bool.and_eq_true] at hg
    exact hg.2
  have hw1C_lt : w1C < 2 ^ 121 := by
    have hraw := hsym_ok.2.2.1
    rw [Nat.shiftLeft_eq, one_mul] at hraw
    dsimp only [w1C]; omega_safe
  have huAll_lt : uAll < 2 ^ (1441 * 256) := by
    dsimp only [uAll, ctx, mkOuterRecContext]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
  have hpos_limb : ∀ j < 721, biasedLimbOuter uPos j = biasedLimbOuter uAll (720 + j) := by
    intro j _
    dsimp only [biasedLimbOuter, uPos, natLimb]
    rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, show 720 * 256 + j * 256 = (720 + j) * 256 by ring]
  obtain ⟨_, hsum_pos⟩ := swarSumAbs_sound 721 256 254 10 uPos (by decide) (by decide)
    (by decide) (by decide) (by decide) (by
      have h := hsym_ok.2.1
      change (swarSumAbsCPS ctx.spec721 uPos (fun g s => (g, s))).1 = true at h
      exact h)
  have hc0_natAbs : (biasedLimbOuter uAll 720).natAbs = c0Abs := by
    have h720 : natLimb 256 uAll 720 = c0U := by
      dsimp only [c0U, uPos, natLimb]
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    dsimp only [c0Abs, biasedLimbOuter]; rw [h720]
    split_ifs with hlt
    · simp only [decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hlt ⊢; omega_safe
    · simp only [decide_eq_true_eq, not_lt, Nat.shiftLeft_eq, one_mul] at hlt ⊢; omega_safe
  have hw1_uAll : (∑ i ∈ Finset.range 1441, (biasedLimbOuter uAll i).natAbs) = w1C := by
    have hraw_split : rawPosSum =
        (∑ j ∈ Finset.range 720, (biasedLimbOuter uAll (721 + j)).natAbs) + c0Abs := by
      rw [← hsum_pos, Finset.sum_range_succ', hpos_limb 0 (by decide), Nat.add_zero, hc0_natAbs]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [hpos_limb (j + 1) (by omega_safe), show 720 + (j + 1) = 721 + j by omega_safe]
    have hsym_abs : ∀ j < 720,
        (biasedLimbOuter uAll (719 - j)).natAbs = (biasedLimbOuter uAll (721 + j)).natAbs := by
      intro j hj
      have hsym_c := hsym_ok.2.2.2
      rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · simp only [hp, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsym_c
        have hrev := applyRevStepsOuter_mkRevSteps uAll (721 + j) huAll_lt (by omega_safe)
        rw [hsym_c, show 1440 - (721 + j) = 719 - j by omega_safe] at hrev
        dsimp only [biasedLimbOuter]; rw [hrev]
      · simp only [hp, show (1 == 0) = false from rfl, ↓reduceIte, beq_iff_eq] at hsym_c
        have hlow_lt : ∀ m < 1441, natLimb 256 uAll m < 2 ^ 255 :=
          (and_repLimbMask_eq_self_imp 1441 256 255 uAll (by decide) (by decide) (by decide)
            (by
              have h1 : (uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)) = uAll :=
                beq_iff_eq.mp hsym_ok.1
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
          have h2 := hlow_lt (1440 - m) (by omega_safe)
          have : 2 ^ 255 + 2 ^ 255 = 2 ^ 256 := by norm_num
          omega_safe
        have h_limb := natLimb_sum_of_lt 256 1441
          (fun m => natLimb 256 uAll m + natLimb 256 (applyRevSteps256 mkRev2048Steps256 uAll) m)
          hdigit_lt (721 + j) (by omega_safe)
        have h_two := natLimb_sum_of_lt 256 1441 (fun _ => 2 ^ 255) (fun _ _ => by decide)
          (721 + j) (by omega_safe)
        rw [← hsum_eq, hsym_c, htwo_sum] at h_limb
        rw [h_two, applyRevStepsOuter_mkRevSteps uAll (721 + j) huAll_lt (by omega_safe),
          show 1440 - (721 + j) = 719 - j by omega_safe] at h_limb
        dsimp only [biasedLimbOuter]
        have h255 : (2 ^ 255 : ℤ) = 2 * (2 ^ 254 : ℤ) := by norm_num
        omega_safe
    rw [show (1441 : ℕ) = (720 + 1) + 720 from rfl, Finset.sum_range_add, Finset.sum_range_succ,
      hc0_natAbs, ← Finset.sum_flip]
    have hflip_eq :
        (∑ j ∈ Finset.range 720, (biasedLimbOuter uAll (720 - 1 - j)).natAbs) =
        ∑ j ∈ Finset.range 720, (biasedLimbOuter uAll (721 + j)).natAbs :=
      Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_range] at hj
        simpa using hsym_abs j hj
    rw [hflip_eq]; dsimp only [w1C]; omega_safe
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
      rw [hst'_def]; dsimp
      have hk_lt36 : k < 36 := by omega_safe
      have hkp1_le36 : k + 1 ≤ 36 := by omega_safe
      have hdCurr2 : 2 ≤ st.dCurr := (hinv.2.2.1).resolve_left (by omega_safe)
      have haux2_bd : 1 / √((k + 1 : ℕ) : ℝ) ≤ (aux2 : ℝ) / (2 : ℝ) ^ 20 := by
        have h := hwit_b.2.2.2.2.2; rw [if_pos hkp1_le36] at h; exact h.2
      have hsqrt_le6 : √((k + 1 : ℕ) : ℝ) ≤ 6 := by
        rw [show (6 : ℝ) = √36 by norm_num]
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
        have : 2 * 2 ^ 20 ≤ 6 * st.dCurr * aux2 := by nlinarith
        have : 6 * st.dCurr * aux2 ≤ (6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk) * aux2 := by
          nlinarith
        omega_safe
      exact (Nat.le_div_iff_mul_le (by positivity)).mpr hmul_ge
  -- Prove the 1505-limb Cauchy product & window truncation `uP -> uphiL` and linear combination `uComb -> nxtL`
  set uDU65 := unbiasTwosOuter 32 ctx.dU65
  have hw1DU_eq : (∑ i ∈ Finset.range 65, (biasedLimbOuter uDU65 i).natAbs) = ctx.w1DU := by decide
  have hw1DU_lt : ctx.w1DU < 2 ^ 116 := by decide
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
    have hmultU_dvd : (((2 ^ (1505 * 256) : ℕ) : ℤ)) ∣
        ((multU : ℤ) - ∑ i ∈ Finset.range 65,
          ((if k % 2 == 1 then -1 else 1) * biasedLimbOuter uDU65 i) * ((2 ^ 256 : ℕ) : ℤ) ^ i) := by
      dsimp only [multU]
      have hdUP_eq : ctx.dUP =
          (uDU65 + (1 <<< (1505 * 256)) - repLimbMaskStrict 65 256 (1 <<< 254)) &&&
            ((1 <<< (1505 * 256)) - 1) := rfl
      split_ifs with hodd
      · have hdUP_lt : ctx.dUP < 2 ^ (1505 * 256) := by
          rw [hdUP_eq, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
          exact Nat.mod_lt _ (by positivity)
        have hneg_mod : ((ctx.negDUP : ℤ)) ≡ -(ctx.dUP : ℤ) [ZMOD ((2 ^ (1505 * 256) : ℕ) : ℤ)] := by
          dsimp only [ctx, mkOuterRecContext]
          rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one, Int.natCast_emod, Nat.cast_sub hdUP_lt.le]
          exact (Int.mod_modEq _ _).trans (Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩)
        have hsum_neg :
            (∑ i ∈ Finset.range 65, ((-1 : ℤ) * biasedLimbOuter uDU65 i) *
              ((2 ^ 256 : ℕ) : ℤ) ^ i) =
            -(∑ i ∈ Finset.range 65, biasedLimbOuter uDU65 i * ((2 ^ 256 : ℕ) : ℤ) ^ i) := by
          rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsum_neg, sub_neg_eq_add]
        have hcomb := dvd_sub (Int.modEq_iff_dvd.mp hneg_mod.symm) hpa0_dvd
        convert hcomb using 1; ring
      · have h1 :
            (∑ i ∈ Finset.range 65, (1 * biasedLimbOuter uDU65 i) * ((2 ^ 256 : ℕ) : ℤ) ^ i) =
            ∑ i ∈ Finset.range 65, biasedLimbOuter uDU65 i * ((2 ^ 256 : ℕ) : ℤ) ^ i :=
          Finset.sum_congr rfl fun _ _ => by ring
        rw [h1]; exact hpa0_dvd
    have hcurrP_dvd : (((2 ^ (1505 * 256) : ℕ) : ℤ)) ∣
        ((currP : ℤ) - ∑ j ∈ Finset.range 1441,
          biasedLimbOuter uAll j * ((2 ^ 256 : ℕ) : ℤ) ^ j) :=
      unbiasTwosOuter_sub_bias_dvd 720 1505 st.currL (by decide) (by decide)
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
      exact hle.trans_lt (by
        have : (ctx.w1DU * w1C : ℤ) < 2 ^ 237 := by exact_mod_cast hprod_bound
        linarith [show (2 ^ 237 : ℤ) < 2 ^ 254 by norm_num])
    intro m hm
    have hmul := biasedRadixMul_limb_eq 256 254 65 1441 (by decide) (by decide) (by decide)
      (by decide) (by decide) multU currP
      (fun i => (if k % 2 == 1 then -1 else 1) * biasedLimbOuter uDU65 i)
      (fun j => biasedLimbOuter uAll j) hmultU_dvd hcurrP_dvd hca_lt m hm
    dsimp only [uP, rawP, ctx, mkOuterRecContext, biasedLimbOuter]
    rw [repLimbMaskStrict_eq]
    simp only [Nat.shiftLeft_eq, one_mul] at hmul ⊢
    rw [hmul]
    refine Finset.sum_congr rfl fun ij _ => by ring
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
        rw [Finset.mem_range]; omega_safe)]
      rw [Nat.cast_mul, ← hw1DU_eq, ← hw1_uAll, Nat.cast_sum, Nat.cast_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum]; rw [← Finset.sum_product']
    exact_mod_cast h1
  have hcentralU_lt : centralU < 2 ^ (1441 * 256) := by
    dsimp only [centralU, ctx, mkOuterRecContext]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
  have hcentralU_limb : ∀ i < 1441, biasedLimbOuter centralU i = biasedLimbOuter uP (32 + i) := by
    intro i hi
    dsimp only [biasedLimbOuter, centralU, natLimb, ctx, mkOuterRecContext]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one,
      mod_pow_div_mod_pow _ (i * 256) 256 (1441 * 256) (by omega_safe),
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show 32 * 256 + i * 256 = (32 + i) * 256 by ring]
  have hcentralU_bd : ∀ i < 1441, |biasedLimbOuter centralU i| < (2 ^ 254 : ℤ) := by
    intro i hi
    rw [hcentralU_limb i hi, Int.abs_eq_natAbs]
    have := (huP_abs_le (32 + i) (by omega_safe)).trans_lt hprod_bound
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
    rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega_safe
  obtain ⟨huUphi_lt, _, hround_uphi, hw1_uphi_bd⟩ :=
    swarRoundOuter_sound centralU hcentralU_lt hcentralU_bd
  set uUphi := unbiasTwosOuter 720 uphiL
  have hw1Uphi_sum : (∑ i ∈ Finset.range 1441, (biasedLimbOuter uUphi i).natAbs) ≤ w1Uphi := by
    have h1 := hw1_uphi_bd (ctx.w1DU * w1C) hcentralU_sum
    dsimp only [w1Uphi, eMul, sf]; omega_safe
  obtain ⟨_, hsTL_eq⟩ := swarSumAbs_sound 32 256 254 5 uTailLo (by decide) (by decide)
    (by decide) (by decide) (by decide) (by
      have h := hg_tails.1
      change (swarSumAbsCPS ctx.spec32 uTailLo (fun g s => (g, s))).1 = true at h
      exact h)
  obtain ⟨_, hsTH_eq⟩ := swarSumAbs_sound 32 256 254 5 uTailHi (by decide) (by decide)
    (by decide) (by decide) (by decide) (by
      have h := hg_tails.2
      change (swarSumAbsCPS ctx.spec32 uTailHi (fun g s => (g, s))).1 = true at h
      exact h)
  have huTailLo_limb : ∀ i < 32, biasedLimbOuter uTailLo i = biasedLimbOuter uP i := by
    intro i hi
    dsimp only [biasedLimbOuter, uTailLo, natLimb, ctx, mkOuterRecContext]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact mod_pow_div_mod_pow uP (i * 256) 256 (32 * 256) (by omega_safe)
  have huTailHi_limb : ∀ i < 32, biasedLimbOuter uTailHi i = biasedLimbOuter uP (1473 + i) := by
    intro i _
    dsimp only [biasedLimbOuter, uTailHi, natLimb]
    rw [Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul, ← pow_add, show (32 + 1441) * 256 + i * 256 = (1473 + i) * 256 by ring]
  have hsTL_lt : sTL < 32 * 2 ^ 237 := by
    rw [← hsTL_eq]
    calc ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailLo i).natAbs
        ≤ ∑ _i ∈ Finset.range 32, (ctx.w1DU * w1C) := Finset.sum_le_sum fun i hi => by
          rw [Finset.mem_range] at hi; rw [huTailLo_limb i hi]; exact huP_abs_le i (by omega_safe)
      _ = 32 * (ctx.w1DU * w1C) := by simp
      _ < 32 * 2 ^ 237 := Nat.mul_lt_mul_of_pos_left hprod_bound (by decide)
  have hsTH_lt : sTH < 32 * 2 ^ 237 := by
    rw [← hsTH_eq]
    calc ∑ i ∈ Finset.range 32, (biasedLimbOuter uTailHi i).natAbs
        ≤ ∑ _i ∈ Finset.range 32, (ctx.w1DU * w1C) := Finset.sum_le_sum fun i hi => by
          rw [Finset.mem_range] at hi; rw [huTailHi_limb i hi]; exact huP_abs_le (1473 + i) (by omega_safe)
      _ = 32 * (ctx.w1DU * w1C) := by simp
      _ < 32 * 2 ^ 237 := Nat.mul_lt_mul_of_pos_left hprod_bound (by decide)
  have hw1Uphi_lt : w1Uphi < 2 ^ 133 := by
    dsimp only [w1Uphi, eMul, tailErrSf, sf]
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul]
    have h1 : (ctx.w1DU * w1C + 2 ^ 112 - 1) / 2 ^ 112 < 2 ^ 126 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc ctx.w1DU * w1C + 2 ^ 112 - 1 < 2 ^ 237 + 2 ^ 112 := by omega_safe
        _ < 2 ^ 126 * 2 ^ 112 := by decide
    have h2 : (sTL + sTH + 2 ^ 112 - 1) / 2 ^ 112 < 2 ^ 132 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc sTL + sTH + 2 ^ 112 - 1 < 64 * 2 ^ 237 + 2 ^ 112 := by omega_safe
        _ < 2 ^ 132 * 2 ^ 112 := by decide
    omega_safe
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
    omega_safe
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
    have h1 : |biasedLimbOuter uUphi i * (invKp1 : ℤ)| ≤ (2 ^ 133 : ℤ) * (2 ^ 112 : ℤ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hw : (w1Uphi : ℤ) < 2 ^ 133 := by exact_mod_cast hw1Uphi_lt
      have hi_z : (invKp1 : ℤ) ≤ 2 ^ 112 := by exact_mod_cast hinvKp1_le
      nlinarith [abs_nonneg (biasedLimbOuter uUphi i)]
    have h2 : |biasedLimbOuter uPrev i * (cPrev : ℤ)| ≤ (2 ^ 121 : ℤ) * (2 ^ 112 : ℤ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      have hw : (st.w1Prev : ℤ) < 2 ^ 121 := by exact_mod_cast hinv.2.1
      have hc_z : (cPrev : ℤ) ≤ 2 ^ 112 := by exact_mod_cast hcPrev_le
      nlinarith [abs_nonneg (biasedLimbOuter uPrev i)]
    dsimp only [combLimb]
    have hsub := abs_sub (biasedLimbOuter uUphi i * (invKp1 : ℤ))
      (biasedLimbOuter uPrev i * (cPrev : ℤ))
    linarith [show ((2 ^ 133 : ℤ) * 2 ^ 112 + (2 ^ 121 : ℤ) * 2 ^ 112) < 2 ^ 254 by norm_num]
  have huComb_lt : uComb < 2 ^ (1441 * 256) := by
    dsimp only [uComb, ctx, mkOuterRecContext]
    rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
  have huComb_limbs : ∀ i < 1441, biasedLimbOuter uComb i = combLimb i := by
    set cVal : ℕ → ℕ := fun i => (combLimb i + (2 ^ 254 : ℤ)).toNat
    have hc_lt : ∀ i < 1441, cVal i < 2 ^ 256 := by
      intro i hi; have := abs_lt.mp (hcomb_bd i hi); dsimp only [cVal]; omega_safe
    have htarget_lt : ∑ i ∈ Finset.range 1441, cVal i * (2 ^ 256) ^ i < 2 ^ (1441 * 256) :=
      sum_lt_pow_mul 256 1441 cVal hc_lt
    have hmodL_eq : ctx.modL = 2 ^ (1441 * 256) := by
      dsimp only [ctx, mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
    have hmaskL_eq : ctx.maskL = 2 ^ (1441 * 256) - 1 := by
      dsimp only [ctx, mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
    have hbiasL_eq : ctx.biasL = ∑ i ∈ Finset.range 1441, (2 ^ 254) * (2 ^ 256) ^ i := by
      dsimp only [ctx, mkOuterRecContext]
      rw [repLimbMaskStrict_eq, show (1 <<< 254 : ℕ) = 2 ^ 254 by decide]
      exact repLimbMask_eq_sum 1441 256 (2 ^ 254) (by decide) (by decide)
    have huphi_mod : ((uphiL : ℤ)) ≡
        ∑ i ∈ Finset.range 1441, biasedLimbOuter uUphi i * ((2 ^ 256 : ℕ) : ℤ) ^ i
        [ZMOD ((2 ^ (1441 * 256) : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.mpr (unbiasTwosOuter_sub_bias_dvd 720 1441 uphiL (by decide) (by decide))).symm
    have hprev_mod : ((st.prevL : ℤ)) ≡
        ∑ i ∈ Finset.range 1441, biasedLimbOuter uPrev i * ((2 ^ 256 : ℕ) : ℤ) ^ i
        [ZMOD ((2 ^ (1441 * 256) : ℕ) : ℤ)] :=
      (Int.modEq_iff_dvd.mpr (unbiasTwosOuter_sub_bias_dvd 720 1441 st.prevL (by decide) (by decide))).symm
    have huComb_mod : ((uComb : ℤ)) ≡
        ∑ i ∈ Finset.range 1441, (cVal i : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ i
        [ZMOD ((2 ^ (1441 * 256) : ℕ) : ℤ)] := by
      have h1 : uComb = ((uphiL * invKp1 + (2 ^ (1441 * 256) - (st.prevL * cPrev) % 2 ^ (1441 * 256))) %
          2 ^ (1441 * 256) + ctx.biasL) % 2 ^ (1441 * 256) := by
        dsimp only [uComb, combMod]
        rw [hmodL_eq, hmaskL_eq, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
      have hlt_p : (st.prevL * cPrev) % 2 ^ (1441 * 256) < 2 ^ (1441 * 256) :=
        Nat.mod_lt _ (by positivity)
      rw [h1, Int.natCast_emod]
      refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
      rw [Nat.cast_add, Int.natCast_emod]
      refine Int.ModEq.trans (Int.ModEq.add_right _ (Int.mod_modEq _ _)) ?_
      rw [Nat.cast_add, Nat.cast_sub hlt_p.le, Int.natCast_emod]
      have hsub_p : (((2 ^ (1441 * 256) : ℕ) : ℤ) - (((st.prevL * cPrev : ℕ) : ℤ) % ((2 ^ (1441 * 256) : ℕ) : ℤ))) ≡
          -((st.prevL : ℤ) * (cPrev : ℤ)) [ZMOD ((2 ^ (1441 * 256) : ℕ) : ℤ)] := by
        refine Int.ModEq.trans (Int.ModEq.sub (Int.modEq_zero_iff_dvd.mpr dvd_rfl) (Int.mod_modEq _ _)) ?_
        push_cast; exact Int.ModEq.of_eq (by ring)
      have hmul_u : (((uphiL * invKp1 : ℕ) : ℤ)) ≡
          (∑ i ∈ Finset.range 1441, biasedLimbOuter uUphi i * ((2 ^ 256 : ℕ) : ℤ) ^ i) * (invKp1 : ℤ)
          [ZMOD ((2 ^ (1441 * 256) : ℕ) : ℤ)] := by
        push_cast; exact Int.ModEq.mul_right _ huphi_mod
      have hmul_p : -((st.prevL : ℤ) * (cPrev : ℤ)) ≡
          -((∑ i ∈ Finset.range 1441, biasedLimbOuter uPrev i * ((2 ^ 256 : ℕ) : ℤ) ^ i) * (cPrev : ℤ))
          [ZMOD ((2 ^ (1441 * 256) : ℕ) : ℤ)] :=
        (Int.ModEq.mul_right _ hprev_mod).neg
      refine ((hmul_u.add (hsub_p.trans hmul_p)).add_right (ctx.biasL : ℤ)).trans (Int.ModEq.of_eq ?_)
      rw [hbiasL_eq, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul, ← sub_eq_add_neg,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi; have := abs_lt.mp (hcomb_bd i hi)
      dsimp only [cVal, combLimb]; rw [Int.toNat_of_nonneg (by omega_safe)]; push_cast; ring
    have huComb_eq : uComb = ∑ i ∈ Finset.range 1441, cVal i * (2 ^ 256) ^ i :=
      nat_eq_of_zmodEq_lt huComb_mod huComb_lt htarget_lt
    intro i hi
    rw [biasedLimbOuter, huComb_eq, natLimb_sum_of_lt 256 1441 cVal hc_lt i hi]
    have := abs_lt.mp (hcomb_bd i hi); dsimp only [cVal]; rw [Int.toNat_of_nonneg (by omega_safe)]; ring
  obtain ⟨_, _, hround_nxt, _⟩ :=
    swarRoundOuter_sound uComb huComb_lt (fun i hi => huComb_limbs i hi ▸ hcomb_bd i hi)
  -- Assemble `outerRecInvariant (k + 1) st'`
  refine ⟨hst'_guard, ?_, hdNext_ge2, ?_, ?_⟩
  · rw [hst'_def]; exact hw1C_lt
  · rw [hst'_def]; dsimp
    have huAll_def : unbiasTwosOuter 720 st.currL = uAll := rfl
    rw [huAll_def, hw1_uAll]
  · intro s
    have hinv_s := hinv.2.2.2.2 s
    -- `evalLaurentOuterC 752 uP s` equals Cauchy product
    have huP_eval : evalLaurentOuterC 752 uP s =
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
                Complex.exp (((((i : ℤ) - (32 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
              (∑ j ∈ Finset.range (2 * 720 + 1),
                ((biasedLimbOuter uAll j : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                  Complex.exp (((((j : ℤ) - (720 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
                  (2 : ℂ) ^ 112))) =
          ∑ ij ∈ Finset.range 65 ×ˢ Finset.range 1441,
            ((((if k % 2 == 1 then -1 else 1) *
                biasedLimbOuter uDU65 ij.1 * biasedLimbOuter uAll ij.2 : ℤ) : ℝ) /
              (2 : ℝ) ^ 112 : ℂ) *
              Complex.exp ((((((ij.1 + ij.2 : ℕ) : ℤ) - (752 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
        rw [show 2 * 32 + 1 = 65 from rfl, show 2 * 720 + 1 = 1441 from rfl, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hexp :
            Complex.exp (((((i : ℤ) - (32 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) *
              Complex.exp (((((j : ℤ) - (720 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) =
            Complex.exp ((((((i + j : ℕ) : ℤ) - (752 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have h2p : (2 : ℂ) ^ 112 ≠ 0 := by norm_num
        split_ifs <;> (push_cast; rw [← hexp]; field_simp [h2p]; ring)
      rw [hprod_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range 1505)
        (f := fun ij : ℕ × ℕ => ij.1 + ij.2) (fun ij hij => by
          rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
          rw [Finset.mem_range]; omega_safe)]
      rw [show 2 * 752 + 1 = 1505 from rfl]
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      rw [huP_limbs m hm, Finset.sum_mul]; push_cast; rw [← Finset.sum_div]; congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ij hij => ?_
      rw [Finset.mem_filter] at hij; rw [hij.2]
    have htail_diff :
        ‖evalLaurentOuterC 720 centralU s / ((2 : ℂ) ^ 112) -
          evalLaurentOuterC 752 uP s / ((2 : ℂ) ^ 112)‖ ≤
          (tailErrSf : ℝ) / (2 : ℝ) ^ 112 := by
      have hsplit : evalLaurentOuterC 752 uP s - evalLaurentOuterC 720 centralU s =
          (∑ i ∈ Finset.range 32,
            ((biasedLimbOuter uP i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
              Complex.exp (((((i : ℤ) - (752 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) +
          (∑ i ∈ Finset.range 32,
            ((biasedLimbOuter uP (1473 + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
              Complex.exp ((((((1473 + i : ℕ) : ℤ) - (752 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) := by
        unfold evalLaurentOuterC
        rw [show 2 * 752 + 1 = (32 + 1441) + 32 from rfl, show 2 * 720 + 1 = 1441 from rfl,
          Finset.sum_range_add, Finset.sum_range_add]
        have hmid :
            (∑ i ∈ Finset.range 1441,
              ((biasedLimbOuter uP (32 + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp ((((((32 + i : ℕ) : ℤ) - (752 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)) =
            ∑ i ∈ Finset.range 1441,
              ((biasedLimbOuter centralU i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
                Complex.exp (((((i : ℤ) - (720 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mem_range] at hi; rw [hcentralU_limb i hi]
          congr 2; push_cast; ring
        rw [hmid, show 32 + 1441 = 1473 from rfl]; ring
      have hsub_div : evalLaurentOuterC 720 centralU s / ((2 : ℂ) ^ 112) -
          evalLaurentOuterC 752 uP s / ((2 : ℂ) ^ 112) =
          -((evalLaurentOuterC 752 uP s - evalLaurentOuterC 720 centralU s) / ((2 : ℂ) ^ 112)) := by ring
      rw [hsub_div, norm_neg, norm_div, norm_pow, Complex.norm_ofNat, hsplit]
      have hlo :
          ‖∑ i ∈ Finset.range 32,
            ((biasedLimbOuter uP i : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
              Complex.exp (((((i : ℤ) - (752 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)‖ ≤
          (sTL : ℝ) / (2 : ℝ) ^ 112 := by
        rw [← hsTL_eq, Nat.cast_sum, Finset.sum_div]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← huTailLo_limb i hi,
          norm_div, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
          norm_pow, Complex.norm_real, Real.norm_ofNat]
        exact le_of_eq (by push_cast; rfl)
      have hhi :
          ‖∑ i ∈ Finset.range 32,
            ((biasedLimbOuter uP (1473 + i) : ℝ) / (2 : ℝ) ^ 112 : ℂ) *
              Complex.exp ((((((1473 + i : ℕ) : ℤ) - (752 : ℤ) : ℤ) : ℝ) / 4 * s : ℝ) * Complex.I)‖ ≤
          (sTH : ℝ) / (2 : ℝ) ^ 112 := by
        rw [← hsTH_eq, Nat.cast_sum, Finset.sum_div]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
        rw [Finset.mem_range] at hi
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← huTailHi_limb i hi,
          norm_div, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
          norm_pow, Complex.norm_real, Real.norm_ofNat]
        exact le_of_eq (by push_cast; rfl)
      have hsum_lh := ((norm_add_le _ _).trans (add_le_add hlo hhi))
      refine (div_le_div_of_nonneg_right hsum_lh (by positivity)).trans ?_
      dsimp only [tailErrSf]; rw [Nat.shiftRight_eq_div_pow]
      have hceil : sTL + sTH ≤ ((sTL + sTH + sf - 1) / 2 ^ 112) * 2 ^ 112 := by
        have := le_div_ceil_mul (sTL + sTH) (2 ^ 112) (by positivity)
        simpa [sf, Nat.shiftLeft_eq, one_mul, mul_comm] using this
      rw [← add_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : (2 : ℝ) ^ 112 * (2 : ℝ) ^ 112 = (2 : ℝ) ^ 224 := by norm_num
      have hcast : ((sTL : ℝ) + (sTH : ℝ)) * (2 : ℝ) ^ 112 ≤
          (((sTL + sTH + sf - 1) / 2 ^ 112 : ℕ) : ℝ) * ((2 : ℝ) ^ 112 * (2 : ℝ) ^ 112) := by
        exact_mod_cast (by nlinarith : (sTL + sTH) * 2 ^ 112 ≤
          ((sTL + sTH + sf - 1) / 2 ^ 112) * (2 ^ 112 * 2 ^ 112))
      linarith
    have huphi_prod_err :
        ‖evalLaurentOuterC 720 uUphi s -
          ((if k % 2 == 1 then (-1 : ℂ) else 1) *
            evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s)‖ ≤
          (eMul : ℝ) / (2 : ℝ) ^ 112 := by
      have h1 : evalLaurentOuterC 752 uP s / ((2 : ℂ) ^ 112) =
          (if k % 2 == 1 then (-1 : ℂ) else 1) *
            evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s := by
        rw [huP_eval]; field_simp [show ((2 : ℂ) ^ 112) ≠ 0 by positivity]
      rw [← h1]
      refine ((norm_sub_le _ (evalLaurentOuterC 720 centralU s / ((2 : ℂ) ^ 112)) _).trans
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
    -- Project `evalLaurentOuterC 720 uUphi s` via `projWave (k + 1)`
    set Wk := outerWaveVal k st.currL s
    set Wprev := outerWaveVal (k - 1) st.prevL s
    set UphiR := projWave (k + 1) (evalLaurentOuterC 720 uUphi s)
    have huAll_symC : evalLaurentOuterC 720 uAll s =
        if k % 2 = 0 then (Wk : ℂ) else Complex.I * (Wk : ℂ) := by
      have hsym_c := hsym_ok.2.2.2
      dsimp only [Wk, outerWaveVal, projWave]
      have huAll_def : unbiasTwosOuter 720 st.currL = uAll := rfl
      rw [huAll_def]
      rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · simp only [hp, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsym_c ⊢
        have hev := symOk_even_evalLaurentOuterC (u := uAll)
          (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
          rfl huAll_lt (by simpa [beq_iff_eq] using hsym_ok.1) hsym_c s
        rw [hev]; simp
      · simp only [hp, one_ne_zero, show (1 == 0) = false from rfl, ↓reduceIte, beq_iff_eq] at hsym_c ⊢
        have hod := symOk_odd_evalLaurentOuterC (u := uAll)
          (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
          (twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255))
          rfl rfl huAll_lt (by simpa [beq_iff_eq] using hsym_ok.1) hsym_c s
        rw [hod]; simp
    set targetProdC : ℂ :=
      if (k + 1) % 2 = 0 then ((outerPeriodicShift s * Wk : ℝ) : ℂ)
      else Complex.I * ((outerPeriodicShift s * Wk : ℝ) : ℂ)
    have hprod_target_err :
        ‖((if k % 2 == 1 then (-1 : ℂ) else 1) *
            evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s) - targetProdC‖ ≤
          (((ctx.uQErr * w1C + sf - 1) >>> 112 : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
      have hdu := (outerDUSpec_eval s).1
      have hdu_def : (ctx.dU65 + repLimbMaskStrict 65 256 (1 <<< 254)) &&& ((1 <<< (65 * 256)) - 1) =
          uDU65 := rfl
      rw [hdu_def] at hdu
      have hfactor :
          ((if k % 2 == 1 then (-1 : ℂ) else 1) *
            evalLaurentOuterC 32 uDU65 s * evalLaurentOuterC 720 uAll s) - targetProdC =
          (if k % 2 == 1 then (-1 : ℂ) else 1) *
            (evalLaurentOuterC 32 uDU65 s - Complex.I * (outerPeriodicShift s : ℂ)) *
            evalLaurentOuterC 720 uAll s := by
        rw [huAll_symC]; dsimp only [targetProdC]
        rcases Nat.mod_two_eq_zero_or_one k with hp | hp
        · have hkp1 : (k + 1) % 2 = 1 := by omega_safe
          have hp_b : (k % 2 == 1) = false := by simp [hp]
          simp only [hp, hkp1, hp_b, one_ne_zero, Bool.false_eq_true, ↓reduceIte]
          push_cast; ring
        · have hkp1 : (k + 1) % 2 = 0 := by omega_safe
          have hp_b : (k % 2 == 1) = true := by simp [hp]
          simp only [hp, hkp1, hp_b, one_ne_zero, ↓reduceIte]
          push_cast; ring_nf; rw [Complex.I_sq]; ring
      rw [hfactor, norm_mul, norm_mul,
        show ‖(if k % 2 == 1 then (-1 : ℂ) else 1)‖ = 1 by split_ifs <;> simp, one_mul]
      have hmul_le := mul_le_mul hdu (hnorm_uAll s) (norm_nonneg _) (by positivity)
      refine hmul_le.trans ?_
      rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hceil : ctx.uQErr * w1C ≤ ((ctx.uQErr * w1C + sf - 1) / 2 ^ 112) * 2 ^ 112 := by
        have := le_div_ceil_mul (ctx.uQErr * w1C) (2 ^ 112) (by positivity)
        simpa [sf, Nat.shiftLeft_eq, one_mul, mul_comm] using this
      exact_mod_cast (by nlinarith : (ctx.uQErr * w1C) * 2 ^ 112 ≤
        ((ctx.uQErr * w1C + sf - 1) / 2 ^ 112) * (2 ^ 112 * 2 ^ 112))
    have hproj_target : projWave (k + 1) targetProdC = outerPeriodicShift s * Wk := by
      dsimp only [projWave, targetProdC]; split_ifs <;> simp
    have hUphiR_err : |UphiR - outerPeriodicShift s * Wk| ≤
        ((((ctx.uQErr * w1C + sf - 1) >>> 112) + eMul : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
      rw [← hproj_target, ← projWave_sub]
      refine (abs_projWave_le (k + 1) _).trans ?_
      refine ((norm_sub_le _ _ _).trans (add_le_add huphi_prod_err hprod_target_err)).trans ?_
      push_cast; linarith
    have hUphiR_abs : |UphiR| ≤ (w1Uphi : ℝ) / (2 : ℝ) ^ 112 :=
      (abs_projWave_le (k + 1) _).trans huUphi_norm
    -- Linear combination evaluation `evalLaurentOuterC 720 uComb s`
    have huComb_eval : evalLaurentOuterC 720 uComb s / ((2 : ℂ) ^ 112) =
        (((invKp1 : ℝ) / (2 : ℝ) ^ 112 : ℝ) : ℂ) * evalLaurentOuterC 720 uUphi s -
          (((cPrev : ℝ) / (2 : ℝ) ^ 112 : ℝ) : ℂ) * evalLaurentOuterC 720 uPrev s := by
      unfold evalLaurentOuterC
      rw [show 2 * 720 + 1 = 1441 from rfl, Finset.sum_div, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [huComb_limbs i hi]
      dsimp only [combLimb]; push_cast; ring
    have hproj_prev_mul : ((cPrev : ℝ) / (2 : ℝ) ^ 112) *
        projWave (k + 1) (evalLaurentOuterC 720 uPrev s) =
        ((cPrev : ℝ) / (2 : ℝ) ^ 112) * Wprev := by
      by_cases hk0 : k = 0
      · rw [hcPrev_zero_of_k0 hk0]; simp
      · congr 1
        dsimp only [Wprev, outerWaveVal, projWave, uPrev]
        have hpar : (k + 1) % 2 = (k - 1) % 2 := by omega_safe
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
    -- Bound total step error `|outerWaveVal (k + 1) nxtL s - ((u * Wk) / √(k + 1) - √(k / (k + 1)) * Wprev)|`
    have hinv_diff : |(invKp1 : ℝ) / (2 : ℝ) ^ 112 - 1 / √((k + 1 : ℕ) : ℝ)| ≤
        1 / (2 : ℝ) ^ 112 := by
      have h1 := hwit_b.1; have h2 := hwit_b.2.1; push_cast at h2
      rw [abs_le]; constructor <;> linarith
    have hcPrev_diff : |(cPrev : ℝ) / (2 : ℝ) ^ 112 - √((k : ℝ) / ((k + 1 : ℕ) : ℝ))| ≤
        1 / (2 : ℝ) ^ 112 := by
      have h1 := hwit_b.2.2.1; have h2 := hwit_b.2.2.2.1; push_cast at h2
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
        have := le_div_ceil_mul (w1Uphi + st.w1Prev) (2 ^ 112) (by positivity)
        simpa [sf, Nat.shiftLeft_eq, one_mul, mul_comm] using this
      have hsum_d : (1 / (2 : ℝ) ^ 112) * ((w1Uphi : ℝ) / (2 : ℝ) ^ 112) +
          (1 / (2 : ℝ) ^ 112) * ((st.w1Prev : ℝ) / (2 : ℝ) ^ 112) =
          ((w1Uphi + st.w1Prev : ℕ) : ℝ) / ((2 : ℝ) ^ 112 * (2 : ℝ) ^ 112) := by
        push_cast; ring
      rw [hsum_d, div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (by nlinarith : (w1Uphi + st.w1Prev) * 2 ^ 112 ≤
        ((w1Uphi + st.w1Prev + sf - 1) / 2 ^ 112) * (2 ^ 112 * 2 ^ 112))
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
    -- Exact Hermite wave recurrence for `outerSignedErr (k + 1) nxtL s`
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
            unfold normHermite; simp [realHermite_one, realHermite_zero]; ring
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
        have := le_div_ceil_mul (sqrtKp1Hi * eStepPhi) (2 ^ 20) (by positivity)
        simpa [Nat.shiftLeft_eq, one_mul, mul_comm] using this
      exact_mod_cast (by nlinarith : (sqrtKp1Hi * eStepPhi) * 2 ^ 112 ≤
        ((sqrtKp1Hi * eStepPhi + (1 <<< 20) - 1) / 2 ^ 20) * (2 ^ 20 * 2 ^ 112))
    have hWk_abs : |Wk| ≤ (w1C : ℝ) / (2 : ℝ) ^ 112 := by
      dsimp only [Wk, outerWaveVal]
      have huAll_def : unbiasTwosOuter 720 st.currL = uAll := rfl
      rw [huAll_def]
      exact (abs_projWave_le k _).trans (hnorm_uAll s)
    -- Now split on `k + 1 ≤ 36` vs `36 ≤ k` for `(dNext, bTuran')`
    rw [hst'_def]; dsimp
    refine ⟨?_, Or.inr ⟨by simpa [Nat.add_sub_cancel] using hinv_s.1,
      by simpa [Nat.add_sub_cancel] using hWk_abs⟩, ?_⟩
    · by_cases h36 : k + 1 ≤ 36
      · dsimp only [dNext]; rw [if_pos h36]
        have hdCurr2 : 2 ≤ st.dCurr := (hinv.2.2.1).resolve_left (by omega_safe)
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
              have := Nat.div_add_mod (aux1 * st.dPrev) (2 ^ 20)
              have := Nat.mod_lt (aux1 * st.dPrev) (by positivity : 0 < 2 ^ 20)
              nlinarith
            exact_mod_cast (by nlinarith : (aux1 * st.dPrev) * 2 ^ 112 ≤
              ((aux1 * st.dPrev) / 2 ^ 20 + 1) * (2 ^ 20 * 2 ^ 112))
        have hnum_bd : |√((k + 1 : ℕ) : ℝ) * dnext| ≤
            ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
          rw [hrec_err]
          have h1 := (abs_add_le (u * dk - √(k : ℝ) * dprev) rStep).trans
            (add_le_add ((abs_sub _ _).trans (add_le_add
              (by rw [abs_mul]; exact mul_le_mul hu_543 hinv_s.1 (abs_nonneg _) (by positivity))
              (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hdprev_bd)))
              hrStep_bd)
          refine h1.trans ?_
          have hd2_r : (2 : ℝ) ≤ (st.dCurr : ℝ) := by exact_mod_cast hdCurr2
          push_cast; linarith
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hnum_bd
        have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hdnext_div : |dnext| ≤
            (((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk : ℕ) : ℝ) / (2 : ℝ) ^ 112) *
              (1 / √((k + 1 : ℕ) : ℝ)) := by
          rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hkp1_pos), mul_comm]
          exact hnum_bd
        refine (hdnext_div.trans (mul_le_mul_of_nonneg_left haux.2 (by positivity))).trans ?_
        rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        set M := 6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk
        have hceil : M * aux2 ≤ ((M * aux2 + (1 <<< 20) - 1) / 2 ^ 20) * 2 ^ 20 := by
          have := le_div_ceil_mul (M * aux2) (2 ^ 20) (by positivity)
          simpa [Nat.shiftLeft_eq, one_mul, mul_comm] using this
        exact_mod_cast (by nlinarith : (M * aux2) * 2 ^ 112 ≤
          ((M * aux2 + (1 <<< 20) - 1) / 2 ^ 20) * (2 ^ 112 * 2 ^ 20))
      · dsimp only [dNext]; rw [if_neg h36]
        have hk36 : 36 ≤ k := by omega_safe
        have hW := (hinv_s.2.2).resolve_left (by omega_safe)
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
          push_cast; ring
        refine (hdnext_abs.trans (mul_le_mul_of_nonneg_right haux (by positivity))).trans ?_
        rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm,
          div_le_div_iff₀ (by positivity) (by positivity)]
        set bP := st.bTuran + 3 * rk
        have hceil : aux1 * bP ≤ ((aux1 * bP + (1 <<< 20) - 1) / 2 ^ 20) * 2 ^ 20 := by
          have := le_div_ceil_mul (aux1 * bP) (2 ^ 20) (by positivity)
          simpa [Nat.shiftLeft_eq, one_mul, mul_comm] using this
        exact_mod_cast (by nlinarith : (aux1 * bP) * 2 ^ 112 ≤
          ((aux1 * bP + (1 <<< 20) - 1) / 2 ^ 20) * (2 ^ 20 * 2 ^ 112))
    · by_cases hlt36 : k + 1 < 36
      · exact Or.inl hlt36
      · right
        rw [Nat.add_sub_cancel]
        by_cases heq36 : k + 1 = 36
        · have hle36 : k + 1 ≤ 36 := le_of_eq heq36
          have heq36_b : (k + 1 == 36) = true := beq_iff_eq.mpr heq36
          dsimp only [bTuran']; rw [if_pos hle36, heq36_b, ↓reduceIte]
          -- Note `|dnext| ≤ dNext / 2^112` (just proved above in the `k + 1 ≤ 36` case!) and `|dk| ≤ st.dCurr / 2^112`
          have hdnext_le : |dnext| ≤ (dNext : ℝ) / (2 : ℝ) ^ 112 := by
            dsimp only [dNext]; rw [if_pos hle36]
            have hdCurr2 : 2 ≤ st.dCurr := (hinv.2.2.1).resolve_left (by omega_safe)
            have haux := hwit_b.2.2.2.2.2; rw [if_pos hle36] at haux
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
                  have := Nat.div_add_mod (aux1 * st.dPrev) (2 ^ 20)
                  have := Nat.mod_lt (aux1 * st.dPrev) (by positivity : 0 < 2 ^ 20)
                  nlinarith
                exact_mod_cast (by nlinarith : (aux1 * st.dPrev) * 2 ^ 112 ≤
                  ((aux1 * st.dPrev) / 2 ^ 20 + 1) * (2 ^ 20 * 2 ^ 112))
            have hnum_bd : |√((k + 1 : ℕ) : ℝ) * dnext| ≤
                ((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk : ℕ) : ℝ) / (2 : ℝ) ^ 112 := by
              rw [hrec_err]
              have h1 := (abs_add_le (u * dk - √(k : ℝ) * dprev) rStep).trans
                (add_le_add ((abs_sub _ _).trans (add_le_add
                  (by rw [abs_mul]; exact mul_le_mul hu_543 hinv_s.1 (abs_nonneg _) (by positivity))
                  (by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hdprev_bd)))
                  hrStep_bd)
              refine h1.trans ?_
              have hd2_r : (2 : ℝ) ≤ (st.dCurr : ℝ) := by exact_mod_cast hdCurr2
              push_cast; linarith
            rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at hnum_bd
            have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hdnext_div : |dnext| ≤
                (((6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk : ℕ) : ℝ) / (2 : ℝ) ^ 112) *
                  (1 / √((k + 1 : ℕ) : ℝ)) := by
              rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hkp1_pos), mul_comm]
              exact hnum_bd
            refine (hdnext_div.trans (mul_le_mul_of_nonneg_left haux.2 (by positivity))).trans ?_
            rw [Nat.shiftRight_eq_div_pow, div_mul_div_comm,
              div_le_div_iff₀ (by positivity) (by positivity)]
            set M := 6 * st.dCurr + ((aux1 * st.dPrev) >>> 20) + rk
            have hceil : M * aux2 ≤ ((M * aux2 + (1 <<< 20) - 1) / 2 ^ 20) * 2 ^ 20 := by
              have := le_div_ceil_mul (M * aux2) (2 ^ 20) (by positivity)
              simpa [Nat.shiftLeft_eq, one_mul, mul_comm] using this
            exact_mod_cast (by nlinarith : (M * aux2) * 2 ^ 112 ≤
              ((M * aux2 + (1 <<< 20) - 1) / 2 ^ 20) * (2 ^ 112 * 2 ^ 20))
          rw [heq36]; unfold turanHermiteEnergy
          have hsqrt36 : √((36 : ℕ) : ℝ) = 6 := by norm_num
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
          have hsq1 : dnext ^ 2 ≤ ((dNext : ℝ) / (2 : ℝ) ^ 112) ^ 2 := by
            rw [← sq_abs dnext]; exact pow_le_pow_left₀ (abs_nonneg _) hdnext_le 2
          have hsq2 : dk ^ 2 ≤ ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) ^ 2 := by
            rw [← sq_abs dk]; exact pow_le_pow_left₀ (abs_nonneg _) hinv_s.1 2
          have hprod12 : |dnext| * |dk| ≤
              ((dNext : ℝ) / (2 : ℝ) ^ 112) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) :=
            mul_le_mul hdnext_le hinv_s.1 (abs_nonneg _) (by positivity)
          push_cast
          have hadd_div : (7 * (dNext : ℝ) + 6 * (st.dCurr : ℝ)) / (2 : ℝ) ^ 112 =
              7 * ((dNext : ℝ) / (2 : ℝ) ^ 112) + 6 * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) := by ring
          rw [hadd_div]
          nlinarith [sq_nonneg ((dNext : ℝ) / (2 : ℝ) ^ 112),
            mul_nonneg (by positivity : (0 : ℝ) ≤ (dNext : ℝ) / (2 : ℝ) ^ 112)
              (by positivity : (0 : ℝ) ≤ (st.dCurr : ℝ) / (2 : ℝ) ^ 112)]
        · have hnot36 : ¬ (k + 1 ≤ 36) := by omega_safe
          have hk36 : 36 ≤ k := by omega_safe
          dsimp only [bTuran']; rw [if_neg hnot36]
          have hW := (hinv_s.2.2).resolve_left (by omega_safe)
          have hturan2 := (turanHermiteEnergy_rational_step hk36 (abs_outerPeriodicShift_le_six s)
            (by positivity : (0 : ℝ) ≤ (st.bTuran : ℝ) / (2 : ℝ) ^ 112)
            (by positivity : (0 : ℝ) ≤ (rk : ℝ) / (2 : ℝ) ^ 112)
            (by simpa using hrec_err) hrStep_bd hW).2
          refine (by simpa using hturan2).trans ?_
          refine pow_le_pow_left₀ (by positivity) ?_ 2
          set bP := st.bTuran + 3 * rk
          have hceil : (k + 2) * bP ≤ (((k + 2) * bP + k) / (k + 1)) * (k + 1) := by
            have := le_div_ceil_mul ( (k + 2) * bP) (k + 1) (by positivity)
            simpa [Nat.add_sub_cancel, mul_comm] using this
          have h1 : (((k + 2 : ℝ)) / ((k + 1 : ℝ))) *
              ((st.bTuran : ℝ) / (2 : ℝ) ^ 112 + 3 * ((rk : ℝ) / (2 : ℝ) ^ 112)) =
              (((k + 2) * bP : ℕ) : ℝ) / (((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ 112) := by
            dsimp only [bP]; push_cast; field_simp; ring
          rw [h1, div_le_div_iff₀ (by positivity) (by positivity)]
          exact_mod_cast (by nlinarith : ((k + 2) * bP) * 2 ^ 112 ≤
            (((k + 2) * bP + k) / (k + 1)) * ((k + 1) * 2 ^ 112))

private lemma runOuterRecSteps_guardOk_mono (ctx : OuterRecContext) :
    ∀ (rem k' : ℕ) (scL : List (Nat × Nat)) (wL : List (Nat × Nat × Nat × Nat × Nat))
      (ueL uoL : List Nat) (st0 : OuterRecState),
      (runOuterRecSteps ctx rem k' scL wL ueL uoL st0).guardOk = true → st0.guardOk = true := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ st0 h; exact h
  | succ rem ih_m =>
      intro k' scL wL ueL uoL st0 h
      unfold runOuterRecSteps at h
      simp only [withStrictNat_eq] at h
      rw [swarSumAbsCPS_eta] at h
      rcases hsc : scL.headD (0, 0) with ⟨scLo, scHi⟩
      simp only [hsc, withStrictNat_eq] at h
      rcases Nat.mod_two_eq_zero_or_one k' with hp | hp
      · have hp_b : (k' % 2 == 0) = true := by simp [hp]
        rw [hp_b, if_pos rfl] at h
        simp only [withStrictNat_eq] at h
        rw [dotRowOuterCPS_eta] at h
        dsimp only at h
        simp only [withStrictNat_eq] at h
        rw [swarSumAbsCPS_eta] at h
        simp only [withStrictNat_eq] at h
        by_cases hk' : k' = 2942
        · subst hk'
          simp only [beq_self_eq_true, ↓reduceIte, withStrictOuterRecState_eq, id_eq,
            Bool.and_eq_true] at h
          exact h.1.1.1
        · have hk_b : (k' == 2942) = false := beq_false_of_ne hk'
          rw [hk_b] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases hw : wL.headD (0, 0, 0, 0, 0) with ⟨invK, cP, sqK, aX, bX⟩
          simp only [hw, withStrictNat_eq] at h
          rw [swarSumAbsCPS_eta, swarSumAbsCPS_eta] at h
          simp only [withStrictNat_eq] at h
          by_cases hk_le : k' + 1 ≤ 36
          · simp only [hk_le, ↓reduceIte, withStrictOuterRecState_eq] at h
            have hprev := ih_m (k' + 1) _ _ _ _ _ h
            simp only [Bool.and_eq_true] at hprev
            exact hprev.1.1.1.1
          · simp only [hk_le, ↓reduceIte, withStrictOuterRecState_eq] at h
            have hprev := ih_m (k' + 1) _ _ _ _ _ h
            simp only [Bool.and_eq_true] at hprev
            exact hprev.1.1.1.1
      · have hp_b : (k' % 2 == 0) = false := by simp [hp]
        rw [hp_b] at h
        simp only [Bool.false_eq_true, ↓reduceIte, withStrictNat_eq] at h
        rw [dotRowOuterCPS_eta] at h
        dsimp only at h
        simp only [withStrictNat_eq] at h
        rw [swarSumAbsCPS_eta] at h
        simp only [withStrictNat_eq] at h
        by_cases hk' : k' = 2942
        · omega_safe
        · have hk_b : (k' == 2942) = false := beq_false_of_ne hk'
          rw [hk_b] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          rcases hw : wL.headD (0, 0, 0, 0, 0) with ⟨invK, cP, sqK, aX, bX⟩
          simp only [hw, withStrictNat_eq] at h
          rw [swarSumAbsCPS_eta, swarSumAbsCPS_eta] at h
          simp only [withStrictNat_eq] at h
          by_cases hk_le : k' + 1 ≤ 36
          · simp only [hk_le, ↓reduceIte, withStrictOuterRecState_eq] at h
            have hprev := ih_m (k' + 1) _ _ _ _ _ h
            simp only [Bool.and_eq_true] at hprev
            exact hprev.1.1.1.1
          · simp only [hk_le, ↓reduceIte, withStrictOuterRecState_eq] at h
            have hprev := ih_m (k' + 1) _ _ _ _ _ h
            simp only [Bool.and_eq_true] at hprev
            exact hprev.1.1.1.1

lemma runOuterRecSteps_sound {stEnd : OuterRecState} (steps k : ℕ) (hk_end : k + steps ≤ 2943)
    (st : OuterRecState) (hinv : outerRecInvariant k st)
    (hsym : runSymSlice steps k st = true)
    (hres : runOuterRecSteps mkOuterRecContext steps k
      (outerScaleBrackets64.drop (k + 1)) (outerRecStepWitnesses.drop k)
      (uePackedRows36.drop ((k + 2) / 2)) (uoPackedRows36.drop ((k + 1) / 2)) st = stEnd)
    (hguard_end : stEnd.guardOk = true) :
    ∃ errSlice : ℕ → ℝ,
      (∀ i < steps, 0 ≤ errSlice i) ∧
      (∀ i < steps, ∀ s : ℝ,
        |condHermiteProfile (k + i + 1) (outerPeriodicShift s) -
          outerApproxProfile (k + i + 1) s| ≤ errSlice i) ∧
      ((st.sumSq64 : ℝ) + ∑ i ∈ Finset.range steps, (errSlice i * (2 : ℝ) ^ 64) ^ 2 ≤
        (stEnd.sumSq64 : ℝ)) ∧
      (k + steps = 2943 ∨ outerRecInvariant (k + steps) stEnd) := by
  induction steps generalizing k st with
  | zero =>
      simp only [runOuterRecSteps] at hres
      subst hres
      refine ⟨fun _ => 0, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ h => absurd h (Nat.not_lt_zero _), by simp, Or.inr (by simpa using hinv)⟩
  | succ steps ih =>
      -- Unpack 1 step of `runOuterRecSteps` and `runSymSlice`
      set ctx := mkOuterRecContext
      set sf : ℕ := 1 <<< 112
      set uAll := (st.currL + ctx.biasL) &&& ctx.maskL
      set uPos := uAll >>> (720 * 256)
      set rawPosSum := swarSumAbsCPS ctx.spec721 uPos (fun _ s => s)
      set c0U := uPos &&& ((1 <<< 256) - 1)
      set s0Neg : Bool := decide (c0U < 1 <<< 254)
      set c0Abs := if s0Neg then (1 <<< 254) - c0U else c0U - (1 <<< 254)
      set w1C := 2 * rawPosSum - c0Abs
      set posTwos := (uPos + ctx.mod721 - ctx.bias721) &&& ctx.mask721
      set scLo := ((outerScaleBrackets64.drop (k + 1)).headD (0, 0)).1
      set scHi := ((outerScaleBrackets64.drop (k + 1)).headD (0, 0)).2
      have hsc_b := outerScaleBrackets_bounds (j := k + 1) (by omega_safe)
      -- From `hsym`, `uAll` has `okLow`, `gPos`, `sumPos < 2^120`, and `symOk` (`even` or `odd`)
      have hsym_step := hsym
      unfold runSymSlice mkOuterSymCtxCPS at hsym_step
      simp only [checkOuterSymChunk, withStrictNat_eq, withStrictBool_eq] at hsym_step
      rw [swarSumAbsCPS_eta] at hsym_step
      simp only [withStrictNat_eq] at hsym_step
      -- `okLow && gPos && (sumPos < 2^120) && symOk = true`
      have hsym_ok :
          (uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1) == uAll) = true ∧
          (swarSumAbsCPS ctx.spec721 uPos (fun g _ => g)) = true ∧
          (rawPosSum < 1 <<< 120) ∧
          (if k % 2 == 0 then applyRevSteps256 mkRev2048Steps256 uAll == uAll
           else (uAll + applyRevSteps256 mkRev2048Steps256 uAll) ==
             repLimbMaskStrict 1441 256 (1 <<< 255)) = true := by
        -- Extract from `hsym_step`: if `!(okLow && ...)` then `false`
        by_contra hcon
        have hfalse : (let symCtx := mkOuterSymCtxCPS id
            let okLow := (uAll &&& symCtx.low255L) == uAll
            let gPos := swarSumAbsCPS symCtx.spec721 uPos (fun g _ => g)
            let symOk := if k % 2 == 0 then applyRevSteps256 symCtx.revSteps uAll == uAll
              else (uAll + applyRevSteps256 symCtx.revSteps uAll) == symCtx.twoBiasL
            okLow && gPos && (rawPosSum < 1 <<< 120) && symOk) = false := by
          simp only [Bool.and_eq_false_iff, Bool.not_eq_true, decide_eq_false_iff_not]
          tauto
        -- Contradicts `hsym_step = true`
        dsimp only [ctx, mkOuterRecContext, mkOuterSymCtxCPS, id_eq, uAll, uPos, rawPosSum] at hfalse hsym_step
        rw [hfalse] at hsym_step
        simp at hsym_step
      -- Bound `‖evalLaurentOuterC 720 uAll s‖ ≤ w1C / 2^112` and `errJ64` for `j = k + 1`
      have hnorm_uAll : ∀ s : ℝ, ‖evalLaurentOuterC 720 uAll s‖ ≤ (w1C : ℝ) / (2 : ℝ) ^ 112 := by
        intro s
        obtain ⟨_, hsum_pos⟩ := swarSumAbs_sound 721 256 254 10 uPos (by decide) (by decide)
          (by decide) (by decide) (by decide) (by
            have h := hsym_ok.2.1
            change (swarSumAbsCPS ctx.spec721 uPos (fun g s => (g, s))).1 = true at h
            exact h)
        have huAll_lt : uAll < 2 ^ (1441 * 256) := by
          dsimp only [uAll, ctx, mkOuterRecContext]
          rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
        have hc0_eq : (c0Abs : ℝ) = |(biasedLimbOuter uAll 720 : ℝ)| := by
          have h720 : natLimb 256 uAll 720 = c0U := by
            dsimp only [c0U, uPos, natLimb]
            rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
          dsimp only [c0Abs, s0Neg, biasedLimbOuter]
          rw [h720]
          split_ifs with hlt
          · simp only [decide_eq_true_eq] at hlt
            rw [Nat.cast_sub (le_of_lt hlt), Nat.shiftLeft_eq, one_mul,
              abs_of_nonpos (by push_cast; linarith)]
            push_cast; ring
          · simp only [decide_eq_true_eq, not_lt] at hlt
            rw [Nat.cast_sub hlt, Nat.shiftLeft_eq, one_mul,
              abs_of_nonneg (by push_cast; linarith)]
            push_cast; ring
        have hpos_limb : ∀ j < 721, biasedLimbOuter uPos j = biasedLimbOuter uAll (720 + j) := by
          intro j _
          dsimp only [biasedLimbOuter, uPos, natLimb]
          rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, show 720 * 256 + j * 256 = (720 + j) * 256 by ring]
        -- By symmetry, `|evalLaurentOuterC 720 uAll s| ≤ w1C / 2^112`
        have hsym_c := hsym_ok.2.2.2
        rcases Nat.mod_two_eq_zero_or_one k with hk_par | hk_par
        · simp only [hk_par, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hsym_c
          have hev := symOk_even_evalLaurentOuterC (u := uAll)
            (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
            rfl huAll_lt (by simpa [beq_iff_eq] using hsym_ok.1) hsym_c s
          rw [hev, Complex.norm_real, Real.norm_eq_abs]
          refine (abs_add_le _ _).trans ?_
          have h0 : |((biasedLimbOuter uAll 720 : ℝ) / (2 : ℝ) ^ 112)| =
              (c0Abs : ℝ) / (2 : ℝ) ^ 112 := by
            rw [abs_div, abs_of_nonneg (by positivity), hc0_eq]
          have htail : |∑ n ∈ Finset.Icc 1 720,
              (2 * (biasedLimbOuter uAll (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.cos ((n : ℝ) * (s / 4))| ≤
              ∑ n ∈ Finset.Icc 1 720,
                2 * ((biasedLimbOuter uPos n).natAbs : ℝ) / (2 : ℝ) ^ 112 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            rw [Finset.mem_Icc] at hn
            rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num),
              ← hpos_limb n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
          have hsum_split : (rawPosSum : ℝ) =
              (c0Abs : ℝ) + ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ) := by
            rw [← hsum_pos, Finset.sum_range_succ', Nat.cast_add, Nat.cast_sum]
            congr 1
            · rw [hpos_limb 0 (by decide), Nat.add_zero, ← Int.cast_abs, Int.abs_eq_natAbs] at hc0_eq
              exact_mod_cast (Nat.cast_injective (α := ℝ) hc0_eq.symm)
            · refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
              · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega_safe
              · intro a _ b _ h; omega_safe
              · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega_safe), by omega_safe⟩
              · intro n _; rfl
          have hw1C_eq : (w1C : ℝ) =
              (c0Abs : ℝ) + 2 * ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ) := by
            have hc0_le : c0Abs ≤ rawPosSum := by
              have : (c0Abs : ℝ) ≤ (rawPosSum : ℝ) := by
                rw [hsum_split]; linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.Icc 1 720) =>
                  (by positivity : (0 : ℝ) ≤ ((biasedLimbOuter uPos n).natAbs : ℝ)))]
              exact_mod_cast this
            dsimp only [w1C]
            rw [Nat.cast_sub (by omega_safe : c0Abs ≤ 2 * rawPosSum)]
            linarith
          rw [h0]; linarith [htail, hw1C_eq, show (∑ n ∈ Finset.Icc 1 720,
            2 * ((biasedLimbOuter uPos n).natAbs : ℝ) / (2 : ℝ) ^ 112) =
            (2 * ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ)) / (2 : ℝ) ^ 112 by
            rw [← Finset.sum_div, ← Finset.mul_sum]]
        · simp only [hk_par, show (1 == 0) = false from rfl, ↓reduceIte, beq_iff_eq] at hsym_c
          have hod := symOk_odd_evalLaurentOuterC (u := uAll)
            (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
            (twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255))
            rfl rfl huAll_lt (by simpa [beq_iff_eq] using hsym_ok.1) hsym_c s
          rw [hod, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          have htail : |∑ n ∈ Finset.Icc 1 720,
              (2 * (biasedLimbOuter uAll (720 + n) : ℝ) / (2 : ℝ) ^ 112) *
                Real.sin ((n : ℝ) * (s / 4))| ≤
              ∑ n ∈ Finset.Icc 1 720,
                2 * ((biasedLimbOuter uPos n).natAbs : ℝ) / (2 : ℝ) ^ 112 := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            rw [Finset.mem_Icc] at hn
            rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (by positivity), abs_of_nonneg (by norm_num),
              ← hpos_limb n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs]
            exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
          have hsum_le : (2 * ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ)) ≤
              (w1C : ℝ) := by
            have hsum_split : (rawPosSum : ℝ) =
                (c0Abs : ℝ) + ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ) := by
              rw [← hsum_pos, Finset.sum_range_succ', Nat.cast_add, Nat.cast_sum]
              congr 1
              · rw [hpos_limb 0 (by decide), Nat.add_zero, ← Int.cast_abs, Int.abs_eq_natAbs] at hc0_eq
                exact_mod_cast (Nat.cast_injective (α := ℝ) hc0_eq.symm)
              · refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
                · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega_safe
                · intro a _ b _ h; omega_safe
                · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega_safe), by omega_safe⟩
                · intro n _; rfl
            have hc0_le : c0Abs ≤ rawPosSum := by
              have : (c0Abs : ℝ) ≤ (rawPosSum : ℝ) := by
                rw [hsum_split]; linarith [Finset.sum_nonneg (fun n (_ : n ∈ Finset.Icc 1 720) =>
                  (by positivity : (0 : ℝ) ≤ ((biasedLimbOuter uPos n).natAbs : ℝ)))]
              exact_mod_cast this
            dsimp only [w1C]; rw [Nat.cast_sub (by omega_safe : c0Abs ≤ 2 * rawPosSum)]; linarith
          calc _ ≤ _ := htail
            _ = (2 * ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uPos n).natAbs : ℝ)) / (2 : ℝ) ^ 112 := by
                rw [← Finset.sum_div, ← Finset.mul_sum]
            _ ≤ (w1C : ℝ) / (2 : ℝ) ^ 112 := by gcongr
      -- Bound `errJ64` for `condHermiteProfile (k + 1) (outerPeriodicShift s) - outerApproxProfile (k + 1) s`
      set scaledPos :=
        if k % 2 == 0 then
          let adj0 := if s0Neg then c0Abs * scLo else ctx.mod721 - ((c0Abs * scLo) &&& ctx.mask721)
          ((posTwos * (2 * scLo)) + adj0) &&& ctx.mask721
        else
          let negSc := (ctx.mod721 - ((posTwos * (2 * scLo)) &&& ctx.mask721)) &&& ctx.mask721
          let adj0 := if s0Neg then ctx.mod721 - ((2 * c0Abs * scLo) &&& ctx.mask721) else 2 * c0Abs * scLo
          (negSc + adj0) &&& ctx.mask721
      set uRow36 := if k % 2 == 0 then (uoPackedRows36.drop ((k + 1) / 2)).headD 0
                    else (uePackedRows36.drop ((k + 2) / 2)).headD 0
      set vRows80 := if k % 2 == 0 then ctx.voRows80 else ctx.veRows80
      set gDotRes := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
        ctx.exp80To256 uRow36 vRows80 (fun g r => (g, r))
      set gScaled := gDotRes.2
      set diffTwos := (scaledPos + (ctx.mod721 - gScaled)) &&& ctx.mask721
      set uDiff := (diffTwos + ctx.bias721) &&& ctx.mask721
      set svdTail176 := swarSumAbsCPS ctx.spec721 uDiff (fun _ s => s)
      set errJ64 := (st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 + sf - 1) >>> 112
      have herrJ_bound : ∀ s : ℝ,
          |condHermiteProfile (k + 1) (outerPeriodicShift s) - outerApproxProfile (k + 1) s| ≤
            (errJ64 : ℝ) / (2 : ℝ) ^ 64 := by
        intro s
        have hcond_eq : condHermiteProfile (k + 1) (outerPeriodicShift s) =
            (-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) *
              (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s)) := by
          rw [condHermiteProfile_succ_eq_hermiteWave]
          unfold hermiteWave gaussianPDFReal
          have hsq : 2 / √((k + 1 : ℕ) : ℝ) * (√(2 * π))⁻¹ = √(2 / (π * ((k + 1 : ℕ) : ℝ))) := by
            have h2pos : (0 : ℝ) < 2 := by norm_num
            have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            rw [Real.sqrt_div h2pos.le, Real.sqrt_mul h2pos.le, Real.sqrt_mul Real.pi_pos.le,
                show (2 : ℝ) = √2 * √2 from (Real.mul_self_sqrt h2pos.le).symm]
            field_simp [ne_of_gt (Real.sqrt_pos.mpr h2pos), ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos),
              ne_of_gt (Real.sqrt_pos.mpr hkp1_pos)]
          linarith [show (2 * (-1 : ℝ) ^ k / √((k + 1 : ℕ) : ℝ)) *
              ((√(2 * π))⁻¹ * Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                normHermite k (outerPeriodicShift s)) =
              (-1 : ℝ) ^ k * (2 / √((k + 1 : ℕ) : ℝ) * (√(2 * π))⁻¹) *
                (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s)) by ring]
        -- Extract `gDotOk` and `gOkDiff` from `hres` and `hguard_end`
        have hg_step : gDotRes.1 = true ∧
            (swarSumAbsCPS ctx.spec721 uDiff (fun g _ => g)) = true := by
          clear ih
          have h1 := hres
          have hsc_hd : (outerScaleBrackets64.drop (k + 1)).headD (0, 0) = (scLo, scHi) :=
            (Prod.mk.eta).symm
          unfold runOuterRecSteps at h1
          simp only [withStrictNat_eq, withStrictBool_eq] at h1
          rw [swarSumAbsCPS_eta] at h1
          simp only [hsc_hd, withStrictNat_eq] at h1
          rcases Nat.mod_two_eq_zero_or_one k with hp | hp
          · have hp_b : (k % 2 == 0) = true := by simp [hp]
            rw [hp_b, if_pos rfl] at h1
            simp only [withStrictNat_eq] at h1
            rw [dotRowOuterCPS_eta] at h1
            dsimp only at h1
            simp only [withStrictNat_eq] at h1
            rw [swarSumAbsCPS_eta] at h1
            simp only [withStrictNat_eq] at h1
            by_cases hk2942' : k = 2942
            · subst hk2942'
              have hsteps0' : steps = 0 := by omega_safe
              subst hsteps0'
              simp only [beq_self_eq_true, ↓reduceIte, withStrictOuterRecState_eq, id_eq] at h1
              have hg_end := hguard_end
              rw [← h1] at hg_end
              simp only [Bool.and_eq_true] at hg_end
              refine ⟨?_, ?_⟩
              · dsimp only [gDotRes, uRow36, vRows80, ctx]
                simp only [hp_b, ↓reduceIte]
                exact hg_end.1.2
              · dsimp only [uDiff, diffTwos, gScaled, gDotRes, uRow36, vRows80, scaledPos,
                  posTwos, w1C, c0Abs, s0Neg, c0U, rawPosSum, uPos, uAll, ctx]
                simp only [hp_b, decide_eq_true_eq, ↓reduceIte]
                exact hg_end.2
            · have hk_b : (k == 2942) = false := beq_false_of_ne hk2942'
              rw [hk_b] at h1
              simp only [Bool.false_eq_true, ↓reduceIte] at h1
              rcases hw : (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0) with
                ⟨invK, cP, sqK, aX, bX⟩
              simp only [hw, withStrictNat_eq] at h1
              rw [swarSumAbsCPS_eta, swarSumAbsCPS_eta] at h1
              simp only [withStrictNat_eq] at h1
              by_cases hk_le : k + 1 ≤ 36 <;>
              · simp only [hk_le, ↓reduceIte, withStrictOuterRecState_eq] at h1
                have hst' := runOuterRecSteps_guardOk_mono ctx steps (k + 1) _ _ _ _ _
                  (by rw [h1]; exact hguard_end)
                simp only [Bool.and_eq_true] at hst'
                refine ⟨?_, ?_⟩
                · dsimp only [gDotRes, uRow36, vRows80, ctx]
                  simp only [hp_b, ↓reduceIte]
                  exact hst'.1.1.2
                · dsimp only [uDiff, diffTwos, gScaled, gDotRes, uRow36, vRows80, scaledPos,
                    posTwos, w1C, c0Abs, s0Neg, c0U, rawPosSum, uPos, uAll, ctx]
                  simp only [hp_b, decide_eq_true_eq, ↓reduceIte]
                  exact hst'.1.2
          · have hp_b : (k % 2 == 0) = false := by simp [hp]
            rw [hp_b] at h1
            simp only [Bool.false_eq_true, ↓reduceIte, withStrictNat_eq] at h1
            rw [dotRowOuterCPS_eta] at h1
            dsimp only at h1
            simp only [withStrictNat_eq] at h1
            rw [swarSumAbsCPS_eta] at h1
            simp only [withStrictNat_eq] at h1
            have hk2942' : k ≠ 2942 := by omega_safe
            have hk_b : (k == 2942) = false := beq_false_of_ne hk2942'
            rw [hk_b] at h1
            simp only [Bool.false_eq_true, ↓reduceIte] at h1
            rcases hw : (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0) with
              ⟨invK, cP, sqK, aX, bX⟩
            simp only [hw, withStrictNat_eq] at h1
            rw [swarSumAbsCPS_eta, swarSumAbsCPS_eta] at h1
            simp only [withStrictNat_eq] at h1
            by_cases hk_le : k + 1 ≤ 36 <;>
            · simp only [hk_le, ↓reduceIte, withStrictOuterRecState_eq] at h1
              have hst' := runOuterRecSteps_guardOk_mono ctx steps (k + 1) _ _ _ _ _
                (by rw [h1]; exact hguard_end)
              simp only [Bool.and_eq_true] at hst'
              refine ⟨?_, ?_⟩
              · dsimp only [gDotRes, uRow36, vRows80, ctx]
                simp only [hp_b, Bool.false_eq_true, ↓reduceIte]
                exact hst'.1.1.2
              · dsimp only [uDiff, diffTwos, gScaled, gDotRes, uRow36, vRows80, scaledPos,
                  posTwos, w1C, c0Abs, s0Neg, c0U, rawPosSum, uPos, uAll, ctx]
                simp only [hp_b, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
                exact hst'.1.2
        -- Apply `dotRowToScaledOuter_coeff` and `swarSumAbs_sound` + `symOk_even/odd`
        have huAll_lt : uAll < 2 ^ (1441 * 256) := by
          dsimp only [uAll, ctx, mkOuterRecContext]
          rw [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
        have hpos_limb : ∀ j < 721, biasedLimbOuter uPos j = biasedLimbOuter uAll (720 + j) := by
          intro j _
          dsimp only [biasedLimbOuter, uPos, natLimb]
          rw [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add, show 720 * 256 + j * 256 = (720 + j) * 256 by ring]
        have hsc_diff : |√(2 / (π * ((k + 1 : ℕ) : ℝ))) - (scLo : ℝ) / (2 : ℝ) ^ 64| ≤
            ((scHi - scLo : ℕ) : ℝ) / (2 : ℝ) ^ 64 := by
          have h1 := hsc_b.1
          have h2 := hsc_b.2.1
          have h3 := hsc_b.2.2
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h2 h3
          rw [Nat.cast_sub (le_of_lt h1), abs_of_nonneg (by linarith)]
          linarith
        have hsc_hi : √(2 / (π * ((k + 1 : ℕ) : ℝ))) ≤ (scHi : ℝ) / (2 : ℝ) ^ 64 := by
          have h3 := hsc_b.2.2
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h3
          exact h3
        -- Bound `|(scLo / 2^64) * realWave - outerApproxProfile (k + 1) s| ≤ svdTail176 / 2^176`
        have htranspose : checkRows36MatchCols (if k % 2 == 0 then voPackedRows36 else vePackedRows36)
            (if k % 2 == 0 then voPackedCols36 else vePackedCols36) = true := by
          rcases Nat.mod_two_eq_zero_or_one k with hp | hp
          · simp [hp, outerTransposeVo_ok]
          · simp [hp, outerTransposeVe_ok]
        have hdot := dotRowToScaledOuter_coeff uRow36
          (if k % 2 == 0 then voPackedRows36 else vePackedRows36)
          (if k % 2 == 0 then voPackedCols36 else vePackedCols36)
          htranspose gDotRes rfl hg_step.1
        obtain ⟨_, hsvd_sum⟩ := swarSumAbs_sound 721 256 254 10 uDiff (by decide) (by decide)
          (by decide) (by decide) (by decide) (by
            have h := hg_step.2
            change (swarSumAbsCPS ctx.spec721 uDiff (fun g s => (g, s))).1 = true at h
            exact h)
        -- Assemble `|(condHermiteProfile (k + 1) u - outerApproxProfile (k + 1) s)| ≤ errJ64 / 2^64`
        have hwave_err : |outerSignedErr k st.currL s| ≤ (st.dCurr : ℝ) / (2 : ℝ) ^ 112 :=
          (hinv.2.2.2.2 s).1
        have hcurr_err_le : |(-1 : ℝ) ^ k *
            (if k % 2 = 0 then (evalLaurentOuterC 720 uAll s).re else (evalLaurentOuterC 720 uAll s).im) -
            (-1 : ℝ) ^ k * (Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s))| ≤
            (st.dCurr : ℝ) / (2 : ℝ) ^ 112 := by
          rw [← mul_sub, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          exact hwave_err
        have hreal_norm : |(-1 : ℝ) ^ k *
            (if k % 2 = 0 then (evalLaurentOuterC 720 uAll s).re else (evalLaurentOuterC 720 uAll s).im)| ≤
            (w1C : ℝ) / (2 : ℝ) ^ 112 := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          split_ifs
          · exact (Complex.abs_re_le_norm _).trans (hnorm_uAll s)
          · exact (Complex.abs_im_le_norm _).trans (hnorm_uAll s)
        have hsvd_bound : |(scLo : ℝ) / (2 : ℝ) ^ 64 * ((-1 : ℝ) ^ k *
            (if k % 2 = 0 then (evalLaurentOuterC 720 uAll s).re else (evalLaurentOuterC 720 uAll s).im)) -
            outerApproxProfile (k + 1) s| ≤ (svdTail176 : ℝ) / (2 : ℝ) ^ 176 := by
          obtain ⟨_, hsum_pos⟩ := swarSumAbs_sound 721 256 254 10 uPos (by decide) (by decide)
            (by decide) (by decide) (by decide) (by
              have h := hsym_ok.2.1
              change (swarSumAbsCPS ctx.spec721 uPos (fun g s => (g, s))).1 = true at h
              exact h)
          have huPos_lt : uPos < 2 ^ (721 * 256) := by
            dsimp only [uPos]
            rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
            exact huAll_lt
          have hmod721_eq : ctx.mod721 = 2 ^ (721 * 256) := by
            dsimp only [ctx, mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
          have hmask721_eq : ctx.mask721 = 2 ^ (721 * 256) - 1 := by
            dsimp only [ctx, mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
          have hbias721_eq : ctx.bias721 = ∑ n ∈ Finset.range 721, (2 ^ 254) * (2 ^ 256) ^ n := by
            dsimp only [ctx, mkOuterRecContext]
            rw [repLimbMaskStrict_eq, show (1 <<< 254 : ℕ) = 2 ^ 254 by decide]
            exact repLimbMask_eq_sum 721 256 (2 ^ 254) (by decide) (by decide)
          have hbias721_lt : ctx.bias721 < 2 ^ (721 * 256) := by
            rw [hbias721_eq]; exact sum_lt_pow_mul 256 721 _ (fun _ _ => by decide)
          have hposTwos_mod : ((posTwos : ℤ)) ≡
              ∑ n ∈ Finset.range 721, biasedLimbOuter uPos n * ((2 ^ 256 : ℕ) : ℤ) ^ n
              [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
            have hsub : posTwos = (uPos + 2 ^ (721 * 256) - ctx.bias721) % 2 ^ (721 * 256) := by
              dsimp only [posTwos]; rw [hmod721_eq, hmask721_eq, nat_and_two_pow_sub_one]
            rw [hsub, Int.natCast_emod]
            refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
            have h1 : ((uPos + 2 ^ (721 * 256) - ctx.bias721 : ℕ) : ℤ) =
                ((uPos : ℤ) - (ctx.bias721 : ℤ)) + ((2 ^ (721 * 256) : ℕ) : ℤ) := by
              rw [Nat.cast_sub (le_trans (le_of_lt hbias721_lt) (Nat.le_add_left _ _)), Nat.cast_add]; ring
            rw [h1]
            have h2 : (uPos : ℤ) - (ctx.bias721 : ℤ) =
                ∑ n ∈ Finset.range 721, biasedLimbOuter uPos n * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
              have hu_eq : (uPos : ℤ) =
                  ∑ n ∈ Finset.range 721, (natLimb 256 uPos n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
                exact_mod_cast nat_eq_sum_natLimb 256 721 uPos huPos_lt
              rw [hu_eq, hbias721_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun n _ => by dsimp only [biasedLimbOuter]; push_cast; ring
            rw [h2]
            exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
          have hc0_signed : biasedLimbOuter uPos 0 = if s0Neg then -(c0Abs : ℤ) else (c0Abs : ℤ) := by
            have h0 : natLimb 256 uPos 0 = c0U := by
              dsimp only [c0U, natLimb]; simp [Nat.shiftLeft_eq]
            dsimp only [biasedLimbOuter, c0Abs, s0Neg]; rw [h0]
            split_ifs with hlt
            · simp only [decide_eq_true_eq, Nat.shiftLeft_eq, one_mul] at hlt ⊢; omega_safe
            · simp only [decide_eq_true_eq, not_lt, Nat.shiftLeft_eq, one_mul] at hlt ⊢; omega_safe
          have hscLo_lt : scLo < 2 ^ 65 := by
            have h2 := hsc_b.2.1
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at h2
            have hle1 : √(2 / (π * ((k + 1 : ℕ) : ℝ))) ≤ 1 := by
              rw [← Real.sqrt_one]
              refine Real.sqrt_le_sqrt ?_
              have hpi : (3 : ℝ) < π := Real.pi_gt_three
              have hkp1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
              rw [div_le_one (by positivity)]
              nlinarith
            have hlt_r : (scLo : ℝ) < (2 : ℝ) ^ 65 := by
              have : (scLo : ℝ) ≤ (2 : ℝ) ^ 64 := by
                rw [div_le_iff₀ (by positivity)] at h2; linarith
              linarith [show (2 : ℝ) ^ 64 < (2 : ℝ) ^ 65 by norm_num]
            exact_mod_cast hlt_r
          set cols := if k % 2 == 0 then voPackedCols36 else vePackedCols36
          set gCoeff : ℕ → ℤ := fun n =>
            if n < 633 then (∑ q ∈ Finset.range 104,
              packed36Coeff uRow36 q * packed36Coeff (cols.getD n 0) q) * (2 ^ 112 : ℤ)
            else 0
          set sLimb : ℕ → ℤ := fun n =>
            if k % 2 == 0 then
              if n = 0 then (scLo : ℤ) * biasedLimbOuter uPos 0
              else 2 * (scLo : ℤ) * biasedLimbOuter uPos n
            else
              if n = 0 then 0 else -(2 * (scLo : ℤ) * biasedLimbOuter uPos n)
          set dLimb : ℕ → ℤ := fun n => sLimb n - gCoeff n
          have hscaledPos_mod : ((scaledPos : ℤ)) ≡
              ∑ n ∈ Finset.range 721, sLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n
              [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
            rcases Nat.mod_two_eq_zero_or_one k with hp | hp
            · have hp_b : (k % 2 == 0) = true := by simp [hp]
              dsimp only [scaledPos]; rw [hp_b, if_pos rfl, hmask721_eq, nat_and_two_pow_sub_one, Int.natCast_emod]
              refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
              push_cast
              have hadj : ((if s0Neg = true then c0Abs * scLo
                  else ctx.mod721 - ((c0Abs * scLo) &&& ctx.mask721) : ℕ) : ℤ) ≡
                  -((scLo : ℤ) * biasedLimbOuter uPos 0) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                rw [hc0_signed]
                cases hs0 : s0Neg
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [hmod721_eq, hmask721_eq, nat_and_two_pow_sub_one]
                  have hlt : (c0Abs * scLo) % 2 ^ (721 * 256) < 2 ^ (721 * 256) :=
                    Nat.mod_lt _ (by positivity)
                  rw [Nat.cast_sub hlt.le, Int.natCast_emod]
                  refine Int.ModEq.trans (Int.ModEq.sub (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
                    (Int.mod_modEq _ _)) ?_
                  push_cast; exact Int.ModEq.of_eq (by ring)
                · simp only [↓reduceIte]; push_cast; exact Int.ModEq.of_eq (by ring)
              have hmul : (posTwos : ℤ) * (2 * (scLo : ℤ)) ≡
                  (∑ n ∈ Finset.range 721, biasedLimbOuter uPos n * ((2 ^ 256 : ℕ) : ℤ) ^ n) *
                    (2 * (scLo : ℤ)) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] :=
                Int.ModEq.mul_right _ hposTwos_mod
              refine (hmul.add hadj).trans (Int.ModEq.of_eq ?_)
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              simp only [sLimb, hp_b, ↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one]
              rw [Finset.sum_mul]
              have htail_eq :
                  (∑ x ∈ Finset.range 720,
                    biasedLimbOuter uPos (x + 1) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1) * (2 * (scLo : ℤ))) =
                  (∑ x ∈ Finset.range 720,
                    2 * (scLo : ℤ) * biasedLimbOuter uPos (x + 1) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1)) :=
                Finset.sum_congr rfl fun x _ => by ring
              rw [add_mul, htail_eq]; ring
            · have hp_b : (k % 2 == 0) = false := by simp [hp]
              dsimp only [scaledPos]; rw [hp_b]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hmask721_eq, nat_and_two_pow_sub_one, Int.natCast_emod]
              refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
              rw [Nat.cast_add]
              have hnegSc : (((ctx.mod721 - ((posTwos * (2 * scLo)) &&& ctx.mask721)) &&&
                  ((2 ^ (721 * 256) : ℕ) - 1) : ℕ) : ℤ) ≡
                  -((∑ n ∈ Finset.range 721, biasedLimbOuter uPos n * ((2 ^ 256 : ℕ) : ℤ) ^ n) *
                    (2 * (scLo : ℤ))) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                rw [nat_and_two_pow_sub_one, hmod721_eq, hmask721_eq, nat_and_two_pow_sub_one, Int.natCast_emod]
                refine Int.ModEq.trans (Int.mod_modEq _ _) ?_
                have hlt : (posTwos * (2 * scLo)) % 2 ^ (721 * 256) < 2 ^ (721 * 256) :=
                  Nat.mod_lt _ (by positivity)
                rw [Nat.cast_sub hlt.le, Int.natCast_emod]
                refine Int.ModEq.trans (Int.ModEq.sub (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
                  (Int.mod_modEq _ _)) ?_
                push_cast
                simpa [zero_sub] using (Int.ModEq.mul_right (2 * (scLo : ℤ)) hposTwos_mod).neg
              have hadj : ((if s0Neg = true then ctx.mod721 - ((2 * c0Abs * scLo) &&& ctx.mask721)
                  else 2 * c0Abs * scLo : ℕ) : ℤ) ≡
                  2 * (scLo : ℤ) * biasedLimbOuter uPos 0 [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                rw [hc0_signed]
                cases hs0 : s0Neg
                · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; exact Int.ModEq.of_eq (by ring)
                · simp only [↓reduceIte]
                  rw [hmod721_eq, hmask721_eq, nat_and_two_pow_sub_one]
                  have hlt : (2 * c0Abs * scLo) % 2 ^ (721 * 256) < 2 ^ (721 * 256) :=
                    Nat.mod_lt _ (by positivity)
                  rw [Nat.cast_sub hlt.le, Int.natCast_emod]
                  refine Int.ModEq.trans (Int.ModEq.sub (Int.modEq_zero_iff_dvd.mpr dvd_rfl)
                    (Int.mod_modEq _ _)) ?_
                  push_cast; exact Int.ModEq.of_eq (by ring)
              refine (hnegSc.add hadj).trans (Int.ModEq.of_eq ?_)
              rw [Finset.sum_range_succ', Finset.sum_range_succ']
              simp only [sLimb, hp_b, Bool.false_eq_true, ↓reduceIte, Nat.succ_ne_zero, pow_zero, mul_one]
              rw [add_mul, Finset.sum_mul, neg_add, ← Finset.sum_neg_distrib]
              have htail_eq :
                  (∑ x ∈ Finset.range 720,
                    -(biasedLimbOuter uPos (x + 1) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1) * (2 * (scLo : ℤ)))) =
                  (∑ x ∈ Finset.range 720,
                    -(2 * (scLo : ℤ) * biasedLimbOuter uPos (x + 1)) * ((2 ^ 256 : ℕ) : ℤ) ^ (x + 1)) :=
                Finset.sum_congr rfl fun x _ => by ring
              rw [htail_eq]; ring
          have hg_mod : ((gScaled : ℤ)) ≡
              ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n
              [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
            have hvRows_eq : vRows80 =
                buildPackedVRowsBiased80 (if k % 2 == 0 then voPackedRows36 else vePackedRows36) := by
              dsimp only [vRows80, ctx, mkOuterRecContext]; split_ifs <;> rfl
            have hdot' : ∀ n < 721,
                biasedLimbOuter ((gScaled + ctx.bias721) &&& ctx.mask721) n = gCoeff n := by
              intro n hn
              have hd := dotRowToScaledOuter_coeff uRow36
                (if k % 2 == 0 then voPackedRows36 else vePackedRows36) cols
                htranspose gDotRes (by dsimp only [gDotRes]; rw [← hvRows_eq]) hg_step.1 n hn
              exact hd
            have hlt : (gScaled + ctx.bias721) &&& ctx.mask721 < 2 ^ (721 * 256) := by
              rw [hmask721_eq, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
            have h1 : (((gScaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) - (ctx.bias721 : ℤ) =
                ∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n := by
              have hsum : (((gScaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) =
                  ∑ n ∈ Finset.range 721,
                    (natLimb 256 ((gScaled + ctx.bias721) &&& ctx.mask721) n : ℤ) *
                      ((2 ^ 256 : ℕ) : ℤ) ^ n := by
                exact_mod_cast nat_eq_sum_natLimb 256 721 _ hlt
              rw [hsum, hbias721_eq, Nat.cast_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.mem_range] at hn
              have hc := hdot' n hn
              dsimp only [biasedLimbOuter] at hc; push_cast at hc ⊢
              linear_combination ((2 ^ 256 : ℕ) : ℤ) ^ n * hc
            rw [← h1]
            have h2 : (((gScaled + ctx.bias721) &&& ctx.mask721 : ℕ) : ℤ) ≡
                (gScaled : ℤ) + (ctx.bias721 : ℤ) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              rw [hmask721_eq, nat_and_two_pow_sub_one, Int.natCast_emod]
              simpa [Nat.cast_add] using Int.mod_modEq ((gScaled + ctx.bias721 : ℕ) : ℤ)
                ((2 ^ (721 * 256) : ℕ) : ℤ)
            simpa using (h2.sub_right (ctx.bias721 : ℤ)).symm
          have hd_bound : ∀ n < 721, |dLimb n| < (2 ^ 254 : ℤ) := by
            intro n hn
            have hc_le : |biasedLimbOuter uPos n| ≤ (rawPosSum : ℤ) := by
              rw [← hsum_pos, Nat.cast_sum]
              have h1 : (biasedLimbOuter uPos n).natAbs ≤
                  ∑ j ∈ Finset.range 721, (biasedLimbOuter uPos j).natAbs :=
                Finset.single_le_sum (f := fun j => (biasedLimbOuter uPos j).natAbs)
                  (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hn)
              rw [Int.abs_eq_natAbs]; exact_mod_cast h1
            have hs_le : |sLimb n| ≤ 2 * (2 ^ 65 : ℤ) * (2 ^ 120 : ℤ) := by
              have hraw_lt : (rawPosSum : ℤ) < 2 ^ 120 := by
                have := hsym_ok.2.2.1; rw [Nat.shiftLeft_eq, one_mul] at this; exact_mod_cast this
              have hsc_z : (scLo : ℤ) < 2 ^ 65 := by exact_mod_cast hscLo_lt
              dsimp only [sLimb]
              split_ifs <;> simp only [abs_zero, abs_neg, abs_mul]
              · rw [abs_of_nonneg (by positivity)]; nlinarith [abs_nonneg (biasedLimbOuter uPos 0)]
              · rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
                nlinarith [abs_nonneg (biasedLimbOuter uPos n)]
              · positivity
              · rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)]
                nlinarith [abs_nonneg (biasedLimbOuter uPos n)]
            have hg_le : |gCoeff n| ≤ 104 * (2 ^ 35 * 2 ^ 35) * 2 ^ 112 := by
              dsimp only [gCoeff]
              split_ifs
              · rw [abs_mul, abs_of_nonneg (by positivity)]
                have hsum : |∑ q ∈ Finset.range 104,
                    packed36Coeff uRow36 q * packed36Coeff (cols.getD n 0) q| ≤
                    104 * (2 ^ 35 * 2 ^ 35) := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                  have hterm : ∀ q ∈ Finset.range 104,
                      |packed36Coeff uRow36 q * packed36Coeff (cols.getD n 0) q| ≤
                        (2 ^ 35 * 2 ^ 35 : ℤ) := by
                    intro q _
                    rw [abs_mul]
                    have hb1 : |packed36Coeff uRow36 q| ≤ (2 ^ 35 : ℤ) := by
                      rw [packedCoeff_eq_natLimb, abs_le]; have := natLimb_lt 36 uRow36 q; omega_safe
                    have hb2 : |packed36Coeff (cols.getD n 0) q| ≤ (2 ^ 35 : ℤ) := by
                      rw [packedCoeff_eq_natLimb, abs_le]; have := natLimb_lt 36 (cols.getD n 0) q; omega_safe
                    exact mul_le_mul hb1 hb2 (abs_nonneg _) (by positivity)
                  exact (Finset.sum_le_sum hterm).trans (by simp)
                gcongr
              · simp; positivity
            have h2 := abs_sub (sLimb n) (gCoeff n)
            dsimp only [dLimb]
            linarith [show (2 * (2 ^ 65 : ℤ) * 2 ^ 120 + 104 * (2 ^ 35 * 2 ^ 35) * 2 ^ 112 : ℤ) <
              2 ^ 254 by norm_num]
          have huDiff_limbs : ∀ n < 721, biasedLimbOuter uDiff n = dLimb n := by
            set cVal : ℕ → ℕ := fun n => (dLimb n + (2 ^ 254 : ℤ)).toNat
            have hc_lt : ∀ n < 721, cVal n < 2 ^ 256 := by
              intro n hn; have := abs_lt.mp (hd_bound n hn); dsimp only [cVal]; omega_safe
            have htarget_lt : ∑ n ∈ Finset.range 721, cVal n * (2 ^ 256) ^ n < 2 ^ (721 * 256) :=
              sum_lt_pow_mul 256 721 cVal hc_lt
            have hsum_eq : (∑ n ∈ Finset.range 721, (cVal n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n) =
                (∑ n ∈ Finset.range 721, dLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (ctx.bias721 : ℤ) := by
              rw [hbias721_eq, Nat.cast_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.mem_range] at hn; have := abs_lt.mp (hd_bound n hn)
              dsimp only [cVal]; rw [Int.toNat_of_nonneg (by omega_safe)]; push_cast; ring
            have hg_lt : gScaled ≤ ctx.mod721 := by
              rw [hmod721_eq]; exact le_of_lt (dotRowToScaledOuterCPS_lt uRow36 vRows80)
            have huDiff_mod : ((uDiff : ℤ)) ≡
                ∑ n ∈ Finset.range 721, (cVal n : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ n
                [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
              have hu_eq : (uDiff : ℤ) ≡
                  ((scaledPos : ℤ) + (ctx.mod721 : ℤ) - (gScaled : ℤ) + (ctx.bias721 : ℤ))
                  [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                have h1 : uDiff = ((scaledPos + (ctx.mod721 - gScaled)) % 2 ^ (721 * 256) + ctx.bias721) %
                    2 ^ (721 * 256) := by
                  dsimp only [uDiff, diffTwos]; rw [hmask721_eq, nat_and_two_pow_sub_one, nat_and_two_pow_sub_one]
                rw [h1, Int.natCast_emod, Nat.cast_add, Int.natCast_emod, Nat.cast_add, Nat.cast_sub hg_lt]
                exact Int.ModEq.trans (Int.mod_modEq _ _) (Int.ModEq.add_right _ (Int.mod_modEq _ _))
              have hmod_zero : ((ctx.mod721 : ℤ)) ≡ 0 [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                rw [hmod721_eq]; exact Int.modEq_zero_iff_dvd.mpr dvd_rfl
              have h0 : (scaledPos : ℤ) + (ctx.mod721 : ℤ) - (gScaled : ℤ) + (ctx.bias721 : ℤ) ≡
                  (∑ n ∈ Finset.range 721, sLimb n * ((2 ^ 256 : ℕ) : ℤ) ^ n) -
                  (∑ n ∈ Finset.range 721, gCoeff n * ((2 ^ 256 : ℕ) : ℤ) ^ n) + (ctx.bias721 : ℤ)
                  [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
                simpa [sub_eq_add_neg, add_assoc] using
                  ((hscaledPos_mod.add hmod_zero).sub hg_mod).add_right (ctx.bias721 : ℤ)
              refine hu_eq.trans (h0.trans ?_)
              rw [hsum_eq, ← Finset.sum_sub_distrib]
              exact Int.ModEq.of_eq (by rfl)
            have huDiff_lt : uDiff < 2 ^ (721 * 256) := by
              dsimp only [uDiff]; rw [hmask721_eq, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
            have huDiff_eq : uDiff = ∑ n ∈ Finset.range 721, cVal n * (2 ^ 256) ^ n :=
              nat_eq_of_zmodEq_lt huDiff_mod huDiff_lt htarget_lt
            intro n hn
            rw [biasedLimbOuter, huDiff_eq, natLimb_sum_of_lt 256 721 cVal hc_lt n hn]
            have := abs_lt.mp (hd_bound n hn); dsimp only [cVal]; rw [Int.toNat_of_nonneg (by omega_safe)]; ring
          -- Now evaluate `(scLo / 2^64) * ((-1)^k * wave) - outerApproxProfile (k + 1) s` by parity of `k`
          have hsym_c := hsym_ok.2.2.2
          rcases Nat.mod_two_eq_zero_or_one k with hp | hp
          · have hp_b : (k % 2 == 0) = true := by simp [hp]
            have hkp1_mod : (k + 1) % 2 = 1 := by omega_safe
            have hpow_even : (-1 : ℝ) ^ k = 1 := by
              obtain ⟨m, rfl⟩ : 2 ∣ k := Nat.dvd_of_mod_eq_zero hp
              rw [pow_mul]; norm_num
            simp only [hp, hp_b, ↓reduceIte, beq_iff_eq] at hsym_c ⊢
            rw [hpow_even, one_mul]
            have hev := symOk_even_evalLaurentOuterC (u := uAll)
              (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
              rfl huAll_lt (by simpa [beq_iff_eq] using hsym_ok.1) hsym_c s
            have hre : (evalLaurentOuterC 720 uAll s).re =
                (biasedLimbOuter uPos 0 : ℝ) / (2 : ℝ) ^ 112 +
                ∑ n ∈ Finset.Icc 1 720,
                  (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112) *
                    Real.cos ((n : ℝ) * (s / 4)) := by
              rw [hev, Complex.ofReal_re, ← hpos_limb 0 (by decide)]
              congr 1; refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.mem_Icc] at hn; rw [hpos_limb n (by omega_safe)]
            have houter_eq : outerApproxProfile (k + 1) s =
                outerOddMatrix ((k + 1) / 2) 0 +
                ∑ n ∈ Finset.Icc 1 632,
                  outerOddMatrix ((k + 1) / 2) n * Real.cos ((n : ℝ) * (s / 4)) := by
              unfold outerApproxProfile evalCos8Pi
              simp [hkp1_mod]
            have hgCoeff_eq : ∀ n < 633,
                (gCoeff n : ℝ) / (2 : ℝ) ^ 176 = outerOddMatrix ((k + 1) / 2) n := by
              intro n hn
              dsimp only [gCoeff, outerOddMatrix, outerUoCoeff, outerVoCoeff, uRow36, cols]
              rw [hp_b, if_pos rfl, if_pos rfl, if_pos hn, list_drop_headD_eq_getD]
              push_cast; rw [Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun q _ => ?_
              have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 112 := by norm_num
              rw [h176]; ring
            have hdiff_eq : (scLo : ℝ) / (2 : ℝ) ^ 64 * (evalLaurentOuterC 720 uAll s).re -
                outerApproxProfile (k + 1) s =
                (dLimb 0 : ℝ) / (2 : ℝ) ^ 176 +
                ∑ n ∈ Finset.Icc 1 720,
                  ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4)) := by
              rw [hre, houter_eq, mul_add, Finset.mul_sum]
              have hsplit : Finset.Icc 1 720 = Finset.Icc 1 632 ∪ Finset.Icc 633 720 := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega_safe
              have hdisj : Disjoint (Finset.Icc 1 632) (Finset.Icc 633 720) := by
                rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega_safe
              rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
              have h0 : (scLo : ℝ) / (2 : ℝ) ^ 64 * ((biasedLimbOuter uPos 0 : ℝ) / (2 : ℝ) ^ 112) -
                  outerOddMatrix ((k + 1) / 2) 0 = (dLimb 0 : ℝ) / (2 : ℝ) ^ 176 := by
                rw [← hgCoeff_eq 0 (by decide)]
                dsimp only [dLimb, sLimb]; rw [hp_b, if_pos rfl, if_pos rfl]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              have h1 : (∑ n ∈ Finset.Icc 1 632,
                  (scLo : ℝ) / (2 : ℝ) ^ 64 *
                    (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112 *
                      Real.cos ((n : ℝ) * (s / 4)))) -
                  ∑ n ∈ Finset.Icc 1 632,
                    outerOddMatrix ((k + 1) / 2) n * Real.cos ((n : ℝ) * (s / 4)) =
                  ∑ n ∈ Finset.Icc 1 632,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4)) := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [Finset.mem_Icc] at hn
                rw [← hgCoeff_eq n (by omega_safe)]
                dsimp only [dLimb, sLimb]; rw [hp_b, if_pos rfl, if_neg (by omega_safe)]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              have h2 : ∑ n ∈ Finset.Icc 633 720,
                  (scLo : ℝ) / (2 : ℝ) ^ 64 *
                    (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112 *
                      Real.cos ((n : ℝ) * (s / 4))) =
                  ∑ n ∈ Finset.Icc 633 720,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4)) := by
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [Finset.mem_Icc] at hn
                dsimp only [dLimb, sLimb, gCoeff]
                rw [hp_b, if_pos rfl, if_neg (by omega_safe), if_neg (by omega_safe)]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              linarith
            rw [hdiff_eq]
            refine (abs_add_le _ _).trans ?_
            have h0_abs : |(dLimb 0 : ℝ) / (2 : ℝ) ^ 176| =
                ((biasedLimbOuter uDiff 0).natAbs : ℝ) / (2 : ℝ) ^ 176 := by
              rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 176),
                ← huDiff_limbs 0 (by decide), ← Int.cast_abs, Int.abs_eq_natAbs]
              rfl
            have htail_abs : |∑ n ∈ Finset.Icc 1 720,
                ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4))| ≤
                ∑ n ∈ Finset.Icc 1 720,
                  ((biasedLimbOuter uDiff n).natAbs : ℝ) / (2 : ℝ) ^ 176 := by
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn => ?_)
              rw [Finset.mem_Icc] at hn
              rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 176),
                ← huDiff_limbs n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
            have htot_eq : (svdTail176 : ℝ) =
                ((biasedLimbOuter uDiff 0).natAbs : ℝ) +
                ∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uDiff n).natAbs : ℝ) := by
              rw [← hsvd_sum, Finset.sum_range_succ', Nat.cast_add, Nat.cast_sum, add_comm]
              congr 1
              refine Finset.sum_bij (fun n _ => n + 1) ?_ ?_ ?_ ?_
              · intro n hn; rw [Finset.mem_range] at hn; rw [Finset.mem_Icc]; omega_safe
              · intro a _ b _ h; omega_safe
              · intro b hb; rw [Finset.mem_Icc] at hb; exact ⟨b - 1, Finset.mem_range.mpr (by omega_safe), by omega_safe⟩
              · intro n _; rfl
            rw [h0_abs]
            calc ((biasedLimbOuter uDiff 0).natAbs : ℝ) / (2 : ℝ) ^ 176 +
                  |∑ n ∈ Finset.Icc 1 720,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.cos ((n : ℝ) * (s / 4))|
                ≤ ((biasedLimbOuter uDiff 0).natAbs : ℝ) / (2 : ℝ) ^ 176 +
                  ∑ n ∈ Finset.Icc 1 720,
                    ((biasedLimbOuter uDiff n).natAbs : ℝ) / (2 : ℝ) ^ 176 :=
                  add_le_add_left htail_abs _
              _ = (svdTail176 : ℝ) / (2 : ℝ) ^ 176 := by
                  rw [← Finset.sum_div, ← add_div, htot_eq]
          · have hp_b : (k % 2 == 0) = false := by simp [hp]
            have hkp1_mod : (k + 1) % 2 = 0 := by omega_safe
            have hpow_odd : (-1 : ℝ) ^ k = -1 := by
              have hk_eq : k = 2 * (k / 2) + 1 := by omega_safe
              rw [hk_eq, pow_add, pow_mul]; norm_num
            simp only [hp, hp_b, one_ne_zero, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hsym_c ⊢
            rw [hpow_odd]
            have hod := symOk_odd_evalLaurentOuterC (u := uAll)
              (low255L := repLimbMaskStrict 1441 256 ((1 <<< 255) - 1))
              (twoBiasL := repLimbMaskStrict 1441 256 (1 <<< 255))
              rfl rfl huAll_lt (by simpa [beq_iff_eq] using hsym_ok.1) hsym_c s
            have him : (evalLaurentOuterC 720 uAll s).im =
                ∑ n ∈ Finset.Icc 1 720,
                  (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112) *
                    Real.sin ((n : ℝ) * (s / 4)) := by
              rw [hod, Complex.I_mul_im, Complex.ofReal_re]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.mem_Icc] at hn; rw [hpos_limb n (by omega_safe)]
            have houter_eq : outerApproxProfile (k + 1) s =
                ∑ n ∈ Finset.Icc 1 632,
                  outerEvenMatrix ((k + 1) / 2) n * Real.sin ((n : ℝ) * (s / 4)) := by
              unfold outerApproxProfile evalSin8Pi
              simp [hkp1_mod]
            have hgCoeff_eq : ∀ n < 633,
                (gCoeff n : ℝ) / (2 : ℝ) ^ 176 = outerEvenMatrix ((k + 1) / 2) n := by
              intro n hn
              have hdiv_eq : (k + 2) / 2 = (k + 1) / 2 := by omega_safe
              dsimp only [gCoeff, outerEvenMatrix, outerUeCoeff, outerVeCoeff, uRow36, cols]
              rw [hp_b]; simp only [Bool.false_eq_true, ↓reduceIte]
              rw [if_pos hn, list_drop_headD_eq_getD, hdiv_eq]
              push_cast; rw [Finset.sum_mul, Finset.sum_div]
              refine Finset.sum_congr rfl fun q _ => ?_
              have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 32 * (2 : ℝ) ^ 32 * (2 : ℝ) ^ 112 := by norm_num
              rw [h176]; ring
            have hdiff_eq : (scLo : ℝ) / (2 : ℝ) ^ 64 * (-1 * (evalLaurentOuterC 720 uAll s).im) -
                outerApproxProfile (k + 1) s =
                ∑ n ∈ Finset.Icc 1 720,
                  ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
              rw [him, houter_eq, neg_one_mul, mul_neg, ← neg_eq_iff_eq_neg.mpr rfl, Finset.mul_sum]
              have hsplit : Finset.Icc 1 720 = Finset.Icc 1 632 ∪ Finset.Icc 633 720 := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega_safe
              have hdisj : Disjoint (Finset.Icc 1 632) (Finset.Icc 633 720) := by
                rw [Finset.disjoint_left]; intro x h1 h2; rw [Finset.mem_Icc] at h1 h2; omega_safe
              rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj]
              have h1 : -(∑ n ∈ Finset.Icc 1 632,
                  (scLo : ℝ) / (2 : ℝ) ^ 64 *
                    (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112 *
                      Real.sin ((n : ℝ) * (s / 4)))) -
                  ∑ n ∈ Finset.Icc 1 632,
                    outerEvenMatrix ((k + 1) / 2) n * Real.sin ((n : ℝ) * (s / 4)) =
                  ∑ n ∈ Finset.Icc 1 632,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
                rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [Finset.mem_Icc] at hn
                rw [← hgCoeff_eq n (by omega_safe)]
                dsimp only [dLimb, sLimb]; rw [hp_b]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [if_neg (by omega_safe)]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              have h2 : -(∑ n ∈ Finset.Icc 633 720,
                  (scLo : ℝ) / (2 : ℝ) ^ 64 *
                    (2 * (biasedLimbOuter uPos n : ℝ) / (2 : ℝ) ^ 112 *
                      Real.sin ((n : ℝ) * (s / 4)))) =
                  ∑ n ∈ Finset.Icc 633 720,
                    ((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4)) := by
                rw [← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun n hn => ?_
                rw [Finset.mem_Icc] at hn
                dsimp only [dLimb, sLimb, gCoeff]; rw [hp_b]; simp only [Bool.false_eq_true, ↓reduceIte]
                rw [if_neg (by omega_safe), if_neg (by omega_safe)]; push_cast
                have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
                rw [h176]; ring
              linarith
            rw [hdiff_eq]
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            have hterm : ∀ n ∈ Finset.Icc 1 720,
                |((dLimb n : ℝ) / (2 : ℝ) ^ 176) * Real.sin ((n : ℝ) * (s / 4))| ≤
                  ((biasedLimbOuter uDiff n).natAbs : ℝ) / (2 : ℝ) ^ 176 := by
              intro n hn; rw [Finset.mem_Icc] at hn
              rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 176),
                ← huDiff_limbs n (by omega_safe), ← Int.cast_abs, Int.abs_eq_natAbs]
              exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
            refine (Finset.sum_le_sum hterm).trans ?_
            rw [← Finset.sum_div]
            have hsub : Finset.Icc 1 720 ⊆ Finset.range 721 := by
              intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega_safe
            have hsum_le : (∑ n ∈ Finset.Icc 1 720, ((biasedLimbOuter uDiff n).natAbs : ℝ)) ≤
                (svdTail176 : ℝ) := by
              rw [← hsvd_sum, Nat.cast_sum]
              exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
            gcongr
        have herrJ_div : ((st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 : ℕ) : ℝ) / (2 : ℝ) ^ 176 ≤
            (errJ64 : ℝ) / (2 : ℝ) ^ 64 := by
          dsimp only [errJ64]
          rw [Nat.shiftRight_eq_div_pow]
          have h1 : st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 ≤
              ((st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 + sf - 1) / 2 ^ 112) * 2 ^ 112 := by
            have := le_div_ceil_mul (st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176) (2 ^ 112) (by positivity)
            simpa [sf, Nat.shiftLeft_eq, one_mul, mul_comm] using this
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num
          rw [h176]
          exact_mod_cast (by nlinarith : (st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176) * 2 ^ 64 ≤
            ((st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 + sf - 1) / 2 ^ 112) * (2 ^ 64 * 2 ^ 112))
        rw [hcond_eq]
        set wave := (-1 : ℝ) ^ k *
          (if k % 2 = 0 then (evalLaurentOuterC 720 uAll s).re else (evalLaurentOuterC 720 uAll s).im)
        set target := Real.exp (-(outerPeriodicShift s) ^ 2 / 2) * normHermite k (outerPeriodicShift s)
        have hdecomp : (-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) * target -
            outerApproxProfile (k + 1) s =
            √(2 / (π * ((k + 1 : ℕ) : ℝ))) * ((-1 : ℝ) ^ k * target - wave) +
            (√(2 / (π * ((k + 1 : ℕ) : ℝ))) - (scLo : ℝ) / (2 : ℝ) ^ 64) * wave +
            ((scLo : ℝ) / (2 : ℝ) ^ 64 * wave - outerApproxProfile (k + 1) s) := by
          have hsq1 : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
          linear_combination (-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) * target * (1 - hsq1)
        have htri : |(-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) * target -
            outerApproxProfile (k + 1) s| ≤
            √(2 / (π * ((k + 1 : ℕ) : ℝ))) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) +
            (((scHi - scLo : ℕ) : ℝ) / (2 : ℝ) ^ 64) * ((w1C : ℝ) / (2 : ℝ) ^ 112) +
            (svdTail176 : ℝ) / (2 : ℝ) ^ 176 := by
          rw [hdecomp]
          refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hsvd_bound)
          · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm]
            exact mul_le_mul_of_nonneg_left hcurr_err_le (Real.sqrt_nonneg _)
          · rw [abs_mul]
            exact mul_le_mul hsc_diff hreal_norm (abs_nonneg _) (by positivity)
        have h1 : √(2 / (π * ((k + 1 : ℕ) : ℝ))) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) ≤
            ((scHi : ℝ) / (2 : ℝ) ^ 64) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) :=
          mul_le_mul_of_nonneg_right hsc_hi (by positivity)
        calc |(-1 : ℝ) ^ k * √(2 / (π * ((k + 1 : ℕ) : ℝ))) * target -
              outerApproxProfile (k + 1) s|
            ≤ ((scHi : ℝ) / (2 : ℝ) ^ 64) * ((st.dCurr : ℝ) / (2 : ℝ) ^ 112) +
                (((scHi - scLo : ℕ) : ℝ) / (2 : ℝ) ^ 64) * ((w1C : ℝ) / (2 : ℝ) ^ 112) +
                (svdTail176 : ℝ) / (2 : ℝ) ^ 176 := by linarith
          _ = ((st.dCurr * scHi + w1C * (scHi - scLo) + svdTail176 : ℕ) : ℝ) / (2 : ℝ) ^ 176 := by
              push_cast; have h176 : (2 : ℝ) ^ 176 = (2 : ℝ) ^ 64 * (2 : ℝ) ^ 112 := by norm_num; rw [h176]; ring
          _ ≤ (errJ64 : ℝ) / (2 : ℝ) ^ 64 := herrJ_div
      by_cases hk2942 : k = 2942
      · subst hk2942
        have hsteps0 : steps = 0 := by omega_safe
        subst hsteps0
        have hsumSq_end : stEnd.sumSq64 = st.sumSq64 + errJ64 * errJ64 := by
          have h1 := hres
          have hsc_hd : (outerScaleBrackets64.drop (2942 + 1)).headD (0, 0) = (scLo, scHi) :=
            (Prod.mk.eta).symm
          have hp_b : (2942 % 2 == 0) = true := by decide
          unfold runOuterRecSteps at h1
          simp only [withStrictNat_eq, withStrictBool_eq] at h1
          rw [swarSumAbsCPS_eta] at h1
          simp only [hsc_hd, withStrictNat_eq, hp_b, ↓reduceIte] at h1
          rw [dotRowOuterCPS_eta] at h1
          dsimp only at h1
          simp only [withStrictNat_eq] at h1
          rw [swarSumAbsCPS_eta] at h1
          simp only [withStrictNat_eq, beq_self_eq_true, ↓reduceIte,
            withStrictOuterRecState_eq, id_eq] at h1
          rw [← h1]
          dsimp only [errJ64, svdTail176, uDiff, diffTwos, scaledPos,
            gScaled, gDotRes, uRow36, vRows80, scLo, scHi, posTwos, w1C, c0Abs, s0Neg, c0U,
            rawPosSum, uPos, uAll, ctx, sf]
          simp only [hp_b, decide_eq_true_eq, ↓reduceIte]
        refine ⟨fun _ => (errJ64 : ℝ) / (2 : ℝ) ^ 64, fun _ _ => by positivity,
          fun i hi s => by have hi0 : i = 0 := by omega_safe; subst hi0; exact herrJ_bound s, ?_, Or.inl rfl⟩
        rw [Finset.range_one, Finset.sum_singleton, hsumSq_end, Nat.cast_add, Nat.cast_mul]
        have hsq : (((errJ64 : ℝ) / (2 : ℝ) ^ 64) * (2 : ℝ) ^ 64) ^ 2 = (errJ64 : ℝ) * (errJ64 : ℝ) := by
          field_simp; ring
        linarith
      · -- Recursive step `k < 2942`
        have hk_lt : k < 2942 := by omega_safe
        set sumSq' := st.sumSq64 + errJ64 * errJ64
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
        set gOkPos := swarSumAbsCPS ctx.spec721 uPos (fun g _ => g)
        set gOkDiff := swarSumAbsCPS ctx.spec721 uDiff (fun g _ => g)
        set st' : OuterRecState := {
          currL   := nxtL
          prevL   := st.currL
          w1Prev  := w1C
          dCurr   := dNext
          dPrev   := st.dCurr
          bTuran  := bTuran'
          sumSq64 := sumSq'
          guardOk := st.guardOk && gOkPos && gDotRes.1 && gOkDiff && (gTL && gTH)
        }
        have hres_next :
            runOuterRecSteps mkOuterRecContext steps (k + 1)
              (outerScaleBrackets64.drop (k + 2)) (outerRecStepWitnesses.drop (k + 1))
              (uePackedRows36.drop ((k + 3) / 2)) (uoPackedRows36.drop ((k + 2) / 2)) st' = stEnd := by
          have h1 := hres
          simp only [runOuterRecSteps, withStrictNat_eq, withStrictBool_eq,
            withStrictOuterRecState_eq, id_eq] at h1
          have hk_beq : (k == 2942) = false := beq_false_of_ne hk2942
          have hsc_hd : (outerScaleBrackets64.drop (k + 1)).headD (0, 0) = (scLo, scHi) :=
            (Prod.mk.eta).symm
          have hwit_hd : (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0) =
              (invKp1, cPrev, sqrtKp1Hi, aux1, aux2) := by
            rcases hw : (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0) with ⟨a, b, c, d, e⟩
            dsimp only [invKp1, cPrev, sqrtKp1Hi, aux1, aux2, wit]; rw [hw]
          have hdot_cps : ∀ {β : Type} (f : Bool → ℕ → β) (uR : ℕ) (vR : List ℕ),
              dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
                ctx.exp80To256 uR vR f =
              let p := dotRow80ToScaled721CPS ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
                ctx.exp80To256 uR vR (fun g r => (g, r))
              f p.1 p.2 := by
            intro β f uR vR
            unfold dotRow80ToScaled721CPS
            simp only [withStrictNat_eq]
            suffices hl : ∀ (uRem : ℕ) (vs : List ℕ) (pA nA sP sN : ℕ),
                dotRow80ToScaled721CPS.loop ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
                  ctx.exp80To256 f ((1 <<< 36) - 1) (1 <<< 35) uRem vs pA nA sP sN =
                let p := dotRow80ToScaled721CPS.loop ctx.mod721 ctx.mask721 ctx.rep633_80_1 ctx.rep633_256_190
                  ctx.exp80To256 (fun g r => (g, r)) ((1 <<< 36) - 1) (1 <<< 35) uRem vs pA nA sP sN
                f p.1 p.2 from hl uR vR 0 0 0 0
            intro uRem vs; induction vs generalizing uRem with
            | nil =>
                intro pA nA sP sN; simp only [dotRow80ToScaled721CPS.loop, withStrictNat_eq]
                split_ifs <;> rfl
            | cons v vs ihv =>
                intro pA nA sP sN; simp only [dotRow80ToScaled721CPS.loop, withStrictNat_eq]
                split_ifs <;> exact ihv _ _ _ _ _
          have hswar_cps : ∀ {β : Type} (sp : SwarSumSpec) (u : ℕ) (f : Bool → ℕ → β),
              swarSumAbsCPS sp u f =
                f (swarSumAbsCPS sp u (fun g _ => g)) (swarSumAbsCPS sp u (fun _ s => s)) := by
            intro β sp u f; simp only [swarSumAbsCPS_eq]
          rcases Nat.mod_two_eq_zero_or_one k with hp | hp
          · have hp_b : (k % 2 == 0) = true := by simp [hp]
            have hp_o : (k % 2 == 1) = false := by simp [hp]
            have hd1 : (k + 2) / 2 = (k + 3) / 2 := by omega_safe
            have hd2 : (k + 1) / 2 + 1 = (k + 2) / 2 := by omega_safe
            rw [hswar_cps ctx.spec721] at h1
            simp only [hsc_hd, withStrictNat_eq, hp_b, ↓reduceIte] at h1
            rw [hdot_cps] at h1
            dsimp only at h1
            simp only [withStrictNat_eq] at h1
            rw [hswar_cps ctx.spec721] at h1
            simp only [withStrictNat_eq, hk_beq, Bool.false_eq_true, ↓reduceIte, hwit_hd] at h1
            rw [hswar_cps ctx.spec32, hswar_cps ctx.spec32] at h1
            simp only [withStrictNat_eq, List.drop_drop, hd1, hd2] at h1
            convert h1 using 2
            · omega_safe
            · dsimp only [st', dNext, bTuran', rk, eStepPhi, w1Uphi, nxtL, nxtSh, uComb, combMod,
                eMul, uphiL, uphiSh, centralU, tailErrSf, gTL, sTL, gTH, sTH, uTailHi, uTailLo,
                uP, rawP, multU, currP, sumSq', errJ64, svdTail176, gOkDiff, uDiff, diffTwos,
                gScaled, gDotRes, uRow36, vRows80, scaledPos, scLo, scHi, posTwos, w1C, c0Abs,
                s0Neg, c0U, rawPosSum, gOkPos, uPos, uAll, ctx, sf]
              simp only [hp_b, hp_o, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> rfl
          · have hp_b : (k % 2 == 0) = false := by simp [hp]
            have hp_o : (k % 2 == 1) = true := by simp [hp]
            have hd1 : (k + 2) / 2 + 1 = (k + 3) / 2 := by omega_safe
            have hd2 : (k + 1) / 2 = (k + 2) / 2 := by omega_safe
            rw [hswar_cps ctx.spec721] at h1
            simp only [hsc_hd, withStrictNat_eq, hp_b, Bool.false_eq_true, ↓reduceIte] at h1
            rw [hdot_cps] at h1
            dsimp only at h1
            simp only [withStrictNat_eq] at h1
            rw [hswar_cps ctx.spec721] at h1
            simp only [withStrictNat_eq, hk_beq, Bool.false_eq_true, ↓reduceIte, hwit_hd] at h1
            rw [hswar_cps ctx.spec32, hswar_cps ctx.spec32] at h1
            simp only [withStrictNat_eq, List.drop_drop, hd1, hd2] at h1
            convert h1 using 2
            · omega_safe
            · dsimp only [st', dNext, bTuran', rk, eStepPhi, w1Uphi, nxtL, nxtSh, uComb, combMod,
                eMul, uphiL, uphiSh, centralU, tailErrSf, gTL, sTL, gTH, sTH, uTailHi, uTailLo,
                uP, rawP, multU, currP, sumSq', errJ64, svdTail176, gOkDiff, uDiff, diffTwos,
                gScaled, gDotRes, uRow36, vRows80, scaledPos, scLo, scHi, posTwos, w1C, c0Abs,
                s0Neg, c0U, rawPosSum, gOkPos, uPos, uAll, ctx, sf]
              simp only [hp_b, hp_o, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]
              split_ifs <;> rfl
        have hst'_guard : st'.guardOk = true :=
          runOuterRecSteps_guardOk_mono mkOuterRecContext steps (k + 1) _ _ _ _ st'
            (by rw [hres_next]; exact hguard_end)
        have hsym_next : runSymSlice steps (k + 1) st' = true := by
          have hs := hsym
          unfold runSymSlice mkOuterSymCtxCPS at hs ⊢
          simp only [checkOuterSymChunk, withStrictNat_eq, withStrictBool_eq] at hs
          have hswar_cps : ∀ {β : Type} (sp : SwarSumSpec) (u : ℕ) (f : Bool → ℕ → β),
              swarSumAbsCPS sp u f =
                f (swarSumAbsCPS sp u (fun g _ => g)) (swarSumAbsCPS sp u (fun _ s => s)) := by
            intro β sp u f; simp only [swarSumAbsCPS_eq]
          rw [hswar_cps] at hs
          have hcond_true :
              (((uAll &&& repLimbMaskStrict 1441 256 ((1 <<< 255) - 1)) == uAll) &&
                gOkPos && decide (rawPosSum < 1 <<< 120) &&
                (if k % 2 == 0 then applyRevSteps256 mkRev2048Steps256 uAll == uAll
                 else (uAll + applyRevSteps256 mkRev2048Steps256 uAll) ==
                   repLimbMaskStrict 1441 256 (1 <<< 255))) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨hsym_ok.1, hsym_ok.2.1⟩, hsym_ok.2.2.1⟩, hsym_ok.2.2.2⟩
          have hk_beq : (k == 2942) = false := beq_false_of_ne hk2942
          have hwit_hd : (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0) =
              (invKp1, cPrev, sqrtKp1Hi, aux1, aux2) := by
            rcases hw : (outerRecStepWitnesses.drop k).headD (0, 0, 0, 0, 0) with ⟨a, b, c, d, e⟩
            dsimp only [invKp1, cPrev, sqrtKp1Hi, aux1, aux2, wit]; rw [hw]
          change _ at hs
          simp only [hcond_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hk_beq,
            hwit_hd, List.drop_drop] at hs
          exact hs
        have hinv' : outerRecInvariant (k + 1) st' :=
          outerRecStep_invariant k hk_lt st hinv hsym_ok hnorm_uAll sumSq'
            gOkPos gDotRes.1 gOkDiff st' rfl hst'_guard
        obtain ⟨errRest, herrRest_nn, herrRest_bd, hsumRest, hend⟩ :=
          ih (k + 1) (by omega_safe) st' hinv' hsym_next (by
            simpa [show (k + 1) + 1 = k + 2 by omega_safe, show (k + 1) + 2 = k + 3 by omega_safe] using hres_next)
        refine ⟨fun i => if i = 0 then (errJ64 : ℝ) / (2 : ℝ) ^ 64 else errRest (i - 1),
          ?_, ?_, ?_, ?_⟩
        · intro i hi
          split_ifs with hi0
          · positivity
          · exact herrRest_nn (i - 1) (by omega_safe)
        · intro i hi s
          split_ifs with hi0
          · subst hi0; simpa using herrJ_bound s
          · have hidx : k + i + 1 = (k + 1) + (i - 1) + 1 := by omega_safe
            rw [hidx]; exact herrRest_bd (i - 1) (by omega_safe) s
        · rw [Finset.sum_range_succ']
          simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel]
          have hsq0 : (((errJ64 : ℝ) / (2 : ℝ) ^ 64) * (2 : ℝ) ^ 64) ^ 2 =
              ((errJ64 * errJ64 : ℕ) : ℝ) := by
            push_cast; field_simp; ring
          have hst'_sq : (st'.sumSq64 : ℝ) = (st.sumSq64 : ℝ) + ((errJ64 * errJ64 : ℕ) : ℝ) := by
            dsimp only [st', sumSq']; push_cast; rfl
          linarith
        · simpa [show (k + 1) + steps = k + (steps + 1) by omega_safe] using hend

private def checkOuterHighDegreeFinalTight : Bool :=
  withStrictOuterRecContext mkOuterRecContext fun ctx =>
  let sEnd := runOuterRecSteps ctx 184 2759
    (outerScaleBrackets64.drop 2760) (outerRecStepWitnesses.drop 2759)
    (uePackedRows36.drop 1380) (uoPackedRows36.drop 1380) outerCheckpointState2759
  sEnd.guardOk && (sEnd.sumSq64 * 10000000000000000 <= 783 * (1 <<< 128))

private theorem outerHighDegreeFinalTight_ok : checkOuterHighDegreeFinalTight = true := by
  decide +kernel

private def outerPrefixBound (K : ℕ) (st : OuterRecState) : Prop :=
  ∃ err : ℕ → ℝ,
    (∀ j < K, 0 ≤ err j) ∧
    (∀ j < K, ∀ s : ℝ,
      |condHermiteProfile j (outerPeriodicShift s) - outerApproxProfile j s| ≤ err j) ∧
    (∑ j ∈ Finset.range K, (err j) ^ 2) ≤
      (st.sumSq64 : ℝ) / (2 : ℝ) ^ 128 +
        2 * ((outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64) *
          ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) +
        ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) ^ 2 ∧
    (K = 2944 ∨ outerRecInvariant (K - 1) st)

private lemma chainOuterSlice (steps k : ℕ) (hk_end : k + steps ≤ 2943)
    (st stNext : OuterRecState)
    (hpre : outerPrefixBound (k + 1) st)
    (hsym : runSymSlice steps k st = true)
    (hres : runOuterRecSteps mkOuterRecContext steps k
      (outerScaleBrackets64.drop (k + 1)) (outerRecStepWitnesses.drop k)
      (uePackedRows36.drop ((k + 2) / 2)) (uoPackedRows36.drop ((k + 1) / 2)) st = stNext)
    (hguard : stNext.guardOk = true) :
    outerPrefixBound (k + 1 + steps) stNext := by
  obtain ⟨err0, herr0_nn, herr0_bd, herr0_sq, hinv0⟩ := hpre
  have hinv : outerRecInvariant k st := by
    rcases hinv0 with h2944 | hinv
    · omega_safe
    · simpa [Nat.add_sub_cancel] using hinv
  obtain ⟨errS, herrS_nn, herrS_bd, herrS_sq, hend⟩ :=
    runOuterRecSteps_sound steps k hk_end st hinv hsym hres hguard
  refine ⟨fun j => if j < k + 1 then err0 j else errS (j - (k + 1)), ?_, ?_, ?_, ?_⟩
  · intro j hj
    split_ifs with hlt
    · exact herr0_nn j hlt
    · exact herrS_nn (j - (k + 1)) (by omega_safe)
  · intro j hj s
    split_ifs with hlt
    · exact herr0_bd j hlt s
    · have hj_eq : j = k + (j - (k + 1)) + 1 := by omega_safe
      rw [hj_eq]; exact herrS_bd (j - (k + 1)) (by omega_safe) s
  · rw [Finset.sum_range_add]
    have h1 : (∑ j ∈ Finset.range (k + 1),
        (if j < k + 1 then err0 j else errS (j - (k + 1))) ^ 2) =
        ∑ j ∈ Finset.range (k + 1), (err0 j) ^ 2 :=
      Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.mp hj)]
    have h2 : (∑ i ∈ Finset.range steps,
        (if k + 1 + i < k + 1 then err0 (k + 1 + i) else errS (k + 1 + i - (k + 1))) ^ 2) =
        (∑ i ∈ Finset.range steps, (errS i * (2 : ℝ) ^ 64) ^ 2) / (2 : ℝ) ^ 128 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [if_neg (by omega_safe), Nat.add_sub_cancel_left]
      have h128 : (2 : ℝ) ^ 128 = ((2 : ℝ) ^ 64) ^ 2 := by norm_num
      rw [h128]; field_simp; ring
    rw [h1, h2]
    have hdiv : (st.sumSq64 : ℝ) / (2 : ℝ) ^ 128 +
        (∑ i ∈ Finset.range steps, (errS i * (2 : ℝ) ^ 64) ^ 2) / (2 : ℝ) ^ 128 ≤
        (stNext.sumSq64 : ℝ) / (2 : ℝ) ^ 128 := by
      rw [← add_div]; exact div_le_div_of_nonneg_right herrS_sq (by positivity)
    linarith
  · rcases hend with h2943 | hinv_next
    · left; omega_safe
    · right; simpa [show k + 1 + steps - 1 = k + steps by omega_safe] using hinv_next

theorem exists_outerProfile_err_sq_le :
    ∃ err : ℕ → ℝ,
      (∀ j < 2944, 0 ≤ err j) ∧
      (∀ j < 2944, ∀ s : ℝ, |condHermiteProfile j (outerPeriodicShift s) - outerApproxProfile j s| ≤ err j) ∧
      (∑ j ∈ Finset.range 2944, (err j) ^ 2) ≤ (28 / 100000000 : ℝ) ^ 2 := by
  have hp0 : outerPrefixBound 1 outerCheckpointState0 := by
    set tail := (543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)
    set e0 := (outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 + tail
    refine ⟨fun _ => e0, fun _ _ => by positivity, ?_, ?_, Or.inr ?_⟩
    · intro j hj s
      have hj0 : j = 0 := by omega_safe
      subst hj0
      exact (finalizeOuterSeedFromKummer_sound s).2.2
    · rw [Finset.range_one, Finset.sum_singleton]
      have hsq_le : ((outerCheckpointState0.sumSq64.sqrt : ℝ) ^ 2) ≤
          (outerCheckpointState0.sumSq64 : ℝ) := by
        have := Nat.sqrt_le outerCheckpointState0.sumSq64
        exact_mod_cast (by simpa [sq] using this)
      have hexp : e0 ^ 2 =
          ((outerCheckpointState0.sumSq64.sqrt : ℝ) ^ 2) / (2 : ℝ) ^ 128 +
            2 * ((outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64) * tail + tail ^ 2 := by
        dsimp only [e0]; have : (2 : ℝ) ^ 128 = ((2 : ℝ) ^ 64) ^ 2 := by norm_num
        rw [this]; ring
      rw [hexp]
      linarith [div_le_div_of_nonneg_right hsq_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 128)]
    · refine ⟨rfl, by decide, Or.inr (by decide), ?_, ?_⟩
      · have : (∑ i ∈ Finset.range 1441,
            (biasedLimbOuter (unbiasTwosOuter 720 outerCheckpointState0.prevL) i).natAbs) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [Finset.mem_range] at hi
          have hpz : outerCheckpointState0.prevL = 0 := rfl
          rw [hpz]
          have hunb : unbiasTwosOuter 720 0 =
              ∑ j ∈ Finset.range 1441, (2 ^ 254) * (2 ^ 256) ^ j := by
            dsimp only [unbiasTwosOuter]
            rw [Nat.zero_add, show 2 * 720 + 1 = 1441 from rfl, Nat.shiftLeft_eq, one_mul,
              nat_and_two_pow_sub_one, repLimbMaskStrict_eq,
              show (1 <<< 254 : ℕ) = 2 ^ 254 by decide,
              repLimbMask_eq_sum 1441 256 (2 ^ 254) (by decide) (by decide),
              Nat.mod_eq_of_lt (sum_lt_pow_mul 256 1441 _ (fun _ _ => by decide))]
          rw [biasedLimbOuter, hunb, natLimb_sum_of_lt 256 1441 _ (fun _ _ => by decide) i hi]
          simp
        rw [this]; exact Nat.zero_le _
      · intro s
        refine ⟨?_, Or.inl rfl, Or.inl (by decide)⟩
        have h0 := (finalizeOuterSeedFromKummer_sound s).2.1
        dsimp only [outerSignedErr, outerWaveVal, projWave]
        simp only [Nat.zero_mod, ↓reduceIte]
        have hre : ((evalLaurentOuterC 720 (unbiasTwosOuter 720 outerCheckpointState0.currL) s -
            ((Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
              normHermite 0 (outerPeriodicShift s) : ℝ) : ℂ)).re) =
            (evalLaurentOuterC 720 (unbiasTwosOuter 720 outerCheckpointState0.currL) s).re -
              Real.exp (-(outerPeriodicShift s) ^ 2 / 2) *
                normHermite 0 (outerPeriodicShift s) := by simp
        rw [← hre]
        exact (Complex.abs_re_le_norm _).trans h0
  have hp1 : outerPrefixBound 185 outerCheckpointState184 :=
    chainOuterSlice 184 0 (by decide) _ _ hp0 outerSymFundamentalBase_ok
      (by have h := outerFundamentalBase_ok
          simpa [checkOuterFundamentalBase, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp2 : outerPrefixBound 369 outerCheckpointState368 :=
    chainOuterSlice 184 184 (by decide) _ _ hp1 outerSymFundamentalLowerMid_ok
      (by have h := outerFundamentalLowerMid_ok
          simpa [checkOuterFundamentalLowerMid, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp3 : outerPrefixBound 553 outerCheckpointState552 :=
    chainOuterSlice 184 368 (by decide) _ _ hp2 outerSymFundamentalUpperMid_ok
      (by have h := outerFundamentalUpperMid_ok
          simpa [checkOuterFundamentalUpperMid, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp4 : outerPrefixBound 736 outerCheckpointState735 :=
    chainOuterSlice 183 552 (by decide) _ _ hp3 outerSymFundamentalTop_ok
      (by have h := outerFundamentalTop_ok
          simpa [checkOuterFundamentalTop, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp5 : outerPrefixBound 920 outerCheckpointState919 :=
    chainOuterSlice 184 735 (by decide) _ _ hp4 outerSymLowDegreeBase_ok
      (by have h := outerLowDegreeBase_ok
          simpa [checkOuterLowDegreeBase, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp6 : outerPrefixBound 1104 outerCheckpointState1103 :=
    chainOuterSlice 184 919 (by decide) _ _ hp5 outerSymLowDegreeLowerMid_ok
      (by have h := outerLowDegreeLowerMid_ok
          simpa [checkOuterLowDegreeLowerMid, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp7 : outerPrefixBound 1288 outerCheckpointState1287 :=
    chainOuterSlice 184 1103 (by decide) _ _ hp6 outerSymLowDegreeUpperMid_ok
      (by have h := outerLowDegreeUpperMid_ok
          simpa [checkOuterLowDegreeUpperMid, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp8 : outerPrefixBound 1472 outerCheckpointState1471 :=
    chainOuterSlice 184 1287 (by decide) _ _ hp7 outerSymLowDegreeTop_ok
      (by have h := outerLowDegreeTop_ok
          simpa [checkOuterLowDegreeTop, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp9 : outerPrefixBound 1656 outerCheckpointState1655 :=
    chainOuterSlice 184 1471 (by decide) _ _ hp8 outerSymTransitionBase_ok
      (by have h := outerTransitionBase_ok
          simpa [checkOuterTransitionBase, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp10 : outerPrefixBound 1840 outerCheckpointState1839 :=
    chainOuterSlice 184 1655 (by decide) _ _ hp9 outerSymTransitionLowerMid_ok
      (by have h := outerTransitionLowerMid_ok
          simpa [checkOuterTransitionLowerMid, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp11 : outerPrefixBound 2024 outerCheckpointState2023 :=
    chainOuterSlice 184 1839 (by decide) _ _ hp10 outerSymTransitionUpperMid_ok
      (by have h := outerTransitionUpperMid_ok
          simpa [checkOuterTransitionUpperMid, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp12 : outerPrefixBound 2208 outerCheckpointState2207 :=
    chainOuterSlice 184 2023 (by decide) _ _ hp11 outerSymTransitionTop_ok
      (by have h := outerTransitionTop_ok
          simpa [checkOuterTransitionTop, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp13 : outerPrefixBound 2392 outerCheckpointState2391 :=
    chainOuterSlice 184 2207 (by decide) _ _ hp12 outerSymHighDegreeBase_ok
      (by have h := outerHighDegreeBase_ok
          simpa [checkOuterHighDegreeBase, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp14 : outerPrefixBound 2576 outerCheckpointState2575 :=
    chainOuterSlice 184 2391 (by decide) _ _ hp13 outerSymHighDegreeLowerMid_ok
      (by have h := outerHighDegreeLowerMid_ok
          simpa [checkOuterHighDegreeLowerMid, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  have hp15 : outerPrefixBound 2760 outerCheckpointState2759 :=
    chainOuterSlice 184 2575 (by decide) _ _ hp14 outerSymHighDegreeUpperMid_ok
      (by have h := outerHighDegreeUpperMid_ok
          simpa [checkOuterHighDegreeUpperMid, withStrictOuterRecContext_eq, beq_iff_eq] using h) rfl
  set sEnd := runOuterRecSteps mkOuterRecContext 184 2759
    (outerScaleBrackets64.drop 2760) (outerRecStepWitnesses.drop 2759)
    (uePackedRows36.drop 1380) (uoPackedRows36.drop 1380) outerCheckpointState2759
  have hfin := outerHighDegreeFinalTight_ok
  simp only [checkOuterHighDegreeFinalTight, withStrictOuterRecContext_eq,
    Bool.and_eq_true, decide_eq_true_eq] at hfin
  have hp16 : outerPrefixBound 2944 sEnd :=
    chainOuterSlice 184 2759 (by decide) _ sEnd hp15 outerSymHighDegreeFinal_ok rfl hfin.1
  obtain ⟨err, herr_nn, herr_bd, herr_sq, _⟩ := hp16
  refine ⟨err, herr_nn, herr_bd, herr_sq.trans ?_⟩
  have hsum_783 : (sEnd.sumSq64 : ℝ) / (2 : ℝ) ^ 128 ≤ 783 / 10000000000000000 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnat : ((sEnd.sumSq64 * 10000000000000000 : ℕ) : ℝ) ≤ ((783 * (1 <<< 128) : ℕ) : ℝ) := by
      exact_mod_cast hfin.2
    push_cast at hnat; rw [Nat.shiftLeft_eq, one_mul] at hnat; linarith
  have htail_le : (543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ) ≤ 1 / 10 ^ 11 := by
    have hnat : (543 : ℕ) ^ 122 * 10 ^ 11 ≤ 100 ^ 122 * oddDoubleFac 60 := by decide
    have hodf_pos : (0 : ℝ) < (oddDoubleFac 60 : ℝ) := by
      have : 0 < oddDoubleFac 60 := by decide
      exact_mod_cast this
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast hnat
  have hsqrt0_le : (outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64 ≤ 1 / 10 ^ 7 := by
    have hsq0 : outerCheckpointState0.sumSq64.sqrt ≤ 10 ^ 12 := by decide
    have h1 : (outerCheckpointState0.sumSq64.sqrt : ℝ) ≤ (10 ^ 12 : ℝ) := by exact_mod_cast hsq0
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith [show (10 ^ 12 : ℝ) * 10 ^ 7 ≤ 1 * (2 : ℝ) ^ 64 by norm_num]
  have hextra :
      2 * ((outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64) *
        ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) +
      ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) ^ 2 ≤
      1 / 10000000000000000 := by
    have h1 : 2 * ((outerCheckpointState0.sumSq64.sqrt : ℝ) / (2 : ℝ) ^ 64) *
        ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) ≤
        2 * (1 / 10 ^ 7 : ℝ) * (1 / 10 ^ 11 : ℝ) := by
      have := mul_le_mul hsqrt0_le htail_le (by positivity) (by positivity)
      linarith
    have h2 : ((543 / 100 : ℝ) ^ 122 / (oddDoubleFac 60 : ℝ)) ^ 2 ≤ (1 / 10 ^ 11 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htail_le 2
    linarith [show (2 * (1 / 10 ^ 7 : ℝ) * (1 / 10 ^ 11 : ℝ) + (1 / 10 ^ 11 : ℝ) ^ 2) ≤
      1 / 10000000000000000 by norm_num]
  linarith [show (783 / 10000000000000000 : ℝ) + 1 / 10000000000000000 =
    (28 / 100000000 : ℝ) ^ 2 by norm_num]

end

end TruthMines.RealGrothendieckConstant

