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

lemma int_dvd_sub_of_emod_eq {a b n : ℤ} (h : a % n = b % n) : n ∣ a - b :=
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

lemma mod_pow_div_mod_pow (u a b m : ℕ) (hle : a + b ≤ m) :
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

lemma natLimb_sum_of_lt (w L : ℕ) (d : ℕ → ℕ) (hd : ∀ i < L, d i < 2 ^ w)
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

lemma packedCoeff_eq_natLimb (packed idx : ℕ) :
    packed36Coeff packed idx = (natLimb 36 packed idx : ℤ) - (2 ^ 35 : ℤ) := by
  unfold packed36Coeff natLimb
  rw [Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one,
    Nat.shiftRight_eq_div_pow, mul_comm 36 idx]
  push_cast; rfl

lemma le_div_ceil_mul (n k : ℕ) (hk : 0 < k) :
    n ≤ ((n + k - 1) / k) * k := by
  have h1 := Nat.div_add_mod (n + k - 1) k
  have h2 := Nat.mod_lt (n + k - 1) hk
  have h3 : ((n + k - 1) / k) * k = k * ((n + k - 1) / k) := mul_comm _ _
  omega

lemma nat_eq_of_zmodEq_lt {a b M : ℕ}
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

lemma repLimbMaskStrict_eq_sum (count w val : ℕ) (hcnt : count < 65536)
    (hval : val < 2 ^ w) :
    repLimbMaskStrict count w val = ∑ i ∈ Finset.range count, val * (2 ^ w) ^ i := by
  rw [repLimbMaskStrict_eq]
  exact repLimbMask_eq_sum count w val hcnt hval

lemma swarSumAbsCPS_eta {α : Type} (spec : SwarSumSpec) (u : ℕ) (k : Bool → ℕ → α) :
    swarSumAbsCPS spec u k =
      k (swarSumAbsCPS spec u (fun g _ => g)) (swarSumAbsCPS spec u (fun _ s => s)) := by
  simp only [swarSumAbsCPS_eq]

lemma sumAbsTwosOuterCPS_eta {α : Type} (m polyTwos : ℕ) (k : Bool → ℕ → α) :
    sumAbsTwos256CPS m polyTwos k =
      k (sumAbsTwos256CPS m polyTwos (fun g _ => g))
        (sumAbsTwos256CPS m polyTwos (fun _ w => w)) := by
  unfold sumAbsTwos256CPS
  simp only [withStrictNat_eq, swarSumAbsCPS_eq]

lemma addCenteredTwosOuterCPS_eta {α : Type} (fkeep mnt accTwos ntTwos : ℕ)
    (k : Bool → ℕ → α) :
    addCenteredTwos256CPS fkeep mnt accTwos ntTwos k =
      let p := addCenteredTwos256CPS fkeep mnt accTwos ntTwos (fun g r => (g, r))
      k p.1 p.2 := by
  unfold addCenteredTwos256CPS
  simp only [withStrictNat_eq, withStrictBool_eq]

lemma convOuterSeedCPS_eta {α : Type}
    (aTwos ma bTwos mb mkeep : ℕ) (negate : Bool) (extraDiv : ℕ)
    (k : Bool → ℕ → ℕ → ℕ → α) :
    convOuterSeedCPS aTwos ma bTwos mb mkeep negate extraDiv k =
      let p := convOuterSeedCPS aTwos ma bTwos mb mkeep negate extraDiv (fun g o m e => (g, o, m, e))
      k p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  unfold convOuterSeedCPS
  simp only [swarSumAbsCPS_eq, withStrictNat_eq, withStrictBool_eq]
  split_ifs <;> rfl

lemma convOuterSeedCPS_mout_le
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
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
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
  have hsf_pos : 0 < sf := by dsimp only [sf]; decide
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
    have huProd_def : uProd = (((pa * pb) &&& (2 ^ ((la + lb - 1) * 256) - 1)) +
        repLimbMask (la + lb - 1) 256 (2 ^ 254)) &&& (2 ^ ((la + lb - 1) * 256) - 1) := by
      dsimp only [uProd, maskC, modC, lc]
      rw [repLimbMaskStrict_eq, Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul]
    rw [biasedLimbOuter, huProd_def, ← hmul]
    push_cast; rfl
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
        rw [← hexp]
        push_cast
        field_simp [h2p]
      · simp only [hneg, Bool.false_eq_true, ↓reduceIte]
        rw [← hexp]
        push_cast
        field_simp [h2p]
    rw [hprod_sum, ← Finset.sum_fiberwise_of_maps_to (t := Finset.range lc)
      (g := fun ij : ℕ × ℕ => ij.1 + ij.2) (fun ij hij => by
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hij
        rw [Finset.mem_range]; dsimp only [lc, la, lb]; omega_safe)]
    rw [← hlc_eq]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    rw [huProd_limb k hk]
    push_cast
    rw [Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ij hij => ?_
    rw [Finset.mem_filter] at hij; rw [← hij.2, Nat.cast_add]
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
    rw [le_div_iff₀ hdenom_r, hmul_abs, hu_eq_i, abs_le]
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
      conv_lhs =>
        rw [show 2 * mout + 1 = winLen from rfl, hmc_split,
          Finset.sum_range_add (n := loIdx + winLen) (m := loIdx),
          Finset.sum_range_add (n := loIdx) (m := winLen),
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
        rw [hnorm_den, div_right_comm (_ : ℝ) ((extraDiv * sf : ℕ) : ℝ) ((2 : ℝ) ^ 112)]
        refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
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
        rw [hnorm_den, div_right_comm (_ : ℝ) ((extraDiv * sf : ℕ) : ℝ) ((2 : ℝ) ^ 112)]
        refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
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
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
    exact Nat.mod_lt _ (by positivity)
  have hacc_eq :
      (unbiasTwosOuter fkeep accTwos : ℤ) =
        ∑ idx ∈ Finset.range lkeep,
          (natLimb 256 (unbiasTwosOuter fkeep accTwos) idx : ℤ) * ((2 ^ 256 : ℕ) : ℤ) ^ idx := by
    exact_mod_cast nat_eq_sum_natLimb 256 lkeep (unbiasTwosOuter fkeep accTwos) hacc_lt
  have hnt_lt_pow : unbiasTwosOuter mnt ntTwos < 2 ^ (lnt * 256) := by
    dsimp only [unbiasTwosOuter, lnt]
    simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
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
      · simp only [add_zero]
        have hnn : 0 ≤ (natLimb 256 (unbiasTwosOuter fkeep accTwos) k : ℤ) - (2 ^ 254 : ℤ) + (2 ^ 254 : ℤ) := by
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
        dsimp only [biasedLimbOuter] at hs2 hc
        have hcz : (cVal k : ℤ) < ((2 ^ 256 : ℕ) : ℤ) := by
          norm_num at hs2 hc ⊢; linarith
        exact_mod_cast hcz
      · simp only [hk_in, ↓reduceIte, add_zero] at hc
        have hlt : (natLimb 256 (unbiasTwosOuter fkeep accTwos) k : ℤ) < ((2 ^ 255 : ℕ) : ℤ) := by
          exact_mod_cast hacc_bd k hk
        have hcz : (cVal k : ℤ) < ((2 ^ 256 : ℕ) : ℤ) := by
          norm_num at hlt hc ⊢; linarith
        exact_mod_cast hcz
    set target := ∑ k ∈ Finset.range lkeep, cVal k * (2 ^ 256) ^ k
    have htarget_lt : target < 2 ^ (lkeep * 256) := sum_lt_pow_mul 256 lkeep cVal hc_lt
    -- Show `unbiasTwosOuter fkeep res.2 ≡ target [MOD 2^(lkeep*256)]`, hence `= target`:
    have hu_res_lt : unbiasTwosOuter fkeep res.2 < 2 ^ (lkeep * 256) := by
      dsimp only [unbiasTwosOuter, lkeep]
      simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one]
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
      dsimp only [M, pad, uNt, lkeep, lnt, unbiasTwosOuter] at hres_mod
      simp only [Nat.shiftLeft_eq, one_mul, nat_and_two_pow_sub_one] at hres_mod
      exact hres_mod
    have hu_res_eq : unbiasTwosOuter fkeep res.2 = target :=
      nat_eq_of_zmodEq_lt hmod_eq hu_res_lt htarget_lt
    have hlimb_c : natLimb 256 (unbiasTwosOuter fkeep res.2) idx = cVal idx := by
      rw [hu_res_eq]
      exact natLimb_sum_of_lt 256 lkeep cVal hc_lt idx hidx
    rw [biasedLimbOuter, hlimb_c, hc_cast idx hidx]
    unfold biasedLimbOuter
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
  have hb_eq : b = (b / 256) * 256 + b % 256 := (Nat.div_add_mod' b 256).symm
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
                congr 1; symm
                rw [Nat.div_add_mod' ((b / 256) / halfLimbs) 2, Nat.div_add_mod' (b / 256) halfLimbs]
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
      have := mt hlt_iff.mpr hlt; omega_safe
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
      rw [natLimb, natLimb, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
        show 607 * 256 + i * 256 = (i + 607) * 256 by ring]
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
          exact nat_xor_two_pow_eq_add
            (Nat.testBit_lt_two_pow (Nat.sub_lt hpos_rem Nat.one_pos))
        rw [hpow, hxor_eq]
      · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (natLimb_lt _ _ _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (natLimb_lt _ _ _) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hr)))]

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
    simp only [zero_mul] at hok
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
      exact list_getD_mem rows r 0 (by rw [hr_len]; exact hr)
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
      have hlen : ∀ (steps : List (ℕ × ℕ × ℕ)) (xs : List ℕ) (idx : ℕ),
          idx < xs.length →
          (expandRows36To80Aux steps xs).getD idx 0 = applyStrideSteps steps (xs.getD idx 0) := by
        intro steps xs; induction xs with
        | nil => intro idx h; simp at h
        | cons x xs ih =>
            intro idx h
            cases idx with
            | zero => simp only [expandRows36To80Aux, withStrictNat_eq, List.getD_cons_zero]
            | succ idx =>
                simp only [expandRows36To80Aux, withStrictNat_eq, List.getD_cons_succ]
                exact ih idx (by simp at h; omega)
      exact hlen _ rows q (by omega)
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
        · simp only [hok, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hgL ⊢
          exact ⟨pA, nA, sP, sN, rfl, rfl, rfl, rfl, by simpa [Nat.shiftLeft_eq] using hok, rfl⟩
        · simp only [hok, decide_false, Bool.not_false, ↓reduceIte] at hgL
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
      rw [← Finset.sum_mul, Finset.sum_add_distrib, hsPosF, hsNegF, Nat.cast_sum, Nat.cast_sum]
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
  have hrep80 : mkOuterRecContext.rep633_80_1 = ∑ n ∈ Finset.range 633, (1 : ℕ) * (2 ^ 80) ^ n := by
    dsimp only [mkOuterRecContext]
    exact repLimbMaskStrict_eq_sum 633 80 1 (by decide) (by decide)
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
  have hmask721 : mkOuterRecContext.mask721 = 2 ^ (721 * 256) - 1 := by
    dsimp only [mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
  have hmod721 : mkOuterRecContext.mod721 = 2 ^ (721 * 256) := by
    dsimp only [mkOuterRecContext]; rw [Nat.shiftLeft_eq, one_mul]
  have hexp_def : mkOuterRecContext.exp80To256 = mkExpandStrideSteps 10 80 256 := rfl
  rw [hexp_def] at hgScaled
  change biasedLimbOuter ((gScaled + mkOuterRecContext.bias721) &&& mkOuterRecContext.mask721) n = _
  clear hres hres_start hres_eq hloop_spec loopFn hexp_def hpF hnF hsPF hsNF hpF_eq hnF_eq hsPF_eq hsNF_eq
  clear_value posF negF sPosF sNegF gScaled
  generalize mkOuterRecContext.rep633_80_1 = R80 at hgScaled hrep80 ⊢
  generalize mkOuterRecContext.rep633_256_190 = R190 at hgScaled hrep190 ⊢
  generalize mkOuterRecContext.bias721 = B721 at hbias721 ⊢
  generalize mkOuterRecContext.mask721 = K721 at hgScaled hmask721 ⊢
  generalize mkOuterRecContext.mod721 = M721 at hgScaled hmod721 ⊢
  have hgBiased_eq :
      (posF + R80 * ((1 <<< 78) + (sNegF <<< 35))) -
        (negF + R80 * (sPosF <<< 35)) =
      ∑ m ∈ Finset.range 633, (D m).toNat * (2 ^ 80) ^ m := by
    have hz :
        ((posF : ℤ) + (R80 : ℤ) * ((2 ^ 78 : ℤ) + (sNegF : ℤ) * 2 ^ 35)) -
        ((negF : ℤ) + (R80 : ℤ) * ((sPosF : ℤ) * 2 ^ 35)) =
        ∑ n ∈ Finset.range 633, D n * (((2 : ℤ) ^ 80) ^ n) := by
      have hposZ : (posF : ℤ) =
          ∑ n ∈ Finset.range 633,
            (∑ q ∈ Finset.range 104,
              (if 0 < packed36Coeff uRow36 q then packed36Coeff uRow36 q *
                (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0)) * (((2 : ℤ) ^ 80) ^ n) := by
        rw [hposF, Nat.cast_sum]
        have h1 : ∀ q ∈ Finset.range 104,
            ((if 0 < packed36Coeff uRow36 q then
                (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0 : ℕ) : ℤ) =
              ∑ n ∈ Finset.range 633,
                (if 0 < packed36Coeff uRow36 q then packed36Coeff uRow36 q *
                  (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0) * (((2 : ℤ) ^ 80) ^ n) := by
          intro q hq
          rw [Finset.mem_range] at hq
          split_ifs with hp
          · have hnat : ((packed36Coeff uRow36 q).natAbs : ℤ) = packed36Coeff uRow36 q :=
              Int.natAbs_of_nonneg hp.le
            rw [Nat.cast_mul, hnat, hv_eq q hq, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            have hvnn : 0 ≤ packed36Coeff (cols.getD n 0) q + (2 ^ 35 : ℤ) := by
              rw [packedCoeff_eq_natLimb]; omega
            rw [Nat.cast_mul, Int.toNat_of_nonneg hvnn, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
            ring
          · simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
      have hnegZ : (negF : ℤ) =
          ∑ n ∈ Finset.range 633,
            (∑ q ∈ Finset.range 104,
              (if packed36Coeff uRow36 q < 0 then (-packed36Coeff uRow36 q) *
                (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0)) * (((2 : ℤ) ^ 80) ^ n) := by
        rw [hnegF, Nat.cast_sum]
        have h1 : ∀ q ∈ Finset.range 104,
            ((if packed36Coeff uRow36 q < 0 then
                (packed36Coeff uRow36 q).natAbs * ((buildPackedVRowsBiased80 rows).getD q 0) else 0 : ℕ) : ℤ) =
              ∑ n ∈ Finset.range 633,
                (if packed36Coeff uRow36 q < 0 then (-packed36Coeff uRow36 q) *
                  (packed36Coeff (cols.getD n 0) q + 2 ^ 35) else 0) * (((2 : ℤ) ^ 80) ^ n) := by
          intro q hq
          rw [Finset.mem_range] at hq
          split_ifs with hp
          · have hnat : ((packed36Coeff uRow36 q).natAbs : ℤ) = -packed36Coeff uRow36 q := by omega
            rw [Nat.cast_mul, hnat, hv_eq q hq, Nat.cast_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ => ?_
            have hvnn : 0 ≤ packed36Coeff (cols.getD n 0) q + (2 ^ 35 : ℤ) := by
              rw [packedCoeff_eq_natLimb]; omega
            rw [Nat.cast_mul, Int.toNat_of_nonneg hvnn, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
            ring
          · simp
        rw [Finset.sum_congr rfl h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_mul]
      have hsPosZ : (sPosF : ℤ) =
          ∑ q ∈ Finset.range 104,
            (if 0 < packed36Coeff uRow36 q then packed36Coeff uRow36 q else 0) := by
        rw [hsPosF, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with hp
        · exact Int.natAbs_of_nonneg hp.le
        · rfl
      have hsNegZ : (sNegF : ℤ) =
          ∑ q ∈ Finset.range 104,
            (if packed36Coeff uRow36 q < 0 then -packed36Coeff uRow36 q else 0) := by
        rw [hsNegF, Nat.cast_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs with hp
        · omega
        · rfl
      have hrep80Z : (R80 : ℤ) = ∑ n ∈ Finset.range 633, (((2 : ℤ) ^ 80) ^ n) := by
        rw [hrep80, Nat.cast_sum]
        refine Finset.sum_congr rfl fun n _ => by
          rw [one_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
      rw [hposZ, hnegZ, hrep80Z, Finset.sum_mul, Finset.sum_mul,
          ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [mul_comm (((2 : ℤ) ^ 80) ^ n) ((2 ^ 78 : ℤ) + (sNegF : ℤ) * 2 ^ 35),
          mul_comm (((2 : ℤ) ^ 80) ^ n) ((sPosF : ℤ) * 2 ^ 35),
          ← add_mul, ← add_mul, ← sub_mul]
      congr 1
      dsimp only [D]
      rw [hsPosZ, hsNegZ, Finset.sum_mul, Finset.sum_mul]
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
      rw [← hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    have hnn : 0 ≤ ∑ n ∈ Finset.range 633, D n * (((2 : ℤ) ^ 80) ^ n) :=
      Finset.sum_nonneg fun n hn => mul_nonneg (hD_bounds n (Finset.mem_range.mp hn)).1 (by positivity)
    have hsh1 : ((1 <<< 78) + (sNegF <<< 35) : ℕ) = 2 ^ 78 + sNegF * 2 ^ 35 := by
      simp only [Nat.shiftLeft_eq, one_mul]
    have hsh2 : (sPosF <<< 35 : ℕ) = sPosF * 2 ^ 35 := by
      simp only [Nat.shiftLeft_eq]
    have hsub_le : negF + R80 * (sPosF <<< 35) ≤
        posF + R80 * ((1 <<< 78) + (sNegF <<< 35)) := by
      rw [← hz] at hnn
      rw [hsh1, hsh2]
      exact_mod_cast (by linarith : (negF : ℤ) + (R80 : ℤ) * ((sPosF : ℤ) * 2 ^ 35) ≤
        (posF : ℤ) + (R80 : ℤ) * ((2 ^ 78 : ℤ) + (sNegF : ℤ) * 2 ^ 35))
    apply Nat.cast_injective (R := ℤ)
    rw [Nat.cast_sub hsub_le, Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
        hsh1, hsh2]
    have hc1 : ((2 ^ 78 + sNegF * 2 ^ 35 : ℕ) : ℤ) = (2 ^ 78 : ℤ) + (sNegF : ℤ) * 2 ^ 35 := by
      push_cast; ring
    have hc2 : ((sPosF * 2 ^ 35 : ℕ) : ℤ) = (sPosF : ℤ) * 2 ^ 35 := by
      push_cast; ring
    rw [hc1, hc2, hz, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [Nat.cast_mul, Int.toNat_of_nonneg (hD_bounds n hn).1, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have hgBiased_lt :
      (posF + R80 * ((1 <<< 78) + (sNegF <<< 35))) -
        (negF + R80 * (sPosF <<< 35)) < 2 ^ (633 * 80) := by
    rw [hgBiased_eq]
    exact sum_lt_pow_mul 80 633 _ (fun n hn => by
      have := hD_bounds n hn; omega_safe)
  have hexp256 :
      applyStrideSteps (mkExpandStrideSteps 10 80 256)
        ((posF + R80 * ((1 <<< 78) + (sNegF <<< 35))) -
         (negF + R80 * (sPosF <<< 35))) =
      ∑ n ∈ Finset.range 633, (D n).toNat * (2 ^ 256) ^ n := by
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
  have hsub190_le : R190 ≤
      (applyStrideSteps (mkExpandStrideSteps 10 80 256)
        ((posF + R80 * ((1 <<< 78) + (sNegF <<< 35))) -
         (negF + R80 * (sPosF <<< 35))) <<< 112) + M721 := by
    have h1 : R190 < 2 ^ (633 * 256) := by
      rw [hrep190]
      exact sum_lt_pow_mul 256 633 _ (fun _ _ => Nat.pow_lt_pow_right (by decide) (by decide))
    have h2 : 2 ^ (633 * 256) ≤ M721 := by
      rw [hmod721]
      exact Nat.pow_le_pow_right (by decide) (by decide)
    omega_safe
  have hmod_eq :
      ((((gScaled + B721) &&& K721 : ℕ) : ℤ)) ≡
        ((∑ j ∈ Finset.range 721, cVal j * (2 ^ 256) ^ j : ℕ) : ℤ) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] := by
    rw [hmask721, nat_and_two_pow_sub_one, Int.natCast_emod]
    refine (Int.mod_modEq _ _).trans ?_
    rw [hgScaled, hmask721, nat_and_two_pow_sub_one, Nat.cast_add, Int.natCast_emod,
        Nat.cast_sub hsub190_le, Nat.cast_add, hmod721]
    have hstep1 :
        ((((((applyStrideSteps (mkExpandStrideSteps 10 80 256)
              ((posF + R80 * ((1 <<< 78) + (sNegF <<< 35))) -
               (negF + R80 * (sPosF <<< 35))) <<< 112 : ℕ) : ℤ) +
            ((2 ^ (721 * 256) : ℕ) : ℤ) - (R190 : ℤ)) %
            ((2 ^ (721 * 256) : ℕ) : ℤ)) + (B721 : ℤ)) : ℤ) ≡
          ((applyStrideSteps (mkExpandStrideSteps 10 80 256)
              ((posF + R80 * ((1 <<< 78) + (sNegF <<< 35))) -
               (negF + R80 * (sPosF <<< 35))) <<< 112 : ℕ) : ℤ) +
            ((2 ^ (721 * 256) : ℕ) : ℤ) - (R190 : ℤ) +
            (B721 : ℤ) [ZMOD ((2 ^ (721 * 256) : ℕ) : ℤ)] :=
      (Int.mod_modEq _ _).add_right _
    refine hstep1.trans ?_
    rw [hexp256, Nat.shiftLeft_eq, hrep190, hbias721]
    have hcast_sum : ∀ (m : ℕ) (f : ℕ → ℕ),
        ((∑ j ∈ Finset.range m, f j * (2 ^ 256) ^ j : ℕ) : ℤ) =
          ∑ j ∈ Finset.range m, (f j : ℤ) * (((2 : ℤ) ^ 256) ^ j) := by
      intro m f; rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    rw [Nat.cast_mul, hcast_sum 633, hcast_sum 633, hcast_sum 721, hcast_sum 721]
    have h2_112 : ((2 ^ 112 : ℕ) : ℤ) = (2 : ℤ) ^ 112 := by norm_num
    rw [h2_112]
    have hsplit : (∑ j ∈ Finset.range 721, ((cVal j : ℤ) * (((2 : ℤ) ^ 256) ^ j))) =
        (∑ j ∈ Finset.range 633, ((cVal j : ℤ) * (((2 : ℤ) ^ 256) ^ j))) +
        ∑ j ∈ Finset.Ico 633 721, ((cVal j : ℤ) * (((2 : ℤ) ^ 256) ^ j)) :=
      (Finset.sum_range_add_sum_Ico _ (by decide : 633 ≤ 721)).symm
    have hbias_split : (∑ j ∈ Finset.range 721, (((2 ^ 254 : ℕ) : ℤ) * (((2 : ℤ) ^ 256) ^ j))) =
        (∑ j ∈ Finset.range 633, (((2 ^ 254 : ℕ) : ℤ) * (((2 : ℤ) ^ 256) ^ j))) +
        ∑ j ∈ Finset.Ico 633 721, (((2 ^ 254 : ℕ) : ℤ) * (((2 : ℤ) ^ 256) ^ j)) :=
      (Finset.sum_range_add_sum_Ico _ (by decide : 633 ≤ 721)).symm
    have hico : (∑ j ∈ Finset.Ico 633 721, ((cVal j : ℤ) * (((2 : ℤ) ^ 256) ^ j))) =
        ∑ j ∈ Finset.Ico 633 721, (((2 ^ 254 : ℕ) : ℤ) * (((2 : ℤ) ^ 256) ^ j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hnot : ¬ j < 633 := by omega_safe
      simp only [cVal, hnot, ↓reduceIte]
    rw [hsplit, hbias_split, hico, Int.modEq_iff_dvd]
    refine ⟨-1, ?_⟩
    have h633 :
        (∑ x ∈ Finset.range 633, ((D x).toNat : ℤ) * (((2 : ℤ) ^ 256) ^ x)) * ((2 : ℤ) ^ 112) -
          (∑ j ∈ Finset.range 633, ((2 ^ 190 : ℕ) : ℤ) * (((2 : ℤ) ^ 256) ^ j)) +
          (∑ j ∈ Finset.range 633, ((2 ^ 254 : ℕ) : ℤ) * (((2 : ℤ) ^ 256) ^ j)) =
        ∑ j ∈ Finset.range 633, (cVal j : ℤ) * (((2 : ℤ) ^ 256) ^ j) := by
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
      have h190 : ((2 ^ 190 : ℕ) : ℤ) = (2 ^ 78 : ℤ) * (2 : ℤ) ^ 112 := by norm_num
      have h254 : ((2 ^ 254 : ℕ) : ℤ) = (2 ^ 254 : ℤ) := by norm_num
      have h112 : (2 ^ 112 : ℤ) = (2 : ℤ) ^ 112 := by norm_num
      rw [h190, h254, h112]
      ring
    linarith
  have hval_eq : ((gScaled + B721) &&& K721) =
      ∑ j ∈ Finset.range 721, cVal j * (2 ^ 256) ^ j := by
    have h1 : (gScaled + B721) &&& K721 < 2 ^ (721 * 256) := by
      rw [hmask721, nat_and_two_pow_sub_one]; exact Nat.mod_lt _ (by positivity)
    exact nat_eq_of_zmodEq_lt hmod_eq h1 htarget_lt
  rw [biasedLimbOuter, hval_eq, natLimb_sum_of_lt 256 721 cVal hc_lt n hn]
  dsimp only [cVal]
  split_ifs with hlt
  · have hnn : 0 ≤ (∑ q ∈ Finset.range 104,
        packed36Coeff uRow36 q * packed36Coeff (cols.getD n 0) q) * (2 ^ 112 : ℤ) +
        (2 ^ 254 : ℤ) := by
      have := (hD_bounds n hlt).1; dsimp only [D] at this; linarith
    rw [Int.toNat_of_nonneg hnn]; ring
  · push_cast

lemma dotRowToScaledOuterCPS_lt (uRow36 : ℕ) (vRows80 : List ℕ) :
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

lemma dotRowOuterCPS_eta {α : Type}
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


end

end TruthMines.RealGrothendieckConstant
