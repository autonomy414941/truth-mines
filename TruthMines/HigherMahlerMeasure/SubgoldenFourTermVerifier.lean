import TruthMines.HigherMahlerMeasure.SubgoldenFourTermBound

/-!
# Pure-Kernel SOS Certificate Compiler, Fourier-Analytic Bridge, and Packed K-d Tree Verifier

This module builds the pure Lean 4 verification pipeline closing the two remaining subgolden
non-trinomial edge branches `A2` (`|a + b| = 2`, `a = b = ±1`) and `B` (`|a + b| = 1`,
`{a, b} = {±1, 0}`) of Lalín and Sinha (*Ramanujan J.* **26** (2011), Remark 17):

1. **Section 5**: Kronecker multi-stream trigonometric Sum-of-Squares (SOS) verifier
   `checkTrig3Kron`, rational Newton integer hypot upper bound `fastHypotCeil`, and uniform
   trigonometric quadratic-localization envelopes `(T1, E1, Q2, DC)`.
2. **Section 6**: Fixed-point `D = 10⁶` 5D state-space K-d tree arithmetic (`Box5Sigma`,
   `boxAuxSigma`, `hTanBoxInt`, `evalCertSigmaMarginD2`), pure-kernel certificate compiler
   `compileFullCert` (`FullCertData → Option GroupedCertSigma`), 41-mode Fourier orthogonality and
   radial Dominated Convergence analytic soundness (`compileFullCert_sound`), sharded pre-order
   packed stream verifier (`checkPackedStreamSigma`, `SpineProofSigma_sound`), and reciprocal
   reflection dispatch (`subgolden_four_term_of_certified_branches`).
-/

set_option autoImplicit false

namespace TruthMines.HigherMahlerMeasure

open Polynomial Real Finset MeasureTheory




/-! ## Section 5: Pure-Kernel Kronecker 3D Trigonometric SOS Verifier and Arcsin Envelope -/

/-- Entry `(da, db, dc, ac, bs)` representing
`ac * cos(da * θ₁ + db * θ₂ + dc * θ₃) + bs * sin(da * θ₁ + db * θ₂ + dc * θ₃)`. -/
abbrev Trig3Term := ℤ × ℤ × ℤ × ℤ × ℤ

/-- Real evaluation of a single 3D trigonometric term. -/
noncomputable def evalTrig3Term (t : Trig3Term) (θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  let (da, db, dc, ac, bs) := t
  let ω : ℝ := (da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃
  (ac : ℝ) * Real.cos ω + (bs : ℝ) * Real.sin ω

/-- Real evaluation of a 3D trigonometric polynomial given as a list of `Trig3Term`s. -/
noncomputable def evalTrig3 (poly : List Trig3Term) (θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  (poly.map (fun t ↦ evalTrig3Term t θ₁ θ₂ θ₃)).sum

/-- Lexicographic strict order on 3D integer frequency keys. -/
def trig3KeyLt (da₁ db₁ dc₁ da₂ db₂ dc₂ : ℤ) : Bool :=
  decide (da₁ < da₂) ||
    (decide (da₁ = da₂) &&
      (decide (db₁ < db₂) || (decide (db₁ = db₂) && decide (dc₁ < dc₂))))

/-- Sorted frequency-merging insertion into a `List Trig3Term`. -/
def trig3InsertAux (da db dc ac bs : ℤ) : List Trig3Term → List Trig3Term
  | [] =>
      if ac == 0 && bs == 0 then [] else [(da, db, dc, ac, bs)]
  | (a, b, c, ac0, bs0) :: rest =>
      if da == a && db == b && dc == c then
        let ac' := ac0 + ac
        let bs' := bs0 + bs
        if ac' == 0 && bs' == 0 then rest else (a, b, c, ac', bs') :: rest
      else if trig3KeyLt da db dc a b c then
        if ac == 0 && bs == 0 then (a, b, c, ac0, bs0) :: rest
        else (da, db, dc, ac, bs) :: (a, b, c, ac0, bs0) :: rest
      else
        (a, b, c, ac0, bs0) :: trig3InsertAux da db dc ac bs rest

lemma evalTrig3_trig3InsertAux (da db dc ac bs : ℤ) (acc : List Trig3Term) (θ₁ θ₂ θ₃ : ℝ) :
    evalTrig3 (trig3InsertAux da db dc ac bs acc) θ₁ θ₂ θ₃ =
      evalTrig3Term (da, db, dc, ac, bs) θ₁ θ₂ θ₃ + evalTrig3 acc θ₁ θ₂ θ₃ := by
  induction acc with
  | nil =>
      dsimp [trig3InsertAux]
      cases h0 : (ac == 0 && bs == 0)
      · simp [evalTrig3]
      · simp only [↓reduceIte, evalTrig3, List.map_nil, List.sum_nil]
        have hac : ac = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h0).1
        have hbs : bs = 0 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h0).2
        simp [evalTrig3Term, hac, hbs]
  | cons hd rest ih =>
      rcases hd with ⟨a, b, c, ac0, bs0⟩
      dsimp only [trig3InsertAux]
      cases heq : (da == a && db == b && dc == c)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        cases hlt : trig3KeyLt da db dc a b c
        · simp only [Bool.false_eq_true, ↓reduceIte, evalTrig3, List.map_cons, List.sum_cons]
          dsimp only [evalTrig3] at ih
          rw [ih]; ring
        · simp only [↓reduceIte]
          cases h0 : (ac == 0 && bs == 0)
          · simp [evalTrig3]
          · simp only [↓reduceIte]
            have h0' := Bool.and_eq_true_iff.mp h0
            have hac : ac = 0 := beq_iff_eq.mp h0'.1
            have hbs : bs = 0 := beq_iff_eq.mp h0'.2
            simp [evalTrig3, evalTrig3Term, hac, hbs]
      · simp only [↓reduceIte]
        have h12 := Bool.and_eq_true_iff.mp heq
        have h1 := Bool.and_eq_true_iff.mp h12.1
        have hda : da = a := beq_iff_eq.mp h1.1
        have hdb : db = b := beq_iff_eq.mp h1.2
        have hdc : dc = c := beq_iff_eq.mp h12.2
        subst hda hdb hdc
        cases h0 : (ac0 + ac == 0 && bs0 + bs == 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, evalTrig3, List.map_cons, List.sum_cons,
            evalTrig3Term]
          push_cast; ring
        · simp only [↓reduceIte]
          have h0' := Bool.and_eq_true_iff.mp h0
          have hac' : ac0 + ac = 0 := beq_iff_eq.mp h0'.1
          have hbs' : bs0 + bs = 0 := beq_iff_eq.mp h0'.2
          simp only [evalTrig3, List.map_cons, List.sum_cons, evalTrig3Term]
          have hac_r : (ac0 : ℝ) + (ac : ℝ) = 0 := by exact_mod_cast hac'
          have hbs_r : (bs0 : ℝ) + (bs : ℝ) = 0 := by exact_mod_cast hbs'
          linarith [congr_arg (· * Real.cos ((da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃)) hac_r,
            congr_arg (· * Real.sin ((da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃)) hbs_r]

/-- Canonicalize `(da, db, dc)` into `(0, 0, 0)` or lexicographically positive `(da, db, dc) > 0`
and merge into `(c0, rest)`. -/
def trig3AddTerm (st : ℤ × List Trig3Term) (da db dc ac bs : ℤ) : ℤ × List Trig3Term :=
  if da == 0 && db == 0 && dc == 0 then
    (st.1 + ac, st.2)
  else if trig3KeyLt 0 0 0 da db dc then
    (st.1, trig3InsertAux da db dc ac bs st.2)
  else
    (st.1, trig3InsertAux (-da) (-db) (-dc) ac (-bs) st.2)

lemma eval_trig3AddTerm (st : ℤ × List Trig3Term) (da db dc ac bs : ℤ) (θ₁ θ₂ θ₃ : ℝ) :
    let st' := trig3AddTerm st da db dc ac bs
    (st'.1 : ℝ) + evalTrig3 st'.2 θ₁ θ₂ θ₃ =
      ((st.1 : ℝ) + evalTrig3 st.2 θ₁ θ₂ θ₃) +
        evalTrig3Term (da, db, dc, ac, bs) θ₁ θ₂ θ₃ := by
  dsimp only [trig3AddTerm]
  cases h0 : (da == 0 && db == 0 && dc == 0)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases hpos : trig3KeyLt 0 0 0 da db dc
    · simp only [Bool.false_eq_true, ↓reduceIte, evalTrig3_trig3InsertAux, evalTrig3Term]
      have hneg :
          ((-da : ℤ) : ℝ) * θ₁ + ((-db : ℤ) : ℝ) * θ₂ + ((-dc : ℤ) : ℝ) * θ₃ =
            -((da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃) := by push_cast; ring
      rw [hneg, Real.cos_neg, Real.sin_neg]
      push_cast; ring
    · simp only [↓reduceIte, evalTrig3_trig3InsertAux]; ring
  · simp only [↓reduceIte]
    have h12 := Bool.and_eq_true_iff.mp h0
    have h1 := Bool.and_eq_true_iff.mp h12.1
    have hda : da = 0 := beq_iff_eq.mp h1.1
    have hdb : db = 0 := beq_iff_eq.mp h1.2
    have hdc : dc = 0 := beq_iff_eq.mp h12.2
    simp [evalTrig3Term, hda, hdb, hdc]; ring

/-- Fixed-fuel Newton iteration for kernel-friendly `⌈√(ac² + bs²)⌉` (avoiding `WellFounded.fix`). -/
def fastSqrtIter : ℕ → ℕ → ℕ → ℕ
  | 0, _, g => g
  | fuel + 1, s, g =>
      if Nat.beq g 0 then 0
      else
        let nxt := (g + s / g) / 2
        if Nat.ble g nxt then g else fastSqrtIter fuel s nxt

/-- Certified `WellFounded.fix`-free integer upper bound on `√(ac² + bs²)`. -/
def fastHypotCeil (ac bs : ℤ) : ℕ :=
  let aa : ℕ := ac.natAbs
  let bb : ℕ := bs.natAbs
  let s : ℕ := aa * aa + bb * bb
  if Nat.beq s 0 then 0
  else
    let g0 : ℕ := aa + bb
    let cand : ℕ := fastSqrtIter 24 (s - 1) g0 + 1
    if Nat.ble s (cand * cand) then cand else g0

lemma abs_trig_le_fastHypotCeil (ac bs : ℤ) (ω : ℝ) :
    |(ac : ℝ) * Real.cos ω + (bs : ℝ) * Real.sin ω| ≤ ((fastHypotCeil ac bs : ℕ) : ℝ) := by
  dsimp [fastHypotCeil]
  set aa : ℕ := ac.natAbs
  set bb : ℕ := bs.natAbs
  set s : ℕ := aa * aa + bb * bb
  have hs_eq : (s : ℝ) = (ac : ℝ) ^ 2 + (bs : ℝ) ^ 2 := by
    have h1 : (ac.natAbs : ℤ) * (ac.natAbs : ℤ) = ac * ac := Int.natAbs_mul_self
    have h2 : (bs.natAbs : ℤ) * (bs.natAbs : ℤ) = bs * bs := Int.natAbs_mul_self
    have h1r : ((ac.natAbs : ℤ) : ℝ) * ((ac.natAbs : ℤ) : ℝ) = (ac : ℝ) * (ac : ℝ) := by
      exact_mod_cast h1
    have h2r : ((bs.natAbs : ℤ) : ℝ) * ((bs.natAbs : ℤ) : ℝ) = (bs : ℝ) * (bs : ℝ) := by
      exact_mod_cast h2
    simp only [Int.cast_natCast] at h1r h2r
    dsimp [s, aa, bb]; push_cast; nlinarith
  cases hs0 : Nat.beq s 0
  · simp only [Bool.false_eq_true, ↓reduceIte]
    set g0 : ℕ := aa + bb
    set cand : ℕ := fastSqrtIter 24 (s - 1) g0 + 1
    set m : ℕ := if Nat.ble s (cand * cand) then cand else g0
    have hm_sq : s ≤ m * m := by
      dsimp [m]
      cases hb : Nat.ble s (cand * cand)
      · simp only [Bool.false_eq_true, ↓reduceIte]; dsimp [s, g0]; nlinarith
      · simp only [↓reduceIte]; exact Nat.le_of_ble_eq_true hb
    have hm_sq_r : (ac : ℝ) ^ 2 + (bs : ℝ) ^ 2 ≤ ((m : ℕ) : ℝ) ^ 2 := by
      rw [← hs_eq]
      have : (s : ℝ) ≤ ((m * m : ℕ) : ℝ) := by exact_mod_cast hm_sq
      simpa [sq] using this
    have hcs :
        ((ac : ℝ) * Real.cos ω + (bs : ℝ) * Real.sin ω) ^ 2 +
          ((ac : ℝ) * Real.sin ω - (bs : ℝ) * Real.cos ω) ^ 2 =
        (ac : ℝ) ^ 2 + (bs : ℝ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq ω
      calc
        ((ac : ℝ) * Real.cos ω + (bs : ℝ) * Real.sin ω) ^ 2 +
            ((ac : ℝ) * Real.sin ω - (bs : ℝ) * Real.cos ω) ^ 2
          = ((ac : ℝ) ^ 2 + (bs : ℝ) ^ 2) * (Real.sin ω ^ 2 + Real.cos ω ^ 2) := by ring
        _ = (ac : ℝ) ^ 2 + (bs : ℝ) ^ 2 := by rw [hsc, mul_one]
    have hle_sq : ((ac : ℝ) * Real.cos ω + (bs : ℝ) * Real.sin ω) ^ 2 ≤ ((m : ℕ) : ℝ) ^ 2 := by
      nlinarith [sq_nonneg ((ac : ℝ) * Real.sin ω - (bs : ℝ) * Real.cos ω)]
    exact abs_le.mpr (abs_le_of_sq_le_sq' hle_sq (Nat.cast_nonneg m))
  · simp only [↓reduceIte, Nat.cast_zero]
    have hs0' : s = 0 := Nat.eq_of_beq_eq_true hs0
    rw [hs0', Nat.cast_zero] at hs_eq
    have hac0 : (ac : ℝ) = 0 := by nlinarith [sq_nonneg (ac : ℝ), sq_nonneg (bs : ℝ)]
    have hbs0 : (bs : ℝ) = 0 := by nlinarith [sq_nonneg (ac : ℝ), sq_nonneg (bs : ℝ)]
    simp [hac0, hbs0]

lemma abs_trig_le_l1 (ac bs : ℤ) (ω : ℝ) :
    |(ac : ℝ) * Real.cos ω + (bs : ℝ) * Real.sin ω| ≤
      ((ac.natAbs + bs.natAbs : ℕ) : ℝ) := by
  have habs_a : |(ac : ℝ)| = (ac.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have habs_b : |(bs : ℝ)| = (bs.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  have h1 : |(ac : ℝ) * Real.cos ω| ≤ (ac.natAbs : ℝ) := by
    rw [abs_mul, habs_a]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_cos_le_one ω)
  have h2 : |(bs : ℝ) * Real.sin ω| ≤ (bs.natAbs : ℝ) := by
    rw [abs_mul, habs_b]
    exact mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.abs_sin_le_one ω)
  calc
    |(ac : ℝ) * Real.cos ω + (bs : ℝ) * Real.sin ω|
      ≤ |(ac : ℝ) * Real.cos ω| + |(bs : ℝ) * Real.sin ω| := abs_add_le _ _
    _ ≤ (ac.natAbs : ℝ) + (bs.natAbs : ℝ) := add_le_add h1 h2
    _ = ((ac.natAbs + bs.natAbs : ℕ) : ℝ) := by push_cast; rfl

/-! ### Kronecker 96-Bit Base-`R` 3D Trigonometric SOS Verifier -/

/-- `2^96`: Kronecker base for carry-free nonnegative polynomial multiplication. -/
def kronBase : ℕ := 79228162514264337593543950336

/-- 1D Kronecker slot `(da * (2 * D₂ + 1) + db) * (2 * D₃ + 1) + dc`. -/
def encodeSlot (D₂ D₃ : ℕ) (da db dc : ℤ) : ℤ :=
  (da * (2 * (D₂ : ℤ) + 1) + db) * (2 * (D₃ : ℤ) + 1) + dc

/-- Euclidean inverse of `encodeSlot D₂ D₃` onto `ℤ × [-D₂, D₂] × [-D₃, D₃]`. -/
def decodeSlot (D₂ D₃ : ℕ) (s : ℤ) : ℤ × ℤ × ℤ :=
  let S₂ : ℤ := 2 * (D₂ : ℤ) + 1
  let S₃ : ℤ := 2 * (D₃ : ℤ) + 1
  let dc : ℤ := (s + (D₃ : ℤ)) % S₃ - (D₃ : ℤ)
  let q₁ : ℤ := (s + (D₃ : ℤ)) / S₃
  let db : ℤ := (q₁ + (D₂ : ℤ)) % S₂ - (D₂ : ℤ)
  let da : ℤ := (q₁ + (D₂ : ℤ)) / S₂
  (da, db, dc)

private lemma decodeSlot_encodeSlot (D₂ D₃ : ℕ) (da db dc : ℤ)
    (hdb1 : -(D₂ : ℤ) ≤ db) (hdb2 : db ≤ (D₂ : ℤ))
    (hdc1 : -(D₃ : ℤ) ≤ dc) (hdc2 : dc ≤ (D₃ : ℤ)) :
    decodeSlot D₂ D₃ (encodeSlot D₂ D₃ da db dc) = (da, db, dc) := by
  dsimp [decodeSlot, encodeSlot]
  set S₂ : ℤ := 2 * (D₂ : ℤ) + 1
  set S₃ : ℤ := 2 * (D₃ : ℤ) + 1
  have hS₂ : 0 < S₂ := by dsimp [S₂]; omega
  have hS₃ : 0 < S₃ := by dsimp [S₃]; omega
  have hr₃_eq :
      ((da * S₂ + db) * S₃ + dc + (D₃ : ℤ)) = (dc + (D₃ : ℤ)) + (da * S₂ + db) * S₃ := by ring
  have hr₃_0 : 0 ≤ dc + (D₃ : ℤ) := by omega
  have hr₃_lt : dc + (D₃ : ℤ) < S₃ := by dsimp [S₃]; omega
  have hmod₃ : (((da * S₂ + db) * S₃ + dc + (D₃ : ℤ)) % S₃) = dc + (D₃ : ℤ) := by
    rw [hr₃_eq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr₃_0 hr₃_lt]
  have hdiv₃ : (((da * S₂ + db) * S₃ + dc + (D₃ : ℤ)) / S₃) = da * S₂ + db := by
    rw [hr₃_eq, Int.add_mul_ediv_right _ _ hS₃.ne', Int.ediv_eq_zero_of_lt hr₃_0 hr₃_lt, zero_add]
  rw [hmod₃, hdiv₃]
  have hr₂_eq : da * S₂ + db + (D₂ : ℤ) = (db + (D₂ : ℤ)) + da * S₂ := by ring
  have hr₂_0 : 0 ≤ db + (D₂ : ℤ) := by omega
  have hr₂_lt : db + (D₂ : ℤ) < S₂ := by dsimp [S₂]; omega
  have hmod₂ : ((da * S₂ + db + (D₂ : ℤ)) % S₂) = db + (D₂ : ℤ) := by
    rw [hr₂_eq, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hr₂_0 hr₂_lt]
  have hdiv₂ : ((da * S₂ + db + (D₂ : ℤ)) / S₂) = da := by
    rw [hr₂_eq, Int.add_mul_ediv_right _ _ hS₂.ne', Int.ediv_eq_zero_of_lt hr₂_0 hr₂_lt, zero_add]
  rw [hmod₂, hdiv₂]
  exact Prod.ext rfl (Prod.ext (by simp) (by simp))

private lemma encodeSlot_decodeSlot (D₂ D₃ : ℕ) (s : ℤ) :
    -(D₂ : ℤ) ≤ (decodeSlot D₂ D₃ s).2.1 ∧ (decodeSlot D₂ D₃ s).2.1 ≤ (D₂ : ℤ) ∧
      -(D₃ : ℤ) ≤ (decodeSlot D₂ D₃ s).2.2 ∧ (decodeSlot D₂ D₃ s).2.2 ≤ (D₃ : ℤ) ∧
      encodeSlot D₂ D₃ (decodeSlot D₂ D₃ s).1 (decodeSlot D₂ D₃ s).2.1 (decodeSlot D₂ D₃ s).2.2 = s := by
  dsimp [decodeSlot, encodeSlot]
  set S₂ : ℤ := 2 * (D₂ : ℤ) + 1
  set S₃ : ℤ := 2 * (D₃ : ℤ) + 1
  have hS₂ : 0 < S₂ := by dsimp [S₂]; omega
  have hS₃ : 0 < S₃ := by dsimp [S₃]; omega
  have hm₃_0 : 0 ≤ (s + (D₃ : ℤ)) % S₃ := Int.emod_nonneg _ hS₃.ne'
  have hm₃_lt : (s + (D₃ : ℤ)) % S₃ < 2 * (D₃ : ℤ) + 1 := Int.emod_lt_of_pos _ hS₃
  have hdiv_mod₃ := Int.mul_ediv_add_emod (s + (D₃ : ℤ)) S₃
  set q₁ : ℤ := (s + (D₃ : ℤ)) / S₃
  have hm₂_0 : 0 ≤ (q₁ + (D₂ : ℤ)) % S₂ := Int.emod_nonneg _ hS₂.ne'
  have hm₂_lt : (q₁ + (D₂ : ℤ)) % S₂ < 2 * (D₂ : ℤ) + 1 := Int.emod_lt_of_pos _ hS₂
  have hdiv_mod₂ := Int.mul_ediv_add_emod (q₁ + (D₂ : ℤ)) S₂
  have hb1 : -(D₂ : ℤ) ≤ (q₁ + (D₂ : ℤ)) % S₂ - (D₂ : ℤ) := by omega
  have hb2 : (q₁ + (D₂ : ℤ)) % S₂ - (D₂ : ℤ) ≤ (D₂ : ℤ) := by omega
  have hc1 : -(D₃ : ℤ) ≤ (s + (D₃ : ℤ)) % S₃ - (D₃ : ℤ) := by omega
  have hc2 : (s + (D₃ : ℤ)) % S₃ - (D₃ : ℤ) ≤ (D₃ : ℤ) := by omega
  refine ⟨hb1, hb2, hc1, hc2, ?_⟩
  have hq₁ : ((q₁ + (D₂ : ℤ)) / S₂) * S₂ + ((q₁ + (D₂ : ℤ)) % S₂ - (D₂ : ℤ)) = q₁ := by
    nlinarith
  rw [hq₁]
  nlinarith

/-- Angle decoded from a 1D Kronecker slot `s : ℤ`. -/
noncomputable def decodeAngle (D₂ D₃ : ℕ) (θ₁ θ₂ θ₃ : ℝ) (s : ℤ) : ℝ :=
  let (da, db, dc) := decodeSlot D₂ D₃ s
  (da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃

private lemma decodeAngle_zero (D₂ D₃ : ℕ) (θ₁ θ₂ θ₃ : ℝ) :
    decodeAngle D₂ D₃ θ₁ θ₂ θ₃ 0 = 0 := by
  have h0 : decodeSlot D₂ D₃ 0 = (0, 0, 0) := by
    simpa [encodeSlot] using
      decodeSlot_encodeSlot D₂ D₃ 0 0 0 (by omega) (by omega) (by omega) (by omega)
  simp [decodeAngle, h0]

private lemma decodeAngle_neg (D₂ D₃ : ℕ) (θ₁ θ₂ θ₃ : ℝ) (s : ℤ) :
    decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (-s) = -decodeAngle D₂ D₃ θ₁ θ₂ θ₃ s := by
  have hs := encodeSlot_decodeSlot D₂ D₃ s
  rcases hdec : decodeSlot D₂ D₃ s with ⟨da, db, dc⟩
  rw [hdec] at hs
  dsimp only at hs
  rcases hs with ⟨hdb1, hdb2, hdc1, hdc2, henc⟩
  have hneg_enc : encodeSlot D₂ D₃ (-da) (-db) (-dc) = -s := by
    rw [← henc]; dsimp [encodeSlot]; ring
  have hdec_neg : decodeSlot D₂ D₃ (-s) = (-da, -db, -dc) := by
    rw [← hneg_enc]
    exact decodeSlot_encodeSlot D₂ D₃ (-da) (-db) (-dc) (by omega) (by omega) (by omega) (by omega)
  simp only [decodeAngle, hdec, hdec_neg]
  push_cast; ring

/-- Nonnegative Kronecker slot `(a * (2 * D₂ + 1) + b) * (2 * D₃ + 1) + c` of linear grid index `u`. -/
def kronGridSlot (D₂ D₃ u : ℕ) : ℕ :=
  let M₂ := D₂ + 1
  let M₃ := D₃ + 1
  let c := u % M₃
  let b := (u / M₃) % M₂
  let a := u / (M₂ * M₃)
  (a * (2 * D₂ + 1) + b) * (2 * D₃ + 1) + c

private lemma kronGridSlot_le (D₁ D₂ D₃ u : ℕ)
    (hu : u < (D₁ + 1) * (D₂ + 1) * (D₃ + 1)) :
    kronGridSlot D₂ D₃ u ≤ (D₁ * (2 * D₂ + 1) + D₂) * (2 * D₃ + 1) + D₃ := by
  dsimp [kronGridSlot]
  set M₂ := D₂ + 1
  set M₃ := D₃ + 1
  have hc : u % M₃ ≤ D₃ := Nat.lt_succ_iff.mp (Nat.mod_lt u (Nat.succ_pos D₃))
  have hb : (u / M₃) % M₂ ≤ D₂ := Nat.lt_succ_iff.mp (Nat.mod_lt _ (Nat.succ_pos D₂))
  have ha : u / (M₂ * M₃) ≤ D₁ := by
    apply Nat.lt_succ_iff.mp
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.succ_pos D₂) (Nat.succ_pos D₃))]
    simpa [M₂, M₃, Nat.mul_assoc] using hu
  have h1 : (u / (M₂ * M₃)) * (2 * D₂ + 1) + (u / M₃) % M₂ ≤ D₁ * (2 * D₂ + 1) + D₂ :=
    Nat.add_le_add (Nat.mul_le_mul_right _ ha) hb
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) hc

private lemma decodeAngle_kronGridSlot_sub (D₂ D₃ u v : ℕ) (θ₁ θ₂ θ₃ : ℝ) :
    decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((kronGridSlot D₂ D₃ u : ℤ) - (kronGridSlot D₂ D₃ v : ℤ)) =
      decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (kronGridSlot D₂ D₃ u : ℤ) -
        decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (kronGridSlot D₂ D₃ v : ℤ) := by
  set M₂ := D₂ + 1
  set M₃ := D₃ + 1
  set cu : ℤ := ((u % M₃ : ℕ) : ℤ)
  set bu : ℤ := (((u / M₃) % M₂ : ℕ) : ℤ)
  set au : ℤ := ((u / (M₂ * M₃) : ℕ) : ℤ)
  set cv : ℤ := ((v % M₃ : ℕ) : ℤ)
  set bv : ℤ := (((v / M₃) % M₂ : ℕ) : ℤ)
  set av : ℤ := ((v / (M₂ * M₃) : ℕ) : ℤ)
  have hcu : 0 ≤ cu ∧ cu ≤ (D₃ : ℤ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    dsimp [cu]; exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt u (Nat.succ_pos D₃))
  have hbu : 0 ≤ bu ∧ bu ≤ (D₂ : ℤ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    dsimp [bu]; exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt (u / M₃) (Nat.succ_pos D₂))
  have hcv : 0 ≤ cv ∧ cv ≤ (D₃ : ℤ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    dsimp [cv]; exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt v (Nat.succ_pos D₃))
  have hbv : 0 ≤ bv ∧ bv ≤ (D₂ : ℤ) := by
    refine ⟨Nat.cast_nonneg _, ?_⟩
    dsimp [bv]; exact_mod_cast Nat.lt_succ_iff.mp (Nat.mod_lt (v / M₃) (Nat.succ_pos D₂))
  have heu : (kronGridSlot D₂ D₃ u : ℤ) = encodeSlot D₂ D₃ au bu cu := by
    dsimp [kronGridSlot, encodeSlot, au, bu, cu, M₂, M₃]
  have hev : (kronGridSlot D₂ D₃ v : ℤ) = encodeSlot D₂ D₃ av bv cv := by
    dsimp [kronGridSlot, encodeSlot, av, bv, cv, M₂, M₃]
  have hsub : (kronGridSlot D₂ D₃ u : ℤ) - (kronGridSlot D₂ D₃ v : ℤ) =
      encodeSlot D₂ D₃ (au - av) (bu - bv) (cu - cv) := by
    rw [heu, hev]; dsimp [encodeSlot]; ring
  have hdu := decodeSlot_encodeSlot D₂ D₃ au bu cu (by omega) hbu.2 (by omega) hcu.2
  have hdv := decodeSlot_encodeSlot D₂ D₃ av bv cv (by omega) hbv.2 (by omega) hcv.2
  have hds := decodeSlot_encodeSlot D₂ D₃ (au - av) (bu - bv) (cu - cv)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only [decodeAngle]
  rw [hsub, hds, heu, hdu, hev, hdv]
  push_cast; ring

/-- Unpack one 64-bit `(rawRe, rawIm)` chunk into nonnegative parts `(xp, xm, yp, ym)`. -/
def unpackSosChunk (chunk : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let rawRe := chunk % 4294967296
  let rawIm := chunk / 4294967296
  let xp := if Nat.ble 2147483648 rawRe then rawRe - 2147483648 else 0
  let xm := if Nat.ble 2147483648 rawRe then 0 else 2147483648 - rawRe
  let yp := if Nat.ble 2147483648 rawIm then rawIm - 2147483648 else 0
  let ym := if Nat.ble 2147483648 rawIm then 0 else 2147483648 - rawIm
  (xp, xm, yp, ym)

/-- Fast accumulator for unpacking a single SOS factor blob. -/
structure BlobEvalAcc where
  xpR : ℕ
  xmR : ℕ
  ypR : ℕ
  ymR : ℕ
  xrpR : ℕ
  xrmR : ℕ
  yrpR : ℕ
  yrmR : ℕ
  sxp : ℕ
  sxm : ℕ
  syp : ℕ
  sym : ℕ

/-- Walk precomputed `(R^k, R^(nMax - k))` pairs to evaluate one SOS factor blob in `O(M)` ops. -/
def evalSosBlobAux : List (ℕ × ℕ) → ℕ → BlobEvalAcc → BlobEvalAcc
  | [], _, acc => acc
  | (pFwd, pRev) :: rest, cur, acc =>
      let (xp, xm, yp, ym) := unpackSosChunk (cur % 18446744073709551616)
      evalSosBlobAux rest (cur / 18446744073709551616)
        { xpR := acc.xpR + xp * pFwd
          xmR := acc.xmR + xm * pFwd
          ypR := acc.ypR + yp * pFwd
          ymR := acc.ymR + ym * pFwd
          xrpR := acc.xrpR + xp * pRev
          xrmR := acc.xrmR + xm * pRev
          yrpR := acc.yrpR + yp * pRev
          yrmR := acc.yrmR + ym * pRev
          sxp := acc.sxp + xp
          sxm := acc.sxm + xm
          syp := acc.syp + yp
          sym := acc.sym + ym }

/-- Accumulator for summing SOS Gram streams across all rank-1 factors `blobs`. -/
structure SosStreamAcc where
  rePosR : ℕ
  reNegR : ℕ
  imPosR : ℕ
  imNegR : ℕ
  rePos1 : ℕ
  reNeg1 : ℕ
  imPos1 : ℕ
  imNeg1 : ℕ

def evalAllSosBlobs : List (ℕ × ℕ) → List ℕ → SosStreamAcc → SosStreamAcc
  | _, [], acc => acc
  | pows, b :: bs, acc =>
      let e := evalSosBlobAux pows b ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      evalAllSosBlobs pows bs
        { rePosR := acc.rePosR + (e.xpR * e.xrpR + e.xmR * e.xrmR + e.ypR * e.yrpR + e.ymR * e.yrmR)
          reNegR := acc.reNegR + (e.xpR * e.xrmR + e.xmR * e.xrpR + e.ypR * e.yrmR + e.ymR * e.yrpR)
          imPosR := acc.imPosR + (e.xpR * e.yrpR + e.xmR * e.yrmR + e.ypR * e.xrmR + e.ymR * e.xrpR)
          imNegR := acc.imNegR + (e.xpR * e.yrmR + e.xmR * e.yrpR + e.ypR * e.xrpR + e.ymR * e.xrmR)
          rePos1 := acc.rePos1 + (e.sxp * e.sxp + e.sxm * e.sxm + e.syp * e.syp + e.sym * e.sym)
          reNeg1 := acc.reNeg1 + (2 * e.sxp * e.sxm + 2 * e.syp * e.sym)
          imPos1 := acc.imPos1 + (e.sxp * e.syp + e.sxm * e.sym + e.syp * e.sxm + e.sym * e.sxp)
          imNeg1 := acc.imNeg1 + (e.sxp * e.sym + e.sxm * e.syp + e.syp * e.sxp + e.sym * e.sxm) }

/-- Accumulator for target polynomial `poly : List Trig3Term`. -/
structure TargStreamAcc where
  ok : Bool
  trePR : ℕ
  treNR : ℕ
  timPR : ℕ
  timNR : ℕ
  treP1 : ℕ
  treN1 : ℕ
  timP1 : ℕ
  timN1 : ℕ

def evalTargStream (D₂ D₃ nMax : ℕ) : List Trig3Term → TargStreamAcc → TargStreamAcc
  | [], acc => acc
  | (da, db, dc, ac, bs) :: rest, acc =>
      if !acc.ok then acc
      else if !(Nat.ble db.natAbs D₂ && Nat.ble dc.natAbs D₃) then
        { acc with ok := false }
      else
        let slotI : ℤ := encodeSlot D₂ D₃ da db dc
        if decide (slotI ≤ 0) then
          { acc with ok := false }
        else
          let s : ℕ := slotI.toNat
          if !(Nat.ble s nMax) then
            { acc with ok := false }
          else
            let acP : ℕ := if decide (0 ≤ ac) then ac.toNat else 0
            let acN : ℕ := if decide (0 ≤ ac) then 0 else (-ac).toNat
            let bsP : ℕ := if decide (0 ≤ bs) then bs.toNat else 0
            let bsN : ℕ := if decide (0 ≤ bs) then 0 else (-bs).toNat
            let pR : ℕ := kronBase ^ s
            evalTargStream D₂ D₃ nMax rest
              { ok := true
                trePR := acc.trePR + acP * pR
                treNR := acc.treNR + acN * pR
                timPR := acc.timPR + bsP * pR
                timNR := acc.timNR + bsN * pR
                treP1 := acc.treP1 + acP
                treN1 := acc.treN1 + acN
                timP1 := acc.timP1 + bsP
                timN1 := acc.timN1 + bsN }

/-- Scan `count` base-`kronBase` digits (`s = 1 .. nMax`) and accumulate `∑ (|dRe| + |dIm|)`. -/
def scanKronTailL1 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, acc => acc
  | fuel + 1, reA, reB, imA, imB, acc =>
      let ra := reA % kronBase
      let rb := reB % kronBase
      let ia := imA % kronBase
      let ib := imB % kronBase
      let dRe := if Nat.ble rb ra then ra - rb else rb - ra
      let dIm := if Nat.ble ib ia then ia - ib else ib - ia
      scanKronTailL1 fuel (reA / kronBase) (reB / kronBase)
        (imA / kronBase) (imB / kronBase) (acc + dRe + dIm)

/-- Pure-kernel GMP Kronecker 3D trigonometric SOS + `ℓ¹`-residual positivity verifier for
`(r0 : ℝ) + evalTrig3 poly θ₁ θ₂ θ₃ ≥ 0`. -/
def checkTrig3Kron (D₁ D₂ D₃ : ℕ) (r0 : ℤ) (poly : List Trig3Term) (blobs : List ℕ) : Bool :=
  let M : ℕ := (D₁ + 1) * (D₂ + 1) * (D₃ + 1)
  let nMax : ℕ := (D₁ * (2 * D₂ + 1) + D₂) * (2 * D₃ + 1) + D₃
  let tAcc := evalTargStream D₂ D₃ nMax poly ⟨true, 0, 0, 0, 0, 0, 0, 0, 0⟩
  if !tAcc.ok then false
  else
    let ks : List ℕ := (List.range M).map (kronGridSlot D₂ D₃)
    let pows : List (ℕ × ℕ) := ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))
    let sAcc := evalAllSosBlobs pows blobs ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    let okCarry : Bool :=
      Nat.ble (tAcc.treP1 + 2 * sAcc.reNeg1 + 1) kronBase &&
      Nat.ble (tAcc.treN1 + 2 * sAcc.rePos1 + 1) kronBase &&
      Nat.ble (tAcc.timP1 + 2 * sAcc.imNeg1 + 1) kronBase &&
      Nat.ble (tAcc.timN1 + 2 * sAcc.imPos1 + 1) kronBase
    if !okCarry then false
    else
      let pMid : ℕ := kronBase ^ nMax
      let pShift : ℕ := pMid * kronBase
      let c0Pos : ℕ := (sAcc.rePosR / pMid) % kronBase
      let c0Neg : ℕ := (sAcc.reNegR / pMid) % kronBase
      let c0Sos : ℤ := (c0Pos : ℤ) - (c0Neg : ℤ)
      let streamReA : ℕ := pMid * tAcc.trePR + 2 * sAcc.reNegR
      let streamReB : ℕ := pMid * tAcc.treNR + 2 * sAcc.rePosR
      let streamImA : ℕ := pMid * tAcc.timPR + 2 * sAcc.imNegR
      let streamImB : ℕ := pMid * tAcc.timNR + 2 * sAcc.imPosR
      let tail : ℕ :=
        scanKronTailL1 nMax
          (streamReA / pShift) (streamReB / pShift)
          (streamImA / pShift) (streamImB / pShift) 0
      decide ((tail : ℤ) ≤ r0 - c0Sos)

private lemma kronBase_pos : 0 < kronBase := by decide

private lemma poly_coeff_lt_of_eval_one_lt (P : ℕ[X]) {R : ℕ} (hP : P.eval 1 < R) (k : ℕ) :
    P.coeff k < R := by
  set N : ℕ := max (P.natDegree + 1) (k + 1)
  have hdeg : P.natDegree < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hkN : k ∈ Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
  have hev : P.eval 1 = ∑ i ∈ Finset.range N, P.coeff i * 1 ^ i :=
    Polynomial.eval_eq_sum_range' hdeg 1
  have hle : P.coeff k * 1 ^ k ≤ ∑ i ∈ Finset.range N, P.coeff i * 1 ^ i :=
    Finset.single_le_sum (f := fun i ↦ P.coeff i * 1 ^ i) (fun _ _ ↦ Nat.zero_le _) hkN
  rw [hev] at hP
  simpa using lt_of_le_of_lt hle hP

private lemma sum_coeff_pow_lt_pow {f : ℕ → ℕ} {R : ℕ} (k : ℕ) (_hR : 0 < R)
    (hf : ∀ i < k, f i < R) :
    (∑ i ∈ Finset.range k, f i * R ^ i) < R ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ']
      have h1 : (∑ i ∈ Finset.range k, f i * R ^ i) < R ^ k :=
        ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
      have h2 : f k + 1 ≤ R := hf k (Nat.lt_succ_self k)
      calc
        (∑ i ∈ Finset.range k, f i * R ^ i) + f k * R ^ k
          < R ^ k + f k * R ^ k := Nat.add_lt_add_right h1 _
        _ = (f k + 1) * R ^ k := by ring
        _ ≤ R * R ^ k := Nat.mul_le_mul_right _ h2

private lemma poly_eval_div_pow_mod_eq_coeff (P : ℕ[X]) {R : ℕ} (hR : 0 < R)
    (hP : P.eval 1 < R) (k : ℕ) :
    (P.eval R / R ^ k) % R = P.coeff k := by
  have hcoeff : ∀ i : ℕ, P.coeff i < R := poly_coeff_lt_of_eval_one_lt P hP
  set N : ℕ := max (P.natDegree + 1) (k + 1)
  have hdeg : P.natDegree < N := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hk1 : k + 1 ≤ N := le_max_right _ _
  have hev : P.eval R = ∑ i ∈ Finset.range N, P.coeff i * R ^ i :=
    Polynomial.eval_eq_sum_range' hdeg R
  have hN_eq : N = (k + 1) + (N - (k + 1)) := (Nat.add_sub_of_le hk1).symm
  rw [hev, hN_eq, Finset.sum_range_add, Finset.sum_range_succ]
  set low : ℕ := ∑ i ∈ Finset.range k, P.coeff i * R ^ i
  have hlow : low < R ^ k := sum_coeff_pow_lt_pow k hR (fun i _ ↦ hcoeff i)
  have htail :
      (∑ x ∈ Finset.range (N - (k + 1)), P.coeff (k + 1 + x) * R ^ (k + 1 + x)) =
        (∑ x ∈ Finset.range (N - (k + 1)), P.coeff (k + 1 + x) * R ^ x) * R * R ^ k := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show k + 1 + x = x + 1 + k by omega, pow_add, pow_succ]
    ring
  rw [htail]
  set Q : ℕ := ∑ x ∈ Finset.range (N - (k + 1)), P.coeff (k + 1 + x) * R ^ x
  have hcomb :
      low + P.coeff k * R ^ k + Q * R * R ^ k = low + (P.coeff k + Q * R) * R ^ k := by ring
  rw [hcomb, Nat.add_mul_div_right _ _ (pow_pos hR k), Nat.div_eq_zero_iff.mpr (Or.inr hlow),
    zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hcoeff k)]

private lemma scanKronTailL1_eq_sum (A B C D : ℕ[X])
    (hA : A.eval 1 < kronBase) (hB : B.eval 1 < kronBase)
    (hC : C.eval 1 < kronBase) (hD : D.eval 1 < kronBase)
    (count start acc : ℕ) :
    scanKronTailL1 count
      (A.eval kronBase / kronBase ^ start)
      (B.eval kronBase / kronBase ^ start)
      (C.eval kronBase / kronBase ^ start)
      (D.eval kronBase / kronBase ^ start) acc =
    acc + ∑ j ∈ Finset.range count,
      (((A.coeff (start + j) : ℤ) - (B.coeff (start + j) : ℤ)).natAbs +
       ((C.coeff (start + j) : ℤ) - (D.coeff (start + j) : ℤ)).natAbs) := by
  induction count generalizing start acc with
  | zero => simp [scanKronTailL1]
  | succ count ih =>
      simp only [scanKronTailL1]
      have hR := kronBase_pos
      have hra : (A.eval kronBase / kronBase ^ start) % kronBase = A.coeff start :=
        poly_eval_div_pow_mod_eq_coeff A hR hA start
      have hrb : (B.eval kronBase / kronBase ^ start) % kronBase = B.coeff start :=
        poly_eval_div_pow_mod_eq_coeff B hR hB start
      have hia : (C.eval kronBase / kronBase ^ start) % kronBase = C.coeff start :=
        poly_eval_div_pow_mod_eq_coeff C hR hC start
      have hib : (D.eval kronBase / kronBase ^ start) % kronBase = D.coeff start :=
        poly_eval_div_pow_mod_eq_coeff D hR hD start
      rw [hra, hrb, hia, hib]
      have hd_abs : ∀ x y : ℕ,
          (if Nat.ble y x then x - y else y - x) = ((x : ℤ) - (y : ℤ)).natAbs := by
        intro x y
        by_cases hxy : Nat.ble y x = true
        · simp only [hxy, ↓reduceIte]
          have hle : y ≤ x := Nat.le_of_ble_eq_true hxy
          omega
        · simp only [hxy, Bool.false_eq_true, ↓reduceIte]
          have hgt : x < y := Nat.lt_of_not_le (fun h ↦ hxy (Nat.ble_eq_true_of_le h))
          omega
      rw [hd_abs (A.coeff start) (B.coeff start), hd_abs (C.coeff start) (D.coeff start)]
      have hsh : ∀ X : ℕ, (X / kronBase ^ start) / kronBase = X / kronBase ^ (start + 1) := by
        intro X; rw [Nat.div_div_eq_div_mul, ← pow_succ]
      rw [hsh, hsh, hsh, hsh, ih (start + 1)]
      rw [Finset.sum_range_succ']
      simp only [Nat.add_zero]
      have hsum_eq :
          (∑ k ∈ Finset.range count,
            (((A.coeff (start + 1 + k) : ℤ) - (B.coeff (start + 1 + k) : ℤ)).natAbs +
             ((C.coeff (start + 1 + k) : ℤ) - (D.coeff (start + 1 + k) : ℤ)).natAbs)) =
          (∑ k ∈ Finset.range count,
            (((A.coeff (start + (k + 1)) : ℤ) - (B.coeff (start + (k + 1)) : ℤ)).natAbs +
             ((C.coeff (start + (k + 1)) : ℤ) - (D.coeff (start + (k + 1)) : ℤ)).natAbs)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show start + 1 + k = start + (k + 1) by omega]
      rw [hsum_eq]
      omega

/-- Symbolic unpacking of a blob along slot list `ks` into `(k, xp, xm, yp, ym)` tuples. -/
private def unpackBlobItems : List ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ)
  | [], _ => []
  | k :: ks, cur =>
      let (xp, xm, yp, ym) := unpackSosChunk (cur % 18446744073709551616)
      (k, xp, xm, yp, ym) :: unpackBlobItems ks (cur / 18446744073709551616)

private noncomputable def blobPolyXp (items : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ[X] :=
  (items.map (fun (k, xp, _, _, _) ↦ Polynomial.monomial k xp)).sum
private noncomputable def blobPolyXm (items : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ[X] :=
  (items.map (fun (k, _, xm, _, _) ↦ Polynomial.monomial k xm)).sum
private noncomputable def blobPolyYp (items : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ[X] :=
  (items.map (fun (k, _, _, yp, _) ↦ Polynomial.monomial k yp)).sum
private noncomputable def blobPolyYm (items : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ[X] :=
  (items.map (fun (k, _, _, _, ym) ↦ Polynomial.monomial k ym)).sum

private noncomputable def blobPolyXrp (nMax : ℕ) (items : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ[X] :=
  (items.map (fun (k, xp, _, _, _) ↦ Polynomial.monomial (nMax - k) xp)).sum
private noncomputable def blobPolyXrm (nMax : ℕ) (items : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ[X] :=
  (items.map (fun (k, _, xm, _, _) ↦ Polynomial.monomial (nMax - k) xm)).sum
private noncomputable def blobPolyYrp (nMax : ℕ) (items : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ[X] :=
  (items.map (fun (k, _, _, yp, _) ↦ Polynomial.monomial (nMax - k) yp)).sum
private noncomputable def blobPolyYrm (nMax : ℕ) (items : List (ℕ × ℕ × ℕ × ℕ × ℕ)) : ℕ[X] :=
  (items.map (fun (k, _, _, _, ym) ↦ Polynomial.monomial (nMax - k) ym)).sum

private lemma eval_list_poly_sum {α : Type*} (xs : List α) (f : α → ℕ[X]) (x : ℕ) :
    ((xs.map f).sum).eval x = (xs.map (fun a ↦ (f a).eval x)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.map_cons, List.sum_cons, Polynomial.eval_add, ih]

private lemma coeff_list_poly_sum {α : Type*} (xs : List α) (f : α → ℕ[X]) (m : ℕ) :
    ((xs.map f).sum).coeff m = (xs.map (fun a ↦ (f a).coeff m)).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih]

private lemma evalSosBlobAux_spec (nMax : ℕ) (ks : List ℕ) (cur : ℕ) (acc : BlobEvalAcc) :
    let items := unpackBlobItems ks cur
    let res := evalSosBlobAux (ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))) cur acc
    res.xpR = acc.xpR + (blobPolyXp items).eval kronBase ∧
    res.xmR = acc.xmR + (blobPolyXm items).eval kronBase ∧
    res.ypR = acc.ypR + (blobPolyYp items).eval kronBase ∧
    res.ymR = acc.ymR + (blobPolyYm items).eval kronBase ∧
    res.xrpR = acc.xrpR + (blobPolyXrp nMax items).eval kronBase ∧
    res.xrmR = acc.xrmR + (blobPolyXrm nMax items).eval kronBase ∧
    res.yrpR = acc.yrpR + (blobPolyYrp nMax items).eval kronBase ∧
    res.yrmR = acc.yrmR + (blobPolyYrm nMax items).eval kronBase ∧
    res.sxp = acc.sxp + (blobPolyXp items).eval 1 ∧
    res.sxm = acc.sxm + (blobPolyXm items).eval 1 ∧
    res.syp = acc.syp + (blobPolyYp items).eval 1 ∧
    res.sym = acc.sym + (blobPolyYm items).eval 1 ∧
    (blobPolyXrp nMax items).eval 1 = (blobPolyXp items).eval 1 ∧
    (blobPolyXrm nMax items).eval 1 = (blobPolyXm items).eval 1 ∧
    (blobPolyYrp nMax items).eval 1 = (blobPolyYp items).eval 1 ∧
    (blobPolyYrm nMax items).eval 1 = (blobPolyYm items).eval 1 := by
  induction ks generalizing cur acc with
  | nil =>
      simp [unpackBlobItems, evalSosBlobAux, blobPolyXp, blobPolyXm, blobPolyYp, blobPolyYm,
        blobPolyXrp, blobPolyXrm, blobPolyYrp, blobPolyYrm]
  | cons k ks ih =>
      simp only [List.map_cons, unpackBlobItems, evalSosBlobAux]
      rcases hch : unpackSosChunk (cur % 18446744073709551616) with ⟨xp, xm, yp, ym⟩
      have hih := ih (cur / 18446744073709551616)
        { xpR := acc.xpR + xp * kronBase ^ k
          xmR := acc.xmR + xm * kronBase ^ k
          ypR := acc.ypR + yp * kronBase ^ k
          ymR := acc.ymR + ym * kronBase ^ k
          xrpR := acc.xrpR + xp * kronBase ^ (nMax - k)
          xrmR := acc.xrmR + xm * kronBase ^ (nMax - k)
          yrpR := acc.yrpR + yp * kronBase ^ (nMax - k)
          yrmR := acc.yrmR + ym * kronBase ^ (nMax - k)
          sxp := acc.sxp + xp
          sxm := acc.sxm + xm
          syp := acc.syp + yp
          sym := acc.sym + ym }
      dsimp only at hih ⊢
      simp only [blobPolyXp, blobPolyXm, blobPolyYp, blobPolyYm,
        blobPolyXrp, blobPolyXrm, blobPolyYrp, blobPolyYrm,
        List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_monomial,
        one_pow, mul_one] at hih ⊢
      rcases hih with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

private noncomputable def blobRePosPoly (nMax : ℕ) (ks : List ℕ) (b : ℕ) : ℕ[X] :=
  let it := unpackBlobItems ks b
  blobPolyXp it * blobPolyXrp nMax it + blobPolyXm it * blobPolyXrm nMax it +
    blobPolyYp it * blobPolyYrp nMax it + blobPolyYm it * blobPolyYrm nMax it

private noncomputable def blobReNegPoly (nMax : ℕ) (ks : List ℕ) (b : ℕ) : ℕ[X] :=
  let it := unpackBlobItems ks b
  blobPolyXp it * blobPolyXrm nMax it + blobPolyXm it * blobPolyXrp nMax it +
    blobPolyYp it * blobPolyYrm nMax it + blobPolyYm it * blobPolyYrp nMax it

private noncomputable def blobImPosPoly (nMax : ℕ) (ks : List ℕ) (b : ℕ) : ℕ[X] :=
  let it := unpackBlobItems ks b
  blobPolyXp it * blobPolyYrp nMax it + blobPolyXm it * blobPolyYrm nMax it +
    blobPolyYp it * blobPolyXrm nMax it + blobPolyYm it * blobPolyXrp nMax it

private noncomputable def blobImNegPoly (nMax : ℕ) (ks : List ℕ) (b : ℕ) : ℕ[X] :=
  let it := unpackBlobItems ks b
  blobPolyXp it * blobPolyYrm nMax it + blobPolyXm it * blobPolyYrp nMax it +
    blobPolyYp it * blobPolyXrp nMax it + blobPolyYm it * blobPolyXrm nMax it

private lemma evalAllSosBlobs_spec (nMax : ℕ) (ks : List ℕ) (blobs : List ℕ) (acc : SosStreamAcc) :
    let pows := ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))
    let res := evalAllSosBlobs pows blobs acc
    let P_rePos : ℕ[X] := (blobs.map (blobRePosPoly nMax ks)).sum
    let P_reNeg : ℕ[X] := (blobs.map (blobReNegPoly nMax ks)).sum
    let P_imPos : ℕ[X] := (blobs.map (blobImPosPoly nMax ks)).sum
    let P_imNeg : ℕ[X] := (blobs.map (blobImNegPoly nMax ks)).sum
    res.rePosR = acc.rePosR + P_rePos.eval kronBase ∧
    res.reNegR = acc.reNegR + P_reNeg.eval kronBase ∧
    res.imPosR = acc.imPosR + P_imPos.eval kronBase ∧
    res.imNegR = acc.imNegR + P_imNeg.eval kronBase ∧
    res.rePos1 = acc.rePos1 + P_rePos.eval 1 ∧
    res.reNeg1 = acc.reNeg1 + P_reNeg.eval 1 ∧
    res.imPos1 = acc.imPos1 + P_imPos.eval 1 ∧
    res.imNeg1 = acc.imNeg1 + P_imNeg.eval 1 := by
  induction blobs generalizing acc with
  | nil => simp [evalAllSosBlobs]
  | cons b bs ih =>
      simp only [evalAllSosBlobs, List.map_cons, List.sum_cons, Polynomial.eval_add]
      set pows := ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))
      set e := evalSosBlobAux pows b ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      have hb := evalSosBlobAux_spec nMax ks b ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
      dsimp only at hb
      simp only [zero_add] at hb
      change e.xpR = _ ∧ e.xmR = _ ∧ e.ypR = _ ∧ e.ymR = _ ∧
        e.xrpR = _ ∧ e.xrmR = _ ∧ e.yrpR = _ ∧ e.yrmR = _ ∧
        e.sxp = _ ∧ e.sxm = _ ∧ e.syp = _ ∧ e.sym = _ ∧ _ at hb
      rcases hb with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
      have hih := ih
        { rePosR := acc.rePosR + (e.xpR * e.xrpR + e.xmR * e.xrmR + e.ypR * e.yrpR + e.ymR * e.yrmR)
          reNegR := acc.reNegR + (e.xpR * e.xrmR + e.xmR * e.xrpR + e.ypR * e.yrmR + e.ymR * e.yrpR)
          imPosR := acc.imPosR + (e.xpR * e.yrpR + e.xmR * e.yrmR + e.ypR * e.xrmR + e.ymR * e.xrpR)
          imNegR := acc.imNegR + (e.xpR * e.yrmR + e.xmR * e.yrpR + e.ypR * e.xrpR + e.ymR * e.xrmR)
          rePos1 := acc.rePos1 + (e.sxp * e.sxp + e.sxm * e.sxm + e.syp * e.syp + e.sym * e.sym)
          reNeg1 := acc.reNeg1 + (2 * e.sxp * e.sxm + 2 * e.syp * e.sym)
          imPos1 := acc.imPos1 + (e.sxp * e.syp + e.sxm * e.sym + e.syp * e.sxm + e.sym * e.sxp)
          imNeg1 := acc.imNeg1 + (e.sxp * e.sym + e.sxm * e.syp + e.syp * e.sxp + e.sym * e.sxm) }
      dsimp only at hih ⊢
      rcases hih with ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩
      refine ⟨i1.trans ?_, i2.trans ?_, i3.trans ?_, i4.trans ?_,
        i5.trans ?_, i6.trans ?_, i7.trans ?_, i8.trans ?_⟩
      · simp only [blobRePosPoly, Polynomial.eval_add, Polynomial.eval_mul,
          h1, h2, h3, h4, h5, h6, h7, h8]; ring
      · simp only [blobReNegPoly, Polynomial.eval_add, Polynomial.eval_mul,
          h1, h2, h3, h4, h5, h6, h7, h8]; ring
      · simp only [blobImPosPoly, Polynomial.eval_add, Polynomial.eval_mul,
          h1, h2, h3, h4, h5, h6, h7, h8]; ring
      · simp only [blobImNegPoly, Polynomial.eval_add, Polynomial.eval_mul,
          h1, h2, h3, h4, h5, h6, h7, h8]; ring
      · simp only [blobRePosPoly, Polynomial.eval_add, Polynomial.eval_mul,
          h9, h10, h11, h12, h13, h14, h15, h16]; ring
      · simp only [blobReNegPoly, Polynomial.eval_add, Polynomial.eval_mul,
          h9, h10, h11, h12, h13, h14, h15, h16]; ring
      · simp only [blobImPosPoly, Polynomial.eval_add, Polynomial.eval_mul,
          h9, h10, h11, h12, h13, h14, h15, h16]; ring
      · simp only [blobImNegPoly, Polynomial.eval_add, Polynomial.eval_mul,
          h9, h10, h11, h12, h13, h14, h15, h16]; ring

private noncomputable def targPolyReP (D₂ D₃ : ℕ) (poly : List Trig3Term) : ℕ[X] :=
  (poly.map (fun (da, db, dc, ac, _) ↦
    Polynomial.monomial (encodeSlot D₂ D₃ da db dc).toNat
      (if decide (0 ≤ ac) then ac.toNat else 0))).sum

private noncomputable def targPolyReN (D₂ D₃ : ℕ) (poly : List Trig3Term) : ℕ[X] :=
  (poly.map (fun (da, db, dc, ac, _) ↦
    Polynomial.monomial (encodeSlot D₂ D₃ da db dc).toNat
      (if decide (0 ≤ ac) then 0 else (-ac).toNat))).sum

private noncomputable def targPolyImP (D₂ D₃ : ℕ) (poly : List Trig3Term) : ℕ[X] :=
  (poly.map (fun (da, db, dc, _, bs) ↦
    Polynomial.monomial (encodeSlot D₂ D₃ da db dc).toNat
      (if decide (0 ≤ bs) then bs.toNat else 0))).sum

private noncomputable def targPolyImN (D₂ D₃ : ℕ) (poly : List Trig3Term) : ℕ[X] :=
  (poly.map (fun (da, db, dc, _, bs) ↦
    Polynomial.monomial (encodeSlot D₂ D₃ da db dc).toNat
      (if decide (0 ≤ bs) then 0 else (-bs).toNat))).sum

private lemma evalTargStream_ok_false (D₂ D₃ nMax : ℕ) (poly : List Trig3Term)
    (acc : TargStreamAcc) (hf : acc.ok = false) :
    (evalTargStream D₂ D₃ nMax poly acc).ok = false := by
  induction poly with
  | nil => exact hf
  | cons hd tl _ =>
      rcases hd with ⟨da, db, dc, ac, bs⟩
      simp [evalTargStream, hf]

private lemma evalTargStream_spec (D₂ D₃ nMax : ℕ) (poly : List Trig3Term)
    (acc : TargStreamAcc) (hok0 : acc.ok = true)
    (hres : (evalTargStream D₂ D₃ nMax poly acc).ok = true) :
    let res := evalTargStream D₂ D₃ nMax poly acc
    (∀ t ∈ poly,
      let (da, db, dc, _, _) := t
      db.natAbs ≤ D₂ ∧ dc.natAbs ≤ D₃ ∧
        1 ≤ encodeSlot D₂ D₃ da db dc ∧ (encodeSlot D₂ D₃ da db dc).toNat ≤ nMax) ∧
    res.trePR = acc.trePR + (targPolyReP D₂ D₃ poly).eval kronBase ∧
    res.treNR = acc.treNR + (targPolyReN D₂ D₃ poly).eval kronBase ∧
    res.timPR = acc.timPR + (targPolyImP D₂ D₃ poly).eval kronBase ∧
    res.timNR = acc.timNR + (targPolyImN D₂ D₃ poly).eval kronBase ∧
    res.treP1 = acc.treP1 + (targPolyReP D₂ D₃ poly).eval 1 ∧
    res.treN1 = acc.treN1 + (targPolyReN D₂ D₃ poly).eval 1 ∧
    res.timP1 = acc.timP1 + (targPolyImP D₂ D₃ poly).eval 1 ∧
    res.timN1 = acc.timN1 + (targPolyImN D₂ D₃ poly).eval 1 := by
  induction poly generalizing acc with
  | nil =>
      simp [evalTargStream, targPolyReP, targPolyReN, targPolyImP, targPolyImN]
  | cons hd rest ih =>
      rcases hd with ⟨da, db, dc, ac, bs⟩
      simp only [evalTargStream, hok0, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
      cases hbd : (Nat.ble db.natAbs D₂ && Nat.ble dc.natAbs D₃)
      · simp only [hbd, Bool.not_false, ↓reduceIte] at hres
        cases hres
      · simp only [hbd, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
        cases hsl0 : decide (encodeSlot D₂ D₃ da db dc ≤ 0)
        · simp only [hsl0, Bool.false_eq_true, ↓reduceIte] at hres ⊢
          cases hsln : Nat.ble (encodeSlot D₂ D₃ da db dc).toNat nMax
          · simp only [hsln, Bool.not_false, ↓reduceIte] at hres
            cases hres
          · simp only [hsln, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hres ⊢
            have hih := ih _ rfl hres
            dsimp only at hih ⊢
            rcases hih with ⟨hall, h1, h2, h3, h4, h5, h6, h7, h8⟩
            have hbd' := Bool.and_eq_true_iff.mp hbd
            have hdb_le : db.natAbs ≤ D₂ := Nat.le_of_ble_eq_true hbd'.1
            have hdc_le : dc.natAbs ≤ D₃ := Nat.le_of_ble_eq_true hbd'.2
            have hsl_pos : 1 ≤ encodeSlot D₂ D₃ da db dc := by
              have : ¬ encodeSlot D₂ D₃ da db dc ≤ 0 := of_decide_eq_false hsl0
              omega
            have hsl_max : (encodeSlot D₂ D₃ da db dc).toNat ≤ nMax := Nat.le_of_ble_eq_true hsln
            rw [h1, h2, h3, h4, h5, h6, h7, h8]
            simp only [targPolyReP, targPolyReN, targPolyImP, targPolyImN,
              List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_monomial,
              one_pow, mul_one]
            refine ⟨?_, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
            intro t ht
            rcases List.mem_cons.mp ht with rfl | hmem
            · exact ⟨hdb_le, hdc_le, hsl_pos, hsl_max⟩
            · exact hall t hmem
        · simp only [hsl0, ↓reduceIte] at hres
          cases hres

private lemma evalTrig3_eq_targPoly_sum (D₂ D₃ nMax : ℕ) (poly : List Trig3Term)
    (θ₁ θ₂ θ₃ : ℝ)
    (hall : ∀ t ∈ poly,
      let (da, db, dc, _, _) := t
      db.natAbs ≤ D₂ ∧ dc.natAbs ≤ D₃ ∧
        1 ≤ encodeSlot D₂ D₃ da db dc ∧ (encodeSlot D₂ D₃ da db dc).toNat ≤ nMax) :
    evalTrig3 poly θ₁ θ₂ θ₃ =
      ∑ s ∈ Finset.Icc 1 nMax,
        ((((targPolyReP D₂ D₃ poly).coeff s : ℤ) - ((targPolyReN D₂ D₃ poly).coeff s : ℤ) : ℤ) : ℝ) *
          Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
      ∑ s ∈ Finset.Icc 1 nMax,
        ((((targPolyImP D₂ D₃ poly).coeff s : ℤ) - ((targPolyImN D₂ D₃ poly).coeff s : ℤ) : ℤ) : ℝ) *
          Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) := by
  induction poly with
  | nil =>
      simp [evalTrig3, targPolyReP, targPolyReN, targPolyImP, targPolyImN]
  | cons hd rest ih =>
      rcases hd with ⟨da, db, dc, ac, bs⟩
      have hhd := hall (da, db, dc, ac, bs) List.mem_cons_self
      dsimp only at hhd
      rcases hhd with ⟨hdb, hdc, hsl1, hsln⟩
      have hrest := ih (fun t ht ↦ hall t (List.mem_cons_of_mem _ ht))
      simp only [evalTrig3, List.map_cons, List.sum_cons]
      dsimp only [evalTrig3] at hrest
      rw [hrest]
      have hcoeff_reP : ∀ s, (targPolyReP D₂ D₃ ((da, db, dc, ac, bs) :: rest)).coeff s =
          (if (encodeSlot D₂ D₃ da db dc).toNat = s then (if decide (0 ≤ ac) then ac.toNat else 0) else 0) +
          (targPolyReP D₂ D₃ rest).coeff s := by
        intro s; simp [targPolyReP, Polynomial.coeff_monomial]
      have hcoeff_reN : ∀ s, (targPolyReN D₂ D₃ ((da, db, dc, ac, bs) :: rest)).coeff s =
          (if (encodeSlot D₂ D₃ da db dc).toNat = s then (if decide (0 ≤ ac) then 0 else (-ac).toNat) else 0) +
          (targPolyReN D₂ D₃ rest).coeff s := by
        intro s; simp [targPolyReN, Polynomial.coeff_monomial]
      have hcoeff_imP : ∀ s, (targPolyImP D₂ D₃ ((da, db, dc, ac, bs) :: rest)).coeff s =
          (if (encodeSlot D₂ D₃ da db dc).toNat = s then (if decide (0 ≤ bs) then bs.toNat else 0) else 0) +
          (targPolyImP D₂ D₃ rest).coeff s := by
        intro s; simp [targPolyImP, Polynomial.coeff_monomial]
      have hcoeff_imN : ∀ s, (targPolyImN D₂ D₃ ((da, db, dc, ac, bs) :: rest)).coeff s =
          (if (encodeSlot D₂ D₃ da db dc).toNat = s then (if decide (0 ≤ bs) then 0 else (-bs).toNat) else 0) +
          (targPolyImN D₂ D₃ rest).coeff s := by
        intro s; simp [targPolyImN, Polynomial.coeff_monomial]
      simp only [hcoeff_reP, hcoeff_reN, hcoeff_imP, hcoeff_imN]
      set s₀ : ℕ := (encodeSlot D₂ D₃ da db dc).toNat
      have hs₀_mem : s₀ ∈ Finset.Icc 1 nMax := by
        rw [Finset.mem_Icc]; refine ⟨?_, hsln⟩; dsimp [s₀]; omega
      have hs₀_cast : (s₀ : ℤ) = encodeSlot D₂ D₃ da db dc := by dsimp [s₀]; omega
      have hdb_i : -(D₂ : ℤ) ≤ db ∧ db ≤ (D₂ : ℤ) := by
        have : |db| ≤ (D₂ : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hdb
        exact abs_le.mp this
      have hdc_i : -(D₃ : ℤ) ≤ dc ∧ dc ≤ (D₃ : ℤ) := by
        have : |dc| ≤ (D₃ : ℤ) := by
          rw [← Int.natCast_natAbs]; exact_mod_cast hdc
        exact abs_le.mp this
      have hang : decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s₀ : ℤ) =
          (da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃ := by
        rw [hs₀_cast]
        simp [decodeAngle, decodeSlot_encodeSlot D₂ D₃ da db dc hdb_i.1 hdb_i.2 hdc_i.1 hdc_i.2]
      have hac_split :
          (((if decide (0 ≤ ac) then ac.toNat else 0 : ℕ) : ℤ) -
           ((if decide (0 ≤ ac) then 0 else (-ac).toNat : ℕ) : ℤ)) = ac := by
        by_cases h : 0 ≤ ac
        · simp [h]
        · simp [h]; omega
      have hbs_split :
          (((if decide (0 ≤ bs) then bs.toNat else 0 : ℕ) : ℤ) -
           ((if decide (0 ≤ bs) then 0 else (-bs).toNat : ℕ) : ℤ)) = bs := by
        by_cases h : 0 ≤ bs
        · simp [h]
        · simp [h]; omega
      have hsum_re :
          (∑ s ∈ Finset.Icc 1 nMax,
            ((((if s₀ = s then (if decide (0 ≤ ac) then ac.toNat else 0) else 0) +
                (targPolyReP D₂ D₃ rest).coeff s : ℕ) : ℤ) -
              (((if s₀ = s then (if decide (0 ≤ ac) then 0 else (-ac).toNat) else 0) +
                (targPolyReN D₂ D₃ rest).coeff s : ℕ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))) =
          (ac : ℝ) * Real.cos ((da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃) +
          (∑ s ∈ Finset.Icc 1 nMax,
            ((((targPolyReP D₂ D₃ rest).coeff s : ℤ) -
              ((targPolyReN D₂ D₃ rest).coeff s : ℤ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))) := by
        have hsplit : ∀ s ∈ Finset.Icc 1 nMax,
            ((((if s₀ = s then (if decide (0 ≤ ac) then ac.toNat else 0) else 0) +
                (targPolyReP D₂ D₃ rest).coeff s : ℕ) : ℤ) -
              (((if s₀ = s then (if decide (0 ≤ ac) then 0 else (-ac).toNat) else 0) +
                (targPolyReN D₂ D₃ rest).coeff s : ℕ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) =
            (if s₀ = s then (ac : ℝ) * Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) else 0) +
            ((((targPolyReP D₂ D₃ rest).coeff s : ℤ) -
              ((targPolyReN D₂ D₃ rest).coeff s : ℤ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) := by
          intro s _
          by_cases heq : s₀ = s
          · subst heq
            simp only [↓reduceIte, Nat.cast_add]
            have h1 : (((if decide (0 ≤ ac) then ac.toNat else 0 : ℕ) : ℤ) -
                ((if decide (0 ≤ ac) then 0 else (-ac).toNat : ℕ) : ℤ) : ℝ) = (ac : ℝ) := by
              exact_mod_cast hac_split
            push_cast at h1 ⊢
            linarith [congr_arg (· * Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s₀ : ℤ))) h1]
          · simp [heq]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        simp [hs₀_mem, hang]
      have hsum_im :
          (∑ s ∈ Finset.Icc 1 nMax,
            ((((if s₀ = s then (if decide (0 ≤ bs) then bs.toNat else 0) else 0) +
                (targPolyImP D₂ D₃ rest).coeff s : ℕ) : ℤ) -
              (((if s₀ = s then (if decide (0 ≤ bs) then 0 else (-bs).toNat) else 0) +
                (targPolyImN D₂ D₃ rest).coeff s : ℕ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))) =
          (bs : ℝ) * Real.sin ((da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃) +
          (∑ s ∈ Finset.Icc 1 nMax,
            ((((targPolyImP D₂ D₃ rest).coeff s : ℤ) -
              ((targPolyImN D₂ D₃ rest).coeff s : ℤ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))) := by
        have hsplit : ∀ s ∈ Finset.Icc 1 nMax,
            ((((if s₀ = s then (if decide (0 ≤ bs) then bs.toNat else 0) else 0) +
                (targPolyImP D₂ D₃ rest).coeff s : ℕ) : ℤ) -
              (((if s₀ = s then (if decide (0 ≤ bs) then 0 else (-bs).toNat) else 0) +
                (targPolyImN D₂ D₃ rest).coeff s : ℕ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) =
            (if s₀ = s then (bs : ℝ) * Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) else 0) +
            ((((targPolyImP D₂ D₃ rest).coeff s : ℤ) -
              ((targPolyImN D₂ D₃ rest).coeff s : ℤ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) := by
          intro s _
          by_cases heq : s₀ = s
          · subst heq
            simp only [↓reduceIte, Nat.cast_add]
            have h1 : (((if decide (0 ≤ bs) then bs.toNat else 0 : ℕ) : ℤ) -
                ((if decide (0 ≤ bs) then 0 else (-bs).toNat : ℕ) : ℤ) : ℝ) = (bs : ℝ) := by
              exact_mod_cast hbs_split
            push_cast at h1 ⊢
            linarith [congr_arg (· * Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s₀ : ℤ))) h1]
          · simp [heq]
        rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
        simp [hs₀_mem, hang]
      simp only [Int.cast_sub, Int.cast_natCast] at hsum_re hsum_im ⊢
      rw [hsum_re, hsum_im]
      dsimp [evalTrig3Term]
      ring

private lemma list_sum_mul_const {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
    (xs.map f).sum * c = (xs.map (fun x ↦ f x * c)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, add_mul, ih]

private lemma list_const_mul_sum {α : Type*} (xs : List α) (f : α → ℝ) (c : ℝ) :
    c * (xs.map f).sum = (xs.map (fun x ↦ c * f x)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, mul_add, ih]

private lemma list_sum_add_distrib {α : Type*} (xs : List α) (f g : α → ℝ) :
    (xs.map (fun x ↦ f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]; ring

private lemma list_sq_add_sq_eq_double_sum {α : Type*} (xs : List α) (f g : α → ℝ) :
    (xs.map f).sum ^ 2 + (xs.map g).sum ^ 2 =
      (xs.map (fun u ↦ (xs.map (fun v ↦ f u * f v + g u * g v)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := list_sum_mul_const xs f (f x)
      have h2 := list_sum_mul_const xs g (g x)
      have h3 := list_const_mul_sum xs f (f x)
      have h4 := list_const_mul_sum xs g (g x)
      have hinner :
          (xs.map (fun u ↦
            (f u * f x + g u * g x) + (xs.map (fun v ↦ f u * f v + g u * g v)).sum)).sum =
          (xs.map (fun u ↦ f u * f x)).sum + (xs.map (fun u ↦ g u * g x)).sum +
            (xs.map (fun u ↦ (xs.map (fun v ↦ f u * f v + g u * g v)).sum)).sum := by
        rw [list_sum_add_distrib, list_sum_add_distrib]
      have hhead := list_sum_add_distrib xs (fun v ↦ f x * f v) (fun v ↦ g x * g v)
      rw [hinner, hhead, ← ih, ← h1, ← h2, ← h3, ← h4]
      ring

private lemma mul_list_monomial_right {α : Type*} (k₁ a₁ : ℕ) (ys : List α)
    (gOf bOf : α → ℕ) :
    Polynomial.monomial k₁ a₁ * (ys.map (fun v ↦ Polynomial.monomial (gOf v) (bOf v))).sum =
      (ys.map (fun v ↦ Polynomial.monomial (k₁ + gOf v) (a₁ * bOf v))).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Polynomial.monomial_mul_monomial, ih]

private lemma coeff_mul_list_monomial {α : Type*} (xs ys : List α)
    (fOf aOf gOf bOf : α → ℕ) (m : ℕ) :
    (((xs.map (fun u ↦ Polynomial.monomial (fOf u) (aOf u))).sum) *
      ((ys.map (fun v ↦ Polynomial.monomial (gOf v) (bOf v))).sum)).coeff m =
    (xs.map (fun u ↦
      (ys.map (fun v ↦ if fOf u + gOf v = m then aOf u * bOf v else 0)).sum)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, Polynomial.coeff_add, ih,
        mul_list_monomial_right, coeff_list_poly_sum]
      congr 1
      refine congr_arg List.sum (List.map_congr_left fun v _ ↦ ?_)
      simp [Polynomial.coeff_monomial]

private lemma list_sum_int_cast {α : Type*} (xs : List α) (f : α → ℕ) :
    (((xs.map f).sum : ℕ) : ℝ) = (xs.map (fun x ↦ ((f x : ℕ) : ℝ))).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [List.map_cons, List.sum_cons, ih]

private lemma blob_sos_nonneg_of_items (D₂ D₃ nMax : ℕ) (ks : List ℕ) (b : ℕ)
    (hks : ∀ k ∈ ks, ∃ u : ℕ, k = kronGridSlot D₂ D₃ u ∧ k ≤ nMax)
    (θ₁ θ₂ θ₃ : ℝ) :
    0 ≤
      ((((blobRePosPoly nMax ks b).coeff nMax : ℤ) -
        ((blobReNegPoly nMax ks b).coeff nMax : ℤ) : ℤ) : ℝ) +
      ∑ s ∈ Finset.Icc 1 nMax,
        ((2 : ℝ) *
          ((((blobRePosPoly nMax ks b).coeff (nMax + s) : ℤ) -
            ((blobReNegPoly nMax ks b).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
          Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
         (2 : ℝ) *
          ((((blobImPosPoly nMax ks b).coeff (nMax + s) : ℤ) -
            ((blobImNegPoly nMax ks b).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
          Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))) := by
  set items := unpackBlobItems ks b
  have hmem_it : ∀ it ∈ items, ∃ u : ℕ, it.1 = kronGridSlot D₂ D₃ u ∧ it.1 ≤ nMax := by
    have haux : ∀ (ks' : List ℕ) (c : ℕ),
        (∀ k ∈ ks', ∃ u : ℕ, k = kronGridSlot D₂ D₃ u ∧ k ≤ nMax) →
        ∀ it ∈ unpackBlobItems ks' c, ∃ u : ℕ, it.1 = kronGridSlot D₂ D₃ u ∧ it.1 ≤ nMax := by
      intro ks'
      induction ks' with
      | nil => intro c _ it hit; simp [unpackBlobItems] at hit
      | cons k ks' ih =>
          intro c hk it hit
          simp only [unpackBlobItems] at hit
          rcases unpackSosChunk (c % 18446744073709551616) with ⟨xp, xm, yp, ym⟩
          rcases List.mem_cons.mp hit with rfl | htl
          · exact hk k List.mem_cons_self
          · exact ih _ (fun k' hk' ↦ hk k' (List.mem_cons_of_mem _ hk')) it htl
    exact haux ks b hks
  let kOf : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun (k, _, _, _, _) ↦ k
  let xpOf : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun (_, xp, _, _, _) ↦ xp
  let xmOf : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun (_, _, xm, _, _) ↦ xm
  let ypOf : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun (_, _, _, yp, _) ↦ yp
  let ymOf : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ := fun (_, _, _, _, ym) ↦ ym
  let reOf : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun u ↦ ((xpOf u : ℝ) - (xmOf u : ℝ))
  let imOf : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun u ↦ ((ypOf u : ℝ) - (ymOf u : ℝ))
  let angOf : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun u ↦ decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (kOf u : ℤ)
  let f : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun u ↦ reOf u * Real.cos (angOf u) - imOf u * Real.sin (angOf u)
  let g : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ := fun u ↦ reOf u * Real.sin (angOf u) + imOf u * Real.cos (angOf u)
  have hre_coeff : ∀ m : ℕ,
      ((((blobRePosPoly nMax ks b).coeff m : ℤ) -
        ((blobReNegPoly nMax ks b).coeff m : ℤ) : ℤ) : ℝ) =
      (items.map (fun u ↦ (items.map (fun v ↦
        if kOf u + (nMax - kOf v) = m then reOf u * reOf v + imOf u * imOf v else 0)).sum)).sum := by
    intro m
    dsimp [blobRePosPoly, blobReNegPoly, blobPolyXp, blobPolyXm, blobPolyYp, blobPolyYm,
      blobPolyXrp, blobPolyXrm, blobPolyYrp, blobPolyYrm]
    simp only [Polynomial.coeff_add]
    have c1 := coeff_mul_list_monomial items items kOf xpOf (fun v ↦ nMax - kOf v) xpOf m
    have c2 := coeff_mul_list_monomial items items kOf xmOf (fun v ↦ nMax - kOf v) xmOf m
    have c3 := coeff_mul_list_monomial items items kOf ypOf (fun v ↦ nMax - kOf v) ypOf m
    have c4 := coeff_mul_list_monomial items items kOf ymOf (fun v ↦ nMax - kOf v) ymOf m
    have c5 := coeff_mul_list_monomial items items kOf xpOf (fun v ↦ nMax - kOf v) xmOf m
    have c6 := coeff_mul_list_monomial items items kOf xmOf (fun v ↦ nMax - kOf v) xpOf m
    have c7 := coeff_mul_list_monomial items items kOf ypOf (fun v ↦ nMax - kOf v) ymOf m
    have c8 := coeff_mul_list_monomial items items kOf ymOf (fun v ↦ nMax - kOf v) ypOf m
    have hEq1 : (items.map (fun (k, xp, _, _, _) ↦ Polynomial.monomial k xp)) =
        items.map (fun u ↦ Polynomial.monomial (kOf u) (xpOf u)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq2 : (items.map (fun (k, _, xm, _, _) ↦ Polynomial.monomial k xm)) =
        items.map (fun u ↦ Polynomial.monomial (kOf u) (xmOf u)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq3 : (items.map (fun (k, _, _, yp, _) ↦ Polynomial.monomial k yp)) =
        items.map (fun u ↦ Polynomial.monomial (kOf u) (ypOf u)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq4 : (items.map (fun (k, _, _, _, ym) ↦ Polynomial.monomial k ym)) =
        items.map (fun u ↦ Polynomial.monomial (kOf u) (ymOf u)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq5 : (items.map (fun (k, xp, _, _, _) ↦ Polynomial.monomial (nMax - k) xp)) =
        items.map (fun v ↦ Polynomial.monomial (nMax - kOf v) (xpOf v)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq6 : (items.map (fun (k, _, xm, _, _) ↦ Polynomial.monomial (nMax - k) xm)) =
        items.map (fun v ↦ Polynomial.monomial (nMax - kOf v) (xmOf v)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq7 : (items.map (fun (k, _, _, yp, _) ↦ Polynomial.monomial (nMax - k) yp)) =
        items.map (fun v ↦ Polynomial.monomial (nMax - kOf v) (ypOf v)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq8 : (items.map (fun (k, _, _, _, ym) ↦ Polynomial.monomial (nMax - k) ym)) =
        items.map (fun v ↦ Polynomial.monomial (nMax - kOf v) (ymOf v)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    simp only [items] at hEq1 hEq2 hEq3 hEq4 hEq5 hEq6 hEq7 hEq8
    rw [hEq1, hEq2, hEq3, hEq4, hEq5, hEq6, hEq7, hEq8, c1, c2, c3, c4, c5, c6, c7, c8]
    push_cast
    simp only [List.map_map]
    have hcomb : ∀ (g1 g2 g3 g4 g5 g6 g7 g8 : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ),
        ((items.map g1).sum + (items.map g2).sum + (items.map g3).sum + (items.map g4).sum) -
        ((items.map g5).sum + (items.map g6).sum + (items.map g7).sum + (items.map g8).sum) =
        (items.map (fun u ↦ (g1 u + g2 u + g3 u + g4 u) - (g5 u + g6 u + g7 u + g8 u))).sum := by
      intro g1 g2 g3 g4 g5 g6 g7 g8
      induction items with
      | nil => simp
      | cons _ _ ih => simp [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hcomb]
    refine congr_arg List.sum (List.map_congr_left fun u _ ↦ ?_)
    simp only [Function.comp_apply, Int.cast_natCast, list_sum_int_cast]
    rw [hcomb]
    refine congr_arg List.sum (List.map_congr_left fun v _ ↦ ?_)
    dsimp only [reOf, imOf]
    split_ifs <;> push_cast <;> ring
  have him_coeff : ∀ m : ℕ,
      ((((blobImPosPoly nMax ks b).coeff m : ℤ) -
        ((blobImNegPoly nMax ks b).coeff m : ℤ) : ℤ) : ℝ) =
      (items.map (fun u ↦ (items.map (fun v ↦
        if kOf u + (nMax - kOf v) = m then reOf u * imOf v - imOf u * reOf v else 0)).sum)).sum := by
    intro m
    dsimp [blobImPosPoly, blobImNegPoly, blobPolyXp, blobPolyXm, blobPolyYp, blobPolyYm,
      blobPolyXrp, blobPolyXrm, blobPolyYrp, blobPolyYrm]
    simp only [Polynomial.coeff_add]
    have c1 := coeff_mul_list_monomial items items kOf xpOf (fun v ↦ nMax - kOf v) ypOf m
    have c2 := coeff_mul_list_monomial items items kOf xmOf (fun v ↦ nMax - kOf v) ymOf m
    have c3 := coeff_mul_list_monomial items items kOf ypOf (fun v ↦ nMax - kOf v) xmOf m
    have c4 := coeff_mul_list_monomial items items kOf ymOf (fun v ↦ nMax - kOf v) xpOf m
    have c5 := coeff_mul_list_monomial items items kOf xpOf (fun v ↦ nMax - kOf v) ymOf m
    have c6 := coeff_mul_list_monomial items items kOf xmOf (fun v ↦ nMax - kOf v) ypOf m
    have c7 := coeff_mul_list_monomial items items kOf ypOf (fun v ↦ nMax - kOf v) xpOf m
    have c8 := coeff_mul_list_monomial items items kOf ymOf (fun v ↦ nMax - kOf v) xmOf m
    have hEq1 : (items.map (fun (k, xp, _, _, _) ↦ Polynomial.monomial k xp)) =
        items.map (fun u ↦ Polynomial.monomial (kOf u) (xpOf u)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq2 : (items.map (fun (k, _, xm, _, _) ↦ Polynomial.monomial k xm)) =
        items.map (fun u ↦ Polynomial.monomial (kOf u) (xmOf u)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq3 : (items.map (fun (k, _, _, yp, _) ↦ Polynomial.monomial k yp)) =
        items.map (fun u ↦ Polynomial.monomial (kOf u) (ypOf u)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq4 : (items.map (fun (k, _, _, _, ym) ↦ Polynomial.monomial k ym)) =
        items.map (fun u ↦ Polynomial.monomial (kOf u) (ymOf u)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq5 : (items.map (fun (k, xp, _, _, _) ↦ Polynomial.monomial (nMax - k) xp)) =
        items.map (fun v ↦ Polynomial.monomial (nMax - kOf v) (xpOf v)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq6 : (items.map (fun (k, _, xm, _, _) ↦ Polynomial.monomial (nMax - k) xm)) =
        items.map (fun v ↦ Polynomial.monomial (nMax - kOf v) (xmOf v)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq7 : (items.map (fun (k, _, _, yp, _) ↦ Polynomial.monomial (nMax - k) yp)) =
        items.map (fun v ↦ Polynomial.monomial (nMax - kOf v) (ypOf v)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    have hEq8 : (items.map (fun (k, _, _, _, ym) ↦ Polynomial.monomial (nMax - k) ym)) =
        items.map (fun v ↦ Polynomial.monomial (nMax - kOf v) (ymOf v)) := by
      refine List.map_congr_left fun ⟨_, _, _, _, _⟩ _ ↦ rfl
    simp only [items] at hEq1 hEq2 hEq3 hEq4 hEq5 hEq6 hEq7 hEq8
    rw [hEq1, hEq2, hEq3, hEq4, hEq5, hEq6, hEq7, hEq8, c1, c2, c3, c4, c5, c6, c7, c8]
    push_cast
    simp only [List.map_map]
    have hcomb : ∀ (g1 g2 g3 g4 g5 g6 g7 g8 : (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ),
        ((items.map g1).sum + (items.map g2).sum + (items.map g3).sum + (items.map g4).sum) -
        ((items.map g5).sum + (items.map g6).sum + (items.map g7).sum + (items.map g8).sum) =
        (items.map (fun u ↦ (g1 u + g2 u + g3 u + g4 u) - (g5 u + g6 u + g7 u + g8 u))).sum := by
      intro g1 g2 g3 g4 g5 g6 g7 g8
      induction items with
      | nil => simp
      | cons _ _ ih => simp [List.map_cons, List.sum_cons, ← ih]; ring
    rw [hcomb]
    refine congr_arg List.sum (List.map_congr_left fun u _ ↦ ?_)
    simp only [Function.comp_apply, Int.cast_natCast, list_sum_int_cast]
    rw [hcomb]
    refine congr_arg List.sum (List.map_congr_left fun v _ ↦ ?_)
    dsimp only [reOf, imOf]
    split_ifs <;> push_cast <;> ring
  have hlist_sum_swap : ∀ {α β : Type} (xs : List α) (ys : List β) (h : α → β → ℝ),
      (xs.map (fun u ↦ (ys.map (fun v ↦ h u v)).sum)).sum =
        (ys.map (fun v ↦ (xs.map (fun u ↦ h u v)).sum)).sum := by
    intro α β xs ys h
    induction xs with
    | nil => simp
    | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        rw [← list_sum_add_distrib]
  have hswap_list_finset : ∀ {α β : Type} (xs : List α) (S : Finset β) (h : α → β → ℝ),
      (∑ s ∈ S, (xs.map (fun u ↦ h u s)).sum) =
        (xs.map (fun u ↦ ∑ s ∈ S, h u s)).sum := by
    intro α β xs S h
    induction xs with
    | nil => simp
    | cons u us ih => simp [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  have hpair_eq : ∀ u ∈ items, ∀ v ∈ items,
      ((if kOf u + (nMax - kOf v) = nMax then reOf u * reOf v + imOf u * imOf v else 0) +
       ∑ s ∈ Finset.Icc 1 nMax,
        ((if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0) *
          Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
         (if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0) *
          Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
         (if kOf v + (nMax - kOf u) = nMax + s then reOf v * reOf u + imOf v * imOf u else 0) *
          Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
         (if kOf v + (nMax - kOf u) = nMax + s then reOf v * imOf u - imOf v * reOf u else 0) *
          Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)))) =
      f u * f v + g u * g v := by
    intro u hu v hv
    obtain ⟨iu, hku_eq, hku_le⟩ := hmem_it u hu
    obtain ⟨iv, hkv_eq, hkv_le⟩ := hmem_it v hv
    have hku : kOf u ≤ nMax := hku_le
    have hkv : kOf v ≤ nMax := hkv_le
    have hang_diff :
        decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((kOf u : ℤ) - (kOf v : ℤ)) = angOf u - angOf v := by
      have hku' : kOf u = u.1 := by rcases u with ⟨_, _, _, _, _⟩; rfl
      have hkv' : kOf v = v.1 := by rcases v with ⟨_, _, _, _, _⟩; rfl
      dsimp only [angOf]
      rw [hku', hkv', hku_eq, hkv_eq]
      exact decodeAngle_kronGridSlot_sub D₂ D₃ iu iv θ₁ θ₂ θ₃
    have hfg :
        f u * f v + g u * g v =
          (reOf u * reOf v + imOf u * imOf v) * Real.cos (angOf u - angOf v) +
          (reOf u * imOf v - imOf u * reOf v) * Real.sin (angOf u - angOf v) := by
      dsimp [f, g]
      rw [Real.cos_sub, Real.sin_sub]; ring
    rw [hfg, ← hang_diff]
    rcases lt_trichotomy (kOf u) (kOf v) with hlt | heq | hgt
    · have h0 : kOf u + (nMax - kOf v) ≠ nMax := by omega
      set s₀ : ℕ := kOf v - kOf u
      have hs₀_mem : s₀ ∈ Finset.Icc 1 nMax := by rw [Finset.mem_Icc]; dsimp [s₀]; omega
      have h1 : ∀ s ∈ Finset.Icc 1 nMax, kOf u + (nMax - kOf v) ≠ nMax + s := by
        intro s hs; rw [Finset.mem_Icc] at hs; omega
      have h2 : ∀ s ∈ Finset.Icc 1 nMax, (kOf v + (nMax - kOf u) = nMax + s) ↔ s₀ = s := by
        intro s _; dsimp [s₀]; omega
      simp only [h0, ↓reduceIte, zero_add]
      have hsum :
          (∑ s ∈ Finset.Icc 1 nMax,
            ((if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * reOf u + imOf v * imOf u else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * imOf u - imOf v * reOf u else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)))) =
          (reOf v * reOf u + imOf v * imOf u) * Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s₀ : ℤ)) +
          (reOf v * imOf u - imOf v * reOf u) * Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s₀ : ℤ)) := by
        have hcongr : ∀ s ∈ Finset.Icc 1 nMax,
            ((if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * reOf u + imOf v * imOf u else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * imOf u - imOf v * reOf u else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))) =
            if s₀ = s then
              (reOf v * reOf u + imOf v * imOf u) * Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
              (reOf v * imOf u - imOf v * reOf u) * Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))
            else 0 := by
          intro s hs
          have hn1 := h1 s hs
          have he2 := h2 s hs
          by_cases hss : s₀ = s
          · have hy : kOf v + (nMax - kOf u) = nMax + s := he2.mpr hss
            simp [hn1, hy, hss]
          · have hn2 : kOf v + (nMax - kOf u) ≠ nMax + s := fun h ↦ hss (he2.mp h)
            simp [hn1, hn2, hss]
        rw [Finset.sum_congr rfl hcongr]
        simp [hs₀_mem]
      rw [hsum]
      have hneg_s : ((kOf u : ℤ) - (kOf v : ℤ)) = -(s₀ : ℤ) := by dsimp [s₀]; omega
      rw [hneg_s, decodeAngle_neg, Real.cos_neg, Real.sin_neg]
      ring
    · have h0 : kOf u + (nMax - kOf v) = nMax := by omega
      have h1 : ∀ s ∈ Finset.Icc 1 nMax, kOf u + (nMax - kOf v) ≠ nMax + s := by
        intro s hs; rw [Finset.mem_Icc] at hs; omega
      have h2 : ∀ s ∈ Finset.Icc 1 nMax, kOf v + (nMax - kOf u) ≠ nMax + s := by
        intro s hs; rw [Finset.mem_Icc] at hs; omega
      have hsum0 :
          (∑ s ∈ Finset.Icc 1 nMax,
            ((if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * reOf u + imOf v * imOf u else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * imOf u - imOf v * reOf u else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)))) = 0 := by
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        simp [h1 s hs, h2 s hs]
      have hdiff0 : ((kOf u : ℤ) - (kOf v : ℤ)) = 0 := by omega
      rw [hsum0, add_zero]
      simp only [h0, ↓reduceIte]
      rw [hdiff0, decodeAngle_zero, Real.cos_zero, Real.sin_zero]
      ring
    · have h0 : kOf u + (nMax - kOf v) ≠ nMax := by omega
      set s₀ : ℕ := kOf u - kOf v
      have hs₀_mem : s₀ ∈ Finset.Icc 1 nMax := by rw [Finset.mem_Icc]; dsimp [s₀]; omega
      have h1 : ∀ s ∈ Finset.Icc 1 nMax, (kOf u + (nMax - kOf v) = nMax + s) ↔ s₀ = s := by
        intro s _; dsimp [s₀]; omega
      have h2 : ∀ s ∈ Finset.Icc 1 nMax, kOf v + (nMax - kOf u) ≠ nMax + s := by
        intro s hs; rw [Finset.mem_Icc] at hs; omega
      simp only [h0, ↓reduceIte, zero_add]
      have hsum :
          (∑ s ∈ Finset.Icc 1 nMax,
            ((if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * reOf u + imOf v * imOf u else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * imOf u - imOf v * reOf u else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)))) =
          (reOf u * reOf v + imOf u * imOf v) * Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s₀ : ℤ)) +
          (reOf u * imOf v - imOf u * reOf v) * Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s₀ : ℤ)) := by
        have hcongr : ∀ s ∈ Finset.Icc 1 nMax,
            ((if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * reOf u + imOf v * imOf u else 0) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (if kOf v + (nMax - kOf u) = nMax + s then reOf v * imOf u - imOf v * reOf u else 0) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))) =
            if s₀ = s then
              (reOf u * reOf v + imOf u * imOf v) * Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
              (reOf u * imOf v - imOf u * reOf v) * Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))
            else 0 := by
          intro s hs
          have he1 := h1 s hs
          have hn2 := h2 s hs
          by_cases hss : s₀ = s
          · have hy : kOf u + (nMax - kOf v) = nMax + s := he1.mpr hss
            simp [hy, hn2, hss]
          · have hn1 : kOf u + (nMax - kOf v) ≠ nMax + s := fun h ↦ hss (he1.mp h)
            simp [hn1, hn2, hss]
        rw [Finset.sum_congr rfl hcongr]
        simp [hs₀_mem]
      rw [hsum]
      have hpos_s : ((kOf u : ℤ) - (kOf v : ℤ)) = (s₀ : ℤ) := by dsimp [s₀]; omega
      rw [hpos_s]
  -- Now sum `hpair_eq u v` over `u ∈ items, v ∈ items`!
  have htot_eq :
      ((((blobRePosPoly nMax ks b).coeff nMax : ℤ) -
        ((blobReNegPoly nMax ks b).coeff nMax : ℤ) : ℤ) : ℝ) +
      ∑ s ∈ Finset.Icc 1 nMax,
        ((2 : ℝ) *
          ((((blobRePosPoly nMax ks b).coeff (nMax + s) : ℤ) -
            ((blobReNegPoly nMax ks b).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
          Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
         (2 : ℝ) *
          ((((blobImPosPoly nMax ks b).coeff (nMax + s) : ℤ) -
            ((blobImNegPoly nMax ks b).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
          Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))) =
      (items.map f).sum ^ 2 + (items.map g).sum ^ 2 := by
    rw [list_sq_add_sq_eq_double_sum items f g, hre_coeff nMax]
    have hterm_s : ∀ s ∈ Finset.Icc 1 nMax,
        (2 : ℝ) *
          ((((blobRePosPoly nMax ks b).coeff (nMax + s) : ℤ) -
            ((blobReNegPoly nMax ks b).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
          Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
        (2 : ℝ) *
          ((((blobImPosPoly nMax ks b).coeff (nMax + s) : ℤ) -
            ((blobImNegPoly nMax ks b).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
          Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) =
        (items.map (fun u ↦ (items.map (fun v ↦
          (if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0) *
            Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
          (if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0) *
            Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
          (if kOf v + (nMax - kOf u) = nMax + s then reOf v * reOf u + imOf v * imOf u else 0) *
            Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
          (if kOf v + (nMax - kOf u) = nMax + s then reOf v * imOf u - imOf v * reOf u else 0) *
            Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)))).sum)).sum := by
      intro s _
      rw [hre_coeff (nMax + s), him_coeff (nMax + s)]
      set c_ang := Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))
      set s_ang := Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))
      let A : (ℕ × ℕ × ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ × ℕ × ℕ) → ℝ := fun u v ↦
        (if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0) * c_ang +
        (if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0) * s_ang
      have hA_sum :
          (2 : ℝ) * (items.map (fun u ↦ (items.map (fun v ↦
            if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0)).sum)).sum * c_ang +
          (2 : ℝ) * (items.map (fun u ↦ (items.map (fun v ↦
            if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0)).sum)).sum * s_ang =
          (items.map (fun u ↦ (items.map (fun v ↦ A u v)).sum)).sum +
            (items.map (fun u ↦ (items.map (fun v ↦ A v u)).sum)).sum := by
        have hlin :
            (items.map (fun u ↦ (items.map (fun v ↦
              if kOf u + (nMax - kOf v) = nMax + s then reOf u * reOf v + imOf u * imOf v else 0)).sum)).sum * c_ang +
            (items.map (fun u ↦ (items.map (fun v ↦
              if kOf u + (nMax - kOf v) = nMax + s then reOf u * imOf v - imOf u * reOf v else 0)).sum)).sum * s_ang =
            (items.map (fun u ↦ (items.map (fun v ↦ A u v)).sum)).sum := by
          rw [list_sum_mul_const, list_sum_mul_const, ← list_sum_add_distrib]
          refine congr_arg List.sum (List.map_congr_left fun u _ ↦ ?_)
          rw [list_sum_mul_const, list_sum_mul_const, ← list_sum_add_distrib]
        have hsw :
            (items.map (fun u ↦ (items.map (fun v ↦ A u v)).sum)).sum =
              (items.map (fun u ↦ (items.map (fun v ↦ A v u)).sum)).sum :=
          hlist_sum_swap items items A
        linarith
      rw [hA_sum, ← list_sum_add_distrib]
      refine congr_arg List.sum (List.map_congr_left fun u _ ↦ ?_)
      change (items.map (fun v ↦ A u v)).sum + (items.map (fun x ↦ A x u)).sum = _
      rw [← list_sum_add_distrib]
      refine congr_arg List.sum (List.map_congr_left fun v _ ↦ ?_)
      dsimp only [A]; ring
    rw [Finset.sum_congr rfl hterm_s,
      hswap_list_finset items (Finset.Icc (1 : ℕ) nMax),
      ← list_sum_add_distrib]
    refine congr_arg List.sum (List.map_congr_left fun u hu ↦ ?_)
    rw [hswap_list_finset items (Finset.Icc (1 : ℕ) nMax), ← list_sum_add_distrib]
    refine congr_arg List.sum (List.map_congr_left fun v hv ↦ ?_)
    exact hpair_eq u hu v hv
  rw [htot_eq]
  nlinarith [sq_nonneg (items.map f).sum, sq_nonneg (items.map g).sum]

private lemma all_blobs_sos_nonneg (D₂ D₃ nMax : ℕ) (ks : List ℕ) (blobs : List ℕ)
    (hks : ∀ k ∈ ks, ∃ u : ℕ, k = kronGridSlot D₂ D₃ u ∧ k ≤ nMax)
    (θ₁ θ₂ θ₃ : ℝ) :
    let P_rePos : ℕ[X] := (blobs.map (blobRePosPoly nMax ks)).sum
    let P_reNeg : ℕ[X] := (blobs.map (blobReNegPoly nMax ks)).sum
    let P_imPos : ℕ[X] := (blobs.map (blobImPosPoly nMax ks)).sum
    let P_imNeg : ℕ[X] := (blobs.map (blobImNegPoly nMax ks)).sum
    0 ≤
      (((P_rePos.coeff nMax : ℤ) - (P_reNeg.coeff nMax : ℤ) : ℤ) : ℝ) +
      ∑ s ∈ Finset.Icc 1 nMax,
        ((2 : ℝ) * (((P_rePos.coeff (nMax + s) : ℤ) - (P_reNeg.coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
          Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
         (2 : ℝ) * (((P_imPos.coeff (nMax + s) : ℤ) - (P_imNeg.coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
          Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ))) := by
  induction blobs with
  | nil => simp
  | cons b bs ih =>
      dsimp only at ih ⊢
      simp only [List.map_cons, List.sum_cons, Polynomial.coeff_add]
      have hb := blob_sos_nonneg_of_items D₂ D₃ nMax ks b hks θ₁ θ₂ θ₃
      have hsplit :
          (∑ s ∈ Finset.Icc 1 nMax,
            ((2 : ℝ) *
              (((((blobRePosPoly nMax ks b).coeff (nMax + s) +
                  ((bs.map (blobRePosPoly nMax ks)).sum).coeff (nMax + s) : ℕ) : ℤ) -
                (((blobReNegPoly nMax ks b).coeff (nMax + s) +
                  ((bs.map (blobReNegPoly nMax ks)).sum).coeff (nMax + s) : ℕ) : ℤ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (2 : ℝ) *
              (((((blobImPosPoly nMax ks b).coeff (nMax + s) +
                  ((bs.map (blobImPosPoly nMax ks)).sum).coeff (nMax + s) : ℕ) : ℤ) -
                (((blobImNegPoly nMax ks b).coeff (nMax + s) +
                  ((bs.map (blobImNegPoly nMax ks)).sum).coeff (nMax + s) : ℕ) : ℤ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)))) =
          (∑ s ∈ Finset.Icc 1 nMax,
            ((2 : ℝ) *
              ((((blobRePosPoly nMax ks b).coeff (nMax + s) : ℤ) -
                ((blobReNegPoly nMax ks b).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (2 : ℝ) *
              ((((blobImPosPoly nMax ks b).coeff (nMax + s) : ℤ) -
                ((blobImNegPoly nMax ks b).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)))) +
          (∑ s ∈ Finset.Icc 1 nMax,
            ((2 : ℝ) *
              (((((bs.map (blobRePosPoly nMax ks)).sum).coeff (nMax + s) : ℤ) -
                (((bs.map (blobReNegPoly nMax ks)).sum).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)) +
             (2 : ℝ) *
              (((((bs.map (blobImPosPoly nMax ks)).sum).coeff (nMax + s) : ℤ) -
                (((bs.map (blobImNegPoly nMax ks)).sum).coeff (nMax + s) : ℤ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ (s : ℤ)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        push_cast; ring
      rw [hsplit]
      push_cast at hb ih ⊢
      linarith

/-- **Soundness of `checkTrig3Kron`**: if `checkTrig3Kron D₁ D₂ D₃ r0 poly blobs = true`, then
`0 ≤ (r0 : ℝ) + evalTrig3 poly θ₁ θ₂ θ₃` for all `(θ₁, θ₂, θ₃) ∈ ℝ³`. -/
theorem evalTrig3_nonneg_of_checkTrig3Kron
    {D₁ D₂ D₃ : ℕ} {r0 : ℤ} {poly : List Trig3Term} {blobs : List ℕ}
    (h : checkTrig3Kron D₁ D₂ D₃ r0 poly blobs = true) (θ₁ θ₂ θ₃ : ℝ) :
    0 ≤ (r0 : ℝ) + evalTrig3 poly θ₁ θ₂ θ₃ := by
  dsimp only [checkTrig3Kron] at h
  set M : ℕ := (D₁ + 1) * (D₂ + 1) * (D₃ + 1)
  set nMax : ℕ := (D₁ * (2 * D₂ + 1) + D₂) * (2 * D₃ + 1) + D₃
  set tAcc := evalTargStream D₂ D₃ nMax poly ⟨true, 0, 0, 0, 0, 0, 0, 0, 0⟩
  by_cases htok : tAcc.ok = true
  · simp only [htok, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    set ks : List ℕ := (List.range M).map (kronGridSlot D₂ D₃)
    set pows : List (ℕ × ℕ) := ks.map (fun k ↦ (kronBase ^ k, kronBase ^ (nMax - k)))
    set sAcc := evalAllSosBlobs pows blobs ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
    set okCarry : Bool :=
      Nat.ble (tAcc.treP1 + 2 * sAcc.reNeg1 + 1) kronBase &&
      Nat.ble (tAcc.treN1 + 2 * sAcc.rePos1 + 1) kronBase &&
      Nat.ble (tAcc.timP1 + 2 * sAcc.imNeg1 + 1) kronBase &&
      Nat.ble (tAcc.timN1 + 2 * sAcc.imPos1 + 1) kronBase
    by_cases hcarry : okCarry = true
    · simp only [hcarry, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have htail_le : (scanKronTailL1 nMax
          ((kronBase ^ nMax * tAcc.trePR + 2 * sAcc.reNegR) / (kronBase ^ nMax * kronBase))
          ((kronBase ^ nMax * tAcc.treNR + 2 * sAcc.rePosR) / (kronBase ^ nMax * kronBase))
          ((kronBase ^ nMax * tAcc.timPR + 2 * sAcc.imNegR) / (kronBase ^ nMax * kronBase))
          ((kronBase ^ nMax * tAcc.timNR + 2 * sAcc.imPosR) / (kronBase ^ nMax * kronBase)) 0 : ℤ) ≤
          r0 - ((((sAcc.rePosR / kronBase ^ nMax) % kronBase : ℕ) : ℤ) -
                (((sAcc.reNegR / kronBase ^ nMax) % kronBase : ℕ) : ℤ)) :=
        of_decide_eq_true h
      have ht_spec := evalTargStream_spec D₂ D₃ nMax poly ⟨true, 0, 0, 0, 0, 0, 0, 0, 0⟩ rfl htok
      dsimp only at ht_spec
      simp only [zero_add] at ht_spec
      change _ ∧ tAcc.trePR = _ ∧ tAcc.treNR = _ ∧ tAcc.timPR = _ ∧ tAcc.timNR = _ ∧
        tAcc.treP1 = _ ∧ tAcc.treN1 = _ ∧ tAcc.timP1 = _ ∧ tAcc.timN1 = _ at ht_spec
      rcases ht_spec with ⟨hall_t, htrPR, htrNR, htiPR, htiNR, htrP1, htrN1, htiP1, htiN1⟩
      have hs_spec := evalAllSosBlobs_spec nMax ks blobs ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
      dsimp only at hs_spec
      simp only [zero_add] at hs_spec
      change sAcc.rePosR = _ ∧ sAcc.reNegR = _ ∧ sAcc.imPosR = _ ∧ sAcc.imNegR = _ ∧
        sAcc.rePos1 = _ ∧ sAcc.reNeg1 = _ ∧ sAcc.imPos1 = _ ∧ sAcc.imNeg1 = _ at hs_spec
      rcases hs_spec with ⟨hsrPR, hsrNR, hsiPR, hsiNR, hsrP1, hsrN1, hsiP1, hsiN1⟩
      set T_reP : ℕ[X] := targPolyReP D₂ D₃ poly
      set T_reN : ℕ[X] := targPolyReN D₂ D₃ poly
      set T_imP : ℕ[X] := targPolyImP D₂ D₃ poly
      set T_imN : ℕ[X] := targPolyImN D₂ D₃ poly
      set S_reP : ℕ[X] := (blobs.map (blobRePosPoly nMax ks)).sum
      set S_reN : ℕ[X] := (blobs.map (blobReNegPoly nMax ks)).sum
      set S_imP : ℕ[X] := (blobs.map (blobImPosPoly nMax ks)).sum
      set S_imN : ℕ[X] := (blobs.map (blobImNegPoly nMax ks)).sum
      change tAcc.trePR = T_reP.eval kronBase at htrPR
      change tAcc.treNR = T_reN.eval kronBase at htrNR
      change tAcc.timPR = T_imP.eval kronBase at htiPR
      change tAcc.timNR = T_imN.eval kronBase at htiNR
      change tAcc.treP1 = T_reP.eval 1 at htrP1
      change tAcc.treN1 = T_reN.eval 1 at htrN1
      change tAcc.timP1 = T_imP.eval 1 at htiP1
      change tAcc.timN1 = T_imN.eval 1 at htiN1
      change sAcc.rePosR = S_reP.eval kronBase at hsrPR
      change sAcc.reNegR = S_reN.eval kronBase at hsrNR
      change sAcc.imPosR = S_imP.eval kronBase at hsiPR
      change sAcc.imNegR = S_imN.eval kronBase at hsiNR
      change sAcc.rePos1 = S_reP.eval 1 at hsrP1
      change sAcc.reNeg1 = S_reN.eval 1 at hsrN1
      change sAcc.imPos1 = S_imP.eval 1 at hsiP1
      change sAcc.imNeg1 = S_imN.eval 1 at hsiN1
      set A_re : ℕ[X] := Polynomial.X ^ nMax * T_reP + Polynomial.C 2 * S_reN
      set B_re : ℕ[X] := Polynomial.X ^ nMax * T_reN + Polynomial.C 2 * S_reP
      set A_im : ℕ[X] := Polynomial.X ^ nMax * T_imP + Polynomial.C 2 * S_imN
      set B_im : ℕ[X] := Polynomial.X ^ nMax * T_imN + Polynomial.C 2 * S_imP
      have hc123 := Bool.and_eq_true_iff.mp hcarry
      have hc12 := Bool.and_eq_true_iff.mp hc123.1
      have hc1 := Bool.and_eq_true_iff.mp hc12.1
      have hle1 := Nat.le_of_ble_eq_true hc1.1
      have hle2 := Nat.le_of_ble_eq_true hc1.2
      have hle3 := Nat.le_of_ble_eq_true hc12.2
      have hle4 := Nat.le_of_ble_eq_true hc123.2
      rw [htrP1, hsrN1] at hle1
      rw [htrN1, hsrP1] at hle2
      rw [htiP1, hsiN1] at hle3
      rw [htiN1, hsiP1] at hle4
      have hA_re1 : A_re.eval 1 < kronBase := by
        dsimp [A_re]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, one_pow, one_mul]; omega
      have hB_re1 : B_re.eval 1 < kronBase := by
        dsimp [B_re]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, one_pow, one_mul]; omega
      have hA_im1 : A_im.eval 1 < kronBase := by
        dsimp [A_im]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, one_pow, one_mul]; omega
      have hB_im1 : B_im.eval 1 < kronBase := by
        dsimp [B_im]; simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C, one_pow, one_mul]; omega
      have hS_reP1 : S_reP.eval 1 < kronBase := by omega
      have hS_reN1 : S_reN.eval 1 < kronBase := by omega
      have hc0P : (sAcc.rePosR / kronBase ^ nMax) % kronBase = S_reP.coeff nMax := by
        rw [hsrPR]; exact poly_eval_div_pow_mod_eq_coeff S_reP kronBase_pos hS_reP1 nMax
      have hc0N : (sAcc.reNegR / kronBase ^ nMax) % kronBase = S_reN.coeff nMax := by
        rw [hsrNR]; exact poly_eval_div_pow_mod_eq_coeff S_reN kronBase_pos hS_reN1 nMax
      rw [hc0P, hc0N] at htail_le
      have hAre_ev : kronBase ^ nMax * tAcc.trePR + 2 * sAcc.reNegR = A_re.eval kronBase := by
        dsimp [A_re]; rw [htrPR, hsrNR]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
      have hBre_ev : kronBase ^ nMax * tAcc.treNR + 2 * sAcc.rePosR = B_re.eval kronBase := by
        dsimp [B_re]; rw [htrNR, hsrPR]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
      have hAim_ev : kronBase ^ nMax * tAcc.timPR + 2 * sAcc.imNegR = A_im.eval kronBase := by
        dsimp [A_im]; rw [htiPR, hsiNR]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
      have hBim_ev : kronBase ^ nMax * tAcc.timNR + 2 * sAcc.imPosR = B_im.eval kronBase := by
        dsimp [B_im]; rw [htiNR, hsiPR]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X, Polynomial.eval_C]
      have hpShift : kronBase ^ nMax * kronBase = kronBase ^ (nMax + 1) := (pow_succ kronBase nMax).symm
      rw [hAre_ev, hBre_ev, hAim_ev, hBim_ev, hpShift] at htail_le
      rw [scanKronTailL1_eq_sum A_re B_re A_im B_im hA_re1 hB_re1 hA_im1 hB_im1 nMax (nMax + 1) 0,
        zero_add] at htail_le
      have hks_valid : ∀ k ∈ ks, ∃ u : ℕ, k = kronGridSlot D₂ D₃ u ∧ k ≤ nMax := by
        intro k hk
        rcases List.mem_map.mp hk with ⟨u, hu, rfl⟩
        exact ⟨u, rfl, kronGridSlot_le D₁ D₂ D₃ u (List.mem_range.mp hu)⟩
      have hsos := all_blobs_sos_nonneg D₂ D₃ nMax ks blobs hks_valid θ₁ θ₂ θ₃
      dsimp only at hsos
      have htarg := evalTrig3_eq_targPoly_sum D₂ D₃ nMax poly θ₁ θ₂ θ₃ hall_t
      have hIcc_eq : ∀ (n : ℕ) (g : ℕ → ℝ),
          (∑ s ∈ Finset.Icc 1 n, g s) = ∑ j ∈ Finset.range n, g (j + 1) := by
        intro n g
        induction n with
        | zero => simp
        | succ n ih =>
            rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 n), ih, Finset.sum_range_succ]
      rw [htarg, hIcc_eq nMax, hIcc_eq nMax]
      rw [hIcc_eq nMax] at hsos
      have hrem_bound :
          -(((∑ j ∈ Finset.range nMax,
              (((A_re.coeff (nMax + 1 + j) : ℤ) - (B_re.coeff (nMax + 1 + j) : ℤ)).natAbs +
               ((A_im.coeff (nMax + 1 + j) : ℤ) - (B_im.coeff (nMax + 1 + j) : ℤ)).natAbs) : ℕ) : ℤ) : ℝ) ≤
          (∑ j ∈ Finset.range nMax,
            ((((A_re.coeff (nMax + (j + 1)) : ℤ) - (B_re.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((j + 1 : ℕ) : ℤ)) +
             (((A_im.coeff (nMax + (j + 1)) : ℤ) - (B_im.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((j + 1 : ℕ) : ℤ)))) := by
        rw [Int.cast_natCast, Nat.cast_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hidx : nMax + 1 + j = nMax + (j + 1) := by omega
        rw [hidx]
        exact neg_le_of_abs_le (abs_trig_le_l1
          ((A_re.coeff (nMax + (j + 1)) : ℤ) - (B_re.coeff (nMax + (j + 1)) : ℤ))
          ((A_im.coeff (nMax + (j + 1)) : ℤ) - (B_im.coeff (nMax + (j + 1)) : ℤ))
          (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((j + 1 : ℕ) : ℤ)))
      have hcoeff_Xpow : ∀ (P : ℕ[X]) (s : ℕ), (Polynomial.X ^ nMax * P).coeff (nMax + s) = P.coeff s := by
        intro P s
        rw [add_comm nMax s, Polynomial.coeff_X_pow_mul]
      have hcoeff_re : ∀ s : ℕ,
          ((A_re.coeff (nMax + s) : ℤ) - (B_re.coeff (nMax + s) : ℤ)) =
            ((T_reP.coeff s : ℤ) - (T_reN.coeff s : ℤ)) -
              2 * ((S_reP.coeff (nMax + s) : ℤ) - (S_reN.coeff (nMax + s) : ℤ)) := by
        intro s
        dsimp [A_re, B_re]
        simp only [Polynomial.coeff_add, hcoeff_Xpow, Polynomial.coeff_C_mul]
        omega
      have hcoeff_im : ∀ s : ℕ,
          ((A_im.coeff (nMax + s) : ℤ) - (B_im.coeff (nMax + s) : ℤ)) =
            ((T_imP.coeff s : ℤ) - (T_imN.coeff s : ℤ)) -
              2 * ((S_imP.coeff (nMax + s) : ℤ) - (S_imN.coeff (nMax + s) : ℤ)) := by
        intro s
        dsimp [A_im, B_im]
        simp only [Polynomial.coeff_add, hcoeff_Xpow, Polynomial.coeff_C_mul]
        omega
      have hsplit_main :
          (∑ j ∈ Finset.range nMax,
            ((((T_reP.coeff (j + 1) : ℤ) - (T_reN.coeff (j + 1) : ℤ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((j + 1 : ℕ) : ℤ)))) +
          (∑ j ∈ Finset.range nMax,
            ((((T_imP.coeff (j + 1) : ℤ) - (T_imN.coeff (j + 1) : ℤ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((j + 1 : ℕ) : ℤ)))) =
          (∑ j ∈ Finset.range nMax,
            ((((A_re.coeff (nMax + (j + 1)) : ℤ) - (B_re.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((j + 1 : ℕ) : ℤ)) +
             (((A_im.coeff (nMax + (j + 1)) : ℤ) - (B_im.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((j + 1 : ℕ) : ℤ)))) +
          (∑ j ∈ Finset.range nMax,
            ((2 : ℝ) * (((S_reP.coeff (nMax + (j + 1)) : ℤ) - (S_reN.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) *
              Real.cos (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((j + 1 : ℕ) : ℤ)) +
             (2 : ℝ) * (((S_imP.coeff (nMax + (j + 1)) : ℤ) - (S_imN.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) *
              Real.sin (decodeAngle D₂ D₃ θ₁ θ₂ θ₃ ((j + 1 : ℕ) : ℤ)))) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hr := hcoeff_re (j + 1)
        have hi := hcoeff_im (j + 1)
        have hr' : (((A_re.coeff (nMax + (j + 1)) : ℤ) - (B_re.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) =
            (((T_reP.coeff (j + 1) : ℤ) - (T_reN.coeff (j + 1) : ℤ) : ℤ) : ℝ) -
              2 * (((S_reP.coeff (nMax + (j + 1)) : ℤ) - (S_reN.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hr
        have hi' : (((A_im.coeff (nMax + (j + 1)) : ℤ) - (B_im.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) =
            (((T_imP.coeff (j + 1) : ℤ) - (T_imN.coeff (j + 1) : ℤ) : ℤ) : ℝ) -
              2 * (((S_imP.coeff (nMax + (j + 1)) : ℤ) - (S_imN.coeff (nMax + (j + 1)) : ℤ) : ℤ) : ℝ) := by
          exact_mod_cast hi
        rw [hr', hi']; ring
      have htail_r :
          (((∑ j ∈ Finset.range nMax,
              (((A_re.coeff (nMax + 1 + j) : ℤ) - (B_re.coeff (nMax + 1 + j) : ℤ)).natAbs +
               ((A_im.coeff (nMax + 1 + j) : ℤ) - (B_im.coeff (nMax + 1 + j) : ℤ)).natAbs) : ℕ) : ℤ) : ℝ) ≤
          (r0 : ℝ) - (((S_reP.coeff nMax : ℤ) - (S_reN.coeff nMax : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast htail_le
      rw [hsplit_main]
      linarith
    · simp [hcarry] at h
  · simp [htok] at h

/-! ### Trigonometric `u = K_U * ψ` Envelope (`|ψ| ≤ 3 / 2` and `|ψ| ≥ 3 / 2`) -/

private lemma nonneg_of_deriv_nonneg_on_Ici (f f' : ℝ → ℝ)
    (hf0 : f 0 = 0)
    (hderiv : ∀ t : ℝ, 0 ≤ t → HasDerivAt f (f' t) t)
    (hpos : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hcont : ContinuousOn f (Set.Icc 0 x) := fun t ht ↦
    (hderiv t ht.1).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ f (interior (Set.Icc 0 x)) := by
    rw [interior_Icc]
    exact fun t ht ↦ (hderiv t ht.1.le).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) hcont hdiff ?_
    rw [interior_Icc]
    intro t ht
    rw [(hderiv t ht.1.le).deriv]
    exact hpos t ht.1.le
  have h0_le : f 0 ≤ f x := hmono ⟨le_refl 0, hx⟩ ⟨hx, le_refl x⟩ hx
  linarith

lemma cos_ge_one_div_sixteen_of_abs_le_three_halves {ψ : ℝ} (hψ : |ψ| ≤ (3 : ℝ) / 2) :
    (1 : ℝ) / 16 ≤ Real.cos ψ := by
  have h_chain : ∀ t : ℝ, 0 ≤ t →
      t - t ^ 3 / 6 ≤ Real.sin t ∧
        1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
    intro t ht
    have h1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := fun u hu ↦
      nonneg_of_deriv_nonneg_on_Ici (fun x ↦ x - Real.sin x) (fun x ↦ 1 - Real.cos x) (by simp)
        (fun s _ ↦ (hasDerivAt_id s).sub (Real.hasDerivAt_sin s))
        (fun s _ ↦ by linarith [Real.cos_le_one s]) hu
    have h2 : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos u - (1 - u ^ 2 / 2) := fun u hu ↦
      nonneg_of_deriv_nonneg_on_Ici (fun x ↦ Real.cos x - (1 - x ^ 2 / 2))
        (fun x ↦ x - Real.sin x) (by norm_num)
        (fun s _ ↦ by
          have hd := (Real.hasDerivAt_cos s).sub
            ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))
          convert hd using 1; ring)
        (fun s hs ↦ by linarith [h1 s hs]) hu
    have h3 : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.sin u - (u - u ^ 3 / 6) := fun u hu ↦
      nonneg_of_deriv_nonneg_on_Ici (fun x ↦ Real.sin x - (x - x ^ 3 / 6))
        (fun x ↦ Real.cos x - (1 - x ^ 2 / 2)) (by norm_num)
        (fun s _ ↦ by
          have hd := (Real.hasDerivAt_sin s).sub
            ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6))
          convert hd using 1; norm_num; ring)
        (fun s hs ↦ by linarith [h2 s hs]) hu
    have h4 : ∀ u : ℝ, 0 ≤ u → 0 ≤ (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u := fun u hu ↦
      nonneg_of_deriv_nonneg_on_Ici (fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x)
        (fun x ↦ Real.sin x - (x - x ^ 3 / 6)) (by norm_num)
        (fun s _ ↦ by
          have hd := (((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
            ((hasDerivAt_pow 4 s).div_const 24)).sub (Real.hasDerivAt_cos s)
          convert hd using 1; norm_num; ring)
        (fun s hs ↦ by linarith [h3 s hs]) hu
    have h5 : ∀ u : ℝ, 0 ≤ u → 0 ≤ (u - u ^ 3 / 6 + u ^ 5 / 120) - Real.sin u := fun u hu ↦
      nonneg_of_deriv_nonneg_on_Ici (fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x)
        (fun x ↦ (1 - x ^ 2 / 2 + x ^ 4 / 24) - Real.cos x) (by norm_num)
        (fun s _ ↦ by
          have hd := (((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6)).add
            ((hasDerivAt_pow 5 s).div_const 120)).sub (Real.hasDerivAt_sin s)
          convert hd using 1; norm_num; ring)
        (fun s hs ↦ by linarith [h4 s hs]) hu
    have h6 : 0 ≤ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) :=
      nonneg_of_deriv_nonneg_on_Ici
        (fun x ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
        (fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (by norm_num)
        (fun s _ ↦ by
          have hd := (Real.hasDerivAt_cos s).sub
            ((((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2)).add
              ((hasDerivAt_pow 4 s).div_const 24)).sub ((hasDerivAt_pow 6 s).div_const 720))
          convert hd using 1; norm_num; ring)
        (fun s hs ↦ by linarith [h5 s hs]) ht
    exact ⟨by linarith [h3 t ht], by linarith⟩
  set a : ℝ := |ψ|
  have ha_nn : 0 ≤ a := abs_nonneg ψ
  rw [(Real.cos_abs ψ).symm]
  have h6 := (h_chain a ha_nn).2
  have ha2_le : a ^ 2 ≤ (9 : ℝ) / 4 := by nlinarith
  have hpoly : (1 : ℝ) / 16 ≤ 1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720 := by
    have hid :
        (1 - a ^ 2 / 2 + a ^ 4 / 24 - a ^ 6 / 720) - (1 : ℝ) / 16 =
          (((9 : ℝ) / 4 - a ^ 2) * ((a ^ 2 - 111 / 8) ^ 2 + 6723 / 64) + 351 / 64) / 720 := by
      ring
    nlinarith [sq_nonneg (a ^ 2 - 111 / 8)]
  linarith

private lemma sin_nonneg_of_nonneg_le_three_halves {ψ : ℝ} (h0 : 0 ≤ ψ) (h1 : ψ ≤ (3 : ℝ) / 2) :
    0 ≤ Real.sin ψ := by
  have h_sin : ψ - ψ ^ 3 / 6 ≤ Real.sin ψ := by
    have h1' : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u := fun u hu ↦
      nonneg_of_deriv_nonneg_on_Ici (fun x ↦ x - Real.sin x) (fun x ↦ 1 - Real.cos x) (by simp)
        (fun s _ ↦ (hasDerivAt_id' s).sub (Real.hasDerivAt_sin s))
        (fun s _ ↦ by linarith [Real.cos_le_one s]) hu
    have h2' : ∀ u : ℝ, 0 ≤ u → 0 ≤ Real.cos u - (1 - u ^ 2 / 2) := fun u hu ↦
      nonneg_of_deriv_nonneg_on_Ici (fun x ↦ Real.cos x - (1 - x ^ 2 / 2))
        (fun x ↦ x - Real.sin x) (by norm_num)
        (fun s _ ↦ by
          have hd := (Real.hasDerivAt_cos s).sub
            ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).div_const 2))
          convert hd using 1; norm_num; ring)
        (fun s hs ↦ by linarith [h1' s hs]) hu
    have h3' := nonneg_of_deriv_nonneg_on_Ici (fun x ↦ Real.sin x - (x - x ^ 3 / 6))
      (fun x ↦ Real.cos x - (1 - x ^ 2 / 2)) (by norm_num)
      (fun s _ ↦ by
        have hd := (Real.hasDerivAt_sin s).sub
          ((hasDerivAt_id' s).sub ((hasDerivAt_pow 3 s).div_const 6))
        convert hd using 1; norm_num; ring)
      (fun s hs ↦ by linarith [h2' s hs]) h0
    linarith
  have hψ2 : ψ ^ 2 ≤ (9 : ℝ) / 4 := by nlinarith
  have hlb : 0 ≤ ψ * (1 - ψ ^ 2 / 6) := mul_nonneg h0 (by linarith)
  nlinarith

lemma trigQuadMinorant_le_sq (ψ : ℝ) :
    (5 : ℝ) / 2 - (8 : ℝ) / 3 * Real.cos ψ + (1 : ℝ) / 6 * Real.cos (2 * ψ) ≤ ψ ^ 2 := by
  have hfour :
      (5 : ℝ) / 2 - (8 : ℝ) / 3 * Real.cos ψ + (1 : ℝ) / 6 * Real.cos (2 * ψ) =
        2 * (1 - Real.cos ψ) + (1 / 3 : ℝ) * (1 - Real.cos ψ) ^ 2 := by
    rw [Real.cos_two_mul]; ring
  rw [hfour]
  have hpos : ∀ t : ℝ, 0 ≤ t →
      2 * (1 - Real.cos t) + (1 / 3 : ℝ) * (1 - Real.cos t) ^ 2 ≤ t ^ 2 := by
    intro t ht
    have hg1 : ∀ u : ℝ, 0 ≤ u → 0 ≤ u - Real.sin u * ((4 - Real.cos u) / 3) := fun u hu ↦
      nonneg_of_deriv_nonneg_on_Ici
        (fun x ↦ x - Real.sin x * ((4 - Real.cos x) / 3))
        (fun x ↦ 2 * (1 - Real.cos x) ^ 2 / 3)
        (by simp)
        (fun s _ ↦ by
          have hd := (hasDerivAt_id' s).sub
            ((Real.hasDerivAt_sin s).mul
              (((hasDerivAt_const s (4 : ℝ)).sub (Real.hasDerivAt_cos s)).div_const 3))
          have hval :
              (1 : ℝ) - (Real.cos s * ((4 - Real.cos s) / 3) +
                Real.sin s * ((0 - -Real.sin s) / 3)) =
              2 * (1 - Real.cos s) ^ 2 / 3 := by
            have hsc := Real.sin_sq_add_cos_sq s
            nlinarith
          rw [← hval]; exact hd)
        (fun s _ ↦ by positivity) hu
    have hg2 := nonneg_of_deriv_nonneg_on_Ici
      (fun s ↦ s ^ 2 - 2 * (1 - Real.cos s) - (1 / 3 : ℝ) * (1 - Real.cos s) ^ 2)
      (fun s ↦ 2 * (s - Real.sin s * ((4 - Real.cos s) / 3)))
      (by norm_num)
      (fun s _ ↦ by
        have hc : HasDerivAt (fun x ↦ 1 - Real.cos x) (Real.sin s) s := by
          have hd0 := (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)
          convert hd0 using 1; ring
        have hd := ((hasDerivAt_pow 2 s).sub (hc.const_mul 2)).sub
          ((hc.pow 2).const_mul ((1 : ℝ) / 3))
        convert hd using 1; ring)
      (fun s hs ↦ by linarith [hg1 s hs]) ht
    linarith
  rcases le_total 0 ψ with h0 | h0
  · exact hpos ψ h0
  · have h := hpos (-ψ) (by linarith)
    simpa [Real.cos_neg] using h

noncomputable def trigOddApprox (ψ : ℝ) : ℝ :=
  (75 : ℝ) / 64 * Real.sin ψ - (25 : ℝ) / 384 * Real.sin (3 * ψ) +
    (3 : ℝ) / 640 * Real.sin (5 * ψ)

noncomputable def trigOddErr (ψ : ℝ) : ℝ :=
  (55 : ℝ) / 24 - (86 : ℝ) / 24 * Real.cos ψ + (40 : ℝ) / 24 * Real.cos (2 * ψ) -
    (10 : ℝ) / 24 * Real.cos (3 * ψ) + (1 : ℝ) / 24 * Real.cos (4 * ψ)

noncomputable def dcLocalizer (ψ : ℝ) : ℝ :=
  -(65 : ℝ) / 32 + (223 : ℝ) / 64 * Real.cos ψ - (67 : ℝ) / 32 * Real.cos (2 * ψ) +
    (49 : ℝ) / 64 * Real.cos (3 * ψ) - (1 : ℝ) / 8 * Real.cos (4 * ψ)

private lemma cos_four_mul (x : ℝ) :
    Real.cos (4 * x) = 8 * (Real.cos x) ^ 4 - 8 * (Real.cos x) ^ 2 + 1 := by
  have h : (4 : ℝ) * x = 2 * (2 * x) := by ring
  rw [h, Real.cos_two_mul, Real.cos_two_mul]; ring

private lemma sin_five_mul (x : ℝ) :
    Real.sin (5 * x) = 16 * (Real.sin x) ^ 5 - 20 * (Real.sin x) ^ 3 + 5 * Real.sin x := by
  have h5 : (5 : ℝ) * x = 3 * x + 2 * x := by ring
  rw [h5, Real.sin_add, Real.sin_three_mul, Real.cos_three_mul, Real.sin_two_mul, Real.cos_two_mul]
  have hsc : (Real.cos x) ^ 2 = 1 - (Real.sin x) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq x]
  have hc4 : (Real.cos x) ^ 4 = (1 - (Real.sin x) ^ 2) ^ 2 := by
    calc (Real.cos x) ^ 4 = ((Real.cos x) ^ 2) ^ 2 := by ring
      _ = (1 - (Real.sin x) ^ 2) ^ 2 := by rw [hsc]
  calc
    (3 * Real.sin x - 4 * Real.sin x ^ 3) * (2 * Real.cos x ^ 2 - 1) +
        (4 * Real.cos x ^ 3 - 3 * Real.cos x) * (2 * Real.sin x * Real.cos x)
      = (3 * Real.sin x - 4 * Real.sin x ^ 3) * (2 * Real.cos x ^ 2 - 1) +
          2 * Real.sin x * (4 * Real.cos x ^ 4 - 3 * Real.cos x ^ 2) := by ring
    _ = 16 * (Real.sin x) ^ 5 - 20 * (Real.sin x) ^ 3 + 5 * Real.sin x := by
          rw [hc4, hsc]; ring

lemma dcLocalizer_nonneg_of_abs_le_three_halves {ψ : ℝ} (hψ : |ψ| ≤ (3 : ℝ) / 2) :
    0 ≤ dcLocalizer ψ := by
  have hfac :
      dcLocalizer ψ = (1 / 16 : ℝ) * (1 - Real.cos ψ) ^ 3 * (16 * Real.cos ψ - 1) := by
    dsimp [dcLocalizer]
    rw [Real.cos_two_mul, Real.cos_three_mul, cos_four_mul]
    ring
  rw [hfac]
  have hc16 : (1 : ℝ) / 16 ≤ Real.cos ψ := cos_ge_one_div_sixteen_of_abs_le_three_halves hψ
  have hc1 : Real.cos ψ ≤ 1 := Real.cos_le_one ψ
  have h1 : 0 ≤ (1 - Real.cos ψ) ^ 3 := pow_nonneg (by linarith) 3
  have h2 : 0 ≤ 16 * Real.cos ψ - 1 := by linarith
  positivity

lemma abs_sub_trigOddApprox_le {ψ : ℝ} (hψ : |ψ| ≤ (3 : ℝ) / 2) :
    |ψ - trigOddApprox ψ| ≤ trigOddErr ψ := by
  let approxP : ℝ → ℝ := fun x ↦
    Real.sin x + (1 / 6 : ℝ) * (Real.sin x) ^ 3 + (3 / 40 : ℝ) * (Real.sin x) ^ 5
  let errP : ℝ → ℝ := fun x ↦
    (1 / 3 : ℝ) * (1 - Real.cos x) ^ 3 + (1 / 3 : ℝ) * (1 - Real.cos x) ^ 4
  have happrox_eq : ∀ x : ℝ, trigOddApprox x = approxP x := by
    intro x; dsimp [trigOddApprox, approxP]
    rw [Real.sin_three_mul, sin_five_mul]; ring
  have herr_eq : ∀ x : ℝ, trigOddErr x = errP x := by
    intro x; dsimp [trigOddErr, errP]
    rw [Real.cos_two_mul, Real.cos_three_mul, cos_four_mul]; ring
  rw [happrox_eq, herr_eq]
  have hmain : ∀ t : ℝ, 0 ≤ t → t ≤ (3 : ℝ) / 2 →
      0 ≤ t - approxP t ∧ t - approxP t ≤ errP t := by
    intro t ht0 ht1
    have hderiv_sub : ∀ s : ℝ,
        HasDerivAt (fun x ↦ x - approxP x)
          ((1 - Real.cos s) ^ 3 * (8 + 9 * Real.cos s + 3 * (Real.cos s) ^ 2) / 8) s := by
      intro s
      dsimp [approxP]
      have hs1 := Real.hasDerivAt_sin s
      have hd := (hasDerivAt_id s).sub
        ((hs1.add ((hs1.pow 3).const_mul ((1 : ℝ) / 6))).add
          ((hs1.pow 5).const_mul ((3 : ℝ) / 40)))
      have hval :
          (1 : ℝ) - ((Real.cos s + (1 / 6 : ℝ) * ((3 : ℕ) * (Real.sin s) ^ (3 - 1) * Real.cos s)) +
            (3 / 40 : ℝ) * ((5 : ℕ) * (Real.sin s) ^ (5 - 1) * Real.cos s)) =
          (1 - Real.cos s) ^ 3 * (8 + 9 * Real.cos s + 3 * (Real.cos s) ^ 2) / 8 := by
        have hsc : (Real.sin s) ^ 2 = 1 - (Real.cos s) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq s]
        have hs4 : (Real.sin s) ^ 4 = (1 - (Real.cos s) ^ 2) ^ 2 := by
          calc (Real.sin s) ^ 4 = ((Real.sin s) ^ 2) ^ 2 := by ring
            _ = (1 - (Real.cos s) ^ 2) ^ 2 := by rw [hsc]
        rw [show 3 - 1 = 2 by rfl, show 5 - 1 = 4 by rfl, hsc, hs4]
        push_cast; ring
      rw [← hval]; exact hd
    have hsub_nn : 0 ≤ t - approxP t := by
      refine nonneg_of_deriv_nonneg_on_Ici (fun x ↦ x - approxP x)
        (fun s ↦ (1 - Real.cos s) ^ 3 * (8 + 9 * Real.cos s + 3 * (Real.cos s) ^ 2) / 8)
        (by simp [approxP])
        (fun s _ ↦ hderiv_sub s) (fun s _ ↦ ?_) ht0
      have hc1 : Real.cos s ≤ 1 := Real.cos_le_one s
      have hquad : 0 ≤ 8 + 9 * Real.cos s + 3 * (Real.cos s) ^ 2 := by
        nlinarith [sq_nonneg (2 * Real.cos s + 3)]
      have h1mc : 0 ≤ (1 - Real.cos s) ^ 3 := pow_nonneg (by linarith) 3
      positivity
    have hderiv_err : ∀ s : ℝ,
        HasDerivAt errP
          (Real.sin s * (1 - Real.cos s) ^ 2 * (1 + (4 / 3 : ℝ) * (1 - Real.cos s))) s := by
      intro s
      dsimp [errP]
      have hc : HasDerivAt (fun x ↦ 1 - Real.cos x) (Real.sin s) s := by
        have hd0 := (hasDerivAt_const s (1 : ℝ)).sub (Real.hasDerivAt_cos s)
        convert hd0 using 1; ring
      have hd := ((hc.pow 3).const_mul ((1 : ℝ) / 3)).add ((hc.pow 4).const_mul ((1 : ℝ) / 3))
      convert hd using 1; ring
    have hderiv_diff : ∀ s : ℝ,
        HasDerivAt (fun x ↦ errP x - (x - approxP x))
          (Real.sin s * (1 - Real.cos s) ^ 2 * (1 + (4 / 3 : ℝ) * (1 - Real.cos s)) -
            (1 - Real.cos s) ^ 3 * (8 + 9 * Real.cos s + 3 * (Real.cos s) ^ 2) / 8) s :=
      fun s ↦ (hderiv_err s).sub (hderiv_sub s)
    have hcont : ContinuousOn (fun x ↦ errP x - (x - approxP x)) (Set.Icc 0 t) :=
      fun s _ ↦ (hderiv_diff s).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun x ↦ errP x - (x - approxP x)) (interior (Set.Icc 0 t)) :=
      fun s _ ↦ (hderiv_diff s).differentiableAt.differentiableWithinAt
    have hmono : MonotoneOn (fun x ↦ errP x - (x - approxP x)) (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) hcont hdiff ?_
      rw [interior_Icc]
      intro s hs
      rw [(hderiv_diff s).deriv]
      have hs0 : 0 ≤ s := hs.1.le
      have hs_top : s ≤ (3 : ℝ) / 2 := hs.2.le.trans ht1
      have hsin_nn : 0 ≤ Real.sin s := sin_nonneg_of_nonneg_le_three_halves hs0 hs_top
      have hcos_nn : 0 ≤ Real.cos s := by
        have habs_s : |s| ≤ (3 : ℝ) / 2 := by rw [abs_of_nonneg hs0]; exact hs_top
        linarith [cos_ge_one_div_sixteen_of_abs_le_three_halves habs_s]
      have hcos_le1 : Real.cos s ≤ 1 := Real.cos_le_one s
      set c : ℝ := Real.cos s
      set A : ℝ := Real.sin s * (1 - c) ^ 2 * (1 + (4 / 3 : ℝ) * (1 - c))
      set B : ℝ := (1 - c) ^ 3 * (8 + 9 * c + 3 * c ^ 2) / 8
      have hA_nn : 0 ≤ A := by dsimp [A]; positivity
      have hB_nn : 0 ≤ B := by dsimp [B]; positivity
      have hsq_diff :
          576 * (A ^ 2 - B ^ 2) =
            (1 - c) ^ 5 *
              ((50 - 38 * c) ^ 2 + 60 + 81 * c ^ 5 + 405 * c ^ 4 +
                c * ((41 * c - 47) ^ 2 + 18 * (c - 5 / 12) ^ 2 + 3359 / 8)) := by
        have hsc : (Real.sin s) ^ 2 = (1 - c) * (1 + c) := by
          dsimp [c]; nlinarith [Real.sin_sq_add_cos_sq s]
        dsimp [A, B]
        have hA2 :
            (Real.sin s * (1 - c) ^ 2 * (1 + (4 / 3 : ℝ) * (1 - c))) ^ 2 =
              (Real.sin s) ^ 2 * (1 - c) ^ 4 * (1 + (4 / 3 : ℝ) * (1 - c)) ^ 2 := by ring
        rw [hA2, hsc]; ring
      have h1mc5 : 0 ≤ (1 - c) ^ 5 := pow_nonneg (by linarith) 5
      have hinner_nn :
          0 ≤ (50 - 38 * c) ^ 2 + 60 + 81 * c ^ 5 + 405 * c ^ 4 +
            c * ((41 * c - 47) ^ 2 + 18 * (c - 5 / 12) ^ 2 + 3359 / 8) := by positivity
      have hAB_sq : B ^ 2 ≤ A ^ 2 := by nlinarith [mul_nonneg h1mc5 hinner_nn]
      nlinarith
    have h0_val : errP 0 - (0 - approxP 0) = 0 := by simp [approxP, errP]
    have hle := hmono ⟨le_refl 0, ht0⟩ ⟨ht0, le_refl t⟩ ht0
    exact ⟨hsub_nn, by linarith⟩
  rcases le_total 0 ψ with h0 | h0
  · have h1 : ψ ≤ (3 : ℝ) / 2 := (le_abs_self ψ).trans hψ
    obtain ⟨hnn, hle⟩ := hmain ψ h0 h1
    rwa [abs_of_nonneg hnn]
  · have h1 : -ψ ≤ (3 : ℝ) / 2 := (neg_le_abs ψ).trans hψ
    obtain ⟨hnn, hle⟩ := hmain (-ψ) (by linarith) h1
    have hodd : ψ - approxP ψ = -((-ψ) - approxP (-ψ)) := by
      dsimp [approxP]; simp [Real.sin_neg]; ring
    have heven : errP (-ψ) = errP ψ := by
      dsimp [errP]; simp [Real.cos_neg]
    rw [hodd, abs_neg, abs_of_nonneg hnn, ← heven]
    exact hle



/-! ## Section 6: Fixed-Point `(M, E_low, h_k, ψ_k, σ)` K-d Tree Verifier and Analytic Bridge -/

/-- Micro-scale denominator `D = 10⁶` for integer state boxes and grouped certificate constants. -/
def boxScaleD : ℤ := 1000000

/-- Square `D² = 10¹²` of the micro-scale denominator. -/
def boxScaleD2 : ℤ := 1000000000000

/-- Exact `S² = 576 × 10¹⁰` denominator for `3D` trigonometric SOS certificates. -/
def sosScaleS2 : ℤ := 5760000000000

/-- Integer 5D state box `[m_lo, m_hi] × [e_lo, e_hi] × [h_lo, h_hi] × [p_lo, p_hi] × [s_lo, s_hi]`
representing `(M, E_low, h_k', ψ_k', σ')` scaled by `D = 10⁶`. -/
structure Box5Sigma where
  m_lo : ℤ
  m_hi : ℤ
  e_lo : ℤ
  e_hi : ℤ
  h_lo : ℤ
  h_hi : ℤ
  p_lo : ℤ
  p_hi : ℤ
  s_lo : ℤ
  s_hi : ℤ

/-- Membership of `(M, E_low, h_k', ψ_k', σ')` in `b : Box5Sigma` (with `D < b.m_lo` and `0 ≤ b.e_lo`). -/
def InBox5Sigma (b : Box5Sigma) (M E_low h_k' ψ_k' σ' : ℝ) : Prop :=
  boxScaleD < b.m_lo ∧ 0 ≤ b.e_lo ∧
  (b.m_lo : ℝ) ≤ (boxScaleD : ℝ) * M ∧ (boxScaleD : ℝ) * M ≤ (b.m_hi : ℝ) ∧
  (b.e_lo : ℝ) ≤ (boxScaleD : ℝ) * E_low ∧ (boxScaleD : ℝ) * E_low ≤ (b.e_hi : ℝ) ∧
  (b.h_lo : ℝ) ≤ (boxScaleD : ℝ) * h_k' ∧ (boxScaleD : ℝ) * h_k' ≤ (b.h_hi : ℝ) ∧
  (b.p_lo : ℝ) ≤ (boxScaleD : ℝ) * ψ_k' ∧ (boxScaleD : ℝ) * ψ_k' ≤ (b.p_hi : ℝ) ∧
  (b.s_lo : ℝ) ≤ (boxScaleD : ℝ) * σ' ∧ (boxScaleD : ℝ) * σ' ≤ (b.s_hi : ℝ)

/-- Normalized real-algebraic feasibility system extracted from `BlaschkeTaylorSystem` under
`intHigherMahlerMeasure 2 P₀ ≤ 30737 / 100000` and edge-sign normalization `ε ∈ {1, -1}`. -/
structure StateFeasibleSigma (a_i b_i : ℤ) (M E_low E_tail H_low W_low h_k' ψ_k' σ' : ℝ) : Prop where
  hM1 : 1 < M
  hbud : (Real.log M) ^ 2 + (1 / 2) * (E_low + ψ_k' ^ 2 + E_tail) ≤ (30737 : ℝ) / 100000
  hE_low_nn : 0 ≤ E_low
  hE_tail_nn : 0 ≤ E_tail
  hH_low_nn : 0 ≤ H_low
  hW_low_nn : 0 ≤ W_low
  hσ_abs : |σ'| ≤ H_low
  hcs_coupled : 2 * (h_k' - ψ_k') ^ 2 ≤ E_low * (H_low + Real.sqrt (H_low ^ 2 - σ' ^ 2))
  hcs_wk : (2 * (h_k' - ψ_k') + σ') ^ 2 ≤ 4 * E_low * W_low
  hH_a : H_low + (M ^ 2 / (M ^ 2 - 1)) * (h_k' + (a_i : ℝ)) ^ 2 ≤ M ^ 2 - 1
  hH_b : H_low + (M ^ 2 / (M ^ 2 - 1)) * (h_k' + (b_i : ℝ)) ^ 2 ≤ M ^ 2 - 1
  hW_plus : W_low + (M ^ 4 / (M ^ 4 - 1)) * (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + ((a_i - b_i : ℤ) : ℝ)) ^ 2 ≤ M ^ 4 - 1
  hW_minus : W_low + (M ^ 4 / (M ^ 4 - 1)) * (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' - ((a_i - b_i : ℤ) : ℝ)) ^ 2 ≤ M ^ 4 - 1

/-- Grouped micro-scaled integer certificate constants in `(M, E_low, h_k', ψ_k', σ')` coordinates. -/
structure GroupedCertSigma where
  a_i : ℤ
  b_i : ℤ
  pk0_u : ℤ
  ca0_u : ℤ
  cb0_u : ℤ
  C2_u : ℤ
  lam_u : ℤ
  c_invM1 : ℤ
  c_invM2 : ℤ
  c_invM3 : ℤ
  c_invM4 : ℤ
  c_invM6 : ℤ
  c_hka : ℤ
  c_hkb : ℤ
  c_Phik : ℤ
  c_sch_lb : ℤ
  c_sch_ub : ℤ
  c_sch_rad_tot : ℤ
  c_sch_shift_tot : ℤ
  rhs_41_d2 : Array (Option ℤ)

/-- Recursive 5D K-d tree partitioning `(M, E_low, h_k', ψ_k', σ')`. -/
inductive BoxTreeSigma where
  | split (coord : Nat) (mid : ℤ) (left right : BoxTreeSigma)
  | infeasible (reason : Nat)
  | infeasibleTan (u_m rho_m : ℤ)
  | cert (u_m rho_m : ℤ) (modes : List (Nat × ℤ × ℤ))

/-- Real analytic inequality certified at resonant mode `m_idx < 41` by `gc : GroupedCertSigma`. -/
def CertifiesModeAt (gc : GroupedCertSigma) (m_idx : Nat)
    (M E_low E_tail H_low h_k' ψ_k' σ' : ℝ) : Prop :=
  ∃ (rhs_base : ℤ) (τ_c τ_s : ℝ),
    gc.rhs_41_d2[m_idx]? = some (some rhs_base) ∧
    0 < τ_c ∧ 0 < τ_s ∧
    let D : ℝ := (boxScaleD : ℝ)
    let D2 : ℝ := (boxScaleD2 : ℝ)
    let ca0 : ℝ := (gc.ca0_u : ℝ) / D
    let cb0 : ℝ := (gc.cb0_u : ℝ) / D
    let pk0 : ℝ := (gc.pk0_u : ℝ) / D
    let C2 : ℝ := (gc.C2_u : ℝ) / D
    let lam : ℝ := (gc.lam_u : ℝ) / D
    let a_r : ℝ := (gc.a_i : ℝ)
    let b_r : ℝ := (gc.b_i : ℝ)
    let d1_sq : ℝ := (1 + ca0 ^ 2) * M ^ 2 - 1 - H_low - (h_k' + a_r + ca0) ^ 2
    let d2_sq : ℝ := (1 + cb0 ^ 2) * M ^ 2 - 1 - H_low - (h_k' + b_r + cb0) ^ 2
    let cen_num : ℝ := 1 + H_low + (h_k' + a_r + ca0) * (h_k' + b_r + cb0)
    let err_cross_num : ℝ := (τ_c * d1_sq + d2_sq / τ_c) / 2
    let err_sh_num : ℝ := (τ_s * d1_sq + 1 / τ_s) / 2
    let num1 : ℝ := (gc.c_invM1 : ℝ) / D + (gc.c_hka : ℝ) / D * (h_k' + a_r) +
      (gc.c_hkb : ℝ) / D * (h_k' + b_r) - (gc.c_sch_shift_tot : ℝ) / D * err_sh_num
    let num2 : ℝ := (gc.c_invM2 : ℝ) / D +
      (gc.c_Phik : ℝ) / D * (2 * h_k' + a_r + b_r + σ') +
      ((gc.c_sch_lb - gc.c_sch_ub : ℤ) : ℝ) / D * cen_num -
      (gc.c_sch_rad_tot : ℝ) / D * err_cross_num
    let lhs : ℝ := num1 / M + num2 / M ^ 2 + ((gc.c_invM3 : ℝ) / D) / M ^ 3 +
      ((gc.c_invM4 : ℝ) / D) / M ^ 4 + ((gc.c_invM6 : ℝ) / D) / M ^ 6
    let var_term : ℝ := 2 * C2 * E_low + 2 * (C2 + lam) * (E_tail + (ψ_k' - pk0) ^ 2)
    (rhs_base : ℝ) / D2 + var_term < lhs

private lemma int_ediv_le_div (a : ℤ) {b : ℤ} (hb : 0 < b) :
    ((a / b : ℤ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [le_div_iff₀ hb_r, mul_comm]
  have hdiv := Int.mul_ediv_add_emod a b
  have hmod : 0 ≤ a % b := Int.emod_nonneg a hb.ne'
  have hle : b * (a / b) ≤ a := by omega
  exact_mod_cast hle

private lemma div_le_int_ceil_ediv (a : ℤ) {b : ℤ} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℤ) : ℝ) := by
  have hb_r : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hb_r, mul_comm]
  have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
  have hmod : (a + b - 1) % b < b := Int.emod_lt_of_pos (a + b - 1) hb
  have hle : a ≤ b * ((a + b - 1) / b) := by omega
  exact_mod_cast hle

def sqMinInt (l u : ℤ) : ℤ :=
  if u < 0 then (u * u) / boxScaleD
  else if 0 < l then (l * l) / boxScaleD
  else 0

private lemma sqMinInt_nonneg_and_le {l u : ℤ} {x : ℝ}
    (hl : (l : ℝ) ≤ (boxScaleD : ℝ) * x) (hu : (boxScaleD : ℝ) * x ≤ (u : ℝ)) :
    0 ≤ sqMinInt l u ∧ ((sqMinInt l u : ℤ) : ℝ) ≤ (boxScaleD : ℝ) * x ^ 2 := by
  have hD : (0 : ℤ) < boxScaleD := by decide
  have hD_r : (0 : ℝ) < (boxScaleD : ℝ) := by norm_num [boxScaleD]
  dsimp [sqMinInt]
  by_cases hu0 : u < 0
  · simp only [hu0, ↓reduceIte]
    have hnn : 0 ≤ (u * u) / boxScaleD := Int.ediv_nonneg (by nlinarith) hD.le
    refine ⟨hnn, ?_⟩
    have h1 := int_ediv_le_div (u * u) hD
    have h2 : (u : ℝ) * (u : ℝ) ≤ ((boxScaleD : ℝ) * x) ^ 2 := by
      have hu_r : (u : ℝ) < 0 := by exact_mod_cast hu0
      nlinarith
    have h3 : ((u * u : ℤ) : ℝ) / (boxScaleD : ℝ) ≤ (boxScaleD : ℝ) * x ^ 2 := by
      rw [div_le_iff₀ hD_r]; push_cast; nlinarith
    exact h1.trans h3
  · simp only [hu0, ↓reduceIte]
    by_cases hl0 : 0 < l
    · simp only [hl0, ↓reduceIte]
      have hnn : 0 ≤ (l * l) / boxScaleD := Int.ediv_nonneg (by nlinarith) hD.le
      refine ⟨hnn, ?_⟩
      have h1 := int_ediv_le_div (l * l) hD
      have h2 : (l : ℝ) * (l : ℝ) ≤ ((boxScaleD : ℝ) * x) ^ 2 := by
        have hl_r : (0 : ℝ) < (l : ℝ) := by exact_mod_cast hl0
        nlinarith
      have h3 : ((l * l : ℤ) : ℝ) / (boxScaleD : ℝ) ≤ (boxScaleD : ℝ) * x ^ 2 := by
        rw [div_le_iff₀ hD_r]; push_cast; nlinarith
      exact h1.trans h3
    · simp only [hl0, ↓reduceIte, Int.cast_zero]
      exact ⟨le_refl 0, mul_nonneg hD_r.le (sq_nonneg x)⟩

def mulIvInt (al ah bl bh : ℤ) : ℤ × ℤ :=
  let p1 := al * bl
  let p2 := al * bh
  let p3 := ah * bl
  let p4 := ah * bh
  let lo := (min (min p1 p2) (min p3 p4)) / boxScaleD
  let hi := (max (max p1 p2) (max p3 p4) + boxScaleD - 1) / boxScaleD
  (lo, hi)

private lemma mulIvInt_mem {al ah bl bh : ℤ} {x y : ℝ}
    (hx1 : (al : ℝ) ≤ (boxScaleD : ℝ) * x) (hx2 : (boxScaleD : ℝ) * x ≤ (ah : ℝ))
    (hy1 : (bl : ℝ) ≤ (boxScaleD : ℝ) * y) (hy2 : (boxScaleD : ℝ) * y ≤ (bh : ℝ)) :
    ((mulIvInt al ah bl bh).1 : ℝ) ≤ (boxScaleD : ℝ) * (x * y) ∧
      (boxScaleD : ℝ) * (x * y) ≤ ((mulIvInt al ah bl bh).2 : ℝ) := by
  have hD : (0 : ℤ) < boxScaleD := by decide
  have hD_r : (0 : ℝ) < (boxScaleD : ℝ) := by norm_num [boxScaleD]
  set X : ℝ := (boxScaleD : ℝ) * x
  set Y : ℝ := (boxScaleD : ℝ) * y
  set mn : ℤ := min (min (al * bl) (al * bh)) (min (ah * bl) (ah * bh))
  set mx : ℤ := max (max (al * bl) (al * bh)) (max (ah * bl) (ah * bh))
  have hmn1 : (mn : ℝ) ≤ (al : ℝ) * (bl : ℝ) := by
    have : mn ≤ al * bl := le_trans (min_le_left _ _) (min_le_left _ _)
    exact_mod_cast this
  have hmn2 : (mn : ℝ) ≤ (al : ℝ) * (bh : ℝ) := by
    have : mn ≤ al * bh := le_trans (min_le_left _ _) (min_le_right _ _)
    exact_mod_cast this
  have hmn3 : (mn : ℝ) ≤ (ah : ℝ) * (bl : ℝ) := by
    have : mn ≤ ah * bl := le_trans (min_le_right _ _) (min_le_left _ _)
    exact_mod_cast this
  have hmn4 : (mn : ℝ) ≤ (ah : ℝ) * (bh : ℝ) := by
    have : mn ≤ ah * bh := le_trans (min_le_right _ _) (min_le_right _ _)
    exact_mod_cast this
  have hmx1 : (al : ℝ) * (bl : ℝ) ≤ (mx : ℝ) := by
    have : al * bl ≤ mx := le_trans (le_max_left _ _) (le_max_left _ _)
    exact_mod_cast this
  have hmx2 : (al : ℝ) * (bh : ℝ) ≤ (mx : ℝ) := by
    have : al * bh ≤ mx := le_trans (le_max_right _ _) (le_max_left _ _)
    exact_mod_cast this
  have hmx3 : (ah : ℝ) * (bl : ℝ) ≤ (mx : ℝ) := by
    have : ah * bl ≤ mx := le_trans (le_max_left _ _) (le_max_right _ _)
    exact_mod_cast this
  have hmx4 : (ah : ℝ) * (bh : ℝ) ≤ (mx : ℝ) := by
    have : ah * bh ≤ mx := le_trans (le_max_right _ _) (le_max_right _ _)
    exact_mod_cast this
  have hXY_bds : (mn : ℝ) ≤ X * Y ∧ X * Y ≤ (mx : ℝ) := by
    rcases le_total 0 X with hX | hX <;> rcases le_total 0 Y with hY | hY
    · refine ⟨?_, ?_⟩
      · rcases le_total 0 (al : ℝ) with hal | hal
        · exact hmn1.trans (by nlinarith)
        · rcases le_total 0 (bh : ℝ) with hbh | hbh
          · exact hmn2.trans (by nlinarith)
          · nlinarith
      · exact (by nlinarith : X * Y ≤ (ah : ℝ) * (bh : ℝ)).trans hmx4
    · refine ⟨?_, ?_⟩
      · exact hmn3.trans (by nlinarith)
      · rcases le_total 0 (al : ℝ) with hal | hal
        · exact (by nlinarith : X * Y ≤ (al : ℝ) * (bh : ℝ)).trans hmx2
        · exact (by nlinarith : X * Y ≤ (al : ℝ) * (bl : ℝ)).trans hmx1
    · refine ⟨?_, ?_⟩
      · exact hmn2.trans (by nlinarith)
      · rcases le_total 0 (bl : ℝ) with hbl | hbl
        · exact (by nlinarith : X * Y ≤ (ah : ℝ) * (bl : ℝ)).trans hmx3
        · exact (by nlinarith : X * Y ≤ (al : ℝ) * (bl : ℝ)).trans hmx1
    · refine ⟨?_, ?_⟩
      · rcases le_total (ah : ℝ) 0 with hah | hah
        · exact hmn4.trans (by nlinarith)
        · exact hmn3.trans (by nlinarith)
      · exact (by nlinarith : X * Y ≤ (al : ℝ) * (bl : ℝ)).trans hmx1
  have hXY_eq : X * Y / (boxScaleD : ℝ) = (boxScaleD : ℝ) * (x * y) := by
    dsimp [X, Y]; field_simp [hD_r.ne']
  dsimp [mulIvInt]
  refine ⟨?_, ?_⟩
  · calc
      ((mn / boxScaleD : ℤ) : ℝ) ≤ (mn : ℝ) / (boxScaleD : ℝ) := int_ediv_le_div mn hD
      _ ≤ X * Y / (boxScaleD : ℝ) := div_le_div_of_nonneg_right hXY_bds.1 hD_r.le
      _ = (boxScaleD : ℝ) * (x * y) := hXY_eq
  · calc
      (boxScaleD : ℝ) * (x * y) = X * Y / (boxScaleD : ℝ) := hXY_eq.symm
      _ ≤ (mx : ℝ) / (boxScaleD : ℝ) := div_le_div_of_nonneg_right hXY_bds.2 hD_r.le
      _ ≤ (((mx + boxScaleD - 1) / boxScaleD : ℤ) : ℝ) := div_le_int_ceil_ediv mx hD

/-- Coupled Cauchy–Schwarz tangent hyperplane lower bound on `H_low`:
for any `|u| ≤ 1` and `ρ ∈ ℝ`,
`u * σ + 2 * ρ * (1 - u²) * (ψ_k - h_k) - ρ² * (1 - u²) * E_low ≤ H_low`. -/
lemma coupled_cs_tangent_lower_bound {E_low H_low h_k' ψ_k' σ' u ρ : ℝ}
    (hE : 0 ≤ E_low) (hH : 0 ≤ H_low) (hσ : |σ'| ≤ H_low)
    (hcs : 2 * (h_k' - ψ_k') ^ 2 ≤ E_low * (H_low + Real.sqrt (H_low ^ 2 - σ' ^ 2)))
    (hu : |u| ≤ 1) :
    u * σ' + 2 * ρ * (1 - u ^ 2) * (ψ_k' - h_k') - ρ ^ 2 * (1 - u ^ 2) * E_low ≤ H_low := by
  have hu2 : 0 ≤ 1 - u ^ 2 := by
    have : u ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg u]
    linarith
  have hσ2 : σ' ^ 2 ≤ H_low ^ 2 := by
    rw [← sq_abs σ', ← sq_abs H_low, abs_of_nonneg hH]
    nlinarith [abs_nonneg σ']
  set s : ℝ := Real.sqrt (H_low ^ 2 - σ' ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = H_low ^ 2 - σ' ^ 2 := Real.sq_sqrt (by linarith)
  -- First show `u * σ' + (1 - u^2) * ((H_low + s) / 2) ≤ H_low`:
  have hmain_u : u * σ' + (1 - u ^ 2) * ((H_low + s) / 2) ≤ H_low := by
    rcases eq_or_lt_of_le (add_nonneg hH hs_nn) with hHs0 | hHs_pos
    · have hH0 : H_low = 0 := by linarith
      have hs0 : s = 0 := by linarith
      have hσ0 : σ' = 0 := abs_nonpos_iff.mp (by linarith [hσ])
      simp [hH0, hs0, hσ0]
    · have hid :
          (H_low + s) * (2 * H_low - 2 * u * σ' - (1 - u ^ 2) * (H_low + s)) =
            (σ' - u * (H_low + s)) ^ 2 + (H_low ^ 2 - σ' ^ 2 - s ^ 2) := by ring
      rw [hs_sq, sub_self, add_zero] at hid
      have hnn : 0 ≤ 2 * H_low - 2 * u * σ' - (1 - u ^ 2) * (H_low + s) := by
        nlinarith [sq_nonneg (σ' - u * (H_low + s))]
      linarith
  -- Now bound `2 * ρ * (ψ_k' - h_k') - ρ^2 * E_low ≤ (H_low + s) / 2`:
  rcases eq_or_lt_of_le hE with hE0 | hE_pos
  · rw [← hE0, zero_mul] at hcs
    have hdh0 : ψ_k' - h_k' = 0 := by nlinarith [sq_nonneg (h_k' - ψ_k')]
    rw [hdh0, ← hE0, mul_zero, mul_zero, add_zero, sub_zero]
    have hub : u * σ' ≤ |u| * |σ'| := le_trans (le_abs_self _) (by rw [abs_mul])
    nlinarith [abs_nonneg u, abs_nonneg σ']
  · have hquad_ρ : 2 * ρ * (ψ_k' - h_k') - ρ ^ 2 * E_low ≤ (H_low + s) / 2 := by
      have hid_ρ :
          E_low * ((H_low + s) - 2 * (2 * ρ * (ψ_k' - h_k') - ρ ^ 2 * E_low)) =
            (E_low * (H_low + s) - 2 * (h_k' - ψ_k') ^ 2) +
              2 * (E_low * ρ - (ψ_k' - h_k')) ^ 2 := by ring
      have hrhs_nn : 0 ≤ E_low * ((H_low + s) - 2 * (2 * ρ * (ψ_k' - h_k') - ρ ^ 2 * E_low)) := by
        nlinarith [sq_nonneg (E_low * ρ - (ψ_k' - h_k'))]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hquad_ρ hu2
    linarith

/-- Integer lower bound (in scale `D = 10⁶`) on the tangent hyperplane minorant of `H_low`. -/
def hTanBoxInt (b : Box5Sigma) (u_m rho_m : ℤ) : ℤ :=
  let om : ℤ := 1000000 - u_m * u_m
  let s_end : ℤ := if 0 ≤ u_m then b.s_lo else b.s_hi
  let t_sig : ℤ := (u_m * s_end) / 1000
  let dh_end : ℤ := if 0 ≤ rho_m then b.p_lo - b.h_hi else b.p_hi - b.h_lo
  let t_dh : ℤ := (2 * rho_m * om * dh_end) / 1000000000
  let t_e : ℤ := (rho_m * rho_m * om * b.e_hi + 1000000000000 - 1) / 1000000000000
  t_sig + t_dh - t_e

private lemma hTanBoxInt_le_H_low {a_i b_i : ℤ} {b : Box5Sigma}
    {M E_low E_tail H_low W_low h_k' ψ_k' σ' : ℝ}
    (hbox : InBox5Sigma b M E_low h_k' ψ_k' σ')
    (hfeas : StateFeasibleSigma a_i b_i M E_low E_tail H_low W_low h_k' ψ_k' σ')
    {u_m : ℤ} (hum : u_m.natAbs ≤ 1000) (rho_m : ℤ) :
    ((hTanBoxInt b u_m rho_m : ℤ) : ℝ) ≤ (boxScaleD : ℝ) * H_low := by
  rcases hbox with ⟨_, _, _, _, _, he_hi, hh_lo, hh_hi, hp_lo, hp_hi, hs_lo, hs_hi⟩
  have hum_abs : |u_m| ≤ 1000 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast hum
  have hum_r : |(u_m : ℝ) / 1000| ≤ 1 := by
    have : |(u_m : ℝ)| ≤ 1000 := by exact_mod_cast hum_abs
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
    linarith
  set u : ℝ := (u_m : ℝ) / 1000
  set ρ : ℝ := (rho_m : ℝ) / 1000
  have htan := coupled_cs_tangent_lower_bound hfeas.hE_low_nn hfeas.hH_low_nn
    hfeas.hσ_abs hfeas.hcs_coupled hum_r (ρ := ρ)
  set om : ℤ := 1000000 - u_m * u_m
  have hom_nn : (0 : ℝ) ≤ (om : ℝ) := by
    have : 0 ≤ om := by
      have h1 := abs_le.mp hum_abs
      dsimp [om]; nlinarith
    exact_mod_cast this
  have hom_eq : (om : ℝ) / 1000000 = 1 - u ^ 2 := by
    dsimp [om, u]; push_cast; ring
  -- 1. `t_sig ≤ D * (u * σ')`
  have h1 : ((((u_m * (if 0 ≤ u_m then b.s_lo else b.s_hi)) / 1000 : ℤ)) : ℝ) ≤
      (boxScaleD : ℝ) * (u * σ') := by
    have hdiv := int_ediv_le_div (u_m * (if 0 ≤ u_m then b.s_lo else b.s_hi)) (by decide : (0 : ℤ) < 1000)
    refine hdiv.trans ?_
    have hD_eq : (boxScaleD : ℝ) = 1000000 := by norm_num [boxScaleD]
    by_cases hu0 : 0 ≤ u_m
    · simp only [hu0, ↓reduceIte]
      have hu0_r : (0 : ℝ) ≤ (u_m : ℝ) := by exact_mod_cast hu0
      have hmul : (u_m : ℝ) * (b.s_lo : ℝ) ≤ (u_m : ℝ) * ((boxScaleD : ℝ) * σ') :=
        mul_le_mul_of_nonneg_left hs_lo hu0_r
      dsimp [u]; push_cast; linarith
    · simp only [hu0, ↓reduceIte]
      have hu0_r : (u_m : ℝ) ≤ 0 := by
        have : u_m < 0 := by omega
        exact_mod_cast this.le
      have hmul : (u_m : ℝ) * (b.s_hi : ℝ) ≤ (u_m : ℝ) * ((boxScaleD : ℝ) * σ') :=
        mul_le_mul_of_nonpos_left hs_hi hu0_r
      dsimp [u]; push_cast; linarith
  -- 2. `t_dh ≤ D * (2 * ρ * (1 - u^2) * (ψ_k' - h_k'))`
  have h2 : ((((2 * rho_m * om * (if 0 ≤ rho_m then b.p_lo - b.h_hi else b.p_hi - b.h_lo)) /
      1000000000 : ℤ)) : ℝ) ≤ (boxScaleD : ℝ) * (2 * ρ * (1 - u ^ 2) * (ψ_k' - h_k')) := by
    have hdiv := int_ediv_le_div
      (2 * rho_m * om * (if 0 ≤ rho_m then b.p_lo - b.h_hi else b.p_hi - b.h_lo))
      (by decide : (0 : ℤ) < 1000000000)
    refine hdiv.trans ?_
    have hrew : (boxScaleD : ℝ) * (2 * ρ * (1 - u ^ 2) * (ψ_k' - h_k')) =
        (2 * (rho_m : ℝ) * (om : ℝ) * ((boxScaleD : ℝ) * (ψ_k' - h_k'))) / 1000000000 := by
      rw [← hom_eq]; dsimp [ρ, boxScaleD]; ring
    rw [hrew]
    by_cases hr0 : 0 ≤ rho_m
    · simp only [hr0, ↓reduceIte]
      have hr0_r : (0 : ℝ) ≤ 2 * (rho_m : ℝ) * (om : ℝ) := by
        have : (0 : ℝ) ≤ (rho_m : ℝ) := by exact_mod_cast hr0
        positivity
      have hdh_le : ((b.p_lo - b.h_hi : ℤ) : ℝ) ≤ (boxScaleD : ℝ) * (ψ_k' - h_k') := by
        push_cast; linarith
      have hmul := mul_le_mul_of_nonneg_left hdh_le hr0_r
      push_cast at hmul ⊢; linarith
    · simp only [hr0, ↓reduceIte]
      have hr0_r : 2 * (rho_m : ℝ) * (om : ℝ) ≤ 0 := by
        have : (rho_m : ℝ) ≤ 0 := by
          have : rho_m < 0 := by omega
          exact_mod_cast this.le
        nlinarith only [this, hom_nn]
      have hdh_ge : (boxScaleD : ℝ) * (ψ_k' - h_k') ≤ ((b.p_hi - b.h_lo : ℤ) : ℝ) := by
        push_cast; linarith
      have hmul := mul_le_mul_of_nonpos_left hdh_ge hr0_r
      push_cast at hmul ⊢; linarith
  -- 3. `D * (ρ^2 * (1 - u^2) * E_low) ≤ t_e`
  have h3 : (boxScaleD : ℝ) * (ρ ^ 2 * (1 - u ^ 2) * E_low) ≤
      ((((rho_m * rho_m * om * b.e_hi + 1000000000000 - 1) / 1000000000000 : ℤ)) : ℝ) := by
    have hceil := div_le_int_ceil_ediv (rho_m * rho_m * om * b.e_hi)
      (by decide : (0 : ℤ) < 1000000000000)
    refine le_trans ?_ hceil
    have hrew : (boxScaleD : ℝ) * (ρ ^ 2 * (1 - u ^ 2) * E_low) =
        ((rho_m : ℝ) * (rho_m : ℝ) * (om : ℝ) * ((boxScaleD : ℝ) * E_low)) / 1000000000000 := by
      rw [← hom_eq]; dsimp [ρ, boxScaleD]; ring
    rw [hrew]
    have hfac_nn : (0 : ℝ) ≤ (rho_m : ℝ) * (rho_m : ℝ) * (om : ℝ) :=
      mul_nonneg (mul_self_nonneg _) hom_nn
    have hmul := mul_le_mul_of_nonneg_left he_hi hfac_nn
    push_cast; linarith
  have hD_nn : (0 : ℝ) ≤ (boxScaleD : ℝ) := by norm_num [boxScaleD]
  have htan_D := mul_le_mul_of_nonneg_left htan hD_nn
  change (((((u_m * (if 0 ≤ u_m then b.s_lo else b.s_hi)) / 1000 : ℤ) +
    ((2 * rho_m * om * (if 0 ≤ rho_m then b.p_lo - b.h_hi else b.p_hi - b.h_lo)) /
      1000000000 : ℤ) -
    ((rho_m * rho_m * om * b.e_hi + 1000000000000 - 1) / 1000000000000 : ℤ) : ℤ)) : ℝ) ≤
    (boxScaleD : ℝ) * H_low
  push_cast
  linarith only [h1, h2, h3, htan_D]
structure BoxAuxSigma where
  e_bud_hi : ℤ
  m2_lo : ℤ
  m2_hi : ℤ
  H_max : ℤ
  W_max : ℤ

def boxAuxSigma (b : Box5Sigma) (a_i b_i : ℤ) : Sum Nat BoxAuxSigma :=
  let D := boxScaleD
  let D2 := boxScaleD2
  let num := 5 * (b.m_lo * b.m_lo - D2) * (5 * b.m_lo * b.m_lo + 32 * D * b.m_lo + 5 * D2)
  let den := 6 * (b.m_lo ^ 4 + 16 * D * b.m_lo ^ 3 + 36 * D2 * b.m_lo ^ 2 + 16 * D ^ 3 * b.m_lo + D ^ 4)
  let pade_sq_lo := (D * num * num) / (den * den)
  let e_bud_hi := 2 * (307370 - pade_sq_lo)
  if decide (b.e_lo + sqMinInt b.p_lo b.p_hi > e_bud_hi) then
    Sum.inl 0
  else
    let m2_lo := (b.m_lo * b.m_lo) / D
    let m2_hi := (b.m_hi * b.m_hi + D - 1) / D
    let denom1 := m2_hi - D
    if decide (denom1 ≤ 0) then
      Sum.inl 1
    else
      let H_max_a := denom1 - (m2_lo * sqMinInt (b.h_lo + a_i * D) (b.h_hi + a_i * D)) / denom1
      let H_max_b := denom1 - (m2_lo * sqMinInt (b.h_lo + b_i * D) (b.h_hi + b_i * D)) / denom1
      let H_max := min H_max_a H_max_b
      if decide (H_max < 0) then
        Sum.inl 1
      else
        let m4_lo := (m2_lo * m2_lo) / D
        let m4_hi := (m2_hi * m2_hi + D - 1) / D
        let denom2 := m4_hi - D
        if decide (denom2 ≤ 0) then
          Sum.inl 2
        else
          let ab_s := (a_i + b_i) * D
          let ab_d := (a_i - b_i) * D
          let u_lo := 2 * b.h_lo + ab_s + b.s_lo
          let u_hi := 2 * b.h_hi + ab_s + b.s_hi
          let W_max_p := denom2 - (m4_lo * sqMinInt (u_lo + ab_d) (u_hi + ab_d)) / denom2
          let W_max_m := denom2 - (m4_lo * sqMinInt (u_lo - ab_d) (u_hi - ab_d)) / denom2
          let W_max := min W_max_p W_max_m
          if decide (W_max < 0) then
            Sum.inl 2
          else
            let wk_lo := 2 * (b.h_lo - b.p_hi) + b.s_lo
            let wk_hi := 2 * (b.h_hi - b.p_lo) + b.s_hi
            if decide (sqMinInt wk_lo wk_hi * D > 4 * b.e_hi * W_max) then
              Sum.inl 3
            else
              Sum.inr ⟨e_bud_hi, m2_lo, m2_hi, H_max, W_max⟩

private lemma boxAuxSigma_sound {a_i b_i : ℤ} {b : Box5Sigma}
    {M E_low E_tail H_low W_low h_k' ψ_k' σ' : ℝ}
    (hbox : InBox5Sigma b M E_low h_k' ψ_k' σ')
    (hfeas : StateFeasibleSigma a_i b_i M E_low E_tail H_low W_low h_k' ψ_k' σ') :
    ∃ aux : BoxAuxSigma,
      boxAuxSigma b a_i b_i = Sum.inr aux ∧
      (boxScaleD : ℝ) * (E_low + ψ_k' ^ 2 + E_tail) ≤ (aux.e_bud_hi : ℝ) ∧
      0 < aux.m2_lo ∧
      (aux.m2_lo : ℝ) ≤ (boxScaleD : ℝ) * M ^ 2 ∧
      (boxScaleD : ℝ) * M ^ 2 ≤ (aux.m2_hi : ℝ) ∧
      (boxScaleD : ℝ) * H_low ≤ (aux.H_max : ℝ) ∧
      (boxScaleD : ℝ) * W_low ≤ (aux.W_max : ℝ) := by
  rcases hbox with ⟨hm_gtD, he_nn, hm_lo, hm_hi, he_lo, he_hi, hh_lo, hh_hi, hp_lo, hp_hi, hs_lo, hs_hi⟩
  have hD : (0 : ℤ) < boxScaleD := by decide
  have hD_r : (0 : ℝ) < (boxScaleD : ℝ) := by norm_num [boxScaleD]
  set D := boxScaleD
  set D2 := boxScaleD2
  set num : ℤ := 5 * (b.m_lo * b.m_lo - D2) * (5 * b.m_lo * b.m_lo + 32 * D * b.m_lo + 5 * D2)
  set den : ℤ := 6 * (b.m_lo ^ 4 + 16 * D * b.m_lo ^ 3 + 36 * D2 * b.m_lo ^ 2 + 16 * D ^ 3 * b.m_lo + D ^ 4)
  have hden_pos : 0 < den := by
    have : (1000000 : ℤ) < b.m_lo := hm_gtD
    dsimp [den, D, D2, boxScaleD, boxScaleD2]
    nlinarith [sq_nonneg b.m_lo, sq_nonneg (b.m_lo ^ 2)]
  set pade_sq_lo : ℤ := (D * num * num) / (den * den)
  set e_bud_hi : ℤ := 2 * (307370 - pade_sq_lo)
  -- Show `(pade_sq_lo : ℝ) ≤ D * (Real.log M)^2`
  have hpade_le : (pade_sq_lo : ℝ) ≤ (D : ℝ) * (Real.log M) ^ 2 := by
    set x₀ : ℝ := (b.m_lo : ℝ) / (D : ℝ)
    have hx₀_ge1 : 1 ≤ x₀ := by
      dsimp [x₀]; rw [ one_le_div hD_r ]
      have : (D : ℝ) < (b.m_lo : ℝ) := by exact_mod_cast hm_gtD
      linarith
    have hx₀_leM : x₀ ≤ M := by
      dsimp [x₀]; rw [div_le_iff₀ hD_r]; linarith
    have hp0 := padeLog4_le_log_of_one_le hx₀_ge1
    have hlog_mono : Real.log x₀ ≤ Real.log M := Real.log_le_log (by linarith) hx₀_leM
    have hp_le_log : padeLog4 x₀ ≤ Real.log M := hp0.2.trans hlog_mono
    have hp_sq : (padeLog4 x₀) ^ 2 ≤ (Real.log M) ^ 2 := by nlinarith [hp0.1]
    have hnum_eq : (num : ℝ) = (D : ℝ) ^ 4 * padeLog4Num x₀ := by
      dsimp [num, padeLog4Num, x₀, D, D2, boxScaleD, boxScaleD2]; push_cast; ring
    have hden_eq : (den : ℝ) = (D : ℝ) ^ 4 * padeLog4Den x₀ := by
      dsimp [den, padeLog4Den, padeLog4Quartic, x₀, D, D2, boxScaleD, boxScaleD2]; push_cast; ring
    have hden_r_ne : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
    have hD4_ne : ((D : ℝ) ^ 4) ≠ 0 := pow_ne_zero 4 hD_r.ne'
    have hrat_eq : (num : ℝ) / (den : ℝ) = padeLog4 x₀ := by
      dsimp [padeLog4]
      rw [hnum_eq, hden_eq, mul_div_mul_left _ _ hD4_ne]
    have h1 := int_ediv_le_div (D * num * num) (mul_pos hden_pos hden_pos)
    have h2 : ((D * num * num : ℤ) : ℝ) / ((den * den : ℤ) : ℝ) =
        (D : ℝ) * ((num : ℝ) / (den : ℝ)) ^ 2 := by
      push_cast; field_simp [hden_r_ne]
    rw [h2, hrat_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hp_sq hD_r.le)
  have hebud_ge : (D : ℝ) * (E_low + ψ_k' ^ 2 + E_tail) ≤ (e_bud_hi : ℝ) := by
    have h1 : E_low + ψ_k' ^ 2 + E_tail ≤ 2 * ((30737 : ℝ) / 100000 - (Real.log M) ^ 2) := by
      linarith [hfeas.hbud]
    have h2 := mul_le_mul_of_nonneg_left h1 hD_r.le
    have hD_val : (D : ℝ) * ((30737 : ℝ) / 100000) = 307370 := by norm_num [D, boxScaleD]
    dsimp [e_bud_hi]; push_cast; linarith
  have hnot0 : ¬ (b.e_lo + sqMinInt b.p_lo b.p_hi > e_bud_hi) := by
    intro hgt
    have hp_sq := (sqMinInt_nonneg_and_le hp_lo hp_hi).2
    have hgt_r : (e_bud_hi : ℝ) < (b.e_lo : ℝ) + ((sqMinInt b.p_lo b.p_hi : ℤ) : ℝ) := by
      exact_mod_cast hgt
    have hEt_nn : 0 ≤ (D : ℝ) * E_tail := mul_nonneg hD_r.le hfeas.hE_tail_nn
    linarith
  set m2_lo : ℤ := (b.m_lo * b.m_lo) / D
  set m2_hi : ℤ := (b.m_hi * b.m_hi + D - 1) / D
  have hm2_lo_pos : 0 < m2_lo := by
    have : D * D < b.m_lo * b.m_lo := by nlinarith
    have hdiv := Int.mul_ediv_add_emod (b.m_lo * b.m_lo) D
    have hmod := Int.emod_lt_of_pos (b.m_lo * b.m_lo) hD
    dsimp [m2_lo]; nlinarith
  have hm2_lo_le : (m2_lo : ℝ) ≤ (D : ℝ) * M ^ 2 := by
    have h1 := int_ediv_le_div (b.m_lo * b.m_lo) hD
    have hmlo_nn : (0 : ℝ) < (b.m_lo : ℝ) := by
      have : (0 : ℤ) < b.m_lo := lt_trans hD hm_gtD
      exact_mod_cast this
    have h2 : ((b.m_lo * b.m_lo : ℤ) : ℝ) ≤ ((D : ℝ) * M) ^ 2 := by push_cast; nlinarith
    have h3 : ((b.m_lo * b.m_lo : ℤ) : ℝ) / (D : ℝ) ≤ (D : ℝ) * M ^ 2 := by
      rw [div_le_iff₀ hD_r]; nlinarith
    exact h1.trans h3
  have hm2_hi_ge : (D : ℝ) * M ^ 2 ≤ (m2_hi : ℝ) := by
    have h1 := div_le_int_ceil_ediv (b.m_hi * b.m_hi) hD
    have hDM_pos : 0 < (D : ℝ) * M := mul_pos hD_r (zero_lt_one.trans hfeas.hM1)
    have h2 : ((D : ℝ) * M) ^ 2 ≤ ((b.m_hi * b.m_hi : ℤ) : ℝ) := by push_cast; nlinarith
    have h3 : (D : ℝ) * M ^ 2 ≤ ((b.m_hi * b.m_hi : ℤ) : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD_r]; nlinarith
    exact h3.trans h1
  set denom1 : ℤ := m2_hi - D
  have hM2m1_pos : 0 < M ^ 2 - 1 := by nlinarith [hfeas.hM1]
  have hdenom1_ge : (D : ℝ) * (M ^ 2 - 1) ≤ (denom1 : ℝ) := by
    dsimp [denom1]; push_cast; linarith
  have hdenom1_pos : 0 < denom1 := by
    have : (0 : ℝ) < (denom1 : ℝ) := lt_of_lt_of_le (mul_pos hD_r hM2m1_pos) hdenom1_ge
    exact_mod_cast this
  have hH_bound : ∀ c_i : ℤ,
      H_low + (M ^ 2 / (M ^ 2 - 1)) * (h_k' + (c_i : ℝ)) ^ 2 ≤ M ^ 2 - 1 →
      (D : ℝ) * H_low ≤
        ((denom1 - (m2_lo * sqMinInt (b.h_lo + c_i * D) (b.h_hi + c_i * D)) / denom1 : ℤ) : ℝ) := by
    intro c_i hHc
    have hsq := sqMinInt_nonneg_and_le
      (x := h_k' + (c_i : ℝ))
      (l := b.h_lo + c_i * D) (u := b.h_hi + c_i * D)
      (by push_cast; linarith) (by push_cast; linarith)
    set q_int : ℤ := (m2_lo * sqMinInt (b.h_lo + c_i * D) (b.h_hi + c_i * D)) / denom1
    have hq1 := int_ediv_le_div (m2_lo * sqMinInt (b.h_lo + c_i * D) (b.h_hi + c_i * D)) hdenom1_pos
    have hnum_le :
        ((m2_lo * sqMinInt (b.h_lo + c_i * D) (b.h_hi + c_i * D) : ℤ) : ℝ) ≤
          ((D : ℝ) * M ^ 2) * ((D : ℝ) * (h_k' + (c_i : ℝ)) ^ 2) := by
      rw [Int.cast_mul]
      exact mul_le_mul hm2_lo_le hsq.2 (by exact_mod_cast hsq.1) (mul_nonneg hD_r.le (sq_nonneg M))
    have hden_r_pos : (0 : ℝ) < (denom1 : ℝ) := by exact_mod_cast hdenom1_pos
    have hq2 : (q_int : ℝ) ≤ (D : ℝ) * ((M ^ 2 / (M ^ 2 - 1)) * (h_k' + (c_i : ℝ)) ^ 2) := by
      refine hq1.trans ?_
      rw [div_le_iff₀ hden_r_pos]
      have hterm_nn : 0 ≤ (D : ℝ) * ((M ^ 2 / (M ^ 2 - 1)) * (h_k' + (c_i : ℝ)) ^ 2) :=
        mul_nonneg hD_r.le (mul_nonneg (div_nonneg (sq_nonneg M) hM2m1_pos.le)
          (sq_nonneg (h_k' + (c_i : ℝ))))
      have h3 := mul_le_mul_of_nonneg_left hdenom1_ge hterm_nn
      have hsimp :
          (D : ℝ) * ((M ^ 2 / (M ^ 2 - 1)) * (h_k' + (c_i : ℝ)) ^ 2) * ((D : ℝ) * (M ^ 2 - 1)) =
            ((D : ℝ) * M ^ 2) * ((D : ℝ) * (h_k' + (c_i : ℝ)) ^ 2) := by
        field_simp [hM2m1_pos.ne']
      linarith only [hnum_le, h3, hsimp]
    -- Also note `M^2 - 1 - H_low` vs `denom1`: wait! `D * (M^2 - 1) ≤ denom1`!
    push_cast
    have hDM : (D : ℝ) * H_low + (D : ℝ) * ((M ^ 2 / (M ^ 2 - 1)) * (h_k' + (c_i : ℝ)) ^ 2) ≤
        (D : ℝ) * (M ^ 2 - 1) := by
      have := mul_le_mul_of_nonneg_left hHc hD_r.le
      linarith only [this]
    linarith only [hq2, hDM, hdenom1_ge]
  set H_max_a : ℤ := denom1 - (m2_lo * sqMinInt (b.h_lo + a_i * D) (b.h_hi + a_i * D)) / denom1
  set H_max_b : ℤ := denom1 - (m2_lo * sqMinInt (b.h_lo + b_i * D) (b.h_hi + b_i * D)) / denom1
  set H_max : ℤ := min H_max_a H_max_b
  have hH_max_ge : (D : ℝ) * H_low ≤ (H_max : ℝ) := by
    dsimp [H_max]; rw [Int.cast_min]
    exact le_min (hH_bound a_i hfeas.hH_a) (hH_bound b_i hfeas.hH_b)
  have hH_max_nn : 0 ≤ H_max := by
    have : (0 : ℝ) ≤ (H_max : ℝ) := le_trans (mul_nonneg hD_r.le hfeas.hH_low_nn) hH_max_ge
    exact_mod_cast this
  set m4_lo : ℤ := (m2_lo * m2_lo) / D
  set m4_hi : ℤ := (m2_hi * m2_hi + D - 1) / D
  have hm4_lo_nn : 0 ≤ m4_lo := Int.ediv_nonneg (mul_self_nonneg _) hD.le
  have hm4_lo_le : (m4_lo : ℝ) ≤ (D : ℝ) * M ^ 4 := by
    have h1 := int_ediv_le_div (m2_lo * m2_lo) hD
    have hm2_nn : (0 : ℝ) ≤ (m2_lo : ℝ) := by exact_mod_cast hm2_lo_pos.le
    have h2 : ((m2_lo * m2_lo : ℤ) : ℝ) ≤ ((D : ℝ) * M ^ 2) ^ 2 := by
      push_cast; nlinarith only [hm2_nn, hm2_lo_le]
    have h3 : ((m2_lo * m2_lo : ℤ) : ℝ) / (D : ℝ) ≤ (D : ℝ) * M ^ 4 := by
      rw [div_le_iff₀ hD_r]; nlinarith only [h2]
    exact h1.trans h3
  have hm4_hi_ge : (D : ℝ) * M ^ 4 ≤ (m4_hi : ℝ) := by
    have h1 := div_le_int_ceil_ediv (m2_hi * m2_hi) hD
    have hDM2_pos : 0 < (D : ℝ) * M ^ 2 :=
      mul_pos hD_r (sq_pos_of_pos (zero_lt_one.trans hfeas.hM1))
    have h2 : ((D : ℝ) * M ^ 2) ^ 2 ≤ ((m2_hi * m2_hi : ℤ) : ℝ) := by
      push_cast; nlinarith only [hDM2_pos, hm2_hi_ge]
    have h3 : (D : ℝ) * M ^ 4 ≤ ((m2_hi * m2_hi : ℤ) : ℝ) / (D : ℝ) := by
      rw [le_div_iff₀ hD_r]; nlinarith only [h2]
    exact h3.trans h1
  set denom2 : ℤ := m4_hi - D
  have hM4m1_pos : 0 < M ^ 4 - 1 := by
    have hM2_gt1 : 1 < M ^ 2 := by nlinarith only [hfeas.hM1]
    nlinarith only [hM2_gt1]
  have hdenom2_ge : (D : ℝ) * (M ^ 4 - 1) ≤ (denom2 : ℝ) := by
    dsimp [denom2]; push_cast; linarith only [hm4_hi_ge]
  have hdenom2_pos : 0 < denom2 := by
    have : (0 : ℝ) < (denom2 : ℝ) := lt_of_lt_of_le (mul_pos hD_r hM4m1_pos) hdenom2_ge
    exact_mod_cast this
  set ab_s : ℤ := (a_i + b_i) * D
  set ab_d : ℤ := (a_i - b_i) * D
  set u_lo : ℤ := 2 * b.h_lo + ab_s + b.s_lo
  set u_hi : ℤ := 2 * b.h_hi + ab_s + b.s_hi
  have hW_bound : ∀ sgn : ℤ, (sgn = 1 ∨ sgn = -1) →
      W_low + (M ^ 4 / (M ^ 4 - 1)) *
        (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + (sgn : ℝ) * ((a_i - b_i : ℤ) : ℝ)) ^ 2 ≤ M ^ 4 - 1 →
      (D : ℝ) * W_low ≤
        ((denom2 - (m4_lo * sqMinInt (u_lo + sgn * ab_d) (u_hi + sgn * ab_d)) / denom2 : ℤ) : ℝ) := by
    intro sgn _ hWs
    have hsq := sqMinInt_nonneg_and_le
      (x := 2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + (sgn : ℝ) * ((a_i - b_i : ℤ) : ℝ))
      (l := u_lo + sgn * ab_d) (u := u_hi + sgn * ab_d)
      (by dsimp [u_lo, ab_s, ab_d]; push_cast; linarith only [hh_lo, hs_lo])
      (by dsimp [u_hi, ab_s, ab_d]; push_cast; linarith only [hh_hi, hs_hi])
    set q_int : ℤ := (m4_lo * sqMinInt (u_lo + sgn * ab_d) (u_hi + sgn * ab_d)) / denom2
    have hq1 := int_ediv_le_div (m4_lo * sqMinInt (u_lo + sgn * ab_d) (u_hi + sgn * ab_d)) hdenom2_pos
    have hnum_le :
        ((m4_lo * sqMinInt (u_lo + sgn * ab_d) (u_hi + sgn * ab_d) : ℤ) : ℝ) ≤
          ((D : ℝ) * M ^ 4) *
            ((D : ℝ) * (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + (sgn : ℝ) * ((a_i - b_i : ℤ) : ℝ)) ^ 2) := by
      rw [Int.cast_mul]
      have hM4_nn : 0 ≤ M ^ 4 := pow_nonneg (zero_le_one.trans hfeas.hM1.le) 4
      exact mul_le_mul hm4_lo_le hsq.2 (by exact_mod_cast hsq.1) (mul_nonneg hD_r.le hM4_nn)
    have hden_r_pos : (0 : ℝ) < (denom2 : ℝ) := by exact_mod_cast hdenom2_pos
    have hq2 : (q_int : ℝ) ≤
        (D : ℝ) * ((M ^ 4 / (M ^ 4 - 1)) *
          (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + (sgn : ℝ) * ((a_i - b_i : ℤ) : ℝ)) ^ 2) := by
      refine hq1.trans ?_
      rw [div_le_iff₀ hden_r_pos]
      have hM4_nn : 0 ≤ M ^ 4 := pow_nonneg (zero_le_one.trans hfeas.hM1.le) 4
      have hterm_nn :
          0 ≤ (D : ℝ) * ((M ^ 4 / (M ^ 4 - 1)) *
            (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + (sgn : ℝ) * ((a_i - b_i : ℤ) : ℝ)) ^ 2) :=
        mul_nonneg hD_r.le (mul_nonneg (div_nonneg hM4_nn hM4m1_pos.le)
          (sq_nonneg (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + (sgn : ℝ) * ((a_i - b_i : ℤ) : ℝ))))
      have h3 := mul_le_mul_of_nonneg_left hdenom2_ge hterm_nn
      have hsimp :
          (D : ℝ) * ((M ^ 4 / (M ^ 4 - 1)) *
            (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + (sgn : ℝ) * ((a_i - b_i : ℤ) : ℝ)) ^ 2) *
            ((D : ℝ) * (M ^ 4 - 1)) =
          ((D : ℝ) * M ^ 4) *
            ((D : ℝ) * (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + (sgn : ℝ) * ((a_i - b_i : ℤ) : ℝ)) ^ 2) := by
        field_simp [hM4m1_pos.ne']
      linarith only [hnum_le, h3, hsimp]
    push_cast
    have hDM :
        (D : ℝ) * W_low + (D : ℝ) * ((M ^ 4 / (M ^ 4 - 1)) *
          (2 * h_k' + ((a_i + b_i : ℤ) : ℝ) + σ' + (sgn : ℝ) * ((a_i - b_i : ℤ) : ℝ)) ^ 2) ≤
        (D : ℝ) * (M ^ 4 - 1) := by
      have := mul_le_mul_of_nonneg_left hWs hD_r.le
      linarith only [this]
    linarith only [hq2, hDM, hdenom2_ge]
  set W_max_p : ℤ := denom2 - (m4_lo * sqMinInt (u_lo + ab_d) (u_hi + ab_d)) / denom2
  set W_max_m : ℤ := denom2 - (m4_lo * sqMinInt (u_lo - ab_d) (u_hi - ab_d)) / denom2
  set W_max : ℤ := min W_max_p W_max_m
  have hW_max_ge : (D : ℝ) * W_low ≤ (W_max : ℝ) := by
    dsimp [W_max]; rw [Int.cast_min]
    have hp := hW_bound 1 (Or.inl rfl) (by simpa using hfeas.hW_plus)
    have hm := hW_bound (-1) (Or.inr rfl) (by
      convert hfeas.hW_minus using 3; ring)
    refine le_min ?_ ?_
    · simpa [W_max_p] using hp
    · have hu_lo_m : u_lo + (-1) * ab_d = u_lo - ab_d := by omega
      have hu_hi_m : u_hi + (-1) * ab_d = u_hi - ab_d := by omega
      rw [hu_lo_m, hu_hi_m] at hm
      exact hm
  have hW_max_nn : 0 ≤ W_max := by
    have : (0 : ℝ) ≤ (W_max : ℝ) := le_trans (mul_nonneg hD_r.le hfeas.hW_low_nn) hW_max_ge
    exact_mod_cast this
  set wk_lo : ℤ := 2 * (b.h_lo - b.p_hi) + b.s_lo
  set wk_hi : ℤ := 2 * (b.h_hi - b.p_lo) + b.s_hi
  have hnot3 : ¬ (sqMinInt wk_lo wk_hi * D > 4 * b.e_hi * W_max) := by
    intro hgt
    have hsq := sqMinInt_nonneg_and_le
      (x := 2 * (h_k' - ψ_k') + σ') (l := wk_lo) (u := wk_hi)
      (by dsimp [wk_lo]; push_cast; linarith only [hh_lo, hp_hi, hs_lo])
      (by dsimp [wk_hi]; push_cast; linarith only [hh_hi, hp_lo, hs_hi])
    have h1 : ((sqMinInt wk_lo wk_hi * D : ℤ) : ℝ) ≤
        ((D : ℝ) ^ 2) * (2 * (h_k' - ψ_k') + σ') ^ 2 := by
      rw [Int.cast_mul]
      have hmul := mul_le_mul_of_nonneg_right hsq.2 hD_r.le
      have hrw : (D : ℝ) * (2 * (h_k' - ψ_k') + σ') ^ 2 * (D : ℝ) =
          ((D : ℝ) ^ 2) * (2 * (h_k' - ψ_k') + σ') ^ 2 := by ring
      linarith only [hmul, hrw]
    have h2 : ((D : ℝ) ^ 2) * (2 * (h_k' - ψ_k') + σ') ^ 2 ≤
        4 * ((D : ℝ) * E_low) * ((D : ℝ) * W_low) := by
      have hmul := mul_le_mul_of_nonneg_left hfeas.hcs_wk (sq_nonneg (D : ℝ))
      have hrw : (D : ℝ) ^ 2 * (4 * E_low * W_low) =
          4 * ((D : ℝ) * E_low) * ((D : ℝ) * W_low) := by ring
      linarith only [hmul, hrw]
    have h3 : 4 * ((D : ℝ) * E_low) * ((D : ℝ) * W_low) ≤ ((4 * b.e_hi * W_max : ℤ) : ℝ) := by
      push_cast
      have hmul : ((D : ℝ) * E_low) * ((D : ℝ) * W_low) ≤ (b.e_hi : ℝ) * (W_max : ℝ) :=
        mul_le_mul he_hi hW_max_ge (mul_nonneg hD_r.le hfeas.hW_low_nn)
          (le_trans (mul_nonneg hD_r.le hfeas.hE_low_nn) he_hi)
      linarith only [hmul]
    have hgt_r : ((4 * b.e_hi * W_max : ℤ) : ℝ) < ((sqMinInt wk_lo wk_hi * D : ℤ) : ℝ) := by
      exact_mod_cast hgt
    linarith only [h1, h2, h3, hgt_r]
  have hd1_false : decide (denom1 ≤ 0) = false := decide_eq_false (by omega)
  have hH_false : decide (H_max < 0) = false := decide_eq_false (by omega)
  have hd2_false : decide (denom2 ≤ 0) = false := decide_eq_false (by omega)
  have hW_false : decide (W_max < 0) = false := decide_eq_false (by omega)
  have h0_false : decide (b.e_lo + sqMinInt b.p_lo b.p_hi > e_bud_hi) = false :=
    decide_eq_false hnot0
  have h3_false : decide (sqMinInt wk_lo wk_hi * D > 4 * b.e_hi * W_max) = false :=
    decide_eq_false hnot3
  refine ⟨⟨e_bud_hi, m2_lo, m2_hi, H_max, W_max⟩, ?_, hebud_ge, hm2_lo_pos,
    hm2_lo_le, hm2_hi_ge, hH_max_ge, hW_max_ge⟩
  dsimp only [boxAuxSigma]
  change (if decide (b.e_lo + sqMinInt b.p_lo b.p_hi > e_bud_hi) then Sum.inl 0 else _) = _
  rw [h0_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  change (if decide (denom1 ≤ 0) then Sum.inl 1 else _) = _
  rw [hd1_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  change (if decide (H_max < 0) then Sum.inl 1 else _) = _
  rw [hH_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  change (if decide (denom2 ≤ 0) then Sum.inl 2 else _) = _
  rw [hd2_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  change (if decide (W_max < 0) then Sum.inl 2 else _) = _
  rw [hW_false]; simp only [Bool.false_eq_true, ↓reduceIte]
  change (if decide (sqMinInt wk_lo wk_hi * D > 4 * b.e_hi * W_max) then Sum.inl 3 else _) = _
  rw [h3_false]; rfl
def checkGroupedCertMeta (gc : GroupedCertSigma) (a_i b_i : ℤ) : Bool :=
  gc.a_i == a_i && gc.b_i == b_i &&
  decide (0 ≤ gc.c_sch_lb) && decide (0 ≤ gc.c_sch_ub) &&
  decide (gc.c_sch_lb + gc.c_sch_ub ≤ gc.c_sch_rad_tot) &&
  decide (0 ≤ gc.c_sch_shift_tot) &&
  decide (0 ≤ gc.C2_u) && decide (0 ≤ gc.lam_u)

def evalCertSigmaMarginCoreD2 (gc : GroupedCertSigma) (rhs_base : ℤ) (b : Box5Sigma)
    (aux : BoxAuxSigma) (hLb tc ts : ℤ) : ℤ :=
  let D := boxScaleD
  let D2 := boxScaleD2
  let a_u := gc.a_i * D
  let b_u := gc.b_i * D
  let c_diff := gc.c_sch_lb - gc.c_sch_ub
  let c1_h := gc.c_hka + gc.c_hkb
  let n1_const := gc.c_invM1 * D + a_u * gc.c_hka + b_u * gc.c_hkb
  let n1_h_lo := n1_const + c1_h * (if decide (0 ≤ c1_h) then b.h_lo else b.h_hi)
  let al_p := b.h_lo + a_u + gc.ca0_u
  let ah_p := b.h_hi + a_u + gc.ca0_u
  let bl_p := b.h_lo + b_u + gc.cb0_u
  let bh_p := b.h_hi + b_u + gc.cb0_u
  let one_p_ca2_hi := D + (gc.ca0_u * gc.ca0_u + D - 1) / D
  let one_p_cb2_hi := D + (gc.cb0_u * gc.cb0_u + D - 1) / D
  let d1_sq_hi := max 0 ((one_p_ca2_hi * aux.m2_hi + D - 1) / D - D - hLb - sqMinInt al_p ah_p)
  let d2_sq_hi := max 0 ((one_p_cb2_hi * aux.m2_hi + D - 1) / D - D - hLb - sqMinInt bl_p bh_p)
  let err_cross_num_hi := ((tc * d1_sq_hi + 999) / 1000 + (1000 * d2_sq_hi + tc - 1) / tc + 1) / 2
  let err_sh_num_hi := ((ts * d1_sq_hi + 999) / 1000 + (1000 * D + ts - 1) / ts + 1) / 2
  let num1_lo := n1_h_lo - gc.c_sch_shift_tot * err_sh_num_hi
  let (ab_prod_lo, ab_prod_hi) := mulIvInt al_p ah_p bl_p bh_p
  let h_for_phik := if decide (0 ≤ gc.c_Phik) then b.h_lo else b.h_hi
  let s_for_phik := if decide (0 ≤ gc.c_Phik) then b.s_lo else b.s_hi
  let phik_num_lo := gc.c_Phik * (2 * h_for_phik + (gc.a_i + gc.b_i) * D + s_for_phik)
  let ab_end := if decide (0 ≤ c_diff) then ab_prod_lo else ab_prod_hi
  let cen_num_lo := c_diff * (D + hLb + ab_end)
  let num2_lo := gc.c_invM2 * D + phik_num_lo + cen_num_lo - gc.c_sch_rad_tot * err_cross_num_hi
  let inv1_lo := D2 / b.m_hi
  let inv1_hi := (D2 + b.m_lo - 1) / b.m_lo
  let inv2_lo := (inv1_lo * inv1_lo) / D
  let inv2_hi := (inv1_hi * inv1_hi + D - 1) / D
  let inv3_lo := (inv2_lo * inv1_lo) / D
  let inv3_hi := (inv2_hi * inv1_hi + D - 1) / D
  let inv4_lo := (inv3_lo * inv1_lo) / D
  let inv4_hi := (inv3_hi * inv1_hi + D - 1) / D
  let inv5_lo := (inv4_lo * inv1_lo) / D
  let inv5_hi := (inv4_hi * inv1_hi + D - 1) / D
  let inv6_lo := (inv5_lo * inv1_lo) / D
  let inv6_hi := (inv5_hi * inv1_hi + D - 1) / D
  let lhs1 := (num1_lo * (if decide (0 ≤ num1_lo) then inv1_lo else inv1_hi)) / D
  let lhs2 := (num2_lo * (if decide (0 ≤ num2_lo) then inv2_lo else inv2_hi)) / D
  let lhs3 := gc.c_invM3 * (if decide (0 ≤ gc.c_invM3) then inv3_lo else inv3_hi)
  let lhs4 := gc.c_invM4 * (if decide (0 ≤ gc.c_invM4) then inv4_lo else inv4_hi)
  let lhs6 := gc.c_invM6 * (if decide (0 ≤ gc.c_invM6) then inv6_lo else inv6_hi)
  let lhs_d2 := lhs1 + lhs2 + lhs3 + lhs4 + lhs6
  let pk0_sq_hi := (gc.pk0_u * gc.pk0_u + D - 1) / D
  let p_end := if decide (0 ≤ gc.pk0_u) then b.p_lo else b.p_hi
  let neg2_pk_psi_hi := (-2 * gc.pk0_u * p_end + D - 1) / D
  let var_d2_hi := 2 * (gc.C2_u + gc.lam_u) * (aux.e_bud_hi + pk0_sq_hi + neg2_pk_psi_hi) -
    2 * gc.lam_u * b.e_lo
  lhs_d2 - (rhs_base + var_d2_hi)

def evalCertSigmaMarginD2 (gc : GroupedCertSigma) (mode_m : Nat) (b : Box5Sigma)
    (aux : BoxAuxSigma) (hLb tc ts : ℤ) : ℤ :=
  match gc.rhs_41_d2[mode_m]? with
  | none => -1
  | some none => -1
  | some (some rhs_base) =>
      if decide (tc ≤ 0) || decide (ts ≤ 0) then -1
      else evalCertSigmaMarginCoreD2 gc rhs_base b aux hLb tc ts

private lemma schur_d_sq_nonneg_of_hH {M H_low h_k' c_r ca0 : ℝ}
    (hM1 : 1 < M)
    (hH : H_low + (M ^ 2 / (M ^ 2 - 1)) * (h_k' + c_r) ^ 2 ≤ M ^ 2 - 1) :
    0 ≤ (1 + ca0 ^ 2) * M ^ 2 - 1 - H_low - (h_k' + c_r + ca0) ^ 2 := by
  have hm2m1 : 0 < M ^ 2 - 1 := by nlinarith
  have hid :
      (M ^ 2 - 1) * (((1 + ca0 ^ 2) * M ^ 2 - 1 - H_low - (h_k' + c_r + ca0) ^ 2) -
        ((M ^ 2 - 1) - H_low - (M ^ 2 / (M ^ 2 - 1)) * (h_k' + c_r) ^ 2)) =
        ((M ^ 2 - 1) * ca0 - (h_k' + c_r)) ^ 2 := by
    field_simp [hm2m1.ne']; ring
  have h1 : 0 ≤ (M ^ 2 - 1) - H_low - (M ^ 2 / (M ^ 2 - 1)) * (h_k' + c_r) ^ 2 := by linarith
  have h2 : 0 ≤ ((M ^ 2 - 1) * ca0 - (h_k' + c_r)) ^ 2 := sq_nonneg _
  nlinarith

private lemma linear_endpoint_le {c l u : ℤ} {x D_r : ℝ}
    (hl : (l : ℝ) ≤ D_r * x) (hu : D_r * x ≤ (u : ℝ)) :
    ((c * (if decide (0 ≤ c) then l else u) : ℤ) : ℝ) ≤ (c : ℝ) * (D_r * x) := by
  by_cases hc : 0 ≤ c
  · simp only [decide_eq_true hc, ↓reduceIte, Int.cast_mul]
    exact mul_le_mul_of_nonneg_left hl (by exact_mod_cast hc)
  · simp only [decide_eq_false hc, Bool.false_eq_true, ↓reduceIte, Int.cast_mul]
    have hc_le : (c : ℝ) ≤ 0 := by
      have : c < 0 := by omega
      exact_mod_cast this.le
    exact mul_le_mul_of_nonpos_left hu hc_le

private lemma evalCertSigmaMarginD2_sound
    {gc : GroupedCertSigma} {a_i b_i : ℤ} {mode_m : Nat} {b : Box5Sigma}
    {aux : BoxAuxSigma} {hLb tc ts : ℤ}
    {M E_low E_tail H_low W_low h_k' ψ_k' σ' : ℝ}
    (hmeta : checkGroupedCertMeta gc a_i b_i = true)
    (hbox : InBox5Sigma b M E_low h_k' ψ_k' σ')
    (hfeas : StateFeasibleSigma a_i b_i M E_low E_tail H_low W_low h_k' ψ_k' σ')
    (hebud : (boxScaleD : ℝ) * (E_low + ψ_k' ^ 2 + E_tail) ≤ (aux.e_bud_hi : ℝ))
    (hm2_hi : (boxScaleD : ℝ) * M ^ 2 ≤ (aux.m2_hi : ℝ))
    (hhLb_le : (hLb : ℝ) ≤ (boxScaleD : ℝ) * H_low)
    (hpos : 0 < evalCertSigmaMarginD2 gc mode_m b aux hLb tc ts) :
    CertifiesModeAt gc mode_m M E_low E_tail H_low h_k' ψ_k' σ' := by
  -- Extract metadata
  dsimp [checkGroupedCertMeta] at hmeta
  have hm1234567 := Bool.and_eq_true_iff.mp hmeta
  have hm123456 := Bool.and_eq_true_iff.mp hm1234567.1
  have hm12345 := Bool.and_eq_true_iff.mp hm123456.1
  have hm1234 := Bool.and_eq_true_iff.mp hm12345.1
  have hm123 := Bool.and_eq_true_iff.mp hm1234.1
  have hm12 := Bool.and_eq_true_iff.mp hm123.1
  have hm1 := Bool.and_eq_true_iff.mp hm12.1
  have hai : gc.a_i = a_i := beq_iff_eq.mp hm1.1
  have hbi : gc.b_i = b_i := beq_iff_eq.mp hm1.2
  have hclb_nn : 0 ≤ gc.c_sch_lb := of_decide_eq_true hm12.2
  have hcub_nn : 0 ≤ gc.c_sch_ub := of_decide_eq_true hm123.2
  have hcrad_ge : gc.c_sch_lb + gc.c_sch_ub ≤ gc.c_sch_rad_tot := of_decide_eq_true hm1234.2
  have hcsh_nn : 0 ≤ gc.c_sch_shift_tot := of_decide_eq_true hm12345.2
  have hC2_nn : 0 ≤ gc.C2_u := of_decide_eq_true hm123456.2
  have hlam_nn : 0 ≤ gc.lam_u := of_decide_eq_true hm1234567.2
  rcases hbox with ⟨hm_gtD, he_nn, hm_lo, hm_hi, he_lo, _, hh_lo, hh_hi, hp_lo, hp_hi, hs_lo, hs_hi⟩
  -- Unfold `evalCertSigmaMarginD2` match & guard
  dsimp only [evalCertSigmaMarginD2] at hpos
  cases hrhs : gc.rhs_41_d2[mode_m]? with
  | none => rw [hrhs] at hpos; dsimp only at hpos; omega
  | some opt_r =>
      rw [hrhs] at hpos
      cases opt_r with
      | none => dsimp only at hpos; omega
      | some rhs_base =>
          dsimp only at hpos
          by_cases htc0 : tc ≤ 0
          · simp [decide_eq_true htc0] at hpos
          · by_cases hts0 : ts ≤ 0
            · simp [decide_eq_false htc0, decide_eq_true hts0] at hpos
            · simp only [decide_eq_false htc0, decide_eq_false hts0, Bool.or_self,
                Bool.false_eq_true, ↓reduceIte] at hpos
              have htc_pos : 0 < tc := by omega
              have hts_pos : 0 < ts := by omega
              set τ_c : ℝ := (tc : ℝ) / 1000
              set τ_s : ℝ := (ts : ℝ) / 1000
              have hτc_pos : 0 < τ_c := by
                dsimp [τ_c]; exact div_pos (by exact_mod_cast htc_pos) (by norm_num)
              have hτs_pos : 0 < τ_s := by
                dsimp [τ_s]; exact div_pos (by exact_mod_cast hts_pos) (by norm_num)
              refine ⟨rhs_base, τ_c, τ_s, hrhs, hτc_pos, hτs_pos, ?_⟩
              have hD : (0 : ℤ) < boxScaleD := by decide
              have hD_r : (0 : ℝ) < (boxScaleD : ℝ) := by norm_num [boxScaleD]
              have hD2_r : (0 : ℝ) < (boxScaleD2 : ℝ) := by norm_num [boxScaleD2]
              have hD2_eq : (boxScaleD2 : ℝ) = (boxScaleD : ℝ) ^ 2 := by
                norm_num [boxScaleD, boxScaleD2]
              set D := boxScaleD
              set D2 := boxScaleD2
              set ca0 : ℝ := (gc.ca0_u : ℝ) / (D : ℝ)
              set cb0 : ℝ := (gc.cb0_u : ℝ) / (D : ℝ)
              set pk0 : ℝ := (gc.pk0_u : ℝ) / (D : ℝ)
              set C2 : ℝ := (gc.C2_u : ℝ) / (D : ℝ)
              set lam : ℝ := (gc.lam_u : ℝ) / (D : ℝ)
              set a_r : ℝ := (gc.a_i : ℝ)
              set b_r : ℝ := (gc.b_i : ℝ)
              set d1_sq : ℝ := (1 + ca0 ^ 2) * M ^ 2 - 1 - H_low - (h_k' + a_r + ca0) ^ 2
              set d2_sq : ℝ := (1 + cb0 ^ 2) * M ^ 2 - 1 - H_low - (h_k' + b_r + cb0) ^ 2
              have hd1_nn : 0 ≤ d1_sq := by
                dsimp [d1_sq, a_r]; rw [hai]
                exact schur_d_sq_nonneg_of_hH hfeas.hM1 hfeas.hH_a
              have hd2_nn : 0 ≤ d2_sq := by
                dsimp [d2_sq, b_r]; rw [hbi]
                exact schur_d_sq_nonneg_of_hH hfeas.hM1 hfeas.hH_b
              set ΔH : ℝ := H_low - (hLb : ℝ) / (D : ℝ)
              have hΔH_nn : 0 ≤ ΔH := by
                dsimp [ΔH]; rw [sub_nonneg, div_le_iff₀ hD_r]; linarith
              -- Bound `d1_sq + ΔH ≤ d1_sq_hi / D` and `d2_sq + ΔH ≤ d2_sq_hi / D`:
              set a_u : ℤ := gc.a_i * D
              set b_u : ℤ := gc.b_i * D
              set al_p : ℤ := b.h_lo + a_u + gc.ca0_u
              set ah_p : ℤ := b.h_hi + a_u + gc.ca0_u
              set bl_p : ℤ := b.h_lo + b_u + gc.cb0_u
              set bh_p : ℤ := b.h_hi + b_u + gc.cb0_u
              set one_p_ca2_hi : ℤ := D + (gc.ca0_u * gc.ca0_u + D - 1) / D
              set one_p_cb2_hi : ℤ := D + (gc.cb0_u * gc.cb0_u + D - 1) / D
              set d1_sq_hi : ℤ :=
                max 0 ((one_p_ca2_hi * aux.m2_hi + D - 1) / D - D - hLb - sqMinInt al_p ah_p)
              set d2_sq_hi : ℤ :=
                max 0 ((one_p_cb2_hi * aux.m2_hi + D - 1) / D - D - hLb - sqMinInt bl_p bh_p)
              have hal_mem : (al_p : ℝ) ≤ (D : ℝ) * (h_k' + a_r + ca0) ∧
                  (D : ℝ) * (h_k' + a_r + ca0) ≤ (ah_p : ℝ) := by
                dsimp [al_p, ah_p, a_u, a_r, ca0]
                have hca : (D : ℝ) * ((gc.ca0_u : ℝ) / (D : ℝ)) = (gc.ca0_u : ℝ) :=
                  mul_div_cancel₀ _ hD_r.ne'
                push_cast; constructor <;> linarith
              have hbl_mem : (bl_p : ℝ) ≤ (D : ℝ) * (h_k' + b_r + cb0) ∧
                  (D : ℝ) * (h_k' + b_r + cb0) ≤ (bh_p : ℝ) := by
                dsimp [bl_p, bh_p, b_u, b_r, cb0]
                have hcb : (D : ℝ) * ((gc.cb0_u : ℝ) / (D : ℝ)) = (gc.cb0_u : ℝ) :=
                  mul_div_cancel₀ _ hD_r.ne'
                push_cast; constructor <;> linarith
              have hd1_hi_ge : (D : ℝ) * (d1_sq + ΔH) ≤ (d1_sq_hi : ℝ) := by
                have hca2 : (D : ℝ) * (1 + ca0 ^ 2) ≤ (one_p_ca2_hi : ℝ) := by
                  have hc1 := div_le_int_ceil_ediv (gc.ca0_u * gc.ca0_u) hD
                  have hrew : (D : ℝ) * ca0 ^ 2 = ((gc.ca0_u * gc.ca0_u : ℤ) : ℝ) / (D : ℝ) := by
                    dsimp [ca0]; push_cast; field_simp [hD_r.ne']
                  dsimp [one_p_ca2_hi]; push_cast; linarith
                have hm2_prod :
                    (D : ℝ) * ((1 + ca0 ^ 2) * M ^ 2) ≤
                      (((one_p_ca2_hi * aux.m2_hi + D - 1) / D : ℤ) : ℝ) := by
                  have hc1 := div_le_int_ceil_ediv (one_p_ca2_hi * aux.m2_hi) hD
                  refine le_trans ?_ hc1
                  rw [le_div_iff₀ hD_r]
                  have h1pca_nn : 0 ≤ (D : ℝ) * (1 + ca0 ^ 2) :=
                    mul_nonneg hD_r.le (by positivity)
                  have hmul := mul_le_mul hca2 hm2_hi (mul_nonneg hD_r.le (sq_nonneg M))
                    (le_trans h1pca_nn hca2)
                  push_cast; nlinarith only [hmul]
                have hsq_a := (sqMinInt_nonneg_and_le hal_mem.1 hal_mem.2).2
                have hraw :
                    (D : ℝ) * (d1_sq + ΔH) ≤
                      ((((one_p_ca2_hi * aux.m2_hi + D - 1) / D - D - hLb -
                        sqMinInt al_p ah_p : ℤ)) : ℝ) := by
                  have hhLb_eq : (D : ℝ) * (H_low - ΔH) = (hLb : ℝ) := by
                    dsimp [ΔH]; field_simp [hD_r.ne']; ring
                  dsimp [d1_sq]; push_cast; linarith only [hm2_prod, hsq_a, hhLb_eq]
                exact hraw.trans (by dsimp [d1_sq_hi]; rw [Int.cast_max]; exact le_max_right _ _)
              have hd2_hi_ge : (D : ℝ) * (d2_sq + ΔH) ≤ (d2_sq_hi : ℝ) := by
                have hcb2 : (D : ℝ) * (1 + cb0 ^ 2) ≤ (one_p_cb2_hi : ℝ) := by
                  have hc1 := div_le_int_ceil_ediv (gc.cb0_u * gc.cb0_u) hD
                  have hrew : (D : ℝ) * cb0 ^ 2 = ((gc.cb0_u * gc.cb0_u : ℤ) : ℝ) / (D : ℝ) := by
                    dsimp [cb0]; push_cast; field_simp [hD_r.ne']
                  dsimp [one_p_cb2_hi]; push_cast; linarith only [hc1, hrew]
                have hm2_prod :
                    (D : ℝ) * ((1 + cb0 ^ 2) * M ^ 2) ≤
                      (((one_p_cb2_hi * aux.m2_hi + D - 1) / D : ℤ) : ℝ) := by
                  have hc1 := div_le_int_ceil_ediv (one_p_cb2_hi * aux.m2_hi) hD
                  refine le_trans ?_ hc1
                  rw [le_div_iff₀ hD_r]
                  have h1pcb_nn : 0 ≤ (D : ℝ) * (1 + cb0 ^ 2) :=
                    mul_nonneg hD_r.le (by positivity)
                  have hmul := mul_le_mul hcb2 hm2_hi (mul_nonneg hD_r.le (sq_nonneg M))
                    (le_trans h1pcb_nn hcb2)
                  push_cast; nlinarith only [hmul]
                have hsq_b := (sqMinInt_nonneg_and_le hbl_mem.1 hbl_mem.2).2
                have hraw :
                    (D : ℝ) * (d2_sq + ΔH) ≤
                      ((((one_p_cb2_hi * aux.m2_hi + D - 1) / D - D - hLb -
                        sqMinInt bl_p bh_p : ℤ)) : ℝ) := by
                  have hhLb_eq : (D : ℝ) * (H_low - ΔH) = (hLb : ℝ) := by
                    dsimp [ΔH]; field_simp [hD_r.ne']; ring
                  dsimp [d2_sq]; push_cast; linarith only [hm2_prod, hsq_b, hhLb_eq]
                exact hraw.trans (by dsimp [d2_sq_hi]; rw [Int.cast_max]; exact le_max_right _ _)
              -- Bound `err_sh_num ≤ err_sh_num_hi / D` and `err_cross_num` with `ΔH` cancellation!
              set err_cross_num_hi : ℤ :=
                ((tc * d1_sq_hi + 999) / 1000 + (1000 * d2_sq_hi + tc - 1) / tc + 1) / 2
              set err_sh_num_hi : ℤ :=
                ((ts * d1_sq_hi + 999) / 1000 + (1000 * D + ts - 1) / ts + 1) / 2
              have herr_sh_le :
                  (D : ℝ) * ((τ_s * d1_sq + 1 / τ_s) / 2) ≤ (err_sh_num_hi : ℝ) := by
                have hd1_le : (D : ℝ) * d1_sq ≤ (d1_sq_hi : ℝ) := by
                  have := mul_nonneg hD_r.le hΔH_nn
                  linarith only [hd1_hi_ge, this]
                have hp1 : (D : ℝ) * (τ_s * d1_sq) ≤ (((ts * d1_sq_hi + 999) / 1000 : ℤ) : ℝ) := by
                  have h999 : ts * d1_sq_hi + 1000 - 1 = ts * d1_sq_hi + 999 := by omega
                  have hc1000 := div_le_int_ceil_ediv (ts * d1_sq_hi) (by decide : (0 : ℤ) < 1000)
                  rw [h999] at hc1000
                  refine le_trans ?_ hc1000
                  have hts_nn : (0 : ℝ) ≤ (ts : ℝ) := by exact_mod_cast hts_pos.le
                  have hmul := mul_le_mul_of_nonneg_left hd1_le hts_nn
                  dsimp [τ_s]; push_cast; linarith only [hmul]
                have hp2 : (D : ℝ) * (1 / τ_s) ≤ (((1000 * D + ts - 1) / ts : ℤ) : ℝ) := by
                  refine le_trans ?_ (div_le_int_ceil_ediv (1000 * D) hts_pos)
                  have hts_ne : (ts : ℝ) ≠ 0 := by exact_mod_cast hts_pos.ne'
                  have heq : (D : ℝ) * (1 / τ_s) = ((1000 * D : ℤ) : ℝ) / (ts : ℝ) := by
                    dsimp [τ_s]; push_cast; field_simp [hts_ne]
                  exact le_of_eq heq
                set s_sh_int : ℤ := (ts * d1_sq_hi + 999) / 1000 + (1000 * D + ts - 1) / ts
                have hp3 := div_le_int_ceil_ediv s_sh_int (by decide : (0 : ℤ) < 2)
                have h2m1 : s_sh_int + 2 - 1 = s_sh_int + 1 := by omega
                rw [h2m1] at hp3
                have hsum : (D : ℝ) * ((τ_s * d1_sq + 1 / τ_s) / 2) ≤ (s_sh_int : ℝ) / 2 := by
                  dsimp [s_sh_int]; push_cast; linarith only [hp1, hp2]
                exact hsum.trans (by simpa [err_sh_num_hi, s_sh_int] using hp3)
              have herr_cross_hi_ge :
                  (D : ℝ) * ((τ_c * (d1_sq + ΔH) + (d2_sq + ΔH) / τ_c) / 2) ≤
                    (err_cross_num_hi : ℝ) := by
                have hp1 : (D : ℝ) * (τ_c * (d1_sq + ΔH)) ≤
                    (((tc * d1_sq_hi + 999) / 1000 : ℤ) : ℝ) := by
                  have h999 : tc * d1_sq_hi + 1000 - 1 = tc * d1_sq_hi + 999 := by omega
                  have hc1000 := div_le_int_ceil_ediv (tc * d1_sq_hi) (by decide : (0 : ℤ) < 1000)
                  rw [h999] at hc1000
                  refine le_trans ?_ hc1000
                  have htc_nn : (0 : ℝ) ≤ (tc : ℝ) := by exact_mod_cast htc_pos.le
                  have hmul := mul_le_mul_of_nonneg_left hd1_hi_ge htc_nn
                  dsimp [τ_c]; push_cast; linarith only [hmul]
                have hp2 : (D : ℝ) * ((d2_sq + ΔH) / τ_c) ≤
                    (((1000 * d2_sq_hi + tc - 1) / tc : ℤ) : ℝ) := by
                  refine le_trans ?_ (div_le_int_ceil_ediv (1000 * d2_sq_hi) htc_pos)
                  have htc_r_pos : (0 : ℝ) < (tc : ℝ) := by exact_mod_cast htc_pos
                  dsimp [τ_c]
                  have hrw : (D : ℝ) * ((d2_sq + ΔH) / ((tc : ℝ) / 1000)) =
                      (1000 * ((D : ℝ) * (d2_sq + ΔH))) / (tc : ℝ) := by
                    field_simp [htc_r_pos.ne']
                  rw [hrw]; push_cast
                  exact div_le_div_of_nonneg_right (by linarith only [hd2_hi_ge]) htc_r_pos.le
                set s_cr_int : ℤ := (tc * d1_sq_hi + 999) / 1000 + (1000 * d2_sq_hi + tc - 1) / tc
                have hp3 := div_le_int_ceil_ediv s_cr_int (by decide : (0 : ℤ) < 2)
                have h2m1 : s_cr_int + 2 - 1 = s_cr_int + 1 := by omega
                rw [h2m1] at hp3
                have hsum :
                    (D : ℝ) * ((τ_c * (d1_sq + ΔH) + (d2_sq + ΔH) / τ_c) / 2) ≤
                      (s_cr_int : ℝ) / 2 := by
                  dsimp [s_cr_int]; push_cast; linarith only [hp1, hp2]
                exact hsum.trans (by simpa [err_cross_num_hi, s_cr_int] using hp3)
              -- Bound `num1_lo ≤ D^2 * num1` and `num2_lo ≤ D^2 * num2`:
              set c1_h : ℤ := gc.c_hka + gc.c_hkb
              set n1_h_lo : ℤ := (gc.c_invM1 * D + a_u * gc.c_hka + b_u * gc.c_hkb) +
                c1_h * (if decide (0 ≤ c1_h) then b.h_lo else b.h_hi)
              set num1_lo : ℤ := n1_h_lo - gc.c_sch_shift_tot * err_sh_num_hi
              set num1 : ℝ := (gc.c_invM1 : ℝ) / (D : ℝ) + (gc.c_hka : ℝ) / (D : ℝ) * (h_k' + a_r) +
                (gc.c_hkb : ℝ) / (D : ℝ) * (h_k' + b_r) -
                (gc.c_sch_shift_tot : ℝ) / (D : ℝ) * ((τ_s * d1_sq + 1 / τ_s) / 2)
              have hnum1_le : (num1_lo : ℝ) ≤ (D2 : ℝ) * num1 := by
                have hlin := linear_endpoint_le (c := c1_h) hh_lo hh_hi
                have hsh_mul :
                    (gc.c_sch_shift_tot : ℝ) * ((D : ℝ) * ((τ_s * d1_sq + 1 / τ_s) / 2)) ≤
                      (gc.c_sch_shift_tot : ℝ) * (err_sh_num_hi : ℝ) :=
                  mul_le_mul_of_nonneg_left herr_sh_le (by exact_mod_cast hcsh_nn)
                have hexp :
                    (D2 : ℝ) * num1 =
                      ((gc.c_invM1 * D + a_u * gc.c_hka + b_u * gc.c_hkb : ℤ) : ℝ) +
                        (c1_h : ℝ) * ((D : ℝ) * h_k') -
                        (gc.c_sch_shift_tot : ℝ) * ((D : ℝ) * ((τ_s * d1_sq + 1 / τ_s) / 2)) := by
                  rw [hD2_eq]; dsimp [num1, c1_h, a_u, b_u, a_r, b_r]
                  push_cast; field_simp [hD_r.ne']; ring
                rw [hexp]; dsimp [num1_lo, n1_h_lo]; push_cast at hlin ⊢; linarith
              set c_diff : ℤ := gc.c_sch_lb - gc.c_sch_ub
              set ab_iv := mulIvInt al_p ah_p bl_p bh_p
              set h_for_phik : ℤ := if decide (0 ≤ gc.c_Phik) then b.h_lo else b.h_hi
              set s_for_phik : ℤ := if decide (0 ≤ gc.c_Phik) then b.s_lo else b.s_hi
              set phik_num_lo : ℤ := gc.c_Phik * (2 * h_for_phik + (gc.a_i + gc.b_i) * D + s_for_phik)
              set ab_end : ℤ := if decide (0 ≤ c_diff) then ab_iv.1 else ab_iv.2
              set cen_num_lo : ℤ := c_diff * (D + hLb + ab_end)
              set num2_lo : ℤ := gc.c_invM2 * D + phik_num_lo + cen_num_lo -
                gc.c_sch_rad_tot * err_cross_num_hi
              set num2 : ℝ := (gc.c_invM2 : ℝ) / (D : ℝ) +
                (gc.c_Phik : ℝ) / (D : ℝ) * (2 * h_k' + a_r + b_r + σ') +
                (c_diff : ℝ) / (D : ℝ) *
                  (1 + H_low + (h_k' + a_r + ca0) * (h_k' + b_r + cb0)) -
                (gc.c_sch_rad_tot : ℝ) / (D : ℝ) * ((τ_c * d1_sq + d2_sq / τ_c) / 2)
              have hnum2_le : (num2_lo : ℝ) ≤ (D2 : ℝ) * num2 := by
                have hph_h := linear_endpoint_le (c := gc.c_Phik) hh_lo hh_hi
                have hph_s := linear_endpoint_le (c := gc.c_Phik) hs_lo hs_hi
                have hph_le :
                    (phik_num_lo : ℝ) ≤
                      (gc.c_Phik : ℝ) * ((D : ℝ) * (2 * h_k' + a_r + b_r + σ')) := by
                  dsimp [phik_num_lo, h_for_phik, s_for_phik, a_r, b_r]
                  push_cast at hph_h hph_s ⊢; linarith
                have hab_mem := mulIvInt_mem hal_mem.1 hal_mem.2 hbl_mem.1 hbl_mem.2
                have hab_end_le :
                    ((c_diff * ab_end : ℤ) : ℝ) ≤
                      (c_diff : ℝ) * ((D : ℝ) * ((h_k' + a_r + ca0) * (h_k' + b_r + cb0))) :=
                  linear_endpoint_le (c := c_diff) hab_mem.1 hab_mem.2
                -- Key `(τ_c - 1)^2 / (2 τ_c) ≥ 0` monotonicity in `H_low ≥ hLb / D`:
                have hτ_amgm : (1 : ℝ) ≤ (τ_c + 1 / τ_c) / 2 := by
                  have hid : (τ_c + 1 / τ_c) / 2 - 1 = (τ_c - 1) ^ 2 / (2 * τ_c) := by
                    field_simp [hτc_pos.ne']; ring
                  have hnn : 0 ≤ (τ_c - 1) ^ 2 / (2 * τ_c) :=
                    div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) hτc_pos.le)
                  linarith only [hid, hnn]
                have hcrad_abs : |(c_diff : ℝ)| ≤ (gc.c_sch_rad_tot : ℝ) := by
                  have : |c_diff| ≤ gc.c_sch_rad_tot := by
                    dsimp [c_diff]; rw [abs_le]; constructor <;> omega
                  exact_mod_cast this
                have hΔH_mono :
                    0 ≤ ((D : ℝ) * ΔH) *
                      ((c_diff : ℝ) + (gc.c_sch_rad_tot : ℝ) * ((τ_c + 1 / τ_c) / 2)) := by
                  refine mul_nonneg (mul_nonneg hD_r.le hΔH_nn) ?_
                  have h1 : |(c_diff : ℝ)| ≤ (gc.c_sch_rad_tot : ℝ) * ((τ_c + 1 / τ_c) / 2) :=
                    le_trans hcrad_abs (le_mul_of_one_le_right
                      (by exact_mod_cast (by omega : 0 ≤ gc.c_sch_rad_tot)) hτ_amgm)
                  have h2 := neg_abs_le (c_diff : ℝ)
                  linarith only [h1, h2]
                have hrad_mul :
                    (gc.c_sch_rad_tot : ℝ) *
                        ((D : ℝ) * ((τ_c * (d1_sq + ΔH) + (d2_sq + ΔH) / τ_c) / 2)) ≤
                      (gc.c_sch_rad_tot : ℝ) * (err_cross_num_hi : ℝ) :=
                  mul_le_mul_of_nonneg_left herr_cross_hi_ge
                    (by exact_mod_cast (by omega : 0 ≤ gc.c_sch_rad_tot))
                have hH_split : (D : ℝ) * H_low = (hLb : ℝ) + (D : ℝ) * ΔH := by
                  dsimp [ΔH]; field_simp [hD_r.ne']; ring
                have herr_split :
                    (D : ℝ) * ((τ_c * (d1_sq + ΔH) + (d2_sq + ΔH) / τ_c) / 2) =
                      (D : ℝ) * ((τ_c * d1_sq + d2_sq / τ_c) / 2) +
                        ((D : ℝ) * ΔH) * ((τ_c + 1 / τ_c) / 2) := by ring
                have hexp :
                    (D2 : ℝ) * num2 =
                      ((gc.c_invM2 * D : ℤ) : ℝ) +
                        (gc.c_Phik : ℝ) * ((D : ℝ) * (2 * h_k' + a_r + b_r + σ')) +
                        (c_diff : ℝ) * ((D : ℝ) + (D : ℝ) * H_low +
                          (D : ℝ) * ((h_k' + a_r + ca0) * (h_k' + b_r + cb0))) -
                        (gc.c_sch_rad_tot : ℝ) * ((D : ℝ) * ((τ_c * d1_sq + d2_sq / τ_c) / 2)) := by
                  rw [hD2_eq]; dsimp [num2]; push_cast; field_simp [hD_r.ne']
                rw [hexp, hH_split]
                rw [herr_split] at hrad_mul
                dsimp [num2_lo, cen_num_lo]
                rw [Int.cast_mul] at hab_end_le
                push_cast
                linarith only [hph_le, hab_end_le, hΔH_mono, hrad_mul]
              -- Bound `inv1 .. inv6` and `lhs_d2 ≤ D2 * lhs`:
              set inv1_lo : ℤ := D2 / b.m_hi
              set inv1_hi : ℤ := (D2 + b.m_lo - 1) / b.m_lo
              set inv2_lo : ℤ := (inv1_lo * inv1_lo) / D
              set inv2_hi : ℤ := (inv1_hi * inv1_hi + D - 1) / D
              set inv3_lo : ℤ := (inv2_lo * inv1_lo) / D
              set inv3_hi : ℤ := (inv2_hi * inv1_hi + D - 1) / D
              set inv4_lo : ℤ := (inv3_lo * inv1_lo) / D
              set inv4_hi : ℤ := (inv3_hi * inv1_hi + D - 1) / D
              set inv5_lo : ℤ := (inv4_lo * inv1_lo) / D
              set inv5_hi : ℤ := (inv4_hi * inv1_hi + D - 1) / D
              set inv6_lo : ℤ := (inv5_lo * inv1_lo) / D
              set inv6_hi : ℤ := (inv5_hi * inv1_hi + D - 1) / D
              have hM_pos : 0 < M := zero_lt_one.trans hfeas.hM1
              have hmlo_pos : 0 < b.m_lo := lt_trans hD hm_gtD
              have hmhi_pos : 0 < b.m_hi := by
                have : (b.m_lo : ℝ) ≤ (b.m_hi : ℝ) := hm_lo.trans hm_hi
                have : b.m_lo ≤ b.m_hi := by exact_mod_cast this
                omega
              have hinv1 : 0 ≤ inv1_lo ∧
                  (inv1_lo : ℝ) ≤ (D : ℝ) * M⁻¹ ∧ (D : ℝ) * M⁻¹ ≤ (inv1_hi : ℝ) := by
                have hDMinv_nn : 0 ≤ (D : ℝ) * M⁻¹ := mul_nonneg hD_r.le (inv_nonneg.mpr hM_pos.le)
                refine ⟨Int.ediv_nonneg (by decide) hmhi_pos.le, ?_, ?_⟩
                · refine (int_ediv_le_div D2 hmhi_pos).trans ?_
                  have hmhi_r : 0 < (b.m_hi : ℝ) := by exact_mod_cast hmhi_pos
                  rw [div_le_iff₀ hmhi_r, hD2_eq]
                  have h1 := mul_le_mul_of_nonneg_left hm_hi hDMinv_nn
                  have hcancel : (D : ℝ) * M⁻¹ * ((D : ℝ) * M) = (D : ℝ) ^ 2 := by
                    field_simp [hM_pos.ne']
                  linarith only [h1, hcancel]
                · refine le_trans ?_ (div_le_int_ceil_ediv D2 hmlo_pos)
                  have hmlo_r : 0 < (b.m_lo : ℝ) := by exact_mod_cast hmlo_pos
                  rw [le_div_iff₀ hmlo_r, hD2_eq]
                  have h1 := mul_le_mul_of_nonneg_left hm_lo hDMinv_nn
                  have hcancel : (D : ℝ) * M⁻¹ * ((D : ℝ) * M) = (D : ℝ) ^ 2 := by
                    field_simp [hM_pos.ne']
                  linarith only [h1, hcancel]
              have hinv_step : ∀ {k : ℕ} {lo_k hi_k : ℤ},
                  0 ≤ lo_k →
                  (lo_k : ℝ) ≤ (D : ℝ) * (M⁻¹) ^ k →
                  (D : ℝ) * (M⁻¹) ^ k ≤ (hi_k : ℝ) →
                  0 ≤ (lo_k * inv1_lo) / D ∧
                  (((lo_k * inv1_lo) / D : ℤ) : ℝ) ≤ (D : ℝ) * (M⁻¹) ^ (k + 1) ∧
                  (D : ℝ) * (M⁻¹) ^ (k + 1) ≤ (((hi_k * inv1_hi + D - 1) / D : ℤ) : ℝ) := by
                intro k lo_k hi_k hlo_nn hlo hhi
                have hDMk_nn : 0 ≤ (D : ℝ) * (M⁻¹) ^ k :=
                  mul_nonneg hD_r.le (pow_nonneg (inv_nonneg.mpr hM_pos.le) k)
                have hDMinv_nn : 0 ≤ (D : ℝ) * M⁻¹ :=
                  mul_nonneg hD_r.le (inv_nonneg.mpr hM_pos.le)
                refine ⟨Int.ediv_nonneg (mul_nonneg hlo_nn hinv1.1) hD.le, ?_, ?_⟩
                · refine (int_ediv_le_div (lo_k * inv1_lo) hD).trans ?_
                  rw [div_le_iff₀ hD_r, pow_succ]
                  have hmul := mul_le_mul hlo hinv1.2.1 (by exact_mod_cast hinv1.1) hDMk_nn
                  push_cast; nlinarith only [hmul]
                · refine le_trans ?_ (div_le_int_ceil_ediv (hi_k * inv1_hi) hD)
                  rw [le_div_iff₀ hD_r, pow_succ]
                  have hmul := mul_le_mul hhi hinv1.2.2 hDMinv_nn (le_trans hDMk_nn hhi)
                  push_cast; nlinarith only [hmul]
              have hinv2 := hinv_step (k := 1) hinv1.1 (by simpa [pow_one] using hinv1.2.1)
                (by simpa [pow_one] using hinv1.2.2)
              have hinv3 := hinv_step (k := 2) hinv2.1 hinv2.2.1 hinv2.2.2
              have hinv4 := hinv_step (k := 3) hinv3.1 hinv3.2.1 hinv3.2.2
              have hinv5 := hinv_step (k := 4) hinv4.1 hinv4.2.1 hinv4.2.2
              have hinv6 := hinv_step (k := 5) hinv5.1 hinv5.2.1 hinv5.2.2
              have hlhs1 :
                  (((num1_lo * (if decide (0 ≤ num1_lo) then inv1_lo else inv1_hi)) / D : ℤ) : ℝ) ≤
                    (D2 : ℝ) * (num1 / M) := by
                refine (int_ediv_le_div _ hD).trans ?_
                rw [div_le_iff₀ hD_r]
                have hrw : (D2 : ℝ) * (num1 / M) * (D : ℝ) = ((D2 : ℝ) * num1) * ((D : ℝ) * M⁻¹) := by
                  ring_nf
                rw [hrw]
                by_cases hn1 : 0 ≤ num1_lo
                · simp only [decide_eq_true hn1, ↓reduceIte, Int.cast_mul]
                  exact mul_le_mul hnum1_le hinv1.2.1 (by exact_mod_cast hinv1.1)
                    (le_trans (by exact_mod_cast hn1) hnum1_le)
                · simp only [decide_eq_false hn1, Bool.false_eq_true, ↓reduceIte, Int.cast_mul]
                  have hn1_le : (num1_lo : ℝ) ≤ 0 := by
                    have : num1_lo < 0 := by omega
                    exact_mod_cast this.le
                  calc
                    (num1_lo : ℝ) * (inv1_hi : ℝ) ≤ (num1_lo : ℝ) * ((D : ℝ) * M⁻¹) :=
                      mul_le_mul_of_nonpos_left hinv1.2.2 hn1_le
                    _ ≤ ((D2 : ℝ) * num1) * ((D : ℝ) * M⁻¹) :=
                      mul_le_mul_of_nonneg_right hnum1_le
                        (mul_nonneg hD_r.le (inv_nonneg.mpr hM_pos.le))
              have hlhs2 :
                  (((num2_lo * (if decide (0 ≤ num2_lo) then inv2_lo else inv2_hi)) / D : ℤ) : ℝ) ≤
                    (D2 : ℝ) * (num2 / M ^ 2) := by
                refine (int_ediv_le_div _ hD).trans ?_
                rw [div_le_iff₀ hD_r]
                have hrw : (D2 : ℝ) * (num2 / M ^ 2) * (D : ℝ) =
                    ((D2 : ℝ) * num2) * ((D : ℝ) * (M⁻¹) ^ 2) := by
                  rw [inv_pow]; ring
                rw [hrw]
                by_cases hn2 : 0 ≤ num2_lo
                · simp only [decide_eq_true hn2, ↓reduceIte, Int.cast_mul]
                  exact mul_le_mul hnum2_le hinv2.2.1 (by exact_mod_cast hinv2.1)
                    (le_trans (by exact_mod_cast hn2) hnum2_le)
                · simp only [decide_eq_false hn2, Bool.false_eq_true, ↓reduceIte, Int.cast_mul]
                  have hn2_le : (num2_lo : ℝ) ≤ 0 := by
                    have : num2_lo < 0 := by omega
                    exact_mod_cast this.le
                  calc
                    (num2_lo : ℝ) * (inv2_hi : ℝ) ≤ (num2_lo : ℝ) * ((D : ℝ) * (M⁻¹) ^ 2) :=
                      mul_le_mul_of_nonpos_left hinv2.2.2 hn2_le
                    _ ≤ ((D2 : ℝ) * num2) * ((D : ℝ) * (M⁻¹) ^ 2) :=
                      mul_le_mul_of_nonneg_right hnum2_le
                        (mul_nonneg hD_r.le (sq_nonneg M⁻¹))
              have hlhs3 :
                  ((gc.c_invM3 * (if decide (0 ≤ gc.c_invM3) then inv3_lo else inv3_hi) : ℤ) : ℝ) ≤
                    (D2 : ℝ) * (((gc.c_invM3 : ℝ) / (D : ℝ)) / M ^ 3) := by
                have h := linear_endpoint_le (c := gc.c_invM3) hinv3.2.1 hinv3.2.2
                have hrw : (gc.c_invM3 : ℝ) * ((D : ℝ) * (M⁻¹) ^ 3) =
                    (D2 : ℝ) * (((gc.c_invM3 : ℝ) / (D : ℝ)) / M ^ 3) := by
                  rw [hD2_eq, inv_pow]; field_simp [hD_r.ne']
                exact h.trans (le_of_eq hrw)
              have hlhs4 :
                  ((gc.c_invM4 * (if decide (0 ≤ gc.c_invM4) then inv4_lo else inv4_hi) : ℤ) : ℝ) ≤
                    (D2 : ℝ) * (((gc.c_invM4 : ℝ) / (D : ℝ)) / M ^ 4) := by
                have h := linear_endpoint_le (c := gc.c_invM4) hinv4.2.1 hinv4.2.2
                have hrw : (gc.c_invM4 : ℝ) * ((D : ℝ) * (M⁻¹) ^ 4) =
                    (D2 : ℝ) * (((gc.c_invM4 : ℝ) / (D : ℝ)) / M ^ 4) := by
                  rw [hD2_eq, inv_pow]; field_simp [hD_r.ne']
                exact h.trans (le_of_eq hrw)
              have hlhs6 :
                  ((gc.c_invM6 * (if decide (0 ≤ gc.c_invM6) then inv6_lo else inv6_hi) : ℤ) : ℝ) ≤
                    (D2 : ℝ) * (((gc.c_invM6 : ℝ) / (D : ℝ)) / M ^ 6) := by
                have h := linear_endpoint_le (c := gc.c_invM6) hinv6.2.1 hinv6.2.2
                have hrw : (gc.c_invM6 : ℝ) * ((D : ℝ) * (M⁻¹) ^ 6) =
                    (D2 : ℝ) * (((gc.c_invM6 : ℝ) / (D : ℝ)) / M ^ 6) := by
                  rw [hD2_eq, inv_pow]; field_simp [hD_r.ne']
                exact h.trans (le_of_eq hrw)
              -- Bound `D2 * var_term ≤ var_d2_hi`:
              set pk0_sq_hi : ℤ := (gc.pk0_u * gc.pk0_u + D - 1) / D
              set p_end : ℤ := if decide (0 ≤ gc.pk0_u) then b.p_lo else b.p_hi
              set neg2_pk_psi_hi : ℤ := (-2 * gc.pk0_u * p_end + D - 1) / D
              set var_d2_hi : ℤ :=
                2 * (gc.C2_u + gc.lam_u) * (aux.e_bud_hi + pk0_sq_hi + neg2_pk_psi_hi) -
                  2 * gc.lam_u * b.e_lo
              have hvar_le :
                  (D2 : ℝ) * (2 * C2 * E_low + 2 * (C2 + lam) * (E_tail + (ψ_k' - pk0) ^ 2)) ≤
                    (var_d2_hi : ℝ) := by
                have hpk_sq : (D : ℝ) * pk0 ^ 2 ≤ (pk0_sq_hi : ℝ) := by
                  refine le_trans ?_ (div_le_int_ceil_ediv (gc.pk0_u * gc.pk0_u) hD)
                  exact le_of_eq (by dsimp [pk0]; push_cast; field_simp [hD_r.ne'])
                have hneg2 : (D : ℝ) * (-2 * pk0 * ψ_k') ≤ (neg2_pk_psi_hi : ℝ) := by
                  refine le_trans ?_ (div_le_int_ceil_ediv (-2 * gc.pk0_u * p_end) hD)
                  have hp_lin := linear_endpoint_le (c := gc.pk0_u) hp_lo hp_hi
                  have hrew : (D : ℝ) * (-2 * pk0 * ψ_k') =
                      (-2 * ((gc.pk0_u : ℝ) * ((D : ℝ) * ψ_k'))) / (D : ℝ) := by
                    dsimp [pk0]; field_simp [hD_r.ne']
                  rw [hrew]
                  refine div_le_div_of_nonneg_right ?_ hD_r.le
                  have hcast : ((-2 * gc.pk0_u * p_end : ℤ) : ℝ) =
                      -2 * ((gc.pk0_u * p_end : ℤ) : ℝ) := by push_cast; ring
                  rw [hcast]
                  dsimp [p_end]
                  linarith only [hp_lin]
                have htot_e :
                    (D : ℝ) * (E_low + E_tail + (ψ_k' - pk0) ^ 2) ≤
                      (aux.e_bud_hi : ℝ) + (pk0_sq_hi : ℝ) + (neg2_pk_psi_hi : ℝ) := by
                  have hexp_sq : E_low + E_tail + (ψ_k' - pk0) ^ 2 =
                      (E_low + ψ_k' ^ 2 + E_tail) + pk0 ^ 2 + (-2 * pk0 * ψ_k') := by ring
                  rw [hexp_sq, mul_add, mul_add]
                  linarith only [hebud, hpk_sq, hneg2]
                have hC2lam_nn : (0 : ℝ) ≤ 2 * ((gc.C2_u : ℝ) + (gc.lam_u : ℝ)) := by
                  have : 0 ≤ gc.C2_u + gc.lam_u := by omega
                  have : (0 : ℝ) ≤ ((gc.C2_u + gc.lam_u : ℤ) : ℝ) := by exact_mod_cast this
                  push_cast at this; linarith only [this]
                have hlam_r_nn : (0 : ℝ) ≤ 2 * (gc.lam_u : ℝ) := by
                  have : (0 : ℝ) ≤ (gc.lam_u : ℝ) := by exact_mod_cast hlam_nn
                  linarith only [this]
                have hm1_var := mul_le_mul_of_nonneg_left htot_e hC2lam_nn
                have hm2_var := mul_le_mul_of_nonneg_left he_lo hlam_r_nn
                have hid_var :
                    (D2 : ℝ) * (2 * C2 * E_low + 2 * (C2 + lam) * (E_tail + (ψ_k' - pk0) ^ 2)) =
                      2 * ((gc.C2_u : ℝ) + (gc.lam_u : ℝ)) *
                        ((D : ℝ) * (E_low + E_tail + (ψ_k' - pk0) ^ 2)) -
                      2 * (gc.lam_u : ℝ) * ((D : ℝ) * E_low) := by
                  rw [hD2_eq]; dsimp [C2, lam]; field_simp [hD_r.ne']; ring
                rw [hid_var]; dsimp [var_d2_hi]; push_cast
                linarith only [hm1_var, hm2_var]
              -- Combine `0 < lhs_d2 - (rhs_base + var_d2_hi)`!
              set lhs1 : ℤ := (num1_lo * (if decide (0 ≤ num1_lo) then inv1_lo else inv1_hi)) / D
              set lhs2 : ℤ := (num2_lo * (if decide (0 ≤ num2_lo) then inv2_lo else inv2_hi)) / D
              set lhs3 : ℤ := gc.c_invM3 * (if decide (0 ≤ gc.c_invM3) then inv3_lo else inv3_hi)
              set lhs4 : ℤ := gc.c_invM4 * (if decide (0 ≤ gc.c_invM4) then inv4_lo else inv4_hi)
              set lhs6 : ℤ := gc.c_invM6 * (if decide (0 ≤ gc.c_invM6) then inv6_lo else inv6_hi)
              set lhs_d2 : ℤ := lhs1 + lhs2 + lhs3 + lhs4 + lhs6
              change 0 < lhs_d2 - (rhs_base + var_d2_hi) at hpos
              have hlt_int : rhs_base + var_d2_hi < lhs_d2 := by omega
              have hlt_r : ((rhs_base + var_d2_hi : ℤ) : ℝ) < (lhs_d2 : ℝ) := by
                exact_mod_cast hlt_int
              dsimp only [lhs_d2] at hlt_r
              push_cast at hlt_r
              dsimp only
              have hcomb_d2 :
                  (rhs_base : ℝ) +
                    (D2 : ℝ) * (2 * C2 * E_low + 2 * (C2 + lam) * (E_tail + (ψ_k' - pk0) ^ 2)) <
                  (D2 : ℝ) *
                    (num1 / M + num2 / M ^ 2 + ((gc.c_invM3 : ℝ) / (D : ℝ)) / M ^ 3 +
                      ((gc.c_invM4 : ℝ) / (D : ℝ)) / M ^ 4 +
                      ((gc.c_invM6 : ℝ) / (D : ℝ)) / M ^ 6) := by
                linarith only [hlt_r, hvar_le, hlhs1, hlhs2, hlhs3, hlhs4, hlhs6]
              have hdiv_d2 := div_lt_div_of_pos_right hcomb_d2 hD2_r
              have hsplit_lhs :
                  ((rhs_base : ℝ) +
                    (D2 : ℝ) * (2 * C2 * E_low + 2 * (C2 + lam) * (E_tail + (ψ_k' - pk0) ^ 2))) /
                    (D2 : ℝ) =
                  (rhs_base : ℝ) / (D2 : ℝ) +
                    (2 * C2 * E_low + 2 * (C2 + lam) * (E_tail + (ψ_k' - pk0) ^ 2)) := by
                field_simp [hD2_r.ne']
              rw [hsplit_lhs, mul_div_cancel_left₀ _ hD2_r.ne'] at hdiv_d2
              exact hdiv_d2

def boxUpdateLeftSigma (b : Box5Sigma) (coord : Nat) (mid : ℤ) : Option Box5Sigma :=
  match coord with
  | 0 => if decide (b.m_lo ≤ mid ∧ mid ≤ b.m_hi) then some { b with m_hi := mid } else none
  | 1 => if decide (b.e_lo ≤ mid ∧ mid ≤ b.e_hi) then some { b with e_hi := mid } else none
  | 2 => if decide (b.h_lo ≤ mid ∧ mid ≤ b.h_hi) then some { b with h_hi := mid } else none
  | 3 => if decide (b.p_lo ≤ mid ∧ mid ≤ b.p_hi) then some { b with p_hi := mid } else none
  | 4 => if decide (b.s_lo ≤ mid ∧ mid ≤ b.s_hi) then some { b with s_hi := mid } else none
  | _ => none

def boxUpdateRightSigma (b : Box5Sigma) (coord : Nat) (mid : ℤ) : Option Box5Sigma :=
  match coord with
  | 0 => if decide (b.m_lo ≤ mid ∧ mid ≤ b.m_hi) then some { b with m_lo := mid } else none
  | 1 => if decide (b.e_lo ≤ mid ∧ mid ≤ b.e_hi) then some { b with e_lo := mid } else none
  | 2 => if decide (b.h_lo ≤ mid ∧ mid ≤ b.h_hi) then some { b with h_lo := mid } else none
  | 3 => if decide (b.p_lo ≤ mid ∧ mid ≤ b.p_hi) then some { b with p_lo := mid } else none
  | 4 => if decide (b.s_lo ≤ mid ∧ mid ≤ b.s_hi) then some { b with s_lo := mid } else none
  | _ => none

private lemma boxUpdateSigma_cover {b bl br : Box5Sigma} {coord : Nat} {mid : ℤ}
    {M E_low h_k' ψ_k' σ' : ℝ}
    (hL : boxUpdateLeftSigma b coord mid = some bl)
    (hR : boxUpdateRightSigma b coord mid = some br)
    (hbox : InBox5Sigma b M E_low h_k' ψ_k' σ') :
    InBox5Sigma bl M E_low h_k' ψ_k' σ' ∨ InBox5Sigma br M E_low h_k' ψ_k' σ' := by
  rcases hbox with ⟨hm_gtD, he_nn, hm1, hm2, he1, he2, hh1, hh2, hp1, hp2, hs1, hs2⟩
  match coord with
  | 0 =>
      dsimp [boxUpdateLeftSigma, boxUpdateRightSigma] at hL hR
      by_cases hcond : b.m_lo ≤ mid ∧ mid ≤ b.m_hi
      · simp only [decide_eq_true hcond, ↓reduceIte, Option.some.injEq] at hL hR
        subst hL hR
        rcases le_total ((boxScaleD : ℝ) * M) (mid : ℝ) with hle | hge
        · exact Or.inl ⟨hm_gtD, he_nn, hm1, hle, he1, he2, hh1, hh2, hp1, hp2, hs1, hs2⟩
        · exact Or.inr ⟨lt_of_lt_of_le hm_gtD hcond.1, he_nn, hge, hm2, he1, he2, hh1, hh2,
            hp1, hp2, hs1, hs2⟩
      · simp [decide_eq_false hcond] at hL
  | 1 =>
      dsimp [boxUpdateLeftSigma, boxUpdateRightSigma] at hL hR
      by_cases hcond : b.e_lo ≤ mid ∧ mid ≤ b.e_hi
      · simp only [decide_eq_true hcond, ↓reduceIte, Option.some.injEq] at hL hR
        subst hL hR
        rcases le_total ((boxScaleD : ℝ) * E_low) (mid : ℝ) with hle | hge
        · exact Or.inl ⟨hm_gtD, he_nn, hm1, hm2, he1, hle, hh1, hh2, hp1, hp2, hs1, hs2⟩
        · exact Or.inr ⟨hm_gtD, le_trans he_nn hcond.1, hm1, hm2, hge, he2, hh1, hh2,
            hp1, hp2, hs1, hs2⟩
      · simp [decide_eq_false hcond] at hL
  | 2 =>
      dsimp [boxUpdateLeftSigma, boxUpdateRightSigma] at hL hR
      by_cases hcond : b.h_lo ≤ mid ∧ mid ≤ b.h_hi
      · simp only [decide_eq_true hcond, ↓reduceIte, Option.some.injEq] at hL hR
        subst hL hR
        rcases le_total ((boxScaleD : ℝ) * h_k') (mid : ℝ) with hle | hge
        · exact Or.inl ⟨hm_gtD, he_nn, hm1, hm2, he1, he2, hh1, hle, hp1, hp2, hs1, hs2⟩
        · exact Or.inr ⟨hm_gtD, he_nn, hm1, hm2, he1, he2, hge, hh2, hp1, hp2, hs1, hs2⟩
      · simp [decide_eq_false hcond] at hL
  | 3 =>
      dsimp [boxUpdateLeftSigma, boxUpdateRightSigma] at hL hR
      by_cases hcond : b.p_lo ≤ mid ∧ mid ≤ b.p_hi
      · simp only [decide_eq_true hcond, ↓reduceIte, Option.some.injEq] at hL hR
        subst hL hR
        rcases le_total ((boxScaleD : ℝ) * ψ_k') (mid : ℝ) with hle | hge
        · exact Or.inl ⟨hm_gtD, he_nn, hm1, hm2, he1, he2, hh1, hh2, hp1, hle, hs1, hs2⟩
        · exact Or.inr ⟨hm_gtD, he_nn, hm1, hm2, he1, he2, hh1, hh2, hge, hp2, hs1, hs2⟩
      · simp [decide_eq_false hcond] at hL
  | 4 =>
      dsimp [boxUpdateLeftSigma, boxUpdateRightSigma] at hL hR
      by_cases hcond : b.s_lo ≤ mid ∧ mid ≤ b.s_hi
      · simp only [decide_eq_true hcond, ↓reduceIte, Option.some.injEq] at hL hR
        subst hL hR
        rcases le_total ((boxScaleD : ℝ) * σ') (mid : ℝ) with hle | hge
        · exact Or.inl ⟨hm_gtD, he_nn, hm1, hm2, he1, he2, hh1, hh2, hp1, hp2, hs1, hle⟩
        · exact Or.inr ⟨hm_gtD, he_nn, hm1, hm2, he1, he2, hh1, hh2, hp1, hp2, hge, hs2⟩
      · simp [decide_eq_false hcond] at hL
  | _ + 5 => simp [boxUpdateLeftSigma] at hL

def checkLeafModesSigma (certs : Array GroupedCertSigma) (b : Box5Sigma) (aux : BoxAuxSigma)
    (hLb : ℤ) : Nat → List (Nat × ℤ × ℤ) → Bool
  | m_idx, [] => m_idx == 41
  | m_idx, (c_idx, tc, ts) :: rest =>
      if Nat.blt m_idx 41 then
        match certs[c_idx]? with
        | none => false
        | some gc =>
            if decide (0 < evalCertSigmaMarginD2 gc m_idx b aux hLb tc ts) then
              checkLeafModesSigma certs b aux hLb (m_idx + 1) rest
            else false
      else false

private lemma checkLeafModesSigma_get (certs : Array GroupedCertSigma) (b : Box5Sigma)
    (aux : BoxAuxSigma) (hLb : ℤ) :
    ∀ (start : Nat) (modes : List (Nat × ℤ × ℤ)),
      checkLeafModesSigma certs b aux hLb start modes = true →
      ∀ m_idx : Nat, start ≤ m_idx → m_idx < 41 →
        ∃ (c_idx : Nat) (gc : GroupedCertSigma) (tc ts : ℤ),
          certs[c_idx]? = some gc ∧
          0 < evalCertSigmaMarginD2 gc m_idx b aux hLb tc ts := by
  intro start modes
  induction modes generalizing start with
  | nil =>
      intro h m_idx hst hlt
      dsimp [checkLeafModesSigma] at h
      have h41 : start = 41 := beq_iff_eq.mp h
      omega
  | cons hd rest ih =>
      rcases hd with ⟨c_idx, tc, ts⟩
      intro h m_idx hst hlt
      dsimp [checkLeafModesSigma] at h
      by_cases hblt : Nat.blt start 41 = true
      · simp only [hblt, ↓reduceIte] at h
        cases hgc : certs[c_idx]? with
        | none => rw [hgc] at h; cases h
        | some gc =>
            rw [hgc] at h
            dsimp only at h
            by_cases hmpos : 0 < evalCertSigmaMarginD2 gc start b aux hLb tc ts
            · simp only [decide_eq_true hmpos, ↓reduceIte] at h
              rcases eq_or_lt_of_le hst with rfl | hgt
              · exact ⟨c_idx, gc, tc, ts, hgc, hmpos⟩
              · exact ih (start + 1) h m_idx (by omega) hlt
            · simp [decide_eq_false hmpos] at h
      · simp [hblt] at h

def checkBoxTreeSigmaAux (tree : BoxTreeSigma) (b : Box5Sigma) (a_i b_i : ℤ)
    (certs : Array GroupedCertSigma) : Bool :=
  match tree with
  | BoxTreeSigma.split coord mid left right =>
      match boxUpdateLeftSigma b coord mid, boxUpdateRightSigma b coord mid with
      | some bl, some br =>
          checkBoxTreeSigmaAux left bl a_i b_i certs &&
          checkBoxTreeSigmaAux right br a_i b_i certs
      | _, _ => false
  | BoxTreeSigma.infeasible reason =>
      match boxAuxSigma b a_i b_i with
      | Sum.inl r_act => r_act == reason
      | Sum.inr _ => false
  | BoxTreeSigma.infeasibleTan u_m rho_m =>
      if !(Nat.ble u_m.natAbs 1000) then false
      else
        match boxAuxSigma b a_i b_i with
        | Sum.inl _ => false
        | Sum.inr aux => decide (hTanBoxInt b u_m rho_m > aux.H_max)
  | BoxTreeSigma.cert u_m rho_m modes =>
      if !(Nat.ble u_m.natAbs 1000) then false
      else
        match boxAuxSigma b a_i b_i with
        | Sum.inl _ => false
        | Sum.inr aux =>
            let hLb : ℤ := max 0 (hTanBoxInt b u_m rho_m)
            checkLeafModesSigma certs b aux hLb 0 modes

def checkBoxTreeSigma (tree : BoxTreeSigma) (root : Box5Sigma) (a_i b_i : ℤ)
    (certs : Array GroupedCertSigma) : Bool :=
  certs.toList.all (fun gc ↦ checkGroupedCertMeta gc a_i b_i) &&
  checkBoxTreeSigmaAux tree root a_i b_i certs

/-- **Soundness of `checkBoxTreeSigma`**: for every feasible normalized state inside `root` and
every resonant mode `m_idx < 41`, some certificate `gc ∈ certs` certifies `CertifiesModeAt`. -/
theorem checkBoxTreeSigma_sound
    {tree : BoxTreeSigma} {root : Box5Sigma} {a_i b_i : ℤ} {certs : Array GroupedCertSigma}
    (htree : checkBoxTreeSigma tree root a_i b_i certs = true)
    {M E_low E_tail H_low W_low h_k' ψ_k' σ' : ℝ}
    (hroot : InBox5Sigma root M E_low h_k' ψ_k' σ')
    (hfeas : StateFeasibleSigma a_i b_i M E_low E_tail H_low W_low h_k' ψ_k' σ')
    {m_idx : Nat} (hm_idx : m_idx < 41) :
    ∃ (c_idx : Nat) (gc : GroupedCertSigma),
      certs[c_idx]? = some gc ∧
      CertifiesModeAt gc m_idx M E_low E_tail H_low h_k' ψ_k' σ' := by
  dsimp [checkBoxTreeSigma] at htree
  obtain ⟨hall_meta, haux_root⟩ := Bool.and_eq_true_iff.mp htree
  have hmeta_of : ∀ {c_idx : Nat} {gc : GroupedCertSigma},
      certs[c_idx]? = some gc → checkGroupedCertMeta gc a_i b_i = true := by
    intro c_idx gc hget
    have hmem : gc ∈ certs.toList := by
      have hlt : c_idx < certs.size := by
        by_contra hge
        have : certs[c_idx]? = none := Array.getElem?_eq_none (by omega)
        rw [this] at hget; cases hget
      rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
      subst hget
      exact Array.getElem_mem_toList hlt
    exact (List.all_eq_true.mp hall_meta) gc hmem
  -- Induct on `tree`:
  have hrec : ∀ (tr : BoxTreeSigma) (b : Box5Sigma),
      checkBoxTreeSigmaAux tr b a_i b_i certs = true →
      InBox5Sigma b M E_low h_k' ψ_k' σ' →
      ∃ (c_idx : Nat) (gc : GroupedCertSigma),
        certs[c_idx]? = some gc ∧
        CertifiesModeAt gc m_idx M E_low E_tail H_low h_k' ψ_k' σ' := by
    intro tr
    induction tr with
    | split coord mid left right ihl ihr =>
        intro b hchk hbox
        dsimp [checkBoxTreeSigmaAux] at hchk
        cases hL : boxUpdateLeftSigma b coord mid with
        | none => rw [hL] at hchk; cases hchk
        | some bl =>
            rw [hL] at hchk
            cases hR : boxUpdateRightSigma b coord mid with
            | none => rw [hR] at hchk; cases hchk
            | some br =>
                rw [hR] at hchk
                dsimp only at hchk
                obtain ⟨hchkL, hchkR⟩ := Bool.and_eq_true_iff.mp hchk
                rcases boxUpdateSigma_cover hL hR hbox with hboxL | hboxR
                · exact ihl bl hchkL hboxL
                · exact ihr br hchkR hboxR
    | infeasible reason =>
        intro b hchk hbox
        obtain ⟨aux, haux_eq, _⟩ := boxAuxSigma_sound hbox hfeas
        dsimp [checkBoxTreeSigmaAux] at hchk
        rw [haux_eq] at hchk; cases hchk
    | infeasibleTan u_m rho_m =>
        intro b hchk hbox
        dsimp [checkBoxTreeSigmaAux] at hchk
        by_cases hum : Nat.ble u_m.natAbs 1000 = true
        · simp only [hum, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          obtain ⟨aux, haux_eq, _, _, _, _, hH_max, _⟩ := boxAuxSigma_sound hbox hfeas
          rw [haux_eq] at hchk; dsimp only at hchk
          have hgt : hTanBoxInt b u_m rho_m > aux.H_max := of_decide_eq_true hchk
          have htan := hTanBoxInt_le_H_low hbox hfeas (Nat.le_of_ble_eq_true hum) rho_m
          have hgt_r : (aux.H_max : ℝ) < ((hTanBoxInt b u_m rho_m : ℤ) : ℝ) := by
            exact_mod_cast hgt
          linarith
        · simp [hum] at hchk
    | cert u_m rho_m modes =>
        intro b hchk hbox
        dsimp [checkBoxTreeSigmaAux] at hchk
        by_cases hum : Nat.ble u_m.natAbs 1000 = true
        · simp only [hum, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          obtain ⟨aux, haux_eq, hebud, _, _, hm2_hi, _, _⟩ := boxAuxSigma_sound hbox hfeas
          rw [haux_eq] at hchk; dsimp only at hchk
          set hLb : ℤ := max 0 (hTanBoxInt b u_m rho_m)
          obtain ⟨c_idx, gc, tc, ts, hget, hmpos⟩ :=
            checkLeafModesSigma_get certs b aux hLb 0 modes hchk m_idx (Nat.zero_le _) hm_idx
          have htan := hTanBoxInt_le_H_low hbox hfeas (Nat.le_of_ble_eq_true hum) rho_m
          have hhLb_le : (hLb : ℝ) ≤ (boxScaleD : ℝ) * H_low := by
            dsimp [hLb]; rw [Int.cast_max, Int.cast_zero]
            exact max_le (mul_nonneg (by norm_num [boxScaleD]) hfeas.hH_low_nn) htan
          exact ⟨c_idx, gc, hget, evalCertSigmaMarginD2_sound (hmeta_of hget) hbox hfeas
            hebud hm2_hi hhLb_le hmpos⟩
        · simp [hum] at hchk
  exact hrec tree root haux_root hroot


/-! ### Subsection 6B: Certificate Compiler (`FullCertData` → `GroupedCertSigma`) & Soundness -/

/-- Integer parity sign `(-1)^e ∈ {1, -1}` matching Python's `-1 if (e & 1) else 1`. -/
def paritySgn (e : ℤ) : ℤ :=
  if e % 2 == 0 then 1 else -1

private lemma paritySgn_sq (e : ℤ) : ((paritySgn e : ℤ) : ℝ) ^ 2 = 1 := by
  dsimp [paritySgn]
  by_cases h : (e % 2 == 0) = true
  · simp [h]
  · simp [h]

private lemma paritySgn_abs (e : ℤ) : |((paritySgn e : ℤ) : ℝ)| = 1 := by
  dsimp [paritySgn]
  by_cases h : (e % 2 == 0) = true
  · simp [h]
  · simp [h]

private lemma cos_int_mul_pi (e : ℤ) :
    Real.cos ((e : ℝ) * Real.pi) = ((paritySgn e : ℤ) : ℝ) := by
  have hdiv : 2 * (e / 2) + e % 2 = e := Int.mul_ediv_add_emod e 2
  have hmod : e % 2 = 0 ∨ e % 2 = 1 := by
    have h0 : 0 ≤ e % 2 := Int.emod_nonneg e (by decide)
    have h1 : e % 2 < 2 := Int.emod_lt_of_pos e (by decide)
    omega
  dsimp [paritySgn]
  rcases hmod with hm0 | hm1
  · have he : (e : ℝ) * Real.pi = ((e / 2 : ℤ) : ℝ) * (2 * Real.pi) := by
      have : e = 2 * (e / 2) := by omega
      conv_lhs => rw [this]
      push_cast; ring
    rw [hm0, show ((0 : ℤ) == 0) = true by rfl]
    simp only [↓reduceIte, Int.cast_one]
    rw [he, Real.cos_int_mul_two_pi]
  · have he : (e : ℝ) * Real.pi = ((e / 2 : ℤ) : ℝ) * (2 * Real.pi) + Real.pi := by
      have : e = 2 * (e / 2) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    have hsin2 : Real.sin (((e / 2 : ℤ) : ℝ) * (2 * Real.pi)) = 0 := by
      have : ((e / 2 : ℤ) : ℝ) * (2 * Real.pi) = (((2 * (e / 2) : ℤ) : ℝ)) * Real.pi := by
        push_cast; ring
      rw [this, Real.sin_int_mul_pi]
    rw [hm1, show ((1 : ℤ) == 0) = false by rfl]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one]
    rw [he, Real.cos_add, Real.cos_int_mul_two_pi, hsin2, Real.cos_pi, Real.sin_pi]
    ring

private lemma cos_add_int_mul_pi (x : ℝ) (e : ℤ) :
    Real.cos (x + (e : ℝ) * Real.pi) = ((paritySgn e : ℤ) : ℝ) * Real.cos x := by
  rw [Real.cos_add, cos_int_mul_pi, Real.sin_int_mul_pi]; ring

private lemma sin_add_int_mul_pi (x : ℝ) (e : ℤ) :
    Real.sin (x + (e : ℝ) * Real.pi) = ((paritySgn e : ℤ) : ℝ) * Real.sin x := by
  rw [Real.sin_add, cos_int_mul_pi, Real.sin_int_mul_pi]; ring

private lemma paritySgn_neg (e : ℤ) : paritySgn (-e) = paritySgn e := by
  have h1 := cos_int_mul_pi (-e)
  have h2 := cos_int_mul_pi e
  rw [Int.cast_neg, neg_mul, Real.cos_neg, h2] at h1
  exact_mod_cast h1.symm

private lemma paritySgn_add (a b : ℤ) : paritySgn (a + b) = paritySgn a * paritySgn b := by
  have h1 := cos_int_mul_pi (a + b)
  rw [Int.cast_add, add_mul, cos_add_int_mul_pi, cos_int_mul_pi, mul_comm, ← Int.cast_mul] at h1
  exact_mod_cast h1.symm

/-- The 10 low-order resonant slopes `(p, q)` with `p / q > 2`, `q ≤ 3`, `p ≤ 8`, `gcd(p, q) = 1`. -/
def tenSlopes : Array (Nat × Nat) :=
  #[(3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (5, 2), (7, 2), (7, 3), (8, 3)]

/-- Resonant label `(p, q, a0, b0)` for `1 ≤ mode_m ≤ 40` (`none` for `mode_m = 0` or `≥ 41`). -/
def modeLabel (mode_m : Nat) : Option (Nat × Nat × Nat × Nat) :=
  if mode_m == 0 || !(Nat.ble mode_m 40) then none
  else
    let j := mode_m - 1
    let s_idx := j / 4
    let ab := j % 4
    match tenSlopes[s_idx]? with
    | none => none
    | some (p, q) => some (p, q, ab / 2, ab % 2)

def findSlopeIdx (p q : Nat) : Nat → List (Nat × Nat) → Option Nat
  | _, [] => none
  | idx, (ps, qs) :: rest =>
      if p == ps && q == qs then some idx
      else findSlopeIdx p q (idx + 1) rest

/-- Active resonant mode index in `0..40` for degree `d`, gap `k`, and endpoint parities `a0, b0 ∈ {0, 1}`. -/
def activeResonantMode (d k a0 b0 : Nat) : Nat :=
  let g := Nat.gcd d k
  let p := d / g
  let q := k / g
  let a0' := a0 % 2
  let b0' := b0 % 2
  match findSlopeIdx p q 0 tenSlopes.toList with
  | none => 0
  | some idx => 1 + 4 * idx + 2 * a0' + b0'

private lemma findSlopeIdx_lt (p q : Nat) :
    ∀ (idx : Nat) (xs : List (Nat × Nat)) {r : Nat},
      findSlopeIdx p q idx xs = some r → r < idx + xs.length
  | _, [], _, h => by simp [findSlopeIdx] at h
  | idx, (ps, qs) :: rest, r, h => by
      dsimp [findSlopeIdx] at h
      by_cases hc : (p == ps && q == qs) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h
        subst h; simp
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        have hih := findSlopeIdx_lt p q (idx + 1) rest h
        simp at hih ⊢; omega

lemma activeResonantMode_lt_41 (d k a0 b0 : Nat) :
    activeResonantMode d k a0 b0 < 41 := by
  simp only [activeResonantMode]
  have ha : a0 % 2 < 2 := Nat.mod_lt _ (by decide)
  have hb : b0 % 2 < 2 := Nat.mod_lt _ (by decide)
  split
  · omega
  · next idx hf =>
      have hlt := findSlopeIdx_lt _ _ 0 tenSlopes.toList hf
      have hlen : tenSlopes.toList.length = 10 := by decide
      omega

/-- The 52 `(m, n, isSin)` specifications of the linear phase-cancellation basis `G(α, β)`. -/
def gSpecs : List (ℤ × ℤ × Bool) :=
  [(2, 0, false), (2, 0, true), (3, 0, false), (3, 0, true), (4, 0, false), (4, 0, true),
   (-4, 1, false), (-4, 1, true), (-3, 1, false), (-3, 1, true), (-2, 1, false), (-2, 1, true),
   (-1, 1, false), (-1, 1, true), (0, 1, false), (0, 1, true), (1, 1, false), (1, 1, true),
   (-4, 2, false), (-4, 2, true), (-3, 2, false), (-3, 2, true), (-2, 2, false), (-2, 2, true),
   (-1, 2, false), (-1, 2, true), (0, 2, false), (0, 2, true), (1, 2, false), (1, 2, true),
   (2, 2, false), (2, 2, true), (3, 2, false), (3, 2, true),
   (-4, 3, false), (-4, 3, true), (-3, 3, false), (-3, 3, true), (-2, 3, false), (-2, 3, true),
   (-1, 3, false), (-1, 3, true), (0, 3, false), (0, 3, true), (1, 3, false), (1, 3, true),
   (2, 3, false), (2, 3, true), (3, 3, false), (3, 3, true), (4, 3, false), (4, 3, true)]

noncomputable def evalGSpec (sp : ℤ × ℤ × Bool) (α β : ℝ) : ℝ :=
  let (m, n, isSin) := sp
  let ω : ℝ := (m : ℝ) * α - (n : ℝ) * β
  if isSin then Real.sin ω else Real.cos ω

noncomputable def evalGList : List ℤ → List (ℤ × ℤ × Bool) → ℝ → ℝ → ℝ
  | gk :: grest, sp :: srest, α, β =>
      ((gk : ℝ) / 10000) * evalGSpec sp α β + evalGList grest srest α β
  | _, _, _, _ => 0

def sumIntNatAbs : List ℤ → ℤ
  | [] => 0
  | x :: xs => (x.natAbs : ℤ) + sumIntNatAbs xs

private lemma sumIntNatAbs_nonneg : ∀ (xs : List ℤ), 0 ≤ sumIntNatAbs xs
  | [] => le_refl 0
  | x :: xs => add_nonneg (Nat.cast_nonneg x.natAbs) (sumIntNatAbs_nonneg xs)

private lemma abs_evalGList_le :
    ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)) (α β : ℝ),
      |evalGList gs sps α β| ≤ (sumIntNatAbs gs : ℝ) / 10000
  | [], _, _, _ => by simp [evalGList, sumIntNatAbs]
  | g :: gs, [], _, _ => by
      dsimp [evalGList]
      rw [abs_zero]
      have hnn : (0 : ℝ) ≤ (sumIntNatAbs (g :: gs) : ℝ) := by
        exact_mod_cast sumIntNatAbs_nonneg (g :: gs)
      exact div_nonneg hnn (by norm_num)
  | g :: gs, sp :: sps, α, β => by
      dsimp [evalGList]
      have hsp : |evalGSpec sp α β| ≤ 1 := by
        rcases sp with ⟨m, n, isSin⟩
        dsimp [evalGSpec]
        cases isSin <;> [exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _]
      have hih := abs_evalGList_le gs sps α β
      have hg_abs : |(g : ℝ)| = ((g.natAbs : ℤ) : ℝ) := by
        have : |g| = (g.natAbs : ℤ) := Int.abs_eq_natAbs g
        exact_mod_cast this
      have hterm : |((g : ℝ) / 10000) * evalGSpec sp α β| ≤ ((g.natAbs : ℤ) : ℝ) / 10000 := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10000), hg_abs]
        exact mul_le_of_le_one_right (div_nonneg (Nat.cast_nonneg _) (by norm_num)) hsp
      have hsum_eq : (sumIntNatAbs (g :: gs) : ℝ) / 10000 =
          ((g.natAbs : ℤ) : ℝ) / 10000 + (sumIntNatAbs gs : ℝ) / 10000 := by
        dsimp [sumIntNatAbs]; push_cast; ring
      rw [hsum_eq]
      exact (abs_add_le _ _).trans (add_le_add hterm hih)

/-- The 85 exact `10⁶`-scaled `(n_phi, [(re6, im6, ma, ng)])` harmonic basis specifications of `F`. -/
def fBasisSpecs (ca0_m cb0_m : ℤ) : List (ℤ × List (ℤ × ℤ × ℤ × ℤ)) :=
  let M6 : ℤ := 1000000
  let Zm (m : ℤ) : List (ℤ × ℤ × ℤ) := [(M6, -(m + 1), 0), (ca0_m * 1000, -m, 0)]
  let orient4 (zs : List (ℤ × ℤ × ℤ)) : List (List (ℤ × ℤ × ℤ × ℤ)) :=
    [zs.map (fun (c, ma, ng) ↦ (c, 0, ma, ng)),
     zs.map (fun (c, ma, ng) ↦ (-c, 0, ma, ng)),
     zs.map (fun (c, ma, ng) ↦ (0, -c, ma, ng)),
     zs.map (fun (c, ma, ng) ↦ (0, c, ma, ng))]
  let Zsch : List (ℤ × ℤ × ℤ) :=
    [(M6 + ca0_m * cb0_m, 0, -1), (ca0_m * 1000, 1, -1), (cb0_m * 1000, -1, -1)]
  let n0 : List (List (ℤ × ℤ × ℤ × ℤ)) :=
    ([0, 1, -1, -2, -3, -4] : List ℤ).map (fun ma ↦ [(M6, 0, ma, -1)]) ++
    ([[(M6, 0, 0, -2)]] ++ ([1, 2, 3, 4] : List ℤ).map (fun m ↦ [(M6, 0, -m, -2)])) ++
    ([[(M6, 0, 0, -3)]] ++ ([1, 2, 3, 4] : List ℤ).map (fun m ↦ [(M6, 0, -m, -3)]))
  let n1 : List (List (ℤ × ℤ × ℤ × ℤ)) :=
    [[(M6, 0, 0, 0)], [(M6, 0, -1, 0)]] ++
    ([1, 2, 3, 4] : List ℤ).map (fun m ↦ [(M6, 0, m, 0)]) ++
    [[(M6, 0, 0, -1)], [(M6, 0, 1, -1)]] ++
    ([1, 2, 3, 4] : List ℤ).map (fun m ↦ [(M6, 0, -m, -1)]) ++
    [[(M6, 0, 0, 1)], [(M6, 0, 0, -2)], [(M6, 0, -1, 1), (-M6, 0, 1, -2)]] ++
    (([1, 2, 3] : List ℤ).flatMap (fun m ↦ [[(M6, 0, m, 1)], [(M6, 0, -m, -2)]])) ++
    orient4 (Zm 1) ++ orient4 (Zm 2) ++ orient4 (Zm 3)
  let n2 : List (List (ℤ × ℤ × ℤ × ℤ)) :=
    [[(M6, 0, 0, 0)], [(M6, 0, -1, 0)]] ++
    ([1, 2, 3, 4] : List ℤ).map (fun m ↦ [(M6, 0, m, 0)]) ++
    [[(M6, 0, 0, -2)], [(M6, 0, 1, -2)]] ++
    ([1, 2, 3, 4] : List ℤ).map (fun m ↦ [(M6, 0, -m, -2)]) ++
    [[(M6, 0, 0, 1)], [(M6, 0, 0, -3)], [(M6, 0, -1, 1), (-M6, 0, 1, -3)]] ++
    (([1, 2, 3] : List ℤ).flatMap (fun m ↦ [[(M6, 0, m, 1)], [(M6, 0, -m, -3)]])) ++
    orient4 Zsch
  let n3 : List (List (ℤ × ℤ × ℤ × ℤ)) :=
    [[(M6, 0, 0, 0)], [(M6, 0, 0, -3)], [(M6, 0, -1, 0), (-M6, 0, 1, -3)]] ++
    (([1, 2, 3, 4] : List ℤ).flatMap (fun m ↦ [[(M6, 0, m, 0)], [(M6, 0, -m, -3)]]))
  n0.map (0, ·) ++ n1.map (1, ·) ++ n2.map (2, ·) ++ n3.map (3, ·)

def buildFExactS2Aux : List ℤ → List (ℤ × List (ℤ × ℤ × ℤ × ℤ)) → ℤ × List Trig3Term →
    ℤ × List Trig3Term
  | ck :: crest, (np_, tlist) :: srest, st =>
      let st' :=
        if ck == 0 then st
        else
          tlist.foldl (fun acc (re6, im6, ma, ng) ↦
            trig3AddTerm acc ma ng np_ (ck * re6 * 576) (-ck * im6 * 576)) st
      buildFExactS2Aux crest srest st'
  | _, _, st => st

/-- Build the exact `S²`-scaled canonical 3D trigonometric polynomial of `F(α, γ, φ)`. -/
def buildFExactS2 (ca0_m cb0_m : ℤ) (cn_k : List ℤ) : ℤ × List Trig3Term :=
  buildFExactS2Aux cn_k (fBasisSpecs ca0_m cb0_m) (0, [])

/-- Exact `S²`-scaled Fourier expansions of `K_U * trigOddApprox`, `K_U * trigOddErr`,
`K_U² * trigQuadMinorant`, and `dcLocalizer`. -/
def trigEnvT1 (K_U : ℤ) : List (ℤ × ℤ) :=
  [(1, K_U * 75 * (sosScaleS2 / 64)),
   (3, -K_U * 25 * (sosScaleS2 / 384)),
   (5, K_U * 3 * (sosScaleS2 / 640))]

def trigEnvE1 (K_U : ℤ) : List (ℤ × ℤ) :=
  [(0, K_U * 55 * (sosScaleS2 / 24)),
   (1, -K_U * 86 * (sosScaleS2 / 24)),
   (2, K_U * 40 * (sosScaleS2 / 24)),
   (3, -K_U * 10 * (sosScaleS2 / 24)),
   (4, K_U * 1 * (sosScaleS2 / 24))]

def trigEnvQ2 (K_U : ℤ) : List (ℤ × ℤ) :=
  let K2 := K_U * K_U
  [(0, K2 * 5 * (sosScaleS2 / 2)),
   (1, -K2 * 8 * (sosScaleS2 / 3)),
   (2, K2 * (sosScaleS2 / 6))]

def trigEnvDC : List (ℤ × ℤ) :=
  [(0, -65 * (sosScaleS2 / 32)),
   (1, 223 * (sosScaleS2 / 64)),
   (2, -67 * (sosScaleS2 / 32)),
   (3, 49 * (sosScaleS2 / 64)),
   (4, -1 * (sosScaleS2 / 8))]

def bucketAddInt (k : ℤ) (v : ℤ) : List (ℤ × ℤ) → List (ℤ × ℤ)
  | [] => [(k, v)]
  | (k0, v0) :: rest =>
      if k == k0 then (k0, v0 + v) :: rest
      else (k0, v0) :: bucketAddInt k v rest

def exactN2gBucketsAux (p q a0 b0 : ℤ) : List ℤ → List (ℤ × ℤ × Bool) → List (ℤ × ℤ) →
    List (ℤ × ℤ)
  | gk :: grest, (m, n, isSin) :: srest, acc =>
      let acc' :=
        if isSin && !(gk == 0) then
          if n == 0 then bucketAddInt (m * q) (paritySgn (m * a0) * gk) acc
          else bucketAddInt (n * p - m * q) (-paritySgn (m * a0 + n * b0) * gk) acc
        else acc
      exactN2gBucketsAux p q a0 b0 grest srest acc'
  | _, _, acc => acc

/-- Exact `10⁸`-scaled numerator of `2 ‖G_odd‖_{L²}²` for resonant mode `mode_m < 41`. -/
def exactN2gNumK2 (mode_m : Nat) (gc_k : List ℤ) : ℤ :=
  if mode_m == 0 then
    (gc_k.map (fun x ↦ x * x)).sum
  else
    match modeLabel mode_m with
    | none => (gc_k.map (fun x ↦ x * x)).sum
    | some (p, q, a0, b0) =>
        let bkts := exactN2gBucketsAux (p : ℤ) (q : ℤ) (a0 : ℤ) (b0 : ℤ) gc_k gSpecs []
        (bkts.map (fun (_, v) ↦ v * v)).sum

/-- Ceiling conversion of `(U_s2 / S²) + (n2g_k2 / (8 * lam_k * 10⁴))` to `D² = 10¹²` scale. -/
def rhsD2Ceil (u_s2 n2g_k2 lam_k : ℤ) : ℤ :=
  let u_d2 := (25 * u_s2 + 143) / 144
  let g_d2 := (100000000 * n2g_k2 + 8 * lam_k - 1) / (8 * lam_k)
  u_d2 + g_d2

/-- Full uncompiled SOS certificate (Stage A + Stage B + tail parameters + packed SOS blobs). -/
structure FullCertData where
  is1d : Bool
  mode_m : Nat
  mw_th : Nat
  mp_th : Nat
  a_i : ℤ
  b_i : ℤ
  pk0_m : ℤ
  ca0_m : ℤ
  cb0_m : ℤ
  cn_k : List ℤ
  gc_k : List ℤ
  C2_k : ℤ
  lam_k : ℤ
  K_U : Nat
  cloc_d : ℤ
  w0_s2 : ℤ
  w_terms : List (ℤ × ℤ × ℤ × ℤ)
  p0_s2 : ℤ
  p_terms : List (ℤ × ℤ × ℤ × ℤ)
  blobs_A : List ℕ
  blobs_B : List ℕ

/-- Build `GroupedCertSigma` from validated `(qcert, rhs_41)` while checking Schur sign constraints. -/
def buildGroupedCertSigma (a_i b_i pk0_m ca0_m cb0_m C2_k lam_k : ℤ)
    (cn_k : List ℤ) (rhs_41 : Array (Option ℤ)) : Option GroupedCertSigma :=
  if !(cn_k.length == 85) then none
  else
    let arr := cn_k.toArray
    let okSch :=
      (List.range 12).all (fun i ↦ decide (0 ≤ arr[37 + i]!)) &&
      (List.range 4).all (fun i ↦ decide (0 ≤ arr[70 + i]!))
    if !okSch then none
    else
      let cu (i : Nat) : ℤ := arr[i]! * 100
      let ab_d : ℤ := a_i - b_i
      let c_sh_tot : ℤ := ((List.range 12).map (fun i ↦ cu (37 + i))).sum
      some {
        a_i := a_i
        b_i := b_i
        pk0_u := pk0_m * 1000
        ca0_u := ca0_m * 1000
        cb0_u := cb0_m * 1000
        C2_u := C2_k * 100
        lam_u := lam_k * 100
        c_invM1 := cu 16 + cu 22
        c_invM2 := cu 0 + cu 49 + cu 50 * ab_d + cu 55 - cu 56 * ab_d
        c_invM3 := cu 28 + cu 29 + cu 30 * ab_d + cu 74 + cu 75 + cu 76 * (3 * ab_d)
        c_invM4 := cu 6 + cu 61 + cu 62 + cu 63 * (2 * ab_d)
        c_invM6 := cu 11
        c_hka := cu 17
        c_hkb := cu 23
        c_Phik := cu 1 + cu 50 + cu 56
        c_sch_lb := cu 70
        c_sch_ub := cu 71
        c_sch_rad_tot := cu 70 + cu 71 + cu 72 + cu 73
        c_sch_shift_tot := c_sh_tot
        rhs_41_d2 := rhs_41
      }

def buildB1Terms2D : List ℤ → List (ℤ × ℤ × Bool) → ℤ × List Trig3Term → ℤ × List Trig3Term
  | gk :: grest, (m, n, isSin) :: srest, acc =>
      let acc' :=
        if gk == 0 then acc
        else if isSin then trig3AddTerm acc m (-n) 0 0 (-gk * 1000)
        else trig3AddTerm acc m (-n) 0 (-gk * 1000) 0
      buildB1Terms2D grest srest acc'
  | _, _, acc => acc

def addPhi0Terms2D (pk0_m : ℤ) : List ℤ → List (ℤ × ℤ × Bool) → ℤ × List Trig3Term →
    ℤ × List Trig3Term
  | gk :: grest, (m, n, isSin) :: srest, acc =>
      let acc' :=
        if gk == 0 then acc
        else
          let cg : ℤ := 2 * pk0_m * gk * 288000
          if isSin then
            let a1 := trig3AddTerm acc (1 - m) n 0 cg 0
            trig3AddTerm a1 (1 + m) (-n) 0 (-cg) 0
          else
            let a1 := trig3AddTerm acc (1 + m) (-n) 0 0 cg
            trig3AddTerm a1 (1 - m) n 0 0 cg
      addPhi0Terms2D pk0_m grest srest acc'
  | _, _, acc => acc

def buildB1Terms1D (p q a0 b0 : ℤ) : List ℤ → List (ℤ × ℤ × Bool) → ℤ × List Trig3Term →
    ℤ × List Trig3Term
  | gk :: grest, (m, n, isSin) :: srest, acc =>
      let acc' :=
        if gk == 0 then acc
        else
          let sgn := paritySgn (m * a0 - n * b0)
          let fr := m * q - n * p
          if isSin then trig3AddTerm acc fr 0 0 0 (-gk * 1000 * sgn)
          else trig3AddTerm acc fr 0 0 (-gk * 1000 * sgn) 0
      buildB1Terms1D p q a0 b0 grest srest acc'
  | _, _, acc => acc

def addPhi0Terms1D (p q a0 b0 s_al : ℤ) : List ℤ → List (ℤ × ℤ × Bool) →
    ℤ × List Trig3Term → ℤ × List Trig3Term
  | gk :: grest, (m, n, isSin) :: srest, acc =>
      let acc' :=
        if gk == 0 then acc
        else
          let sgn := paritySgn (m * a0 - n * b0)
          let fr := m * q - n * p
          let cg : ℤ := gk * sgn * s_al * 288000
          if isSin then
            let a1 := trig3AddTerm acc (q - fr) 0 0 cg 0
            trig3AddTerm a1 (q + fr) 0 0 (-cg) 0
          else
            let a1 := trig3AddTerm acc (q + fr) 0 0 0 cg
            trig3AddTerm a1 (q - fr) 0 0 0 cg
      addPhi0Terms1D p q a0 b0 s_al grest srest acc'
  | _, _, acc => acc

/-- Frequency-range check on `fc.p_terms` ensuring non-zero bounded 2D modes (`|ma| ≤ 8`, `|nb| ≤ 4`,
`(ma, nb) ≠ (0, 0)`) or strictly positive 1D modes (`0 < mt`). -/
def checkPTermsRange (fc : FullCertData) : Bool :=
  if !fc.is1d then
    fc.p_terms.all (fun (ma, nb, _, _) ↦
      (ma != 0 || nb != 0) && Nat.ble ma.natAbs 8 && Nat.ble nb.natAbs 4)
  else
    fc.p_terms.all (fun (mt, _, _, _) ↦ decide (0 < mt))

/-- Pure-kernel compiler verifying Stage A SOS, Stage B SOS, tail monotonicity, and Schur signs
of `fc : FullCertData`, returning `some gc` on success. -/
def compileFullCert (fc : FullCertData) : Option GroupedCertSigma :=
  if !(fc.cn_k.length == 85 && fc.gc_k.length == 52 &&
       decide (0 < fc.C2_k) && decide (0 < fc.lam_k) &&
       decide (0 ≤ fc.cloc_d) && fc.K_U % 2 == 0 && decide (2 ≤ fc.K_U) &&
       checkPTermsRange fc) then
    none
  else
    let (f0, f_poly) := buildFExactS2 fc.ca0_m fc.cb0_m fc.cn_k
    let u0_int : ℤ := (((3 * fc.K_U) / 2 : Nat) : ℤ)
    let KU_z : ℤ := (fc.K_U : ℤ)
    let T1 := trigEnvT1 KU_z
    let E1 := trigEnvE1 KU_z
    let Q2 := trigEnvQ2 KU_z
    let DC := trigEnvDC
    let W_l1_s2 : ℤ :=
      (fc.w0_s2.natAbs : ℤ) +
        (fc.w_terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
    let Phi0_ub_s2 : ℤ :=
      (2 * (fc.pk0_m.natAbs : ℤ) * sumIntNatAbs fc.gc_k) * 576000 +
        (4 * fc.C2_k * fc.pk0_m * fc.pk0_m) * 576
    let p_osc_l1_s2 : ℤ :=
      (fc.p_terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
    if !fc.is1d then
      let stA1 := fc.w_terms.foldl (fun acc (ma, ng, ac, bs) ↦
        trig3AddTerm acc ma ng 0 ac bs) (fc.w0_s2 - f0, [])
      let stA := f_poly.foldl (fun acc (da, db, dc, ac, bs) ↦
        trig3AddTerm acc da db dc (-ac) (-bs)) stA1
      if !(checkTrig3Kron 7 3 3 stA.1 stA.2 fc.blobs_A) then none
      else
        let B1_ub_e7 : ℤ := 1000 * sumIntNatAbs fc.gc_k + 4 * fc.C2_k * (fc.pk0_m.natAbs : ℤ)
        let tail_s2 : ℤ :=
          W_l1_s2 + B1_ub_e7 * u0_int * 576000 -
            fc.C2_k * (u0_int * u0_int) * 576000000 + Phi0_ub_s2
        if !(decide (B1_ub_e7 ≤ 2 * u0_int * fc.C2_k * 1000) &&
             decide (tail_s2 ≤ fc.p0_s2 - p_osc_l1_s2)) then
          none
        else
          let hb0 : ℤ × List Trig3Term :=
            (fc.w0_s2 - 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576, [])
          let hb1 := fc.w_terms.foldl (fun acc (ma, ng, ac, bs) ↦
            trig3AddTerm acc ma ng (ng * KU_z) ac bs) hb0
          let b1_st := trig3AddTerm (buildB1Terms2D fc.gc_k gSpecs (0, []))
            1 0 0 0 (4 * fc.C2_k * fc.pk0_m)
          let hb2 := b1_st.2.foldl (fun acc (da, db, _, ac7, bs7) ↦
            T1.foldl (fun acc2 (kp, cp_s2) ↦
              let unit := cp_s2 / 20000000
              let a1 := trig3AddTerm acc2 da db kp (-bs7 * unit) (ac7 * unit)
              trig3AddTerm a1 da db (-kp) (bs7 * unit) (-ac7 * unit)) acc) hb1
          let hb3 := E1.foldl (fun acc (kp, cp_s2) ↦
            trig3AddTerm acc 0 0 kp (B1_ub_e7 * (cp_s2 / 10000000)) 0) hb2
          let hb4 := Q2.foldl (fun acc (kp, cp_s2) ↦
            trig3AddTerm acc 0 0 kp (-fc.C2_k * (cp_s2 / 10000)) 0) hb3
          let hb5 := trig3AddTerm hb4 2 0 0 (2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576) 0
          let hb6 := addPhi0Terms2D fc.pk0_m fc.gc_k gSpecs hb5
          let hb :=
            if decide (0 < fc.cloc_d) then
              DC.foldl (fun acc (kp, cp_s2) ↦
                trig3AddTerm acc 0 0 kp (fc.cloc_d * (cp_s2 / 10)) 0) hb6
            else hb6
          let stB1 := fc.p_terms.foldl (fun acc (ma, nb, ac, bs) ↦
            trig3AddTerm acc ma nb 0 ac bs) (fc.p0_s2 - hb.1, [])
          let stB := hb.2.foldl (fun acc (d1, d2, d3, ac, bs) ↦
            trig3AddTerm acc d1 d2 d3 (-ac) (-bs)) stB1
          if !(checkTrig3Kron 8 4 (3 * fc.K_U) stB.1 stB.2 fc.blobs_B) then none
          else
            let rhsList : List (Option ℤ) := (List.range 41).map (fun mm ↦
              let u_m_s2 : ℤ :=
                if mm == 0 then fc.p0_s2
                else
                  match modeLabel mm with
                  | none => fc.p0_s2
                  | some (pm, qm, a0m, b0m) =>
                      fc.p0_s2 + (fc.p_terms.foldl (fun s (ma, nb, ac_p, _) ↦
                        if ma * (qm : ℤ) + nb * (pm : ℤ) == 0 then
                          s + paritySgn (ma * (a0m : ℤ) + nb * (b0m : ℤ)) * ac_p
                        else s) 0)
              some (rhsD2Ceil u_m_s2 (exactN2gNumK2 mm fc.gc_k) fc.lam_k))
            buildGroupedCertSigma fc.a_i fc.b_i fc.pk0_m fc.ca0_m fc.cb0_m
              fc.C2_k fc.lam_k fc.cn_k rhsList.toArray
    else
      match modeLabel fc.mode_m with
      | none => none
      | some (p_n, q_n, a0_n, b0_n) =>
          let p : ℤ := (p_n : ℤ)
          let q : ℤ := (q_n : ℤ)
          let a0 : ℤ := (a0_n : ℤ)
          let b0 : ℤ := (b0_n : ℤ)
          let f1 := f_poly.foldl (fun acc (ma, ng, np_, ac_f, bs_f) ↦
            let sgn := paritySgn (ma * a0)
            trig3AddTerm acc (ma * q) ng np_ (ac_f * sgn) (bs_f * sgn)) (f0, [])
          let stA1 := fc.w_terms.foldl (fun acc (mt, ng, ac, bs) ↦
            trig3AddTerm acc mt ng 0 ac bs) (fc.w0_s2 - f1.1, [])
          let stA := f1.2.foldl (fun acc (da, db, dc, ac, bs) ↦
            trig3AddTerm acc da db dc (-ac) (-bs)) stA1
          if !(checkTrig3Kron fc.mw_th 3 3 stA.1 stA.2 fc.blobs_A) then none
          else
            let b1_st := trig3AddTerm (buildB1Terms1D p q a0 b0 fc.gc_k gSpecs (0, []))
              q 0 0 0 (4 * fc.C2_k * fc.pk0_m * paritySgn a0)
            let B1_ub_e7 : ℤ :=
              (b1_st.1.natAbs : ℤ) +
                (b1_st.2.map (fun (_, _, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
            let tail_s2 : ℤ :=
              W_l1_s2 + B1_ub_e7 * u0_int * 576000 -
                fc.C2_k * (u0_int * u0_int) * 576000000 + Phi0_ub_s2
            if !(decide (B1_ub_e7 ≤ 2 * u0_int * fc.C2_k * 1000) &&
                 decide (tail_s2 ≤ fc.p0_s2 - p_osc_l1_s2)) then
              none
            else
              let hb0 : ℤ × List Trig3Term :=
                (fc.w0_s2 - 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576, [])
              let hb1 := fc.w_terms.foldl (fun acc (mt, ng, ac, bs) ↦
                let sgn := paritySgn (ng * b0)
                trig3AddTerm acc (mt + ng * p) 0 (ng * KU_z) (ac * sgn) (bs * sgn)) hb0
              let hb1_0 :=
                if b1_st.1 == 0 then hb1
                else
                  T1.foldl (fun acc2 (kp, cp_s2) ↦
                    let unit := cp_s2 / 20000000
                    let a1 := trig3AddTerm acc2 0 0 kp 0 (b1_st.1 * unit)
                    trig3AddTerm a1 0 0 (-kp) 0 (-b1_st.1 * unit)) hb1
              let hb2 := b1_st.2.foldl (fun acc (dt, _, _, ac7, bs7) ↦
                T1.foldl (fun acc2 (kp, cp_s2) ↦
                  let unit := cp_s2 / 20000000
                  let a1 := trig3AddTerm acc2 dt 0 kp (-bs7 * unit) (ac7 * unit)
                  trig3AddTerm a1 dt 0 (-kp) (bs7 * unit) (-ac7 * unit)) acc) hb1_0
              let hb3 := E1.foldl (fun acc (kp, cp_s2) ↦
                trig3AddTerm acc 0 0 kp (B1_ub_e7 * (cp_s2 / 10000000)) 0) hb2
              let hb4 := Q2.foldl (fun acc (kp, cp_s2) ↦
                trig3AddTerm acc 0 0 kp (-fc.C2_k * (cp_s2 / 10000)) 0) hb3
              let hb5 := trig3AddTerm hb4 (2 * q) 0 0 (2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576) 0
              let hb6 := addPhi0Terms1D p q a0 b0 (2 * fc.pk0_m * paritySgn a0) fc.gc_k gSpecs hb5
              let hb :=
                if decide (0 < fc.cloc_d) then
                  DC.foldl (fun acc (kp, cp_s2) ↦
                    trig3AddTerm acc 0 0 kp (fc.cloc_d * (cp_s2 / 10)) 0) hb6
                else hb6
              let stB1 := fc.p_terms.foldl (fun acc (mt, _, ac, bs) ↦
                trig3AddTerm acc mt 0 0 ac bs) (fc.p0_s2 - hb.1, [])
              let stB := hb.2.foldl (fun acc (d1, _, d3, ac, bs) ↦
                trig3AddTerm acc d1 0 d3 (-ac) (-bs)) stB1
              if !(checkTrig3Kron fc.mp_th 0 (3 * fc.K_U) stB.1 stB.2 fc.blobs_B) then none
              else
                let rhsVal := rhsD2Ceil fc.p0_s2 (exactN2gNumK2 fc.mode_m fc.gc_k) fc.lam_k
                let rhsList : List (Option ℤ) :=
                  (List.range 41).map (fun mm ↦ if mm == fc.mode_m then some rhsVal else none)
                buildGroupedCertSigma fc.a_i fc.b_i fc.pk0_m fc.ca0_m fc.cb0_m
                  fc.C2_k fc.lam_k fc.cn_k rhsList.toArray


/-! ### Subsection 6B Part 2a: Pointwise Soundness of `compileFullCert` -/

noncomputable def evalTrig3St (st : ℤ × List Trig3Term) (θ₁ θ₂ θ₃ : ℝ) : ℝ :=
  (st.1 : ℝ) + evalTrig3 st.2 θ₁ θ₂ θ₃

private lemma evalTrig3St_nil (c : ℤ) (θ₁ θ₂ θ₃ : ℝ) :
    evalTrig3St (c, []) θ₁ θ₂ θ₃ = (c : ℝ) := by
  simp [evalTrig3St, evalTrig3]

private lemma evalTrig3St_addTerm (st : ℤ × List Trig3Term) (da db dc ac bs : ℤ)
    (θ₁ θ₂ θ₃ : ℝ) :
    evalTrig3St (trig3AddTerm st da db dc ac bs) θ₁ θ₂ θ₃ =
      evalTrig3St st θ₁ θ₂ θ₃ +
        ((ac : ℝ) * Real.cos ((da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃) +
         (bs : ℝ) * Real.sin ((da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃)) := by
  have h := eval_trig3AddTerm st da db dc ac bs θ₁ θ₂ θ₃
  simpa only [evalTrig3St, evalTrig3Term] using h

private lemma evalTrig3St_foldl_mem {α : Type*} (xs : List α)
    (step : ℤ × List Trig3Term → α → ℤ × List Trig3Term) (f : α → ℝ)
    (θ₁ θ₂ θ₃ : ℝ)
    (hstep : ∀ x ∈ xs, ∀ st : ℤ × List Trig3Term,
      evalTrig3St (step st x) θ₁ θ₂ θ₃ = evalTrig3St st θ₁ θ₂ θ₃ + f x) :
    ∀ st₀ : ℤ × List Trig3Term,
      evalTrig3St (xs.foldl step st₀) θ₁ θ₂ θ₃ =
        evalTrig3St st₀ θ₁ θ₂ θ₃ + (xs.map f).sum := by
  induction xs with
  | nil => intro st₀; simp
  | cons x rest ih =>
      intro st₀
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have hx := hstep x (List.mem_cons_self ..) st₀
      have hrest := ih (fun y hy ↦ hstep y (List.mem_cons_of_mem x hy)) (step st₀ x)
      rw [hrest, hx]; ring

private lemma list_sum_map_neg {α : Type*} (xs : List α) (f : α → ℝ) :
    (xs.map (fun x ↦ -f x)).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private lemma evalTrig3_eq_sum_mem (poly : List Trig3Term) (θ₁ θ₂ θ₃ : ℝ) (f : Trig3Term → ℝ)
    (hf : ∀ t ∈ poly, evalTrig3Term t θ₁ θ₂ θ₃ = f t) :
    evalTrig3 poly θ₁ θ₂ θ₃ = (poly.map f).sum := by
  dsimp [evalTrig3]
  congr 1
  exact List.map_congr_left hf

private lemma abs_evalTrig3_le_sum_hypot (poly : List Trig3Term) (θ₁ θ₂ θ₃ : ℝ) :
    |evalTrig3 poly θ₁ θ₂ θ₃| ≤
      (((poly.map (fun (_, _, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum : ℤ) : ℝ) := by
  induction poly with
  | nil => simp [evalTrig3]
  | cons t rest ih =>
      rcases t with ⟨da, db, dc, ac, bs⟩
      simp only [evalTrig3, List.map_cons, List.sum_cons, Int.cast_add]
      have ht : |evalTrig3Term (da, db, dc, ac, bs) θ₁ θ₂ θ₃| ≤ (((fastHypotCeil ac bs : ℕ) : ℤ) : ℝ) := by
        dsimp [evalTrig3Term]
        simpa using abs_trig_le_fastHypotCeil ac bs _
      exact (abs_add_le _ _).trans (add_le_add ht ih)

private lemma abs_list_trig2_le_hypot (terms : List (ℤ × ℤ × ℤ × ℤ)) (θ₁ θ₂ : ℝ) :
    |(terms.map (fun (m, n, ac, bs) ↦
        (ac : ℝ) * Real.cos ((m : ℝ) * θ₁ + (n : ℝ) * θ₂) +
        (bs : ℝ) * Real.sin ((m : ℝ) * θ₁ + (n : ℝ) * θ₂))).sum| ≤
      (((terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum : ℤ) : ℝ) := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
      rcases t with ⟨m, n, ac, bs⟩
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      have ht : |(ac : ℝ) * Real.cos ((m : ℝ) * θ₁ + (n : ℝ) * θ₂) +
          (bs : ℝ) * Real.sin ((m : ℝ) * θ₁ + (n : ℝ) * θ₂)| ≤
          (((fastHypotCeil ac bs : ℕ) : ℤ) : ℝ) := by
        simpa using abs_trig_le_fastHypotCeil ac bs _
      exact (abs_add_le _ _).trans (add_le_add ht ih)

private lemma abs_list_trig1_le_hypot (terms : List (ℤ × ℤ × ℤ × ℤ)) (θ : ℝ) :
    |(terms.map (fun (mt, _, ac, bs) ↦
        (ac : ℝ) * Real.cos ((mt : ℝ) * θ) +
        (bs : ℝ) * Real.sin ((mt : ℝ) * θ))).sum| ≤
      (((terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum : ℤ) : ℝ) := by
  induction terms with
  | nil => simp
  | cons t rest ih =>
      rcases t with ⟨mt, nb, ac, bs⟩
      simp only [List.map_cons, List.sum_cons, Int.cast_add]
      have ht : |(ac : ℝ) * Real.cos ((mt : ℝ) * θ) +
          (bs : ℝ) * Real.sin ((mt : ℝ) * θ)| ≤
          (((fastHypotCeil ac bs : ℕ) : ℤ) : ℝ) := by
        simpa using abs_trig_le_fastHypotCeil ac bs _
      exact (abs_add_le _ _).trans (add_le_add ht ih)

private lemma trig3InsertAux_preserves (P : ℤ → ℤ → ℤ → Prop)
    (hneg : ∀ a b c, P a b c → P (-a) (-b) (-c))
    (da db dc ac bs : ℤ) (hda : P da db dc) :
    ∀ (xs : List Trig3Term),
      (∀ t ∈ xs, P t.1 t.2.1 t.2.2.1) →
      ∀ t ∈ trig3InsertAux da db dc ac bs xs, P t.1 t.2.1 t.2.2.1
  | [], _ => by
      dsimp [trig3InsertAux]
      split
      · simp
      · intro t ht; simp only [List.mem_singleton] at ht; subst ht; exact hda
  | (a, b, c, ac0, bs0) :: rest, hxs => by
      dsimp only [trig3InsertAux]
      have hhd : P a b c := hxs (a, b, c, ac0, bs0) (List.mem_cons_self ..)
      have hrest : ∀ t ∈ rest, P t.1 t.2.1 t.2.2.1 :=
        fun t ht ↦ hxs t (List.mem_cons_of_mem _ ht)
      by_cases heq : (da == a && db == b && dc == c) = true
      · simp only [heq, ↓reduceIte]
        split
        · exact hrest
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | hmem
          · exact hhd
          · exact hrest t hmem
      · simp only [heq, Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : trig3KeyLt da db dc a b c = true
        · simp only [hlt, ↓reduceIte]
          split
          · exact hxs
          · intro t ht
            rcases List.mem_cons.mp ht with rfl | hmem
            · exact hda
            · exact hxs t hmem
        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          intro t ht
          rcases List.mem_cons.mp ht with rfl | hmem
          · exact hhd
          · exact trig3InsertAux_preserves P hneg da db dc ac bs hda rest hrest t hmem

private lemma trig3AddTerm_preserves (P : ℤ → ℤ → ℤ → Prop)
    (hneg : ∀ a b c, P a b c → P (-a) (-b) (-c))
    (st : ℤ × List Trig3Term) (da db dc ac bs : ℤ)
    (hst : ∀ t ∈ st.2, P t.1 t.2.1 t.2.2.1) (hda : P da db dc) :
    ∀ t ∈ (trig3AddTerm st da db dc ac bs).2, P t.1 t.2.1 t.2.2.1 := by
  dsimp [trig3AddTerm]
  split
  · exact hst
  · split
    · exact trig3InsertAux_preserves P hneg da db dc ac bs hda st.2 hst
    · exact trig3InsertAux_preserves P hneg (-da) (-db) (-dc) ac (-bs) (hneg _ _ _ hda) st.2 hst

private lemma foldl_preserves {α : Type*} (P : ℤ → ℤ → ℤ → Prop)
    (xs : List α) (step : ℤ × List Trig3Term → α → ℤ × List Trig3Term)
    (hstep : ∀ x ∈ xs, ∀ st : ℤ × List Trig3Term,
      (∀ t ∈ st.2, P t.1 t.2.1 t.2.2.1) → ∀ t ∈ (step st x).2, P t.1 t.2.1 t.2.2.1) :
    ∀ (st₀ : ℤ × List Trig3Term),
      (∀ t ∈ st₀.2, P t.1 t.2.1 t.2.2.1) →
      ∀ t ∈ (xs.foldl step st₀).2, P t.1 t.2.1 t.2.2.1 := by
  induction xs with
  | nil => intro st₀ h0; exact h0
  | cons x rest ih =>
      intro st₀ h0
      exact ih (fun y hy ↦ hstep y (List.mem_cons_of_mem x hy)) (step st₀ x)
        (hstep x (List.mem_cons_self ..) st₀ h0)

private lemma trig3AddTerm_fst_of_ne_zero (st : ℤ × List Trig3Term) (da db dc ac bs : ℤ)
    (hne : da ≠ 0 ∨ db ≠ 0) :
    (trig3AddTerm st da db dc ac bs).1 = st.1 := by
  dsimp [trig3AddTerm]
  have h0 : (da == 0 && db == 0 && dc == 0) = false := by
    rcases hne with hda | hdb
    · have : (da == 0) = false := beq_eq_false_iff_ne.mpr hda
      simp [this]
    · have : (db == 0) = false := beq_eq_false_iff_ne.mpr hdb
      simp [this]
  rw [h0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

private lemma evalTrig3St_T1_step (KU_z da db ac7 bs7 : ℤ) (acc : ℤ × List Trig3Term)
    (θ₁ θ₂ ψ : ℝ) :
    evalTrig3St ((trigEnvT1 KU_z).foldl (fun acc2 (kp, cp_s2) ↦
      let unit := cp_s2 / 20000000
      let a1 := trig3AddTerm acc2 da db kp (-bs7 * unit) (ac7 * unit)
      trig3AddTerm a1 da db (-kp) (bs7 * unit) (-ac7 * unit)) acc) θ₁ θ₂ ψ =
    evalTrig3St acc θ₁ θ₂ ψ +
      ((sosScaleS2 : ℝ) / 10000000) *
        ((ac7 : ℝ) * Real.cos ((da : ℝ) * θ₁ + (db : ℝ) * θ₂) +
         (bs7 : ℝ) * Real.sin ((da : ℝ) * θ₁ + (db : ℝ) * θ₂)) *
        ((KU_z : ℝ) * trigOddApprox ψ) := by
  have hd1 : (KU_z * 75 * (sosScaleS2 / 64)) / 20000000 = KU_z * 337500 := by
    have h : KU_z * 75 * (sosScaleS2 / 64) = (KU_z * 337500) * 20000000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  have hd3 : (-KU_z * 25 * (sosScaleS2 / 384)) / 20000000 = -KU_z * 18750 := by
    have h : -KU_z * 25 * (sosScaleS2 / 384) = (-KU_z * 18750) * 20000000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  have hd5 : (KU_z * 3 * (sosScaleS2 / 640)) / 20000000 = KU_z * 1350 := by
    have h : KU_z * 3 * (sosScaleS2 / 640) = (KU_z * 1350) * 20000000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  dsimp only [trigEnvT1, List.foldl]
  rw [hd1, hd3, hd5]
  repeat rw [evalTrig3St_addTerm]
  generalize (da : ℝ) * θ₁ + (db : ℝ) * θ₂ = ω
  have trig_pair : ∀ (k : ℤ) (u : ℤ),
      ((-bs7 * u : ℤ) : ℝ) * Real.cos (ω + (k : ℝ) * ψ) + ((ac7 * u : ℤ) : ℝ) * Real.sin (ω + (k : ℝ) * ψ) +
      (((bs7 * u : ℤ) : ℝ) * Real.cos (ω + ((-k : ℤ) : ℝ) * ψ) + ((-ac7 * u : ℤ) : ℝ) * Real.sin (ω + ((-k : ℤ) : ℝ) * ψ)) =
      2 * (u : ℝ) * ((ac7 : ℝ) * Real.cos ω + (bs7 : ℝ) * Real.sin ω) * Real.sin ((k : ℝ) * ψ) := by
    intro k u
    have hsub : ω + ((-k : ℤ) : ℝ) * ψ = ω - (k : ℝ) * ψ := by push_cast; ring
    rw [hsub, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub]
    push_cast; ring
  have hp1 := trig_pair 1 (KU_z * 337500)
  have hp3 := trig_pair 3 (-KU_z * 18750)
  have hp5 := trig_pair 5 (KU_z * 1350)
  rw [add_assoc (evalTrig3St acc θ₁ θ₂ ψ), hp1,
      add_assoc (evalTrig3St acc θ₁ θ₂ ψ + _), hp3,
      add_assoc (evalTrig3St acc θ₁ θ₂ ψ + _ + _), hp5]
  dsimp [trigOddApprox, sosScaleS2]
  push_cast; norm_num; ring

private lemma evalTrig3St_E1 (KU_z B1_ub_e7 : ℤ) (acc : ℤ × List Trig3Term)
    (θ₁ θ₂ ψ : ℝ) :
    evalTrig3St ((trigEnvE1 KU_z).foldl (fun acc2 (kp, cp_s2) ↦
      trig3AddTerm acc2 0 0 kp (B1_ub_e7 * (cp_s2 / 10000000)) 0) acc) θ₁ θ₂ ψ =
    evalTrig3St acc θ₁ θ₂ ψ +
      ((sosScaleS2 : ℝ) / 10000000) * (B1_ub_e7 : ℝ) * ((KU_z : ℝ) * trigOddErr ψ) := by
  have he0 : (KU_z * 55 * (sosScaleS2 / 24)) / 10000000 = KU_z * 1320000 := by
    have h : KU_z * 55 * (sosScaleS2 / 24) = (KU_z * 1320000) * 10000000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  have he1 : (-KU_z * 86 * (sosScaleS2 / 24)) / 10000000 = -KU_z * 2064000 := by
    have h : -KU_z * 86 * (sosScaleS2 / 24) = (-KU_z * 2064000) * 10000000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  have he2 : (KU_z * 40 * (sosScaleS2 / 24)) / 10000000 = KU_z * 960000 := by
    have h : KU_z * 40 * (sosScaleS2 / 24) = (KU_z * 960000) * 10000000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  have he3 : (-KU_z * 10 * (sosScaleS2 / 24)) / 10000000 = -KU_z * 240000 := by
    have h : -KU_z * 10 * (sosScaleS2 / 24) = (-KU_z * 240000) * 10000000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  have he4 : (KU_z * 1 * (sosScaleS2 / 24)) / 10000000 = KU_z * 24000 := by
    have h : KU_z * 1 * (sosScaleS2 / 24) = (KU_z * 24000) * 10000000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  dsimp only [trigEnvE1, List.foldl]
  rw [he0, he1, he2, he3, he4]
  repeat rw [evalTrig3St_addTerm]
  dsimp [trigOddErr, sosScaleS2]
  simp only [Int.cast_zero, zero_mul, zero_add, Real.cos_zero, mul_one, Int.cast_one, one_mul]
  push_cast; ring

private lemma evalTrig3St_Q2 (KU_z C2_k : ℤ) (acc : ℤ × List Trig3Term)
    (θ₁ θ₂ ψ : ℝ) :
    evalTrig3St ((trigEnvQ2 KU_z).foldl (fun acc2 (kp, cp_s2) ↦
      trig3AddTerm acc2 0 0 kp (-C2_k * (cp_s2 / 10000)) 0) acc) θ₁ θ₂ ψ =
    evalTrig3St acc θ₁ θ₂ ψ -
      ((sosScaleS2 : ℝ) / 10000) * (C2_k : ℝ) *
        ((KU_z : ℝ) ^ 2 *
          ((5 : ℝ) / 2 - (8 : ℝ) / 3 * Real.cos ψ + (1 : ℝ) / 6 * Real.cos (2 * ψ))) := by
  set K2 : ℤ := KU_z * KU_z
  have hq0 : (K2 * 5 * (sosScaleS2 / 2)) / 10000 = K2 * 1440000000 := by
    have h : K2 * 5 * (sosScaleS2 / 2) = (K2 * 1440000000) * 10000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  have hq1 : (-K2 * 8 * (sosScaleS2 / 3)) / 10000 = -K2 * 1536000000 := by
    have h : -K2 * 8 * (sosScaleS2 / 3) = (-K2 * 1536000000) * 10000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  have hq2 : (K2 * (sosScaleS2 / 6)) / 10000 = K2 * 96000000 := by
    have h : K2 * (sosScaleS2 / 6) = (K2 * 96000000) * 10000 := by
      dsimp [sosScaleS2]; ring
    rw [h, Int.mul_ediv_cancel _ (by norm_num)]
  dsimp only [trigEnvQ2, List.foldl]
  change evalTrig3St
    (trig3AddTerm
      (trig3AddTerm
        (trig3AddTerm acc 0 0 0 (-C2_k * ((K2 * 5 * (sosScaleS2 / 2)) / 10000)) 0)
        0 0 1 (-C2_k * ((-K2 * 8 * (sosScaleS2 / 3)) / 10000)) 0)
      0 0 2 (-C2_k * ((K2 * (sosScaleS2 / 6)) / 10000)) 0) θ₁ θ₂ ψ = _
  rw [hq0, hq1, hq2]
  repeat rw [evalTrig3St_addTerm]
  dsimp [sosScaleS2, K2]
  simp only [Int.cast_zero, zero_mul, zero_add, Real.cos_zero, mul_one, Int.cast_one, one_mul]
  push_cast; ring

private lemma evalTrig3St_DC (cloc_d : ℤ) (acc : ℤ × List Trig3Term)
    (θ₁ θ₂ ψ : ℝ) :
    evalTrig3St (trigEnvDC.foldl (fun acc2 (kp, cp_s2) ↦
      trig3AddTerm acc2 0 0 kp (cloc_d * (cp_s2 / 10)) 0) acc) θ₁ θ₂ ψ =
    evalTrig3St acc θ₁ θ₂ ψ + (sosScaleS2 : ℝ) * ((cloc_d : ℝ) / 10) * dcLocalizer ψ := by
  dsimp only [trigEnvDC, List.foldl]
  repeat rw [evalTrig3St_addTerm]
  dsimp [dcLocalizer, sosScaleS2]
  norm_num; ring

private lemma gSpecs_ne_zero : ∀ sp ∈ gSpecs, sp.1 ≠ 0 ∨ sp.2.1 ≠ 0 := by
  decide

private lemma buildB1Terms2D_props :
    ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)) (st : ℤ × List Trig3Term) (α β₀ : ℝ),
      (∀ sp ∈ sps, sp.1 ≠ 0 ∨ sp.2.1 ≠ 0) →
      (∀ t ∈ st.2, t.2.2.1 = 0) →
      (buildB1Terms2D gs sps st).1 = st.1 ∧
      (∀ t ∈ (buildB1Terms2D gs sps st).2, t.2.2.1 = 0) ∧
      evalTrig3St (buildB1Terms2D gs sps st) α β₀ 0 =
        evalTrig3St st α β₀ 0 - 10000000 * evalGList gs sps α β₀
  | [], _, st, _, _, _, hdc => ⟨rfl, hdc, by simp [buildB1Terms2D, evalGList]⟩
  | _ :: _, [], st, _, _, _, hdc => ⟨rfl, hdc, by simp [buildB1Terms2D, evalGList]⟩
  | gk :: grest, (m, n, isSin) :: srest, st, α, β₀, hsps, hdc => by
      dsimp only [buildB1Terms2D, evalGList]
      have hmn : m ≠ 0 ∨ -n ≠ 0 := by
        rcases hsps (m, n, isSin) (List.mem_cons_self ..) with hm | hn
        · exact Or.inl hm
        · exact Or.inr (neg_ne_zero.mpr hn)
      have hsrest : ∀ sp ∈ srest, sp.1 ≠ 0 ∨ sp.2.1 ≠ 0 :=
        fun sp hsp ↦ hsps sp (List.mem_cons_of_mem _ hsp)
      set st' :=
        if gk == 0 then st
        else if isSin then trig3AddTerm st m (-n) 0 0 (-gk * 1000)
        else trig3AddTerm st m (-n) 0 (-gk * 1000) 0
      have hst'_1 : st'.1 = st.1 := by
        dsimp [st']
        by_cases h0 : (gk == 0) = true
        · simp [h0]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          cases isSin <;> exact trig3AddTerm_fst_of_ne_zero st m (-n) 0 _ _ hmn
      have hst'_dc : ∀ t ∈ st'.2, t.2.2.1 = 0 := by
        dsimp [st']
        by_cases h0 : (gk == 0) = true
        · simp only [h0, ↓reduceIte]; exact hdc
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          cases isSin <;>
            exact trig3AddTerm_preserves (fun _ _ c ↦ c = 0)
              (fun _ _ c hc ↦ by simp [hc]) st m (-n) 0 _ _ hdc rfl
      have hst'_ev :
          evalTrig3St st' α β₀ 0 =
            evalTrig3St st α β₀ 0 -
              10000000 * (((gk : ℝ) / 10000) * evalGSpec (m, n, isSin) α β₀) := by
        dsimp [st', evalGSpec]
        by_cases h0 : (gk == 0) = true
        · have hgk0 : gk = 0 := beq_iff_eq.mp h0
          simp [hgk0]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          have hω : (m : ℝ) * α + ((-n : ℤ) : ℝ) * β₀ + ((0 : ℤ) : ℝ) * (0 : ℝ) =
              (m : ℝ) * α - (n : ℝ) * β₀ := by push_cast; ring
          cases isSin
          · simp only [Bool.false_eq_true, ↓reduceIte, evalTrig3St_addTerm]
            rw [hω]; push_cast; ring
          · simp only [↓reduceIte, evalTrig3St_addTerm]
            rw [hω]; push_cast; ring
      obtain ⟨h1, h2, h3⟩ := buildB1Terms2D_props grest srest st' α β₀ hsrest hst'_dc
      exact ⟨h1.trans hst'_1, h2, by linarith⟩

private lemma addPhi0Terms2D_eval (pk0_m : ℤ) :
    ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)) (st : ℤ × List Trig3Term) (α β₀ ψ : ℝ),
      evalTrig3St (addPhi0Terms2D pk0_m gs sps st) α β₀ ψ =
        evalTrig3St st α β₀ ψ +
          (sosScaleS2 : ℝ) * evalGList gs sps α β₀ * (2 * ((pk0_m : ℝ) / 1000) * Real.sin α)
  | [], _, st, _, _, _ => by simp [addPhi0Terms2D, evalGList]
  | _ :: _, [], st, _, _, _ => by simp [addPhi0Terms2D, evalGList]
  | gk :: grest, (m, n, isSin) :: srest, st, α, β₀, ψ => by
      dsimp only [addPhi0Terms2D, evalGList]
      set cg : ℤ := 2 * pk0_m * gk * 288000
      set st' :=
        if gk == 0 then st
        else if isSin then
          let a1 := trig3AddTerm st (1 - m) n 0 cg 0
          trig3AddTerm a1 (1 + m) (-n) 0 (-cg) 0
        else
          let a1 := trig3AddTerm st (1 + m) (-n) 0 0 cg
          trig3AddTerm a1 (1 - m) n 0 0 cg
      have hst'_ev :
          evalTrig3St st' α β₀ ψ =
            evalTrig3St st α β₀ ψ +
              (sosScaleS2 : ℝ) * (((gk : ℝ) / 10000) * evalGSpec (m, n, isSin) α β₀) *
                (2 * ((pk0_m : ℝ) / 1000) * Real.sin α) := by
        dsimp [st', evalGSpec]
        by_cases h0 : (gk == 0) = true
        · have hgk0 : gk = 0 := beq_iff_eq.mp h0
          simp [hgk0]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          have h_sub : ((1 - m : ℤ) : ℝ) * α + (n : ℝ) * β₀ + ((0 : ℤ) : ℝ) * ψ =
              α - ((m : ℝ) * α - (n : ℝ) * β₀) := by push_cast; ring
          have h_add : ((1 + m : ℤ) : ℝ) * α + ((-n : ℤ) : ℝ) * β₀ + ((0 : ℤ) : ℝ) * ψ =
              α + ((m : ℝ) * α - (n : ℝ) * β₀) := by push_cast; ring
          cases isSin
          · simp only [Bool.false_eq_true, ↓reduceIte, evalTrig3St_addTerm]
            rw [h_add, h_sub]
            generalize (m : ℝ) * α - (n : ℝ) * β₀ = ω
            rw [Real.sin_add, Real.sin_sub]
            dsimp [cg, sosScaleS2]; push_cast; ring
          · simp only [↓reduceIte, evalTrig3St_addTerm]
            rw [h_sub, h_add]
            generalize (m : ℝ) * α - (n : ℝ) * β₀ = ω
            rw [Real.cos_sub, Real.cos_add]
            dsimp [cg, sosScaleS2]; push_cast; ring
      have hih := addPhi0Terms2D_eval pk0_m grest srest st' α β₀ ψ
      linarith

private lemma evalGSpec_1D (p q a0 b0 : ℤ) (m n : ℤ) (isSin : Bool) (θ : ℝ) :
    evalGSpec (m, n, isSin) ((q : ℝ) * θ + (a0 : ℝ) * Real.pi)
      ((p : ℝ) * θ + (b0 : ℝ) * Real.pi) =
    (paritySgn (m * a0 - n * b0) : ℝ) *
      (if isSin then Real.sin (((m * q - n * p : ℤ) : ℝ) * θ)
       else Real.cos (((m * q - n * p : ℤ) : ℝ) * θ)) := by
  dsimp [evalGSpec]
  have hω :
      (m : ℝ) * ((q : ℝ) * θ + (a0 : ℝ) * Real.pi) -
        (n : ℝ) * ((p : ℝ) * θ + (b0 : ℝ) * Real.pi) =
      (((m * q - n * p : ℤ) : ℝ) * θ) + ((m * a0 - n * b0 : ℤ) : ℝ) * Real.pi := by
    push_cast; ring
  rw [hω]
  cases isSin
  · simp only [Bool.false_eq_true, ↓reduceIte, cos_add_int_mul_pi]
  · simp only [↓reduceIte, sin_add_int_mul_pi]

private lemma buildB1Terms1D_props (p q a0 b0 : ℤ) :
    ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)) (st : ℤ × List Trig3Term) (θ : ℝ),
      (∀ t ∈ st.2, t.2.1 = 0 ∧ t.2.2.1 = 0) →
      (∀ t ∈ (buildB1Terms1D p q a0 b0 gs sps st).2, t.2.1 = 0 ∧ t.2.2.1 = 0) ∧
      evalTrig3St (buildB1Terms1D p q a0 b0 gs sps st) θ 0 0 =
        evalTrig3St st θ 0 0 -
          10000000 * evalGList gs sps ((q : ℝ) * θ + (a0 : ℝ) * Real.pi)
            ((p : ℝ) * θ + (b0 : ℝ) * Real.pi)
  | [], _, st, _, hbc => ⟨hbc, by simp [buildB1Terms1D, evalGList]⟩
  | _ :: _, [], st, _, hbc => ⟨hbc, by simp [buildB1Terms1D, evalGList]⟩
  | gk :: grest, (m, n, isSin) :: srest, st, θ, hbc => by
      dsimp only [buildB1Terms1D, evalGList]
      set sgn := paritySgn (m * a0 - n * b0)
      set fr := m * q - n * p
      set st' :=
        if gk == 0 then st
        else if isSin then trig3AddTerm st fr 0 0 0 (-gk * 1000 * sgn)
        else trig3AddTerm st fr 0 0 (-gk * 1000 * sgn) 0
      have hst'_bc : ∀ t ∈ st'.2, t.2.1 = 0 ∧ t.2.2.1 = 0 := by
        dsimp [st']
        by_cases h0 : (gk == 0) = true
        · simp only [h0, ↓reduceIte]; exact hbc
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          cases isSin <;>
            exact trig3AddTerm_preserves (fun _ b c ↦ b = 0 ∧ c = 0)
              (fun _ b c ⟨hb, hc⟩ ↦ ⟨by simp [hb], by simp [hc]⟩) st fr 0 0 _ _ hbc ⟨rfl, rfl⟩
      have hst'_ev :
          evalTrig3St st' θ 0 0 =
            evalTrig3St st θ 0 0 -
              10000000 * (((gk : ℝ) / 10000) *
                evalGSpec (m, n, isSin) ((q : ℝ) * θ + (a0 : ℝ) * Real.pi)
                  ((p : ℝ) * θ + (b0 : ℝ) * Real.pi)) := by
        rw [evalGSpec_1D]
        dsimp [st']
        by_cases h0 : (gk == 0) = true
        · have hgk0 : gk = 0 := beq_iff_eq.mp h0
          simp [hgk0]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          cases isSin
          · simp only [Bool.false_eq_true, ↓reduceIte, evalTrig3St_addTerm]
            simp only [Int.cast_zero, zero_mul, add_zero]
            dsimp [sgn, fr]; push_cast; ring
          · simp only [↓reduceIte, evalTrig3St_addTerm]
            simp only [Int.cast_zero, zero_mul, add_zero]
            dsimp [sgn, fr]; push_cast; ring
      obtain ⟨h1, h2⟩ := buildB1Terms1D_props p q a0 b0 grest srest st' θ hst'_bc
      exact ⟨h1, by linarith⟩

private lemma addPhi0Terms1D_props (p q a0 b0 pk0_m : ℤ) :
    ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)) (st : ℤ × List Trig3Term) (θ ψ : ℝ),
      (∀ t ∈ st.2, t.2.1 = 0) →
      (∀ t ∈ (addPhi0Terms1D p q a0 b0 (2 * pk0_m * paritySgn a0) gs sps st).2, t.2.1 = 0) ∧
      evalTrig3St (addPhi0Terms1D p q a0 b0 (2 * pk0_m * paritySgn a0) gs sps st) θ 0 ψ =
        evalTrig3St st θ 0 ψ +
          (sosScaleS2 : ℝ) *
            evalGList gs sps ((q : ℝ) * θ + (a0 : ℝ) * Real.pi)
              ((p : ℝ) * θ + (b0 : ℝ) * Real.pi) *
            (2 * ((pk0_m : ℝ) / 1000) * Real.sin ((q : ℝ) * θ + (a0 : ℝ) * Real.pi))
  | [], _, st, _, _, hdb => ⟨hdb, by simp [addPhi0Terms1D, evalGList]⟩
  | _ :: _, [], st, _, _, hdb => ⟨hdb, by simp [addPhi0Terms1D, evalGList]⟩
  | gk :: grest, (m, n, isSin) :: srest, st, θ, ψ, hdb => by
      dsimp only [addPhi0Terms1D, evalGList]
      set s_al : ℤ := 2 * pk0_m * paritySgn a0
      set sgn : ℤ := paritySgn (m * a0 - n * b0)
      set fr : ℤ := m * q - n * p
      set cg : ℤ := gk * sgn * s_al * 288000
      set st' :=
        if gk == 0 then st
        else if isSin then
          let a1 := trig3AddTerm st (q - fr) 0 0 cg 0
          trig3AddTerm a1 (q + fr) 0 0 (-cg) 0
        else
          let a1 := trig3AddTerm st (q + fr) 0 0 0 cg
          trig3AddTerm a1 (q - fr) 0 0 0 cg
      have hdb_pres : ∀ (s0 : ℤ × List Trig3Term) (da dc ac bs : ℤ),
          (∀ t ∈ s0.2, t.2.1 = 0) → ∀ t ∈ (trig3AddTerm s0 da 0 dc ac bs).2, t.2.1 = 0 :=
        fun s0 da dc ac bs hs0 ↦
          trig3AddTerm_preserves (fun _ b _ ↦ b = 0) (fun _ b _ hb ↦ by simp [hb])
            s0 da 0 dc ac bs hs0 rfl
      have hst'_db : ∀ t ∈ st'.2, t.2.1 = 0 := by
        dsimp [st']
        by_cases h0 : (gk == 0) = true
        · simp only [h0, ↓reduceIte]; exact hdb
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          cases isSin <;> exact hdb_pres _ _ _ _ _ (hdb_pres _ _ _ _ _ hdb)
      have hst'_ev :
          evalTrig3St st' θ 0 ψ =
            evalTrig3St st θ 0 ψ +
              (sosScaleS2 : ℝ) *
                (((gk : ℝ) / 10000) *
                  evalGSpec (m, n, isSin) ((q : ℝ) * θ + (a0 : ℝ) * Real.pi)
                    ((p : ℝ) * θ + (b0 : ℝ) * Real.pi)) *
                (2 * ((pk0_m : ℝ) / 1000) * Real.sin ((q : ℝ) * θ + (a0 : ℝ) * Real.pi)) := by
        rw [evalGSpec_1D, sin_add_int_mul_pi]
        dsimp [st']
        by_cases h0 : (gk == 0) = true
        · have hgk0 : gk = 0 := beq_iff_eq.mp h0
          simp [hgk0]
        · simp only [h0, Bool.false_eq_true, ↓reduceIte]
          have h_sub : ((q - fr : ℤ) : ℝ) * θ + ((0 : ℤ) : ℝ) * 0 + ((0 : ℤ) : ℝ) * ψ =
              (q : ℝ) * θ - (fr : ℝ) * θ := by push_cast; ring
          have h_add : ((q + fr : ℤ) : ℝ) * θ + ((0 : ℤ) : ℝ) * 0 + ((0 : ℤ) : ℝ) * ψ =
              (q : ℝ) * θ + (fr : ℝ) * θ := by push_cast; ring
          cases isSin
          · simp only [Bool.false_eq_true, ↓reduceIte, evalTrig3St_addTerm]
            rw [h_add, h_sub, Real.sin_add, Real.sin_sub]
            dsimp [cg, s_al, sgn, fr, sosScaleS2]; push_cast; ring
          · simp only [↓reduceIte, evalTrig3St_addTerm]
            rw [h_sub, h_add, Real.cos_sub, Real.cos_add]
            dsimp [cg, s_al, sgn, fr, sosScaleS2]; push_cast; ring
      obtain ⟨h1, h2⟩ := addPhi0Terms1D_props p q a0 b0 pk0_m grest srest st' θ ψ hst'_db
      exact ⟨h1, by linarith⟩

/-- Real evaluation of `F(α, γ, φ)` built from `fc : FullCertData`. -/
noncomputable def evalFCert (fc : FullCertData) (α γ φ : ℝ) : ℝ :=
  let (f0, f_poly) := buildFExactS2 fc.ca0_m fc.cb0_m fc.cn_k
  evalTrig3St (f0, f_poly) α γ φ / (sosScaleS2 : ℝ)

/-- Real evaluation of the 2D Stage-B majorant `P₂(α, β₀)`. -/
noncomputable def evalP2DCert (fc : FullCertData) (α β₀ : ℝ) : ℝ :=
  ((fc.p0_s2 : ℝ) +
    (fc.p_terms.map (fun (ma, nb, ac, bs) ↦
      (ac : ℝ) * Real.cos ((ma : ℝ) * α + (nb : ℝ) * β₀) +
      (bs : ℝ) * Real.sin ((ma : ℝ) * α + (nb : ℝ) * β₀))).sum) / (sosScaleS2 : ℝ)

/-- Real evaluation of the 1D Stage-B majorant `P₁(θ)`. -/
noncomputable def evalP1DCert (fc : FullCertData) (θ : ℝ) : ℝ :=
  ((fc.p0_s2 : ℝ) +
    (fc.p_terms.map (fun (mt, _, ac, bs) ↦
      (ac : ℝ) * Real.cos ((mt : ℝ) * θ) +
      (bs : ℝ) * Real.sin ((mt : ℝ) * θ))).sum) / (sosScaleS2 : ℝ)

/-- Resonant `S²`-scaled constant term of `evalP2DCert fc` on mode `mm < 41`. -/
def u2dModeS2 (fc : FullCertData) (mm : Nat) : ℤ :=
  if mm == 0 then fc.p0_s2
  else
    match modeLabel mm with
    | none => fc.p0_s2
    | some (pm, qm, a0m, b0m) =>
        fc.p0_s2 + (fc.p_terms.foldl (fun s (ma, nb, ac_p, _) ↦
          if ma * (qm : ℤ) + nb * (pm : ℤ) == 0 then
            s + paritySgn (ma * (a0m : ℤ) + nb * (b0m : ℤ)) * ac_p
          else s) 0)

private lemma tail_quad_mono {B C u0 z : ℝ} (hC : 0 < C) (_hu0 : 0 ≤ u0)
    (hpeak : B ≤ 2 * u0 * C) (hz : u0 ≤ z) :
    B * z - C * z ^ 2 ≤ B * u0 - C * u0 ^ 2 := by
  have hdiff : 0 ≤ z - u0 := by linarith
  have hslope : B - C * (z + u0) ≤ 0 := by nlinarith
  have hid : (B * z - C * z ^ 2) - (B * u0 - C * u0 ^ 2) = (B - C * (z + u0)) * (z - u0) := by
    ring
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hslope hdiff]

/-- **Complete Pointwise & Metadata Specification of `compileFullCert`**:
extracts validated grouped parameters, the `rhs_41_d2` mode table, and the certified global
pointwise Stage-A + Stage-B + Tail trigonometric inequality (in 2D or 1D-orbit form). -/
theorem compileFullCert_spec {fc : FullCertData} {gc : GroupedCertSigma}
    (hcomp : compileFullCert fc = some gc) :
    fc.cn_k.length = 85 ∧ fc.gc_k.length = 52 ∧ 0 < fc.C2_k ∧ 0 < fc.lam_k ∧
    checkPTermsRange fc = true ∧
    buildGroupedCertSigma fc.a_i fc.b_i fc.pk0_m fc.ca0_m fc.cb0_m
      fc.C2_k fc.lam_k fc.cn_k gc.rhs_41_d2 = some gc ∧
    ((fc.is1d = false ∧
      (∀ mm : Nat, mm < 41 →
        gc.rhs_41_d2[mm]? =
          some (some (rhsD2Ceil (u2dModeS2 fc mm) (exactN2gNumK2 mm fc.gc_k) fc.lam_k))) ∧
      (∀ α β₀ φ x : ℝ,
        let pk0 : ℝ := (fc.pk0_m : ℝ) / 1000
        let C2 : ℝ := (fc.C2_k : ℝ) / 10000
        evalFCert fc α (β₀ + x + 2 * pk0 * Real.sin α) φ -
          evalGList fc.gc_k gSpecs α β₀ * x - C2 * x ^ 2 ≤ evalP2DCert fc α β₀)) ∨
     (fc.is1d = true ∧
      ∃ (p_n q_n a0_n b0_n : Nat),
        modeLabel fc.mode_m = some (p_n, q_n, a0_n, b0_n) ∧
        (∀ (mm : Nat) (r : ℤ), gc.rhs_41_d2[mm]? = some (some r) →
          mm = fc.mode_m ∧
          r = rhsD2Ceil fc.p0_s2 (exactN2gNumK2 fc.mode_m fc.gc_k) fc.lam_k) ∧
        (∀ θ φ x : ℝ,
          let α : ℝ := (q_n : ℝ) * θ + (a0_n : ℝ) * Real.pi
          let β₀ : ℝ := (p_n : ℝ) * θ + (b0_n : ℝ) * Real.pi
          let pk0 : ℝ := (fc.pk0_m : ℝ) / 1000
          let C2 : ℝ := (fc.C2_k : ℝ) / 10000
          evalFCert fc α (β₀ + x + 2 * pk0 * Real.sin α) φ -
            evalGList fc.gc_k gSpecs α β₀ * x - C2 * x ^ 2 ≤ evalP1DCert fc θ))) := by
  dsimp only [compileFullCert] at hcomp
  set okHdr : Bool :=
    fc.cn_k.length == 85 && fc.gc_k.length == 52 &&
    decide (0 < fc.C2_k) && decide (0 < fc.lam_k) &&
    decide (0 ≤ fc.cloc_d) && fc.K_U % 2 == 0 && decide (2 ≤ fc.K_U) &&
    checkPTermsRange fc
  by_cases hhdr : okHdr = true
  · simp only [hhdr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
    have h7 := Bool.and_eq_true_iff.mp hhdr
    have h6 := Bool.and_eq_true_iff.mp h7.1
    have h5 := Bool.and_eq_true_iff.mp h6.1
    have h4 := Bool.and_eq_true_iff.mp h5.1
    have h3 := Bool.and_eq_true_iff.mp h4.1
    have h2 := Bool.and_eq_true_iff.mp h3.1
    have h1 := Bool.and_eq_true_iff.mp h2.1
    have hcn_len : fc.cn_k.length = 85 := beq_iff_eq.mp h1.1
    have hgc_len : fc.gc_k.length = 52 := beq_iff_eq.mp h1.2
    have hC2_pos : 0 < fc.C2_k := of_decide_eq_true h2.2
    have hlam_pos : 0 < fc.lam_k := of_decide_eq_true h3.2
    have hcloc_nn : 0 ≤ fc.cloc_d := of_decide_eq_true h4.2
    have hKU_even : fc.K_U % 2 = 0 := beq_iff_eq.mp h5.2
    have hKU_ge2 : 2 ≤ fc.K_U := of_decide_eq_true h6.2
    have hp_rng : checkPTermsRange fc = true := h7.2
    have hS2_pos : (0 : ℝ) < (sosScaleS2 : ℝ) := by norm_num [sosScaleS2]
    set f_pair := buildFExactS2 fc.ca0_m fc.cb0_m fc.cn_k
    set f0 : ℤ := f_pair.1
    set f_poly : List Trig3Term := f_pair.2
    set u0_int : ℤ := (((3 * fc.K_U) / 2 : Nat) : ℤ)
    set KU_z : ℤ := (fc.K_U : ℤ)
    have hu0_eq : (u0_int : ℝ) = ((3 : ℝ) / 2) * (KU_z : ℝ) := by
      have hu_z : 2 * u0_int = 3 * KU_z := by dsimp [u0_int, KU_z]; omega
      have hu_r : ((2 * u0_int : ℤ) : ℝ) = ((3 * KU_z : ℤ) : ℝ) := by exact_mod_cast hu_z
      push_cast at hu_r
      linarith only [hu_r]
    have hKU_pos : (0 : ℝ) < (KU_z : ℝ) := by
      dsimp [KU_z]; exact_mod_cast (by omega : 0 < fc.K_U)
    have hu0_nn : (0 : ℝ) ≤ (u0_int : ℝ) := by rw [hu0_eq]; positivity
    have hbuild_rhs : ∀ (rArr : Array (Option ℤ)),
        buildGroupedCertSigma fc.a_i fc.b_i fc.pk0_m fc.ca0_m fc.cb0_m
          fc.C2_k fc.lam_k fc.cn_k rArr = some gc → gc.rhs_41_d2 = rArr := by
      intro rArr hb
      dsimp [buildGroupedCertSigma] at hb
      split at hb
      · cases hb
      · split at hb
        · cases hb
        · injection hb with hgc_eq; rw [← hgc_eq]
    have hPhi0_ub : ∀ α β₀ : ℝ,
        (sosScaleS2 : ℝ) *
          (evalGList fc.gc_k gSpecs α β₀ * (2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α) -
            ((fc.C2_k : ℝ) / 10000) * (2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α) ^ 2) ≤
        (((2 * (fc.pk0_m.natAbs : ℤ) * sumIntNatAbs fc.gc_k) * 576000 +
          (4 * fc.C2_k * fc.pk0_m * fc.pk0_m) * 576 : ℤ) : ℝ) := by
      intro α β₀
      have hG := abs_evalGList_le fc.gc_k gSpecs α β₀
      have hpk_abs : |((fc.pk0_m : ℝ) / 1000)| = ((fc.pk0_m.natAbs : ℤ) : ℝ) / 1000 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 1000)]
        have : |(fc.pk0_m : ℝ)| = ((fc.pk0_m.natAbs : ℤ) : ℝ) := by
          exact_mod_cast Int.abs_eq_natAbs fc.pk0_m
        rw [this]
      have hsin_le : |2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α| ≤
          2 * (((fc.pk0_m.natAbs : ℤ) : ℝ) / 1000) := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hpk_abs]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one α)
      have hprod_le :
          evalGList fc.gc_k gSpecs α β₀ * (2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α) ≤
            ((sumIntNatAbs fc.gc_k : ℝ) / 10000) * (2 * (((fc.pk0_m.natAbs : ℤ) : ℝ) / 1000)) := by
        calc
          evalGList fc.gc_k gSpecs α β₀ * (2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α)
            ≤ |evalGList fc.gc_k gSpecs α β₀ * (2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α)| :=
              le_abs_self _
          _ = |evalGList fc.gc_k gSpecs α β₀| * |2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α| :=
              abs_mul _ _
          _ ≤ ((sumIntNatAbs fc.gc_k : ℝ) / 10000) * (2 * (((fc.pk0_m.natAbs : ℤ) : ℝ) / 1000)) :=
              mul_le_mul hG hsin_le (abs_nonneg _)
                (div_nonneg (by exact_mod_cast sumIntNatAbs_nonneg fc.gc_k) (by norm_num))
      have hC2_nn : (0 : ℝ) ≤ (fc.C2_k : ℝ) / 10000 := by
        have : (0 : ℝ) < (fc.C2_k : ℝ) := by exact_mod_cast hC2_pos
        positivity
      have hsq_nn : (0 : ℝ) ≤ ((fc.C2_k : ℝ) / 10000) * (2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α) ^ 2 := by
        positivity
      have hpk2_nn : (0 : ℝ) ≤ ((fc.C2_k : ℝ) / 10000) * (4 * ((fc.pk0_m : ℝ) / 1000) ^ 2) := by
        positivity
      have hunscaled :
          evalGList fc.gc_k gSpecs α β₀ * (2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α) -
            ((fc.C2_k : ℝ) / 10000) * (2 * ((fc.pk0_m : ℝ) / 1000) * Real.sin α) ^ 2 ≤
          ((sumIntNatAbs fc.gc_k : ℝ) / 10000) * (2 * (((fc.pk0_m.natAbs : ℤ) : ℝ) / 1000)) +
            ((fc.C2_k : ℝ) / 10000) * (4 * ((fc.pk0_m : ℝ) / 1000) ^ 2) := by
        linarith
      have hscaled := mul_le_mul_of_nonneg_left hunscaled hS2_pos.le
      have hrhs_id :
          (sosScaleS2 : ℝ) *
            (((sumIntNatAbs fc.gc_k : ℝ) / 10000) * (2 * (((fc.pk0_m.natAbs : ℤ) : ℝ) / 1000)) +
              ((fc.C2_k : ℝ) / 10000) * (4 * ((fc.pk0_m : ℝ) / 1000) ^ 2)) =
          (((2 * (fc.pk0_m.natAbs : ℤ) * sumIntNatAbs fc.gc_k) * 576000 +
            (4 * fc.C2_k * fc.pk0_m * fc.pk0_m) * 576 : ℤ) : ℝ) := by
        dsimp [sosScaleS2]; push_cast; ring
      linarith
    cases his1d : fc.is1d
    · -- 2D UNIVERSAL BRANCH (`fc.is1d = false`)
      simp only [his1d, Bool.not_false, ↓reduceIte] at hcomp
      set stA1 := fc.w_terms.foldl (fun acc (ma, ng, ac, bs) ↦
        trig3AddTerm acc ma ng 0 ac bs) (fc.w0_s2 - f0, [])
      set stA := f_poly.foldl (fun acc (da, db, dc, ac, bs) ↦
        trig3AddTerm acc da db dc (-ac) (-bs)) stA1
      by_cases hA : checkTrig3Kron 7 3 3 stA.1 stA.2 fc.blobs_A = true
      · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
        set W_l1_s2 : ℤ :=
          (fc.w0_s2.natAbs : ℤ) +
            (fc.w_terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
        set Phi0_ub_s2 : ℤ :=
          (2 * (fc.pk0_m.natAbs : ℤ) * sumIntNatAbs fc.gc_k) * 576000 +
            (4 * fc.C2_k * fc.pk0_m * fc.pk0_m) * 576
        set p_osc_l1_s2 : ℤ :=
          (fc.p_terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
        set B1_ub_e7 : ℤ := 1000 * sumIntNatAbs fc.gc_k + 4 * fc.C2_k * (fc.pk0_m.natAbs : ℤ)
        set tail_s2 : ℤ :=
          W_l1_s2 + B1_ub_e7 * u0_int * 576000 -
            fc.C2_k * (u0_int * u0_int) * 576000000 + Phi0_ub_s2
        by_cases htail_chk :
            (decide (B1_ub_e7 ≤ 2 * u0_int * fc.C2_k * 1000) &&
             decide (tail_s2 ≤ fc.p0_s2 - p_osc_l1_s2)) = true
        · simp only [htail_chk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
          have htc := Bool.and_eq_true_iff.mp htail_chk
          have hpeak_int : B1_ub_e7 ≤ 2 * u0_int * fc.C2_k * 1000 := of_decide_eq_true htc.1
          have htail_int : tail_s2 ≤ fc.p0_s2 - p_osc_l1_s2 := of_decide_eq_true htc.2
          set hb0 : ℤ × List Trig3Term :=
            (fc.w0_s2 - 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576, [])
          set hb1 := fc.w_terms.foldl (fun acc (ma, ng, ac, bs) ↦
            trig3AddTerm acc ma ng (ng * KU_z) ac bs) hb0
          set b1_st := trig3AddTerm (buildB1Terms2D fc.gc_k gSpecs (0, []))
            1 0 0 0 (4 * fc.C2_k * fc.pk0_m)
          set hb2 := b1_st.2.foldl (fun acc (da, db, _, ac7, bs7) ↦
            (trigEnvT1 KU_z).foldl (fun acc2 (kp, cp_s2) ↦
              let unit := cp_s2 / 20000000
              let a1 := trig3AddTerm acc2 da db kp (-bs7 * unit) (ac7 * unit)
              trig3AddTerm a1 da db (-kp) (bs7 * unit) (-ac7 * unit)) acc) hb1
          set hb3 := (trigEnvE1 KU_z).foldl (fun acc (kp, cp_s2) ↦
            trig3AddTerm acc 0 0 kp (B1_ub_e7 * (cp_s2 / 10000000)) 0) hb2
          set hb4 := (trigEnvQ2 KU_z).foldl (fun acc (kp, cp_s2) ↦
            trig3AddTerm acc 0 0 kp (-fc.C2_k * (cp_s2 / 10000)) 0) hb3
          set hb5 := trig3AddTerm hb4 2 0 0 (2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576) 0
          set hb6 := addPhi0Terms2D fc.pk0_m fc.gc_k gSpecs hb5
          set hb :=
            if decide (0 < fc.cloc_d) then
              trigEnvDC.foldl (fun acc (kp, cp_s2) ↦
                trig3AddTerm acc 0 0 kp (fc.cloc_d * (cp_s2 / 10)) 0) hb6
            else hb6
          set stB1 := fc.p_terms.foldl (fun acc (ma, nb, ac, bs) ↦
            trig3AddTerm acc ma nb 0 ac bs) (fc.p0_s2 - hb.1, [])
          set stB := hb.2.foldl (fun acc (d1, d2, d3, ac, bs) ↦
            trig3AddTerm acc d1 d2 d3 (-ac) (-bs)) stB1
          by_cases hB : checkTrig3Kron 8 4 (3 * fc.K_U) stB.1 stB.2 fc.blobs_B = true
          · simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
            set rhsList : List (Option ℤ) := (List.range 41).map (fun mm ↦
              some (rhsD2Ceil (u2dModeS2 fc mm) (exactN2gNumK2 mm fc.gc_k) fc.lam_k))
            have hrhs_eq : gc.rhs_41_d2 = rhsList.toArray := hbuild_rhs rhsList.toArray hcomp
            refine ⟨hcn_len, hgc_len, hC2_pos, hlam_pos, hp_rng, by rwa [hrhs_eq], Or.inl ⟨rfl, ?_, ?_⟩⟩
            · intro mm hmm
              rw [hrhs_eq]
              simp [rhsList, hmm]
            · intro α β₀ φ x
              dsimp only []
              set pk0 : ℝ := (fc.pk0_m : ℝ) / 1000
              set C2 : ℝ := (fc.C2_k : ℝ) / 10000
              set u : ℝ := x + 2 * pk0 * Real.sin α
              set γ : ℝ := β₀ + u
              have hγ_eq : β₀ + x + 2 * pk0 * Real.sin α = γ := by dsimp [γ, u]; ring
              rw [hγ_eq]
              set Gval : ℝ := evalGList fc.gc_k gSpecs α β₀
              set B1_ab : ℝ := -Gval + 4 * C2 * pk0 * Real.sin α
              set Phi0_ab : ℝ := Gval * (2 * pk0 * Real.sin α) - C2 * (2 * pk0 * Real.sin α) ^ 2
              have hcancel : -Gval * x - C2 * x ^ 2 = B1_ab * u - C2 * u ^ 2 + Phi0_ab := by
                dsimp [B1_ab, Phi0_ab, u]; ring
              -- Stage A evaluation:
              set W_val : ℝ := (fc.w0_s2 : ℝ) +
                (fc.w_terms.map (fun (ma, ng, ac, bs) ↦
                  (ac : ℝ) * Real.cos ((ma : ℝ) * α + (ng : ℝ) * γ) +
                  (bs : ℝ) * Real.sin ((ma : ℝ) * α + (ng : ℝ) * γ))).sum
              have hstA1_ev : evalTrig3St stA1 α γ φ = W_val - (f0 : ℝ) := by
                dsimp [stA1, W_val]
                rw [evalTrig3St_foldl_mem _ _ _ α γ φ, evalTrig3St_nil]
                · push_cast; ring
                · intro wt _ st
                  rcases wt with ⟨ma, ng, ac, bs⟩
                  rw [evalTrig3St_addTerm]
                  simp only [Int.cast_zero, zero_mul, add_zero]
              have hstA_ev : evalTrig3St stA α γ φ = W_val - evalTrig3St (f0, f_poly) α γ φ := by
                dsimp [stA]
                rw [evalTrig3St_foldl_mem _ _ (fun t ↦ -evalTrig3Term t α γ φ) α γ φ]
                · rw [hstA1_ev, list_sum_map_neg]
                  dsimp [evalTrig3St, evalTrig3]; ring
                · intro t _ st
                  rcases t with ⟨da, db, dc, ac, bs⟩
                  rw [evalTrig3St_addTerm]
                  dsimp [evalTrig3Term]; push_cast; ring
              have hStageA : evalTrig3St (f0, f_poly) α γ φ ≤ W_val := by
                have hnn := evalTrig3_nonneg_of_checkTrig3Kron hA α γ φ
                change 0 ≤ evalTrig3St stA α γ φ at hnn
                linarith only [hnn, hstA_ev]
              have hB1_abs : |B1_ab| ≤ (B1_ub_e7 : ℝ) / 10000000 := by
                have hG := abs_evalGList_le fc.gc_k gSpecs α β₀
                have hC2_nn : (0 : ℝ) ≤ (fc.C2_k : ℝ) := by exact_mod_cast hC2_pos.le
                have hpk_abs : |(fc.pk0_m : ℝ)| = ((fc.pk0_m.natAbs : ℤ) : ℝ) := by
                  exact_mod_cast Int.abs_eq_natAbs fc.pk0_m
                have h2 : |4 * C2 * pk0 * Real.sin α| ≤
                    (4 * (fc.C2_k : ℝ) * ((fc.pk0_m.natAbs : ℤ) : ℝ)) / 10000000 := by
                  dsimp [C2, pk0]
                  have hrew : 4 * ((fc.C2_k : ℝ) / 10000) * ((fc.pk0_m : ℝ) / 1000) * Real.sin α =
                      ((4 * (fc.C2_k : ℝ) * (fc.pk0_m : ℝ)) / 10000000) * Real.sin α := by ring
                  rw [hrew, abs_mul, abs_div, abs_mul, abs_mul,
                    abs_of_pos (by norm_num : (0 : ℝ) < 10000000),
                    abs_of_pos (by norm_num : (0 : ℝ) < 4),
                    abs_of_nonneg hC2_nn, hpk_abs]
                  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one α)
                calc
                  |B1_ab| = |-Gval + 4 * C2 * pk0 * Real.sin α| := rfl
                  _ ≤ |-Gval| + |4 * C2 * pk0 * Real.sin α| := abs_add_le _ _
                  _ = |Gval| + |4 * C2 * pk0 * Real.sin α| := by rw [abs_neg]
                  _ ≤ (sumIntNatAbs fc.gc_k : ℝ) / 10000 +
                        (4 * (fc.C2_k : ℝ) * ((fc.pk0_m.natAbs : ℤ) : ℝ)) / 10000000 :=
                      add_le_add hG h2
                  _ = (B1_ub_e7 : ℝ) / 10000000 := by dsimp [B1_ub_e7]; push_cast; ring
              -- Split on `|u| ≤ u0_int` vs `u0_int < |u|`:
              suffices hS2_goal :
                  evalTrig3St (f0, f_poly) α γ φ +
                    (sosScaleS2 : ℝ) * (-Gval * x - C2 * x ^ 2) ≤
                  (sosScaleS2 : ℝ) * evalP2DCert fc α β₀ by
                dsimp [evalFCert]
                rw [div_eq_mul_inv]
                have hdiv := (div_le_iff₀ hS2_pos).mpr (by linarith only [hS2_goal] :
                  evalTrig3St (f0, f_poly) α γ φ + (sosScaleS2 : ℝ) * (-Gval * x - C2 * x ^ 2) ≤
                    evalP2DCert fc α β₀ * (sosScaleS2 : ℝ))
                have hlhs :
                    (evalTrig3St (f0, f_poly) α γ φ +
                      (sosScaleS2 : ℝ) * (-Gval * x - C2 * x ^ 2)) / (sosScaleS2 : ℝ) =
                    evalTrig3St (f0, f_poly) α γ φ * (sosScaleS2 : ℝ)⁻¹ - Gval * x - C2 * x ^ 2 := by
                  field_simp [hS2_pos.ne']; ring
                linarith only [hdiv, hlhs]
              rw [hcancel]
              by_cases hu_le : |u| ≤ (u0_int : ℝ)
              · -- Stage B region (`|u| ≤ (3 / 2) * K_U`)
                set ψ : ℝ := u / (KU_z : ℝ)
                have hu_ψ : u = (KU_z : ℝ) * ψ := by
                  dsimp [ψ]; rw [mul_div_cancel₀ _ hKU_pos.ne']
                have hψ_le : |ψ| ≤ (3 : ℝ) / 2 := by
                  dsimp [ψ]
                  rw [abs_div, abs_of_pos hKU_pos, div_le_iff₀ hKU_pos]
                  linarith only [hu_le, hu0_eq]
                have hhb1_ev :
                    evalTrig3St hb1 α β₀ ψ =
                      W_val - ((2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576 : ℤ) : ℝ) := by
                  dsimp [hb1, hb0, W_val]
                  rw [evalTrig3St_foldl_mem _ _ _ α β₀ ψ, evalTrig3St_nil]
                  · push_cast; ring
                  · intro wt _ st
                    rcases wt with ⟨ma, ng, ac, bs⟩
                    rw [evalTrig3St_addTerm]
                    have hang :
                        (ma : ℝ) * α + (ng : ℝ) * β₀ + ((ng * KU_z : ℤ) : ℝ) * ψ =
                          (ma : ℝ) * α + (ng : ℝ) * γ := by
                      dsimp [γ]; rw [hu_ψ]; push_cast; ring
                    rw [hang]
                obtain ⟨hb1_0_fst, hb1_0_dc, hb1_0_ev⟩ :=
                  buildB1Terms2D_props fc.gc_k gSpecs (0, []) α β₀ gSpecs_ne_zero (by simp)
                have hb1_st_fst : b1_st.1 = 0 := by
                  dsimp [b1_st]
                  rw [trig3AddTerm_fst_of_ne_zero _ 1 0 0 _ _ (Or.inl (by decide))]
                  exact hb1_0_fst
                have hb1_st_dc : ∀ t ∈ b1_st.2, t.2.2.1 = 0 :=
                  trig3AddTerm_preserves (fun _ _ c ↦ c = 0) (fun _ _ c hc ↦ by simp [hc])
                    _ 1 0 0 _ _ hb1_0_dc rfl
                have hb1_st_ev : evalTrig3 b1_st.2 α β₀ 0 = 10000000 * B1_ab := by
                  have htot : evalTrig3St b1_st α β₀ 0 = 10000000 * B1_ab := by
                    dsimp [b1_st]
                    rw [evalTrig3St_addTerm, hb1_0_ev, evalTrig3St_nil]
                    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_one, one_mul, zero_add]
                    dsimp [B1_ab, Gval, C2, pk0]; push_cast; ring
                  dsimp [evalTrig3St] at htot
                  rw [hb1_st_fst, Int.cast_zero, zero_add] at htot
                  exact htot
                have hhb2_ev :
                    evalTrig3St hb2 α β₀ ψ =
                      evalTrig3St hb1 α β₀ ψ +
                        (sosScaleS2 : ℝ) * B1_ab * ((KU_z : ℝ) * trigOddApprox ψ) := by
                  dsimp [hb2]
                  rw [evalTrig3St_foldl_mem _ _
                    (fun t ↦ ((sosScaleS2 : ℝ) / 10000000) *
                      (evalTrig3Term t α β₀ 0) * ((KU_z : ℝ) * trigOddApprox ψ)) α β₀ ψ]
                  · have hmap :
                        (b1_st.2.map (fun t ↦ ((sosScaleS2 : ℝ) / 10000000) *
                          evalTrig3Term t α β₀ 0 * ((KU_z : ℝ) * trigOddApprox ψ))).sum =
                        ((sosScaleS2 : ℝ) / 10000000) * evalTrig3 b1_st.2 α β₀ 0 *
                          ((KU_z : ℝ) * trigOddApprox ψ) := by
                      dsimp [evalTrig3]
                      induction b1_st.2 with
                      | nil => simp
                      | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; linarith
                    rw [hmap, hb1_st_ev]; ring
                  · intro t ht st
                    have hdc0 : t.2.2.1 = 0 := hb1_st_dc t ht
                    rcases t with ⟨da, db, dc, ac7, bs7⟩
                    dsimp only at hdc0
                    subst hdc0
                    rw [evalTrig3St_T1_step]
                    dsimp [evalTrig3Term]
                    simp only [Int.cast_zero, zero_mul, add_zero]
                have hhb3_ev := evalTrig3St_E1 KU_z B1_ub_e7 hb2 α β₀ ψ
                have hhb4_ev := evalTrig3St_Q2 KU_z fc.C2_k hb3 α β₀ ψ
                have hhb5_ev :
                    evalTrig3St hb5 α β₀ ψ =
                      evalTrig3St hb4 α β₀ ψ +
                        ((2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576 : ℤ) : ℝ) * Real.cos (2 * α) := by
                  dsimp [hb5]
                  rw [evalTrig3St_addTerm]
                  simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_ofNat]
                have hhb6_ev : evalTrig3St hb6 α β₀ ψ =
                    evalTrig3St hb5 α β₀ ψ +
                      (sosScaleS2 : ℝ) * Gval * (2 * pk0 * Real.sin α) :=
                  addPhi0Terms2D_eval fc.pk0_m fc.gc_k gSpecs hb5 α β₀ ψ
                have hhb_ge : evalTrig3St hb6 α β₀ ψ ≤ evalTrig3St hb α β₀ ψ := by
                  dsimp [hb]
                  by_cases hcl : decide (0 < fc.cloc_d) = true
                  · simp only [hcl, ↓reduceIte]
                    rw [evalTrig3St_DC]
                    have hcl_pos : (0 : ℝ) < (fc.cloc_d : ℝ) := by
                      exact_mod_cast of_decide_eq_true hcl
                    have hdc_nn := dcLocalizer_nonneg_of_abs_le_three_halves hψ_le
                    have hprod_nn : 0 ≤ (sosScaleS2 : ℝ) * ((fc.cloc_d : ℝ) / 10) * dcLocalizer ψ := by
                      positivity
                    linarith only [hprod_nn]
                  · simp only [hcl, Bool.false_eq_true, ↓reduceIte]; exact le_refl _
                have hstB1_ev :
                    evalTrig3St stB1 α β₀ ψ = (sosScaleS2 : ℝ) * evalP2DCert fc α β₀ - (hb.1 : ℝ) := by
                  dsimp [stB1, evalP2DCert]
                  rw [evalTrig3St_foldl_mem _ _ _ α β₀ ψ, evalTrig3St_nil]
                  · field_simp [hS2_pos.ne']; push_cast; ring
                  · intro pt _ st
                    rcases pt with ⟨ma, nb, ac, bs⟩
                    rw [evalTrig3St_addTerm]
                    simp only [Int.cast_zero, zero_mul, add_zero]
                have hstB_ev :
                    evalTrig3St stB α β₀ ψ =
                      (sosScaleS2 : ℝ) * evalP2DCert fc α β₀ - evalTrig3St hb α β₀ ψ := by
                  dsimp [stB]
                  rw [evalTrig3St_foldl_mem _ _ (fun t ↦ -evalTrig3Term t α β₀ ψ) α β₀ ψ]
                  · rw [hstB1_ev, list_sum_map_neg]
                    dsimp [evalTrig3St, evalTrig3]; ring
                  · intro t _ st
                    rcases t with ⟨d1, d2, d3, ac, bs⟩
                    rw [evalTrig3St_addTerm]
                    dsimp [evalTrig3Term]; push_cast; ring
                have hStageB : evalTrig3St hb α β₀ ψ ≤ (sosScaleS2 : ℝ) * evalP2DCert fc α β₀ := by
                  have hnn := evalTrig3_nonneg_of_checkTrig3Kron hB α β₀ ψ
                  change 0 ≤ evalTrig3St stB α β₀ ψ at hnn
                  linarith only [hnn, hstB_ev]
                -- Combine Stage B envelopes:
                have hB1_env :
                    B1_ab * u ≤
                      B1_ab * ((KU_z : ℝ) * trigOddApprox ψ) +
                        ((B1_ub_e7 : ℝ) / 10000000) * ((KU_z : ℝ) * trigOddErr ψ) := by
                  have hrem : u - (KU_z : ℝ) * trigOddApprox ψ =
                      (KU_z : ℝ) * (ψ - trigOddApprox ψ) := by rw [hu_ψ]; ring
                  have herr := abs_sub_trigOddApprox_le hψ_le
                  have herr_nn : 0 ≤ trigOddErr ψ := (abs_nonneg _).trans herr
                  have hprod :
                      B1_ab * (u - (KU_z : ℝ) * trigOddApprox ψ) ≤
                        ((B1_ub_e7 : ℝ) / 10000000) * ((KU_z : ℝ) * trigOddErr ψ) := by
                    rw [hrem]
                    calc
                      B1_ab * ((KU_z : ℝ) * (ψ - trigOddApprox ψ))
                        ≤ |B1_ab * ((KU_z : ℝ) * (ψ - trigOddApprox ψ))| := le_abs_self _
                      _ = |B1_ab| * ((KU_z : ℝ) * |ψ - trigOddApprox ψ|) := by
                          rw [abs_mul, abs_mul, abs_of_pos hKU_pos]
                      _ ≤ ((B1_ub_e7 : ℝ) / 10000000) * ((KU_z : ℝ) * trigOddErr ψ) :=
                          mul_le_mul hB1_abs
                            (mul_le_mul_of_nonneg_left herr hKU_pos.le)
                            (by positivity)
                            (le_trans (abs_nonneg _) hB1_abs)
                  linarith only [hprod]
                have hQ2_env :
                    -C2 * ((KU_z : ℝ) ^ 2 *
                        ((5 : ℝ) / 2 - (8 : ℝ) / 3 * Real.cos ψ +
                          (1 : ℝ) / 6 * Real.cos (2 * ψ))) ≥ -C2 * u ^ 2 := by
                  have hq := trigQuadMinorant_le_sq ψ
                  have hC2_r : (0 : ℝ) < C2 := by
                    dsimp [C2]
                    have : (0 : ℝ) < (fc.C2_k : ℝ) := by exact_mod_cast hC2_pos
                    positivity
                  have hu2 : u ^ 2 = (KU_z : ℝ) ^ 2 * ψ ^ 2 := by rw [hu_ψ]; ring
                  have hq_ku := mul_le_mul_of_nonneg_left hq (sq_nonneg (KU_z : ℝ))
                  have hq_c2 := mul_le_mul_of_nonneg_left hq_ku hC2_r.le
                  rw [← hu2] at hq_c2
                  linarith only [hq_c2]
                have hcos2 :
                    -((2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576 : ℤ) : ℝ) +
                      ((2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576 : ℤ) : ℝ) * Real.cos (2 * α) =
                    -(sosScaleS2 : ℝ) * C2 * (2 * pk0 * Real.sin α) ^ 2 := by
                  have hc2 : Real.cos (2 * α) = 1 - 2 * (Real.sin α) ^ 2 := by
                    rw [Real.cos_two_mul]
                    have hsc := Real.sin_sq_add_cos_sq α
                    linarith only [hsc]
                  rw [hc2]
                  dsimp [sosScaleS2, C2, pk0]; push_cast; ring
                have hhb6_tot :
                    evalTrig3St (f0, f_poly) α γ φ +
                      (sosScaleS2 : ℝ) * (B1_ab * u - C2 * u ^ 2 + Phi0_ab) ≤
                    evalTrig3St hb6 α β₀ ψ := by
                  have hB1_s2 := mul_le_mul_of_nonneg_left hB1_env hS2_pos.le
                  have hQ2_s2 := mul_le_mul_of_nonneg_left hQ2_env.le hS2_pos.le
                  have hphi_id : (sosScaleS2 : ℝ) * Phi0_ab =
                      (sosScaleS2 : ℝ) * Gval * (2 * pk0 * Real.sin α) -
                        (sosScaleS2 : ℝ) * C2 * (2 * pk0 * Real.sin α) ^ 2 := by
                    dsimp [Phi0_ab]; ring
                  have hC2_id : ((sosScaleS2 : ℝ) / 10000) * (fc.C2_k : ℝ) = (sosScaleS2 : ℝ) * C2 := by
                    dsimp [C2]; ring
                  have hB1u_id : ((sosScaleS2 : ℝ) / 10000000) * (B1_ub_e7 : ℝ) =
                      (sosScaleS2 : ℝ) * ((B1_ub_e7 : ℝ) / 10000000) := by ring
                  rw [hhb6_ev, hhb5_ev, hhb4_ev, hhb3_ev, hhb2_ev, hhb1_ev, hC2_id, hB1u_id]
                  linarith only [hStageA, hB1_s2, hQ2_s2, hcos2, hphi_id]
                linarith only [hhb6_tot, hhb_ge, hStageB]
              · -- Tail region (`u0_int < |u|`)
                push Not at hu_le
                have hW_ub : W_val ≤ (W_l1_s2 : ℝ) := by
                  dsimp [W_val, W_l1_s2]
                  rw [Int.cast_add]
                  have hw0 : (fc.w0_s2 : ℝ) ≤ ((fc.w0_s2.natAbs : ℤ) : ℝ) := by
                    have h1 : (fc.w0_s2 : ℝ) ≤ |(fc.w0_s2 : ℝ)| := le_abs_self _
                    have h2 : |(fc.w0_s2 : ℝ)| = ((fc.w0_s2.natAbs : ℤ) : ℝ) := by
                      exact_mod_cast Int.abs_eq_natAbs fc.w0_s2
                    linarith only [h1, h2]
                  have hw_osc := (le_abs_self _).trans (abs_list_trig2_le_hypot fc.w_terms α γ)
                  exact add_le_add hw0 hw_osc
                have hP_lb : ((fc.p0_s2 - p_osc_l1_s2 : ℤ) : ℝ) ≤
                    (sosScaleS2 : ℝ) * evalP2DCert fc α β₀ := by
                  dsimp [evalP2DCert, p_osc_l1_s2]
                  rw [mul_div_cancel₀ _ hS2_pos.ne', Int.cast_sub]
                  have hp_osc := neg_le_of_abs_le (abs_list_trig2_le_hypot fc.p_terms α β₀)
                  linarith only [hp_osc]
                have hB1_u : B1_ab * u ≤ ((B1_ub_e7 : ℝ) / 10000000) * |u| := by
                  calc
                    B1_ab * u ≤ |B1_ab * u| := le_abs_self _
                    _ = |B1_ab| * |u| := abs_mul _ _
                    _ ≤ ((B1_ub_e7 : ℝ) / 10000000) * |u| :=
                        mul_le_mul_of_nonneg_right hB1_abs (abs_nonneg u)
                have hC2_pos_r : (0 : ℝ) < C2 := by
                  dsimp [C2]
                  have : (0 : ℝ) < (fc.C2_k : ℝ) := by exact_mod_cast hC2_pos
                  positivity
                have hpeak_r : (B1_ub_e7 : ℝ) / 10000000 ≤ 2 * (u0_int : ℝ) * C2 := by
                  have hp : (B1_ub_e7 : ℝ) ≤ ((2 * u0_int * fc.C2_k * 1000 : ℤ) : ℝ) := by
                    exact_mod_cast hpeak_int
                  have hid : ((2 * u0_int * fc.C2_k * 1000 : ℤ) : ℝ) / 10000000 =
                      2 * (u0_int : ℝ) * C2 := by dsimp [C2]; push_cast; ring
                  have hp_div : (B1_ub_e7 : ℝ) / 10000000 ≤
                      ((2 * u0_int * fc.C2_k * 1000 : ℤ) : ℝ) / 10000000 :=
                    div_le_div_of_nonneg_right hp (by norm_num)
                  linarith only [hp_div, hid]
                have hquad := tail_quad_mono hC2_pos_r hu0_nn hpeak_r hu_le.le
                have hu2_abs : |u| ^ 2 = u ^ 2 := sq_abs u
                rw [hu2_abs] at hquad
                have hquad_s2 := mul_le_mul_of_nonneg_left
                  (show B1_ab * u - C2 * u ^ 2 ≤
                    ((B1_ub_e7 : ℝ) / 10000000) * (u0_int : ℝ) - C2 * (u0_int : ℝ) ^ 2
                    by linarith only [hB1_u, hquad]) hS2_pos.le
                have hPhi0_s2 : (sosScaleS2 : ℝ) * Phi0_ab ≤ (Phi0_ub_s2 : ℝ) :=
                  hPhi0_ub α β₀
                have htail_r : (tail_s2 : ℝ) ≤ ((fc.p0_s2 - p_osc_l1_s2 : ℤ) : ℝ) := by
                  exact_mod_cast htail_int
                have htail_def :
                    (W_l1_s2 : ℝ) +
                      (sosScaleS2 : ℝ) *
                        (((B1_ub_e7 : ℝ) / 10000000) * (u0_int : ℝ) - C2 * (u0_int : ℝ) ^ 2) +
                      (Phi0_ub_s2 : ℝ) = (tail_s2 : ℝ) := by
                  dsimp [tail_s2, sosScaleS2, C2]; push_cast; ring
                linarith only [hStageA, hW_ub, hquad_s2, hPhi0_s2, htail_def, htail_r, hP_lb]
          · simp [hB] at hcomp
        · simp [htail_chk] at hcomp
      · simp [hA] at hcomp
    · -- 1D RESONANT ORBIT BRANCH (`fc.is1d = true`)
      simp only [his1d, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
      generalize hml : modeLabel fc.mode_m = ml_res at hcomp
      cases ml_res with
      | none => cases hcomp
      | some pqab =>
          rcases pqab with ⟨p_n, q_n, a0_n, b0_n⟩
          dsimp only at hcomp
          set p : ℤ := (p_n : ℤ)
          set q : ℤ := (q_n : ℤ)
          set a0 : ℤ := (a0_n : ℤ)
          set b0 : ℤ := (b0_n : ℤ)
          set f1 := f_poly.foldl (fun acc (ma, ng, np_, ac_f, bs_f) ↦
            let sgn := paritySgn (ma * a0)
            trig3AddTerm acc (ma * q) ng np_ (ac_f * sgn) (bs_f * sgn)) (f0, [])
          set stA1 := fc.w_terms.foldl (fun acc (mt, ng, ac, bs) ↦
            trig3AddTerm acc mt ng 0 ac bs) (fc.w0_s2 - f1.1, [])
          set stA := f1.2.foldl (fun acc (da, db, dc, ac, bs) ↦
            trig3AddTerm acc da db dc (-ac) (-bs)) stA1
          by_cases hA : checkTrig3Kron fc.mw_th 3 3 stA.1 stA.2 fc.blobs_A = true
          · simp only [hA, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
            set W_l1_s2 : ℤ :=
              (fc.w0_s2.natAbs : ℤ) +
                (fc.w_terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
            set Phi0_ub_s2 : ℤ :=
              (2 * (fc.pk0_m.natAbs : ℤ) * sumIntNatAbs fc.gc_k) * 576000 +
                (4 * fc.C2_k * fc.pk0_m * fc.pk0_m) * 576
            set p_osc_l1_s2 : ℤ :=
              (fc.p_terms.map (fun (_, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
            set b1_st := trig3AddTerm (buildB1Terms1D p q a0 b0 fc.gc_k gSpecs (0, []))
              q 0 0 0 (4 * fc.C2_k * fc.pk0_m * paritySgn a0)
            set B1_ub_e7 : ℤ :=
              (b1_st.1.natAbs : ℤ) +
                (b1_st.2.map (fun (_, _, _, ac, bs) ↦ (fastHypotCeil ac bs : ℤ))).sum
            set tail_s2 : ℤ :=
              W_l1_s2 + B1_ub_e7 * u0_int * 576000 -
                fc.C2_k * (u0_int * u0_int) * 576000000 + Phi0_ub_s2
            by_cases htail_chk :
                (decide (B1_ub_e7 ≤ 2 * u0_int * fc.C2_k * 1000) &&
                 decide (tail_s2 ≤ fc.p0_s2 - p_osc_l1_s2)) = true
            · simp only [htail_chk, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
              have htc := Bool.and_eq_true_iff.mp htail_chk
              have hpeak_int : B1_ub_e7 ≤ 2 * u0_int * fc.C2_k * 1000 := of_decide_eq_true htc.1
              have htail_int : tail_s2 ≤ fc.p0_s2 - p_osc_l1_s2 := of_decide_eq_true htc.2
              set hb0 : ℤ × List Trig3Term :=
                (fc.w0_s2 - 2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576, [])
              set hb1 := fc.w_terms.foldl (fun acc (mt, ng, ac, bs) ↦
                let sgn := paritySgn (ng * b0)
                trig3AddTerm acc (mt + ng * p) 0 (ng * KU_z) (ac * sgn) (bs * sgn)) hb0
              set hb1_0 :=
                if b1_st.1 == 0 then hb1
                else
                  (trigEnvT1 KU_z).foldl (fun acc2 (kp, cp_s2) ↦
                    let unit := cp_s2 / 20000000
                    let a1 := trig3AddTerm acc2 0 0 kp 0 (b1_st.1 * unit)
                    trig3AddTerm a1 0 0 (-kp) 0 (-b1_st.1 * unit)) hb1
              set hb2 := b1_st.2.foldl (fun acc (dt, _, _, ac7, bs7) ↦
                (trigEnvT1 KU_z).foldl (fun acc2 (kp, cp_s2) ↦
                  let unit := cp_s2 / 20000000
                  let a1 := trig3AddTerm acc2 dt 0 kp (-bs7 * unit) (ac7 * unit)
                  trig3AddTerm a1 dt 0 (-kp) (bs7 * unit) (-ac7 * unit)) acc) hb1_0
              set hb3 := (trigEnvE1 KU_z).foldl (fun acc (kp, cp_s2) ↦
                trig3AddTerm acc 0 0 kp (B1_ub_e7 * (cp_s2 / 10000000)) 0) hb2
              set hb4 := (trigEnvQ2 KU_z).foldl (fun acc (kp, cp_s2) ↦
                trig3AddTerm acc 0 0 kp (-fc.C2_k * (cp_s2 / 10000)) 0) hb3
              set hb5 := trig3AddTerm hb4 (2 * q) 0 0 (2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576) 0
              set hb6 := addPhi0Terms1D p q a0 b0 (2 * fc.pk0_m * paritySgn a0) fc.gc_k gSpecs hb5
              set hb :=
                if decide (0 < fc.cloc_d) then
                  trigEnvDC.foldl (fun acc (kp, cp_s2) ↦
                    trig3AddTerm acc 0 0 kp (fc.cloc_d * (cp_s2 / 10)) 0) hb6
                else hb6
              set stB1 := fc.p_terms.foldl (fun acc (mt, _, ac, bs) ↦
                trig3AddTerm acc mt 0 0 ac bs) (fc.p0_s2 - hb.1, [])
              set stB := hb.2.foldl (fun acc (d1, _, d3, ac, bs) ↦
                trig3AddTerm acc d1 0 d3 (-ac) (-bs)) stB1
              by_cases hB : checkTrig3Kron fc.mp_th 0 (3 * fc.K_U) stB.1 stB.2 fc.blobs_B = true
              · simp only [hB, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcomp
                set rhsVal := rhsD2Ceil fc.p0_s2 (exactN2gNumK2 fc.mode_m fc.gc_k) fc.lam_k
                set rhsList : List (Option ℤ) :=
                  (List.range 41).map (fun mm ↦ if mm == fc.mode_m then some rhsVal else none)
                have hrhs_eq : gc.rhs_41_d2 = rhsList.toArray := hbuild_rhs rhsList.toArray hcomp
                refine ⟨hcn_len, hgc_len, hC2_pos, hlam_pos, hp_rng, by rwa [hrhs_eq],
                  Or.inr ⟨rfl, p_n, q_n, a0_n, b0_n, rfl, ?_, ?_⟩⟩
                · intro mm r hget
                  rw [hrhs_eq] at hget
                  have hlt : mm < 41 := by
                    by_contra hge
                    have : rhsList.toArray[mm]? = none := Array.getElem?_eq_none (by simp [rhsList]; omega)
                    rw [this] at hget; cases hget
                  simp only [rhsList, List.getElem?_toArray, List.getElem?_map, List.getElem?_range,
                    hlt, Option.map_some, Option.some.injEq] at hget
                  by_cases heq : (mm == fc.mode_m) = true
                  · simp only [heq, ↓reduceIte, Option.some.injEq] at hget
                    exact ⟨beq_iff_eq.mp heq, hget.symm⟩
                  · simp [heq] at hget
                · intro θ φ x
                  dsimp only []
                  set α : ℝ := (q_n : ℝ) * θ + (a0_n : ℝ) * Real.pi
                  set β₀ : ℝ := (p_n : ℝ) * θ + (b0_n : ℝ) * Real.pi
                  set pk0 : ℝ := (fc.pk0_m : ℝ) / 1000
                  set C2 : ℝ := (fc.C2_k : ℝ) / 10000
                  set u : ℝ := x + 2 * pk0 * Real.sin α
                  set γ : ℝ := β₀ + u
                  have hγ_eq : β₀ + x + 2 * pk0 * Real.sin α = γ := by dsimp [γ, u]; ring
                  rw [hγ_eq]
                  have hα_z : α = (q : ℝ) * θ + (a0 : ℝ) * Real.pi := by dsimp [α, q, a0]; push_cast; rfl
                  have hβ_z : β₀ = (p : ℝ) * θ + (b0 : ℝ) * Real.pi := by dsimp [β₀, p, b0]; push_cast; rfl
                  set Gval : ℝ := evalGList fc.gc_k gSpecs α β₀
                  set B1_ab : ℝ := -Gval + 4 * C2 * pk0 * Real.sin α
                  set Phi0_ab : ℝ := Gval * (2 * pk0 * Real.sin α) - C2 * (2 * pk0 * Real.sin α) ^ 2
                  have hcancel : -Gval * x - C2 * x ^ 2 = B1_ab * u - C2 * u ^ 2 + Phi0_ab := by
                    dsimp [B1_ab, Phi0_ab, u]; ring
                  -- 1D Stage A: `evalTrig3St f1 θ γ φ = evalTrig3St (f0, f_poly) α γ φ`
                  have hf1_ev : evalTrig3St f1 θ γ φ = evalTrig3St (f0, f_poly) α γ φ := by
                    dsimp [f1]
                    rw [evalTrig3St_foldl_mem _ _ (fun t ↦ evalTrig3Term t α γ φ) θ γ φ,
                      evalTrig3St_nil]
                    · dsimp [evalTrig3St, evalTrig3]
                    · intro t _ st
                      rcases t with ⟨ma, ng, np_, ac_f, bs_f⟩
                      rw [evalTrig3St_addTerm]
                      dsimp [evalTrig3Term]
                      have hang :
                          (ma : ℝ) * α + (ng : ℝ) * γ + (np_ : ℝ) * φ =
                            (((ma * q : ℤ) : ℝ) * θ + (ng : ℝ) * γ + (np_ : ℝ) * φ) +
                              ((ma * a0 : ℤ) : ℝ) * Real.pi := by
                        rw [hα_z]; push_cast; ring
                      rw [hang, cos_add_int_mul_pi, sin_add_int_mul_pi]
                      push_cast; ring
                  set W_val : ℝ := (fc.w0_s2 : ℝ) +
                    (fc.w_terms.map (fun (mt, ng, ac, bs) ↦
                      (ac : ℝ) * Real.cos ((mt : ℝ) * θ + (ng : ℝ) * γ) +
                      (bs : ℝ) * Real.sin ((mt : ℝ) * θ + (ng : ℝ) * γ))).sum
                  have hstA1_ev : evalTrig3St stA1 θ γ φ = W_val - (f1.1 : ℝ) := by
                    dsimp [stA1, W_val]
                    rw [evalTrig3St_foldl_mem _ _ _ θ γ φ, evalTrig3St_nil]
                    · push_cast; ring
                    · intro wt _ st
                      rcases wt with ⟨mt, ng, ac, bs⟩
                      rw [evalTrig3St_addTerm]
                      simp only [Int.cast_zero, zero_mul, add_zero]
                  have hstA_ev : evalTrig3St stA θ γ φ = W_val - evalTrig3St (f0, f_poly) α γ φ := by
                    rw [← hf1_ev]
                    dsimp [stA]
                    rw [evalTrig3St_foldl_mem _ _ (fun t ↦ -evalTrig3Term t θ γ φ) θ γ φ]
                    · rw [hstA1_ev, list_sum_map_neg]
                      dsimp [evalTrig3St, evalTrig3]; ring
                    · intro t _ st
                      rcases t with ⟨da, db, dc, ac, bs⟩
                      rw [evalTrig3St_addTerm]
                      dsimp [evalTrig3Term]; push_cast; ring
                  have hStageA : evalTrig3St (f0, f_poly) α γ φ ≤ W_val := by
                    have hnn := evalTrig3_nonneg_of_checkTrig3Kron hA θ γ φ
                    change 0 ≤ evalTrig3St stA θ γ φ at hnn
                    linarith only [hnn, hstA_ev]
                  -- Evaluate `b1_st` at `(θ, 0, 0)` and prove `|B1_ab| ≤ B1_ub_e7 / 10^7`:
                  obtain ⟨hb1_0_bc, hb1_0_ev⟩ :=
                    buildB1Terms1D_props p q a0 b0 fc.gc_k gSpecs (0, []) θ (by simp)
                  have hb1_st_bc : ∀ t ∈ b1_st.2, t.2.1 = 0 ∧ t.2.2.1 = 0 :=
                    trig3AddTerm_preserves (fun _ b c ↦ b = 0 ∧ c = 0)
                      (fun _ b c ⟨hb, hc⟩ ↦ ⟨by simp [hb], by simp [hc]⟩)
                      _ q 0 0 _ _ hb1_0_bc ⟨rfl, rfl⟩
                  have hb1_st_ev : evalTrig3St b1_st θ 0 0 = 10000000 * B1_ab := by
                    dsimp [b1_st]
                    rw [evalTrig3St_addTerm, hb1_0_ev, evalTrig3St_nil]
                    simp only [Int.cast_zero, zero_mul, add_zero, zero_add]
                    have hsin_α : Real.sin α = (paritySgn a0 : ℝ) * Real.sin ((q : ℝ) * θ) := by
                      rw [hα_z, sin_add_int_mul_pi]
                    dsimp [B1_ab, Gval, C2, pk0]
                    rw [← hα_z, ← hβ_z, hsin_α]
                    push_cast; ring
                  have hB1_abs : |B1_ab| ≤ (B1_ub_e7 : ℝ) / 10000000 := by
                    have htot_abs : |evalTrig3St b1_st θ 0 0| ≤ (B1_ub_e7 : ℝ) := by
                      dsimp [evalTrig3St, B1_ub_e7]
                      rw [Int.cast_add]
                      have h1 : |(b1_st.1 : ℝ)| = ((b1_st.1.natAbs : ℤ) : ℝ) := by
                        exact_mod_cast Int.abs_eq_natAbs b1_st.1
                      have h2 := abs_evalTrig3_le_sum_hypot b1_st.2 θ 0 0
                      exact (abs_add_le _ _).trans (by rw [h1]; exact add_le_add_right h2 _)
                    rw [hb1_st_ev, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 10000000)] at htot_abs
                    linarith only [htot_abs]
                  suffices hS2_goal :
                      evalTrig3St (f0, f_poly) α γ φ +
                        (sosScaleS2 : ℝ) * (-Gval * x - C2 * x ^ 2) ≤
                      (sosScaleS2 : ℝ) * evalP1DCert fc θ by
                    dsimp [evalFCert]
                    rw [div_eq_mul_inv]
                    have hdiv := (div_le_iff₀ hS2_pos).mpr (by linarith only [hS2_goal] :
                      evalTrig3St (f0, f_poly) α γ φ + (sosScaleS2 : ℝ) * (-Gval * x - C2 * x ^ 2) ≤
                        evalP1DCert fc θ * (sosScaleS2 : ℝ))
                    have hlhs :
                        (evalTrig3St (f0, f_poly) α γ φ +
                          (sosScaleS2 : ℝ) * (-Gval * x - C2 * x ^ 2)) / (sosScaleS2 : ℝ) =
                        evalTrig3St (f0, f_poly) α γ φ * (sosScaleS2 : ℝ)⁻¹ - Gval * x - C2 * x ^ 2 := by
                      field_simp [hS2_pos.ne']; ring
                    linarith only [hdiv, hlhs]
                  rw [hcancel]
                  by_cases hu_le : |u| ≤ (u0_int : ℝ)
                  · -- 1D Stage B (`|u| ≤ (3 / 2) * K_U`)
                    set ψ : ℝ := u / (KU_z : ℝ)
                    have hu_ψ : u = (KU_z : ℝ) * ψ := by
                      dsimp [ψ]; rw [mul_div_cancel₀ _ hKU_pos.ne']
                    have hψ_le : |ψ| ≤ (3 : ℝ) / 2 := by
                      dsimp [ψ]
                      rw [abs_div, abs_of_pos hKU_pos, div_le_iff₀ hKU_pos]
                      linarith only [hu_le, hu0_eq]
                    have hdb_pres : ∀ (s0 : ℤ × List Trig3Term) (da dc ac bs : ℤ),
                        (∀ t ∈ s0.2, t.2.1 = 0) → ∀ t ∈ (trig3AddTerm s0 da 0 dc ac bs).2, t.2.1 = 0 :=
                      fun s0 da dc ac bs hs0 ↦
                        trig3AddTerm_preserves (fun _ b _ ↦ b = 0) (fun _ b _ hb ↦ by simp [hb])
                          s0 da 0 dc ac bs hs0 rfl
                    have hT1_db : ∀ (da ac7 bs7 : ℤ) (s0 : ℤ × List Trig3Term),
                        (∀ t ∈ s0.2, t.2.1 = 0) →
                        ∀ t ∈ ((trigEnvT1 KU_z).foldl (fun acc2 (kp, cp_s2) ↦
                          let unit := cp_s2 / 20000000
                          let a1 := trig3AddTerm acc2 da 0 kp (-bs7 * unit) (ac7 * unit)
                          trig3AddTerm a1 da 0 (-kp) (bs7 * unit) (-ac7 * unit)) s0).2, t.2.1 = 0 :=
                      fun da ac7 bs7 s0 hs0 ↦
                        foldl_preserves (fun _ b _ ↦ b = 0) (trigEnvT1 KU_z) _
                          (fun _ _ st hst ↦ hdb_pres _ _ _ _ _ (hdb_pres _ _ _ _ _ hst)) s0 hs0
                    have hhb1_db : ∀ t ∈ hb1.2, t.2.1 = 0 :=
                      foldl_preserves (fun _ b _ ↦ b = 0) fc.w_terms _
                        (fun _ _ st hst ↦ hdb_pres _ _ _ _ _ hst) hb0 (by simp [hb0])
                    have hhb1_0_db : ∀ t ∈ hb1_0.2, t.2.1 = 0 := by
                      dsimp [hb1_0]
                      split
                      · exact hhb1_db
                      · exact foldl_preserves (fun _ b _ ↦ b = 0) (trigEnvT1 KU_z) _
                          (fun _ _ st hst ↦ hdb_pres _ _ _ _ _ (hdb_pres _ _ _ _ _ hst)) hb1 hhb1_db
                    have hhb2_db : ∀ t ∈ hb2.2, t.2.1 = 0 :=
                      foldl_preserves (fun _ b _ ↦ b = 0) b1_st.2 _
                        (fun t _ st hst ↦ by
                          rcases t with ⟨dt, db, dc, ac7, bs7⟩
                          exact hT1_db dt ac7 bs7 st hst) hb1_0 hhb1_0_db
                    have hhb3_db : ∀ t ∈ hb3.2, t.2.1 = 0 :=
                      foldl_preserves (fun _ b _ ↦ b = 0) (trigEnvE1 KU_z) _
                        (fun _ _ st hst ↦ hdb_pres _ _ _ _ _ hst) hb2 hhb2_db
                    have hhb4_db : ∀ t ∈ hb4.2, t.2.1 = 0 :=
                      foldl_preserves (fun _ b _ ↦ b = 0) (trigEnvQ2 KU_z) _
                        (fun _ _ st hst ↦ hdb_pres _ _ _ _ _ hst) hb3 hhb3_db
                    have hhb5_db : ∀ t ∈ hb5.2, t.2.1 = 0 := hdb_pres hb4 (2 * q) 0 _ _ hhb4_db
                    obtain ⟨hhb6_db, hhb6_ev_raw⟩ :=
                      addPhi0Terms1D_props p q a0 b0 fc.pk0_m fc.gc_k gSpecs hb5 θ ψ hhb5_db
                    have hhb_db : ∀ t ∈ hb.2, t.2.1 = 0 := by
                      dsimp [hb]
                      split
                      · exact foldl_preserves (fun _ b _ ↦ b = 0) trigEnvDC _
                          (fun _ _ st hst ↦ hdb_pres _ _ _ _ _ hst) hb6 hhb6_db
                      · exact hhb6_db
                    -- Evaluate `hb1..hb6` at `(θ, 0, ψ)`:
                    have hhb1_ev :
                        evalTrig3St hb1 θ 0 ψ =
                          W_val - ((2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576 : ℤ) : ℝ) := by
                      dsimp [hb1, hb0, W_val]
                      rw [evalTrig3St_foldl_mem _ _ _ θ 0 ψ, evalTrig3St_nil]
                      · push_cast; ring
                      · intro wt _ st
                        rcases wt with ⟨mt, ng, ac, bs⟩
                        rw [evalTrig3St_addTerm]
                        have hang :
                            (mt : ℝ) * θ + (ng : ℝ) * γ =
                              (((mt + ng * p : ℤ) : ℝ) * θ + ((0 : ℤ) : ℝ) * 0 +
                                ((ng * KU_z : ℤ) : ℝ) * ψ) + ((ng * b0 : ℤ) : ℝ) * Real.pi := by
                          dsimp [γ]; rw [hβ_z, hu_ψ]; push_cast; ring
                        rw [hang, cos_add_int_mul_pi, sin_add_int_mul_pi]
                        push_cast; ring
                    have hhb1_0_ev :
                        evalTrig3St hb1_0 θ 0 ψ =
                          evalTrig3St hb1 θ 0 ψ +
                            ((sosScaleS2 : ℝ) / 10000000) * (b1_st.1 : ℝ) *
                              ((KU_z : ℝ) * trigOddApprox ψ) := by
                      dsimp [hb1_0]
                      by_cases hb0_z : (b1_st.1 == 0) = true
                      · have hz : b1_st.1 = 0 := beq_iff_eq.mp hb0_z
                        simp [hz]
                      · simp only [hb0_z, Bool.false_eq_true, ↓reduceIte]
                        have hstep0 := evalTrig3St_T1_step KU_z 0 0 b1_st.1 0 hb1 θ 0 ψ
                        simp only [neg_zero, zero_mul, Int.cast_zero, add_zero, Real.cos_zero,
                          mul_one, Real.sin_zero] at hstep0
                        exact hstep0
                    have hhb2_ev :
                        evalTrig3St hb2 θ 0 ψ =
                          evalTrig3St hb1 θ 0 ψ +
                            (sosScaleS2 : ℝ) * B1_ab * ((KU_z : ℝ) * trigOddApprox ψ) := by
                      dsimp [hb2]
                      rw [evalTrig3St_foldl_mem _ _
                        (fun t ↦ ((sosScaleS2 : ℝ) / 10000000) *
                          (evalTrig3Term t θ 0 0) * ((KU_z : ℝ) * trigOddApprox ψ)) θ 0 ψ]
                      · have hmap :
                            (b1_st.2.map (fun t ↦ ((sosScaleS2 : ℝ) / 10000000) *
                              evalTrig3Term t θ 0 0 * ((KU_z : ℝ) * trigOddApprox ψ))).sum =
                            ((sosScaleS2 : ℝ) / 10000000) * evalTrig3 b1_st.2 θ 0 0 *
                              ((KU_z : ℝ) * trigOddApprox ψ) := by
                          dsimp [evalTrig3]
                          induction b1_st.2 with
                          | nil => simp
                          | cons hd tl ih => simp only [List.map_cons, List.sum_cons]; linarith
                        rw [hmap, hhb1_0_ev]
                        have htot := hb1_st_ev
                        dsimp [evalTrig3St] at htot
                        have hid : ((sosScaleS2 : ℝ) / 10000000) * (b1_st.1 : ℝ) * ((KU_z : ℝ) * trigOddApprox ψ) +
                            ((sosScaleS2 : ℝ) / 10000000) * evalTrig3 b1_st.2 θ 0 0 * ((KU_z : ℝ) * trigOddApprox ψ) =
                            ((sosScaleS2 : ℝ) / 10000000) * ((b1_st.1 : ℝ) + evalTrig3 b1_st.2 θ 0 0) *
                              ((KU_z : ℝ) * trigOddApprox ψ) := by ring
                        rw [add_assoc, hid, htot]; ring
                      · intro t ht st
                        have ⟨hdb0, hdc0⟩ := hb1_st_bc t ht
                        rcases t with ⟨dt, db, dc, ac7, bs7⟩
                        dsimp only at hdb0 hdc0
                        subst hdb0 hdc0
                        rw [evalTrig3St_T1_step]
                        dsimp [evalTrig3Term]
                        simp only [Int.cast_zero, zero_mul, add_zero]
                    have hhb3_ev := evalTrig3St_E1 KU_z B1_ub_e7 hb2 θ 0 ψ
                    have hhb4_ev := evalTrig3St_Q2 KU_z fc.C2_k hb3 θ 0 ψ
                    have hhb5_ev :
                        evalTrig3St hb5 θ 0 ψ =
                          evalTrig3St hb4 θ 0 ψ +
                            ((2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576 : ℤ) : ℝ) *
                              Real.cos (2 * ((q : ℝ) * θ)) := by
                      dsimp [hb5]
                      rw [evalTrig3St_addTerm]
                      have hang : ((2 * q : ℤ) : ℝ) * θ + ((0 : ℤ) : ℝ) * 0 + ((0 : ℤ) : ℝ) * ψ =
                          2 * ((q : ℝ) * θ) := by push_cast; ring
                      rw [hang]; push_cast; ring
                    have hhb6_ev : evalTrig3St hb6 θ 0 ψ =
                        evalTrig3St hb5 θ 0 ψ +
                          (sosScaleS2 : ℝ) * Gval * (2 * pk0 * Real.sin α) := by
                      dsimp [Gval, pk0]
                      rw [hα_z, hβ_z]
                      exact hhb6_ev_raw
                    have hhb_ge : evalTrig3St hb6 θ 0 ψ ≤ evalTrig3St hb θ 0 ψ := by
                      dsimp [hb]
                      by_cases hcl : decide (0 < fc.cloc_d) = true
                      · simp only [hcl, ↓reduceIte]
                        rw [evalTrig3St_DC]
                        have hcl_pos : (0 : ℝ) < (fc.cloc_d : ℝ) := by
                          exact_mod_cast of_decide_eq_true hcl
                        have hdc_nn := dcLocalizer_nonneg_of_abs_le_three_halves hψ_le
                        have hprod_nn : 0 ≤ (sosScaleS2 : ℝ) * ((fc.cloc_d : ℝ) / 10) * dcLocalizer ψ := by
                          positivity
                        linarith only [hprod_nn]
                      · simp only [hcl, Bool.false_eq_true, ↓reduceIte]; exact le_refl _
                    have hstB1_ev :
                        evalTrig3St stB1 θ 0 ψ = (sosScaleS2 : ℝ) * evalP1DCert fc θ - (hb.1 : ℝ) := by
                      dsimp [stB1, evalP1DCert]
                      rw [evalTrig3St_foldl_mem _ _ _ θ 0 ψ, evalTrig3St_nil]
                      · field_simp [hS2_pos.ne']; push_cast; ring
                      · intro pt _ st
                        rcases pt with ⟨mt, nb, ac, bs⟩
                        rw [evalTrig3St_addTerm]
                        simp only [Int.cast_zero, zero_mul, add_zero]
                    have hstB_ev :
                        evalTrig3St stB θ 0 ψ =
                          (sosScaleS2 : ℝ) * evalP1DCert fc θ - evalTrig3St hb θ 0 ψ := by
                      dsimp [stB]
                      rw [evalTrig3St_foldl_mem _ _ (fun t ↦ -evalTrig3Term t θ 0 ψ) θ 0 ψ]
                      · rw [hstB1_ev, list_sum_map_neg]
                        dsimp [evalTrig3St, evalTrig3]; ring
                      · intro t ht st
                        have hdb0 : t.2.1 = 0 := hhb_db t ht
                        rcases t with ⟨d1, d2, d3, ac, bs⟩
                        dsimp only at hdb0
                        subst hdb0
                        rw [evalTrig3St_addTerm]
                        dsimp [evalTrig3Term]; push_cast; ring
                    have hStageB : evalTrig3St hb θ 0 ψ ≤ (sosScaleS2 : ℝ) * evalP1DCert fc θ := by
                      have hnn := evalTrig3_nonneg_of_checkTrig3Kron hB θ 0 ψ
                      change 0 ≤ evalTrig3St stB θ 0 ψ at hnn
                      linarith only [hnn, hstB_ev]
                    have hB1_env :
                        B1_ab * u ≤
                          B1_ab * ((KU_z : ℝ) * trigOddApprox ψ) +
                            ((B1_ub_e7 : ℝ) / 10000000) * ((KU_z : ℝ) * trigOddErr ψ) := by
                      have hrem : u - (KU_z : ℝ) * trigOddApprox ψ =
                          (KU_z : ℝ) * (ψ - trigOddApprox ψ) := by rw [hu_ψ]; ring
                      have herr := abs_sub_trigOddApprox_le hψ_le
                      have hprod :
                          B1_ab * (u - (KU_z : ℝ) * trigOddApprox ψ) ≤
                            ((B1_ub_e7 : ℝ) / 10000000) * ((KU_z : ℝ) * trigOddErr ψ) := by
                        rw [hrem]
                        calc
                          B1_ab * ((KU_z : ℝ) * (ψ - trigOddApprox ψ))
                            ≤ |B1_ab * ((KU_z : ℝ) * (ψ - trigOddApprox ψ))| := le_abs_self _
                          _ = |B1_ab| * ((KU_z : ℝ) * |ψ - trigOddApprox ψ|) := by
                              rw [abs_mul, abs_mul, abs_of_pos hKU_pos]
                          _ ≤ ((B1_ub_e7 : ℝ) / 10000000) * ((KU_z : ℝ) * trigOddErr ψ) :=
                              mul_le_mul hB1_abs
                                (mul_le_mul_of_nonneg_left herr hKU_pos.le)
                                (by positivity)
                                (le_trans (abs_nonneg _) hB1_abs)
                      linarith only [hprod]
                    have hQ2_env :
                        -C2 * ((KU_z : ℝ) ^ 2 *
                            ((5 : ℝ) / 2 - (8 : ℝ) / 3 * Real.cos ψ +
                              (1 : ℝ) / 6 * Real.cos (2 * ψ))) ≥ -C2 * u ^ 2 := by
                      have hq := trigQuadMinorant_le_sq ψ
                      have hC2_r : (0 : ℝ) < C2 := by
                        dsimp [C2]
                        have : (0 : ℝ) < (fc.C2_k : ℝ) := by exact_mod_cast hC2_pos
                        positivity
                      have hu2 : u ^ 2 = (KU_z : ℝ) ^ 2 * ψ ^ 2 := by rw [hu_ψ]; ring
                      have hq_ku := mul_le_mul_of_nonneg_left hq (sq_nonneg (KU_z : ℝ))
                      have hq_c2 := mul_le_mul_of_nonneg_left hq_ku hC2_r.le
                      rw [← hu2] at hq_c2
                      linarith only [hq_c2]
                    have hsin_sq_α : (Real.sin α) ^ 2 = (Real.sin ((q : ℝ) * θ)) ^ 2 := by
                      rw [hα_z, sin_add_int_mul_pi, mul_pow, paritySgn_sq, one_mul]
                    have hcos2 :
                        -((2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576 : ℤ) : ℝ) +
                          ((2 * fc.C2_k * fc.pk0_m * fc.pk0_m * 576 : ℤ) : ℝ) *
                            Real.cos (2 * ((q : ℝ) * θ)) =
                        -(sosScaleS2 : ℝ) * C2 * (2 * pk0 * Real.sin α) ^ 2 := by
                      have hc2 : Real.cos (2 * ((q : ℝ) * θ)) =
                          1 - 2 * (Real.sin ((q : ℝ) * θ)) ^ 2 := by
                        rw [Real.cos_two_mul]
                        have hsc := Real.sin_sq_add_cos_sq ((q : ℝ) * θ)
                        linarith only [hsc]
                      rw [hc2, ← hsin_sq_α]
                      dsimp [sosScaleS2, C2, pk0]; push_cast; ring
                    have hhb6_tot :
                        evalTrig3St (f0, f_poly) α γ φ +
                          (sosScaleS2 : ℝ) * (B1_ab * u - C2 * u ^ 2 + Phi0_ab) ≤
                        evalTrig3St hb6 θ 0 ψ := by
                      have hB1_s2 := mul_le_mul_of_nonneg_left hB1_env hS2_pos.le
                      have hQ2_s2 := mul_le_mul_of_nonneg_left hQ2_env.le hS2_pos.le
                      have hphi_id : (sosScaleS2 : ℝ) * Phi0_ab =
                          (sosScaleS2 : ℝ) * Gval * (2 * pk0 * Real.sin α) -
                            (sosScaleS2 : ℝ) * C2 * (2 * pk0 * Real.sin α) ^ 2 := by
                        dsimp [Phi0_ab]; ring
                      have hC2_id : ((sosScaleS2 : ℝ) / 10000) * (fc.C2_k : ℝ) = (sosScaleS2 : ℝ) * C2 := by
                        dsimp [C2]; ring
                      have hB1u_id : ((sosScaleS2 : ℝ) / 10000000) * (B1_ub_e7 : ℝ) =
                          (sosScaleS2 : ℝ) * ((B1_ub_e7 : ℝ) / 10000000) := by ring
                      rw [hhb6_ev, hhb5_ev, hhb4_ev, hhb3_ev, hhb2_ev, hhb1_ev, hC2_id, hB1u_id]
                      linarith only [hStageA, hB1_s2, hQ2_s2, hcos2, hphi_id]
                    linarith only [hhb6_tot, hhb_ge, hStageB]
                  · -- 1D Tail region (`u0_int < |u|`)
                    push Not at hu_le
                    have hW_ub : W_val ≤ (W_l1_s2 : ℝ) := by
                      dsimp [W_val, W_l1_s2]
                      rw [Int.cast_add]
                      have hw0 : (fc.w0_s2 : ℝ) ≤ ((fc.w0_s2.natAbs : ℤ) : ℝ) := by
                        have h1 : (fc.w0_s2 : ℝ) ≤ |(fc.w0_s2 : ℝ)| := le_abs_self _
                        have h2 : |(fc.w0_s2 : ℝ)| = ((fc.w0_s2.natAbs : ℤ) : ℝ) := by
                          exact_mod_cast Int.abs_eq_natAbs fc.w0_s2
                        linarith only [h1, h2]
                      have hw_osc := (le_abs_self _).trans (abs_list_trig2_le_hypot fc.w_terms θ γ)
                      exact add_le_add hw0 hw_osc
                    have hP_lb : ((fc.p0_s2 - p_osc_l1_s2 : ℤ) : ℝ) ≤
                        (sosScaleS2 : ℝ) * evalP1DCert fc θ := by
                      dsimp [evalP1DCert, p_osc_l1_s2]
                      rw [mul_div_cancel₀ _ hS2_pos.ne', Int.cast_sub]
                      have hp_osc := neg_le_of_abs_le (abs_list_trig1_le_hypot fc.p_terms θ)
                      linarith only [hp_osc]
                    have hB1_u : B1_ab * u ≤ ((B1_ub_e7 : ℝ) / 10000000) * |u| := by
                      calc
                        B1_ab * u ≤ |B1_ab * u| := le_abs_self _
                        _ = |B1_ab| * |u| := abs_mul _ _
                        _ ≤ ((B1_ub_e7 : ℝ) / 10000000) * |u| :=
                            mul_le_mul_of_nonneg_right hB1_abs (abs_nonneg u)
                    have hC2_pos_r : (0 : ℝ) < C2 := by
                      dsimp [C2]
                      have : (0 : ℝ) < (fc.C2_k : ℝ) := by exact_mod_cast hC2_pos
                      positivity
                    have hpeak_r : (B1_ub_e7 : ℝ) / 10000000 ≤ 2 * (u0_int : ℝ) * C2 := by
                      have hp : (B1_ub_e7 : ℝ) ≤ ((2 * u0_int * fc.C2_k * 1000 : ℤ) : ℝ) := by
                        exact_mod_cast hpeak_int
                      have hid : ((2 * u0_int * fc.C2_k * 1000 : ℤ) : ℝ) / 10000000 =
                          2 * (u0_int : ℝ) * C2 := by dsimp [C2]; push_cast; ring
                      have hp_div : (B1_ub_e7 : ℝ) / 10000000 ≤
                          ((2 * u0_int * fc.C2_k * 1000 : ℤ) : ℝ) / 10000000 :=
                        div_le_div_of_nonneg_right hp (by norm_num)
                      linarith only [hp_div, hid]
                    have hquad := tail_quad_mono hC2_pos_r hu0_nn hpeak_r hu_le.le
                    have hu2_abs : |u| ^ 2 = u ^ 2 := sq_abs u
                    rw [hu2_abs] at hquad
                    have hquad_s2 := mul_le_mul_of_nonneg_left
                      (show B1_ab * u - C2 * u ^ 2 ≤
                        ((B1_ub_e7 : ℝ) / 10000000) * (u0_int : ℝ) - C2 * (u0_int : ℝ) ^ 2
                        by linarith only [hB1_u, hquad]) hS2_pos.le
                    have hPhi0_s2 : (sosScaleS2 : ℝ) * Phi0_ab ≤ (Phi0_ub_s2 : ℝ) :=
                      hPhi0_ub α β₀
                    have htail_r : (tail_s2 : ℝ) ≤ ((fc.p0_s2 - p_osc_l1_s2 : ℤ) : ℝ) := by
                      exact_mod_cast htail_int
                    have htail_def :
                        (W_l1_s2 : ℝ) +
                          (sosScaleS2 : ℝ) *
                            (((B1_ub_e7 : ℝ) / 10000000) * (u0_int : ℝ) - C2 * (u0_int : ℝ) ^ 2) +
                          (Phi0_ub_s2 : ℝ) = (tail_s2 : ℝ) := by
                      dsimp [tail_s2, sosScaleS2, C2]; push_cast; ring
                    linarith only [hStageA, hW_ub, hquad_s2, hPhi0_s2, htail_def, htail_r, hP_lb]
              · simp [hB] at hcomp
            · simp [htail_chk] at hcomp
          · simp [hA] at hcomp
  · simp [hhdr] at hcomp



/-! ### Subsection 6B Part 2b: Fourier Orthogonality, Resonant Modes, and `L²` Energy Bounds -/

private lemma integral_add_cont_two_pi {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (f t + g t) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), f t) + (∫ t in (0 : ℝ)..(2 * Real.pi), g t) :=
  intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)

private lemma continuous_list_sum_local {α : Type*} (xs : List α) (f : α → ℝ → ℝ)
    (hf : ∀ x ∈ xs, Continuous (f x)) :
    Continuous (fun t ↦ (xs.map (fun x ↦ f x t)).sum) := by
  induction xs with
  | nil => simp; exact continuous_const
  | cons x rest ih =>
      have hx := hf x (List.mem_cons_self ..)
      have hrest := ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons]; exact hx.add hrest

private lemma integral_cos_int_mul_two_pi (n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.cos ((n : ℝ) * t) =
      if n = 0 then 2 * Real.pi else 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    have hn_r : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ ↦ Real.sin ((n : ℝ) * x) / (n : ℝ))
          (Real.cos ((n : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (n : ℝ)
      have h2 := ((Real.hasDerivAt_sin ((n : ℝ) * t)).comp t h1).div_const (n : ℝ)
      simpa [Function.comp, mul_div_cancel_right₀ _ hn_r] using h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have h2n : (n : ℝ) * (2 * Real.pi) = (((2 * n : ℤ) : ℝ)) * Real.pi := by push_cast; ring
    rw [h2n, Real.sin_int_mul_pi, mul_zero, Real.sin_zero, zero_div, sub_self]

private lemma integral_sin_int_mul_two_pi (n : ℤ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Real.sin ((n : ℝ) * t) = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_r : (n : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hn
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ ↦ (-Real.cos ((n : ℝ) * x)) / (n : ℝ))
          (Real.sin ((n : ℝ) * t)) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ ↦ (n : ℝ) * x) (n : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (n : ℝ)
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos ((n : ℝ) * x))
          (-Real.sin ((n : ℝ) * t) * (n : ℝ)) t :=
        (Real.hasDerivAt_cos ((n : ℝ) * t)).comp t h1
      have h3 := h2.neg.div_const (n : ℝ)
      have hval : -(-Real.sin ((n : ℝ) * t) * (n : ℝ)) / (n : ℝ) = Real.sin ((n : ℝ) * t) := by
        field_simp [hn_r]
      rwa [hval] at h3
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    rw [Real.cos_int_mul_two_pi, mul_zero, Real.cos_zero, sub_self]

private lemma integral_cos_mul_sin_two_pi (m : ℤ) (n : ℕ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) = 0 := by
  have hfn : (fun t : ℝ ↦ Real.cos ((m : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin (((m + (n : ℤ) : ℤ) : ℝ) * t) -
        (1 / 2 : ℝ) * Real.sin (((m - (n : ℤ) : ℤ) : ℝ) * t) := by
    ext t
    have h1 : Real.sin (((m + (n : ℤ) : ℤ) : ℝ) * t) =
        Real.sin ((m : ℝ) * t + (n : ℝ) * t) := by push_cast; ring_nf
    have h2 : Real.sin (((m - (n : ℤ) : ℤ) : ℝ) * t) =
        Real.sin ((m : ℝ) * t - (n : ℝ) * t) := by push_cast; ring_nf
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  rw [hfn, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_sin_int_mul_two_pi, integral_sin_int_mul_two_pi, mul_zero, sub_self]

private lemma integral_sin_mul_sin_two_pi {m n : ℕ} (_hm : 1 ≤ m) (_hn : 1 ≤ n) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t) =
      if m = n then Real.pi else 0 := by
  have hsum_ne : ((m : ℤ) + (n : ℤ)) ≠ 0 := by omega
  have hfn : (fun t : ℝ ↦ Real.sin ((m : ℝ) * t) * Real.sin ((n : ℝ) * t)) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) -
        (1 / 2 : ℝ) * Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t) := by
    ext t
    have h1 : Real.cos ((((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * t) =
        Real.cos ((m : ℝ) * t - (n : ℝ) * t) := by push_cast; ring_nf
    have h2' : Real.cos ((((m : ℤ) + (n : ℤ) : ℤ) : ℝ) * t) =
        Real.cos ((m : ℝ) * t + (n : ℝ) * t) := by push_cast; ring_nf
    rw [h1, h2', Real.cos_sub, Real.cos_add]; ring
  rw [hfn, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos_int_mul_two_pi, integral_cos_int_mul_two_pi]
  simp only [hsum_ne, ↓reduceIte, mul_zero, sub_zero]
  by_cases hmn : m = n
  · subst hmn; simp
  · have hdiff_ne : ((m : ℤ) - (n : ℤ)) ≠ 0 := by omega
    simp [hmn, hdiff_ne]

private lemma intervalIntegrable_list_sum_two_pi {α : Type*} (xs : List α) (f : α → ℝ → ℝ)
    (hf : ∀ x ∈ xs, IntervalIntegrable (f x) volume (0 : ℝ) (2 * Real.pi)) :
    IntervalIntegrable (fun t ↦ (xs.map (fun x ↦ f x t)).sum) volume (0 : ℝ) (2 * Real.pi) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      have hx := hf x (List.mem_cons_self ..)
      have hrest := ih (fun y hy ↦ hf y (List.mem_cons_of_mem x hy))
      simp only [List.map_cons, List.sum_cons]; exact hx.add hrest

private lemma integral_list_sum_two_pi {α : Type*} (xs : List α) (f : α → ℝ → ℝ)
    (hf : ∀ x ∈ xs, IntervalIntegrable (f x) volume (0 : ℝ) (2 * Real.pi)) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (xs.map (fun x ↦ f x t)).sum =
      (xs.map (fun x ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), f x t)).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hx := hf x (List.mem_cons_self ..)
      have hhf_rest : ∀ y ∈ rest, IntervalIntegrable (f y) volume (0 : ℝ) (2 * Real.pi) :=
        fun y hy ↦ hf y (List.mem_cons_of_mem x hy)
      rw [intervalIntegral.integral_add hx (intervalIntegrable_list_sum_two_pi rest f hhf_rest),
        ih hhf_rest]

private lemma coprime_small_in_tenSlopes {p q : Nat}
    (hq1 : 1 ≤ q) (h2q : 2 * q < p) (hp8 : p ≤ 8) (hcop : Nat.Coprime p q) :
    (findSlopeIdx p q 0 tenSlopes.toList).isSome = true := by
  have hq3 : q ≤ 3 := by omega
  have hcases :
      (p, q) = (3, 1) ∨ (p, q) = (4, 1) ∨ (p, q) = (5, 1) ∨ (p, q) = (6, 1) ∨
      (p, q) = (7, 1) ∨ (p, q) = (8, 1) ∨ (p, q) = (5, 2) ∨ (p, q) = (7, 2) ∨
      (p, q) = (7, 3) ∨ (p, q) = (8, 3) := by
    interval_cases q
    · interval_cases p
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    · interval_cases p
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exfalso; exact absurd hcop (by decide)
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exfalso; exact absurd hcop (by decide)
    · interval_cases p
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
  rcases hcases with h | h | h | h | h | h | h | h | h | h <;>
    (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; decide)

private lemma not_mem_tenSlopes_freq_ne_zero {p q : Nat}
    (hq1 : 1 ≤ q) (h2q : 2 * q < p) (hcop : Nat.Coprime p q)
    (hnone : findSlopeIdx p q 0 tenSlopes.toList = none)
    {ma nb : ℤ} (hnz : ma ≠ 0 ∨ nb ≠ 0) (hma : ma.natAbs ≤ 8) (_hnb : nb.natAbs ≤ 4) :
    ma * (q : ℤ) + nb * (p : ℤ) ≠ 0 := by
  intro heq
  have h1 : (-ma) * (q : ℤ) = nb * (p : ℤ) := by linarith
  have habs := congr_arg Int.natAbs h1
  rw [Int.natAbs_mul, Int.natAbs_neg, Int.natAbs_mul,
    Int.natAbs_natCast, Int.natAbs_natCast] at habs
  by_cases hma0 : ma.natAbs = 0
  · rw [hma0, zero_mul] at habs
    have hnb0 : nb.natAbs = 0 := by
      rcases Nat.mul_eq_zero.mp habs.symm with h | h
      · exact h
      · omega
    rcases hnz with h | h
    · exact h (Int.natAbs_eq_zero.mp hma0)
    · exact h (Int.natAbs_eq_zero.mp hnb0)
  · have hdvd : p ∣ ma.natAbs * q := ⟨nb.natAbs, by linarith⟩
    have hpdvd : p ∣ ma.natAbs := hcop.dvd_of_dvd_mul_right hdvd
    have hp_le : p ≤ ma.natAbs := Nat.le_of_dvd (Nat.pos_of_ne_zero hma0) hpdvd
    have hs := coprime_small_in_tenSlopes hq1 h2q (hp_le.trans hma) hcop
    rw [hnone] at hs; cases hs

private lemma findSlopeIdx_get (p q : Nat) :
    ∀ (idx : Nat) (xs : List (Nat × Nat)) {r : Nat},
      findSlopeIdx p q idx xs = some r →
      idx ≤ r ∧ xs[r - idx]? = some (p, q)
  | _, [], _, h => by simp [findSlopeIdx] at h
  | idx, (ps, qs) :: rest, r, h => by
      dsimp [findSlopeIdx] at h
      by_cases hc : (p == ps && q == qs) = true
      · simp only [hc, ↓reduceIte, Option.some.injEq] at h
        obtain ⟨hp, hq⟩ := Bool.and_eq_true_iff.mp hc
        subst h
        simp [beq_iff_eq.mp hp, beq_iff_eq.mp hq]
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hle, hget⟩ := findSlopeIdx_get p q (idx + 1) rest h
        refine ⟨by omega, ?_⟩
        have hsub : r - idx = (r - (idx + 1)) + 1 := by omega
        rw [hsub, List.getElem?_cons_succ]
        exact hget

private lemma activeResonantMode_spec {d k a0 b0 : Nat}
    (hk1 : 1 ≤ k) (h2k : 2 * k < d) (ha0 : a0 < 2) (hb0 : b0 < 2) :
    1 ≤ Nat.gcd d k ∧
    d = (d / Nat.gcd d k) * Nat.gcd d k ∧
    k = (k / Nat.gcd d k) * Nat.gcd d k ∧
    1 ≤ k / Nat.gcd d k ∧
    2 * (k / Nat.gcd d k) < d / Nat.gcd d k ∧
    Nat.Coprime (d / Nat.gcd d k) (k / Nat.gcd d k) ∧
    ((activeResonantMode d k a0 b0 = 0 ∧
      findSlopeIdx (d / Nat.gcd d k) (k / Nat.gcd d k) 0 tenSlopes.toList = none) ∨
     (1 ≤ activeResonantMode d k a0 b0 ∧
      modeLabel (activeResonantMode d k a0 b0) =
        some (d / Nat.gcd d k, k / Nat.gcd d k, a0, b0))) := by
  have hg_pos : 0 < Nat.gcd d k := Nat.gcd_pos_of_pos_right d (by omega)
  have hd_eq : d = (d / Nat.gcd d k) * Nat.gcd d k :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_left d k)).symm
  have hk_eq : k = (k / Nat.gcd d k) * Nat.gcd d k :=
    (Nat.div_mul_cancel (Nat.gcd_dvd_right d k)).symm
  have hq1 : 1 ≤ k / Nat.gcd d k :=
    Nat.div_pos (Nat.gcd_le_right d (by omega)) hg_pos
  have h2q : 2 * (k / Nat.gcd d k) < d / Nat.gcd d k := by
    have : (2 * (k / Nat.gcd d k)) * Nat.gcd d k < (d / Nat.gcd d k) * Nat.gcd d k := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  have hcop : Nat.Coprime (d / Nat.gcd d k) (k / Nat.gcd d k) :=
    Nat.coprime_div_gcd_div_gcd hg_pos
  refine ⟨hg_pos, hd_eq, hk_eq, hq1, h2q, hcop, ?_⟩
  dsimp [activeResonantMode]
  rw [Nat.mod_eq_of_lt ha0, Nat.mod_eq_of_lt hb0]
  cases hf : findSlopeIdx (d / Nat.gcd d k) (k / Nat.gcd d k) 0 tenSlopes.toList with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some idx =>
      simp only []
      right
      have hlt := findSlopeIdx_lt (d / Nat.gcd d k) (k / Nat.gcd d k) 0 tenSlopes.toList hf
      have hlen : tenSlopes.toList.length = 10 := by decide
      have hidx10 : idx < 10 := by rw [hlen] at hlt; omega
      obtain ⟨_, hget⟩ := findSlopeIdx_get (d / Nat.gcd d k) (k / Nat.gcd d k) 0 tenSlopes.toList hf
      rw [Nat.sub_zero] at hget
      refine ⟨by omega, ?_⟩
      dsimp [modeLabel]
      have hne0 : ((1 + 4 * idx + 2 * a0 + b0) == 0) = false := by
        rw [beq_eq_false_iff_ne]; omega
      have hle40 : Nat.ble (1 + 4 * idx + 2 * a0 + b0) 40 = true :=
        Nat.ble_eq.mpr (by omega)
      rw [hne0, hle40]
      simp only [Bool.not_true, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      have hj : (1 + 4 * idx + 2 * a0 + b0) - 1 = 4 * idx + (2 * a0 + b0) := by omega
      have hs : (4 * idx + (2 * a0 + b0)) / 4 = idx := by omega
      have hab : (4 * idx + (2 * a0 + b0)) % 4 = 2 * a0 + b0 := by omega
      have ha_div : (2 * a0 + b0) / 2 = a0 := by omega
      have hb_rem : (2 * a0 + b0) % 2 = b0 := by omega
      rw [hj, hs, hab, ha_div, hb_rem]
      have hget_arr : tenSlopes[idx]? = some (d / Nat.gcd d k, k / Nat.gcd d k) := by
        simpa using hget
      rw [hget_arr]

private lemma foldl_resonant_p2d_eq_sum (terms : List (ℤ × ℤ × ℤ × ℤ)) (p q a0 b0 : Nat) :
    ∀ (s₀ : ℤ),
      ((terms.foldl (fun s (ma, nb, ac_p, _) ↦
        if ma * (q : ℤ) + nb * (p : ℤ) == 0 then
          s + paritySgn (ma * (a0 : ℤ) + nb * (b0 : ℤ)) * ac_p
        else s) s₀ : ℤ) : ℝ) =
      (s₀ : ℝ) +
        (terms.map (fun x ↦
          if x.1 * (q : ℤ) + x.2.1 * (p : ℤ) = 0 then
            ((paritySgn (x.1 * (a0 : ℤ) + x.2.1 * (b0 : ℤ)) * x.2.2.1 : ℤ) : ℝ)
          else 0)).sum := by
  induction terms with
  | nil => intro s₀; simp
  | cons hd tl ih =>
      rcases hd with ⟨ma, nb, ac_p, bs_p⟩
      intro s₀
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hz : ma * (q : ℤ) + nb * (p : ℤ) = 0
      · have hzb : (ma * (q : ℤ) + nb * (p : ℤ) == 0) = true := beq_iff_eq.mpr hz
        rw [hzb]; simp only [hz, ↓reduceIte, ih]; push_cast; ring
      · have hzb : (ma * (q : ℤ) + nb * (p : ℤ) == 0) = false := beq_eq_false_iff_ne.mpr hz
        rw [hzb]; simp only [Bool.false_eq_true, hz, ↓reduceIte, ih]; ring

private noncomputable def evalP2DTerm (x : ℤ × ℤ × ℤ × ℤ) (α β : ℝ) : ℝ :=
  let (ma, nb, ac, bs) := x
  (ac : ℝ) * Real.cos ((ma : ℝ) * α + (nb : ℝ) * β) +
    (bs : ℝ) * Real.sin ((ma : ℝ) * α + (nb : ℝ) * β)

private lemma integral_evalP2DCert_two_pi {fc : FullCertData}
    (his2d : fc.is1d = false) (hrng : checkPTermsRange fc = true)
    {d k a0 b0 : Nat} (hk1 : 1 ≤ k) (h2k : 2 * k < d) (ha0 : a0 < 2) (hb0 : b0 < 2) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      evalP2DCert fc ((k : ℝ) * t + (a0 : ℝ) * Real.pi) ((d : ℝ) * t + (b0 : ℝ) * Real.pi) =
    (2 * Real.pi) *
      ((u2dModeS2 fc (activeResonantMode d k a0 b0) : ℝ) / (sosScaleS2 : ℝ)) := by
  simp only [checkPTermsRange, his2d, Bool.not_false, ↓reduceIte] at hrng
  have hall := List.all_eq_true.mp hrng
  obtain ⟨hg1, hd_eq, hk_eq, hq1, h2q, hcop, hmode⟩ :=
    activeResonantMode_spec hk1 h2k ha0 hb0
  set g := Nat.gcd d k
  set p := d / g
  set q := k / g
  set mm := activeResonantMode d k a0 b0
  have hp2d_eq : ∀ t : ℝ,
      evalP2DCert fc ((k : ℝ) * t + (a0 : ℝ) * Real.pi) ((d : ℝ) * t + (b0 : ℝ) * Real.pi) =
      ((fc.p0_s2 : ℝ) +
        (fc.p_terms.map (fun x ↦
          evalP2DTerm x ((k : ℝ) * t + (a0 : ℝ) * Real.pi)
            ((d : ℝ) * t + (b0 : ℝ) * Real.pi))).sum) / (sosScaleS2 : ℝ) := by
    intro t; rfl
  simp_rw [hp2d_eq]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (fc.p0_s2 : ℝ)) volume (0 : ℝ) (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hint_terms : ∀ x ∈ fc.p_terms,
      IntervalIntegrable
        (fun t : ℝ ↦ evalP2DTerm x ((k : ℝ) * t + (a0 : ℝ) * Real.pi)
          ((d : ℝ) * t + (b0 : ℝ) * Real.pi))
        volume (0 : ℝ) (2 * Real.pi) := by
    intro x _; rcases x with ⟨ma, nb, ac, bs⟩
    dsimp [evalP2DTerm]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add hint_c (intervalIntegrable_list_sum_two_pi _ _ hint_terms),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    integral_list_sum_two_pi _ _ hint_terms]
  have hterm_int : ∀ x ∈ fc.p_terms,
      (∫ t in (0 : ℝ)..(2 * Real.pi),
        evalP2DTerm x ((k : ℝ) * t + (a0 : ℝ) * Real.pi) ((d : ℝ) * t + (b0 : ℝ) * Real.pi)) =
      (if x.1 * (q : ℤ) + x.2.1 * (p : ℤ) = 0 then
        (2 * Real.pi) * ((paritySgn (x.1 * (a0 : ℤ) + x.2.1 * (b0 : ℤ)) * x.2.2.1 : ℤ) : ℝ)
       else 0) := by
    intro x _
    rcases x with ⟨ma, nb, ac, bs⟩
    dsimp [evalP2DTerm]
    set freq : ℤ := (ma * (q : ℤ) + nb * (p : ℤ)) * (g : ℤ)
    set ph : ℤ := ma * (a0 : ℤ) + nb * (b0 : ℤ)
    have hfn :
        (fun t : ℝ ↦
          (ac : ℝ) * Real.cos ((ma : ℝ) * ((k : ℝ) * t + (a0 : ℝ) * Real.pi) +
              (nb : ℝ) * ((d : ℝ) * t + (b0 : ℝ) * Real.pi)) +
            (bs : ℝ) * Real.sin ((ma : ℝ) * ((k : ℝ) * t + (a0 : ℝ) * Real.pi) +
              (nb : ℝ) * ((d : ℝ) * t + (b0 : ℝ) * Real.pi))) =
        fun t : ℝ ↦
          ((ac * paritySgn ph : ℤ) : ℝ) * Real.cos ((freq : ℝ) * t) +
            ((bs * paritySgn ph : ℤ) : ℝ) * Real.sin ((freq : ℝ) * t) := by
      ext t
      have hang :
          (ma : ℝ) * ((k : ℝ) * t + (a0 : ℝ) * Real.pi) +
            (nb : ℝ) * ((d : ℝ) * t + (b0 : ℝ) * Real.pi) =
          (freq : ℝ) * t + (ph : ℝ) * Real.pi := by
        dsimp [freq, ph]; rw [hd_eq, hk_eq]; push_cast; ring
      rw [hang, cos_add_int_mul_pi, sin_add_int_mul_pi]; push_cast; ring
    rw [hfn, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_int_mul_two_pi, integral_sin_int_mul_two_pi, mul_zero, add_zero]
    by_cases hmq : ma * (q : ℤ) + nb * (p : ℤ) = 0
    · have hfreq0 : freq = 0 := by dsimp [freq]; rw [hmq, zero_mul]
      simp only [hmq, hfreq0, ↓reduceIte]; push_cast; ring
    · have hfreq_ne : freq ≠ 0 := mul_ne_zero hmq (by omega)
      simp [hmq, hfreq_ne]
  rw [List.map_congr_left hterm_int]
  rcases hmode with ⟨hmm0, hnone⟩ | ⟨hmm1, hlbl⟩
  · have hzero : ∀ x ∈ fc.p_terms,
        (if x.1 * (q : ℤ) + x.2.1 * (p : ℤ) = 0 then
          (2 * Real.pi) * ((paritySgn (x.1 * (a0 : ℤ) + x.2.1 * (b0 : ℤ)) * x.2.2.1 : ℤ) : ℝ)
         else (0 : ℝ)) = 0 := by
      intro x hx
      have hx_ok := hall x hx
      rcases x with ⟨ma, nb, ac, bs⟩
      dsimp only at hx_ok ⊢
      obtain ⟨h12, hnb4⟩ := Bool.and_eq_true_iff.mp hx_ok
      obtain ⟨hnz_b, hma8⟩ := Bool.and_eq_true_iff.mp h12
      have hnz : ma ≠ 0 ∨ nb ≠ 0 := by
        rcases Bool.or_eq_true_iff.mp hnz_b with h | h
        · exact Or.inl (bne_iff_ne.mp h)
        · exact Or.inr (bne_iff_ne.mp h)
      have hne := not_mem_tenSlopes_freq_ne_zero hq1 h2q hcop hnone hnz
        (Nat.le_of_ble_eq_true hma8) (Nat.le_of_ble_eq_true hnb4)
      simp [hne]
    rw [List.map_congr_left hzero]
    have hsum0 : (List.map (fun _ ↦ (0 : ℝ)) fc.p_terms).sum = 0 := by
      induction fc.p_terms <;> simp [*]
    rw [hsum0, add_zero]
    change (2 * Real.pi * (fc.p0_s2 : ℝ)) / (sosScaleS2 : ℝ) =
      (2 * Real.pi) * ((u2dModeS2 fc mm : ℝ) / (sosScaleS2 : ℝ))
    have hu0 : u2dModeS2 fc mm = fc.p0_s2 := by
      have : mm = 0 := hmm0
      rw [this]; rfl
    rw [hu0]; ring
  · have hu_eq :
        (u2dModeS2 fc mm : ℝ) =
          (fc.p0_s2 : ℝ) +
            (fc.p_terms.map (fun x ↦
              if x.1 * (q : ℤ) + x.2.1 * (p : ℤ) = 0 then
                ((paritySgn (x.1 * (a0 : ℤ) + x.2.1 * (b0 : ℤ)) * x.2.2.1 : ℤ) : ℝ)
              else 0)).sum := by
      dsimp [u2dModeS2]
      have hne0 : (mm == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hlbl' : modeLabel mm = some (p, q, a0, b0) := hlbl
      rw [hne0, hlbl']
      simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_add]
      rw [foldl_resonant_p2d_eq_sum, Int.cast_zero, zero_add]
    rw [hu_eq]
    have hfactor :
        (List.map (fun (x : ℤ × ℤ × ℤ × ℤ) ↦
          if x.1 * (q : ℤ) + x.2.1 * (p : ℤ) = 0 then
            (2 * Real.pi) * ((paritySgn (x.1 * (a0 : ℤ) + x.2.1 * (b0 : ℤ)) * x.2.2.1 : ℤ) : ℝ)
          else 0) fc.p_terms).sum =
        (2 * Real.pi) *
          (List.map (fun (x : ℤ × ℤ × ℤ × ℤ) ↦
            if x.1 * (q : ℤ) + x.2.1 * (p : ℤ) = 0 then
              ((paritySgn (x.1 * (a0 : ℤ) + x.2.1 * (b0 : ℤ)) * x.2.2.1 : ℤ) : ℝ)
            else 0) fc.p_terms).sum := by
      induction fc.p_terms with
      | nil => simp
      | cons hd tl ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          split <;> ring
    rw [hfactor]; ring

private noncomputable def evalP1DTerm (x : ℤ × ℤ × ℤ × ℤ) (θ : ℝ) : ℝ :=
  let (mt, _, ac, bs) := x
  (ac : ℝ) * Real.cos ((mt : ℝ) * θ) + (bs : ℝ) * Real.sin ((mt : ℝ) * θ)

private lemma integral_evalP1DCert_two_pi {fc : FullCertData}
    (his1d : fc.is1d = true) (hrng : checkPTermsRange fc = true)
    {g : Nat} (hg1 : 1 ≤ g) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), evalP1DCert fc ((g : ℝ) * t) =
      (2 * Real.pi) * ((fc.p0_s2 : ℝ) / (sosScaleS2 : ℝ)) := by
  simp only [checkPTermsRange, his1d, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hrng
  have hall := List.all_eq_true.mp hrng
  have hp1d_eq : ∀ t : ℝ,
      evalP1DCert fc ((g : ℝ) * t) =
        ((fc.p0_s2 : ℝ) +
          (fc.p_terms.map (fun x ↦ evalP1DTerm x ((g : ℝ) * t))).sum) / (sosScaleS2 : ℝ) := by
    intro t; rfl
  simp_rw [hp1d_eq]
  have hint_c : IntervalIntegrable (fun _ : ℝ ↦ (fc.p0_s2 : ℝ)) volume (0 : ℝ) (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hint_terms : ∀ x ∈ fc.p_terms,
      IntervalIntegrable (fun t : ℝ ↦ evalP1DTerm x ((g : ℝ) * t))
        volume (0 : ℝ) (2 * Real.pi) := by
    intro x _; rcases x with ⟨mt, nb, ac, bs⟩
    dsimp [evalP1DTerm]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add hint_c (intervalIntegrable_list_sum_two_pi _ _ hint_terms),
    intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    integral_list_sum_two_pi _ _ hint_terms]
  have hzero : ∀ x ∈ fc.p_terms,
      (∫ t in (0 : ℝ)..(2 * Real.pi), evalP1DTerm x ((g : ℝ) * t)) = 0 := by
    intro x hx
    have hmt_pos : 0 < x.1 := of_decide_eq_true (by
      have h := hall x hx; rcases x with ⟨mt, nb, ac, bs⟩; exact h)
    rcases x with ⟨mt, nb, ac, bs⟩
    dsimp only [evalP1DTerm]
    set freq : ℤ := mt * (g : ℤ)
    have hfreq_ne : freq ≠ 0 := mul_ne_zero (by omega) (by omega)
    have hfn :
        (fun t : ℝ ↦ (ac : ℝ) * Real.cos ((mt : ℝ) * ((g : ℝ) * t)) +
            (bs : ℝ) * Real.sin ((mt : ℝ) * ((g : ℝ) * t))) =
        fun t : ℝ ↦ (ac : ℝ) * Real.cos ((freq : ℝ) * t) +
            (bs : ℝ) * Real.sin ((freq : ℝ) * t) := by
      ext t; dsimp [freq]; push_cast; ring_nf
    rw [hfn, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_cos_int_mul_two_pi, integral_sin_int_mul_two_pi]
    simp [hfreq_ne]
  rw [List.map_congr_left hzero]
  have hsum0 : (List.map (fun _ ↦ (0 : ℝ)) fc.p_terms).sum = 0 := by
    induction fc.p_terms <;> simp [*]
  rw [hsum0, add_zero]; ring

/-! #### Exact Bucket Evaluation & Orthogonality for `G(α, β₀)` and `x_N` -/

noncomputable def evalBucketsSin (g : Nat) (bkts : List (ℤ × ℤ)) (t : ℝ) : ℝ :=
  (bkts.map (fun p ↦
    ((p.2 : ℝ) / 10000) * Real.sin (((p.1 * (g : ℤ) : ℤ) : ℝ) * t))).sum

private lemma continuous_evalBucketsSin (g : Nat) (bkts : List (ℤ × ℤ)) :
    Continuous (evalBucketsSin g bkts) := by
  unfold evalBucketsSin
  exact continuous_list_sum_local _ _ (fun _ _ ↦ by fun_prop)

private lemma bucketAddInt_eval (g : Nat) (jj v : ℤ) (bkts : List (ℤ × ℤ)) (t : ℝ) :
    evalBucketsSin g (bucketAddInt jj v bkts) t =
      evalBucketsSin g bkts t +
        ((v : ℝ) / 10000) * Real.sin (((jj * (g : ℤ) : ℤ) : ℝ) * t) := by
  induction bkts with
  | nil => simp [bucketAddInt, evalBucketsSin]
  | cons hd tl ih =>
      rcases hd with ⟨k0, v0⟩
      dsimp [bucketAddInt]
      by_cases heq : (jj == k0) = true
      · simp only [heq, ↓reduceIte, evalBucketsSin, List.map_cons, List.sum_cons]
        have hk : jj = k0 := beq_iff_eq.mp heq
        subst hk; push_cast; ring
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, evalBucketsSin,
          List.map_cons, List.sum_cons]
        dsimp [evalBucketsSin] at ih
        rw [ih]; ring

private lemma bucketAddInt_mem_keys {jj v : ℤ} {bkts : List (ℤ × ℤ)} {p : ℤ × ℤ}
    (hp : p ∈ bucketAddInt jj v bkts) :
    p.1 = jj ∨ ∃ q ∈ bkts, p.1 = q.1 := by
  induction bkts with
  | nil =>
      simp only [bucketAddInt, List.mem_singleton] at hp
      subst hp; exact Or.inl rfl
  | cons hd tl ih =>
      rcases hd with ⟨k0, v0⟩
      dsimp [bucketAddInt] at hp
      by_cases heq : (jj == k0) = true
      · simp only [heq, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | htl
        · exact Or.inr ⟨(k0, v0), List.mem_cons_self .., rfl⟩
        · exact Or.inr ⟨p, List.mem_cons_of_mem _ htl, rfl⟩
      · simp only [heq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hp
        rcases hp with rfl | htl
        · exact Or.inr ⟨(k0, v0), List.mem_cons_self .., rfl⟩
        · rcases ih htl with h1 | ⟨q, hq, hpq⟩
          · exact Or.inl h1
          · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hpq⟩

private lemma bucketAddInt_pairwise (jj v : ℤ) (bkts : List (ℤ × ℤ))
    (hpw : bkts.Pairwise (fun a b ↦ a.1 ≠ b.1)) :
    (bucketAddInt jj v bkts).Pairwise (fun a b ↦ a.1 ≠ b.1) := by
  induction bkts with
  | nil => simp [bucketAddInt]
  | cons hd tl ih =>
      rcases hd with ⟨k0, v0⟩
      rw [List.pairwise_cons] at hpw
      dsimp [bucketAddInt]
      cases heq : (jj == k0)
      · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        have hjk : jj ≠ k0 := beq_eq_false_iff_ne.mp heq
        refine ⟨?_, ih hpw.2⟩
        intro b hb
        rcases bucketAddInt_mem_keys hb with hbj | ⟨q, hq, hbq⟩
        · rw [hbj]; exact hjk.symm
        · rw [hbq]; exact hpw.1 q hq
      · simp only [↓reduceIte, List.pairwise_cons]
        exact ⟨fun b hb ↦ hpw.1 b hb, hpw.2⟩

private lemma bucketAddInt_key_ge (B : ℤ) (jj v : ℤ) (hjj : B ≤ jj) (bkts : List (ℤ × ℤ))
    (hbkts : ∀ p ∈ bkts, B ≤ p.1) :
    ∀ p ∈ bucketAddInt jj v bkts, B ≤ p.1 := by
  intro p hp
  rcases bucketAddInt_mem_keys hp with h1 | ⟨q, hq, h2⟩
  · rw [h1]; exact hjj
  · rw [h2]; exact hbkts q hq

private lemma bucketAddInt_sq_sum_of_fresh (jj v : ℤ) (bkts : List (ℤ × ℤ))
    (hfresh : ∀ p ∈ bkts, p.1 ≠ jj) :
    ((bucketAddInt jj v bkts).map (fun x ↦ x.2 * x.2)).sum =
      (bkts.map (fun x ↦ x.2 * x.2)).sum + v * v := by
  induction bkts with
  | nil => simp [bucketAddInt]
  | cons hd tl ih =>
      rcases hd with ⟨k0, v0⟩
      have hne : jj ≠ k0 := fun h ↦ hfresh (k0, v0) (List.mem_cons_self ..) h.symm
      have hneb : (jj == k0) = false := beq_eq_false_iff_ne.mpr hne
      dsimp [bucketAddInt]
      rw [hneb]; simp only [Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
      rw [ih (fun p hp ↦ hfresh p (List.mem_cons_of_mem _ hp))]; ring

private lemma integral_evalBucketsSin_mul_sin {g m : Nat} (_hg1 : 1 ≤ g)
    (bkts : List (ℤ × ℤ)) (hgt : ∀ p ∈ bkts, (m : ℤ) < p.1 * (g : ℤ)) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      evalBucketsSin g bkts t * Real.sin ((m : ℝ) * t) = 0 := by
  induction bkts with
  | nil => simp [evalBucketsSin]
  | cons hd tl ih =>
      rcases hd with ⟨jj, v⟩
      have hhd_gt : (m : ℤ) < jj * (g : ℤ) := hgt (jj, v) (List.mem_cons_self ..)
      have htl_gt : ∀ p ∈ tl, (m : ℤ) < p.1 * (g : ℤ) :=
        fun p hp ↦ hgt p (List.mem_cons_of_mem _ hp)
      have hfn :
          (fun t : ℝ ↦ evalBucketsSin g ((jj, v) :: tl) t * Real.sin ((m : ℝ) * t)) =
          fun t : ℝ ↦
            ((v : ℝ) / 10000) * (Real.sin (((jj * (g : ℤ) : ℤ) : ℝ) * t) * Real.sin ((m : ℝ) * t)) +
              evalBucketsSin g tl t * Real.sin ((m : ℝ) * t) := by
        ext t; simp only [evalBucketsSin, List.map_cons, List.sum_cons]; ring
      have hcont_tl := continuous_evalBucketsSin g tl
      rw [hfn, integral_add_cont_two_pi
          (f := fun t ↦ ((v : ℝ) / 10000) * (Real.sin (((jj * (g : ℤ) : ℤ) : ℝ) * t) * Real.sin ((m : ℝ) * t)))
          (g := fun t ↦ evalBucketsSin g tl t * Real.sin ((m : ℝ) * t))
          (by fun_prop) (hcont_tl.mul (by fun_prop)),
        ih htl_gt, add_zero, intervalIntegral.integral_const_mul]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · set freqN : Nat := (jj * (g : ℤ)).toNat
        have hpos : 0 < jj * (g : ℤ) := by omega
        have hcast : ((jj * (g : ℤ) : ℤ) : ℝ) = (freqN : ℝ) := by
          have : (freqN : ℤ) = jj * (g : ℤ) := Int.toNat_of_nonneg hpos.le
          exact_mod_cast this.symm
        have hneN : freqN ≠ m := by
          have : (freqN : ℤ) = jj * (g : ℤ) := Int.toNat_of_nonneg hpos.le
          omega
        rw [hcast, integral_sin_mul_sin_two_pi (by omega) (by omega)]
        simp [hneN]

private lemma list_mul_evalBucketsSin (c : ℝ) (fN g : Nat) (tl : List (ℤ × ℤ)) (t : ℝ) :
    (c * Real.sin ((fN : ℝ) * t)) * evalBucketsSin g tl t =
      (tl.map (fun p ↦
        (c * ((p.2 : ℝ) / 10000)) *
          (Real.sin ((fN : ℝ) * t) * Real.sin (((p.1 * (g : ℤ) : ℤ) : ℝ) * t)))).sum := by
  dsimp [evalBucketsSin]
  induction tl with
  | nil => simp
  | cons p rest ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, ih]
      ring

private lemma integral_evalBucketsSin_sq {g : Nat} (hg1 : 1 ≤ g)
    (bkts : List (ℤ × ℤ))
    (hpw : bkts.Pairwise (fun a b ↦ a.1 ≠ b.1))
    (hpos : ∀ p ∈ bkts, 1 ≤ p.1) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), (evalBucketsSin g bkts t) ^ 2 =
      Real.pi * ((((bkts.map (fun x ↦ x.2 * x.2)).sum : ℤ) : ℝ) / 100000000) := by
  induction bkts with
  | nil => simp [evalBucketsSin]
  | cons hd tl ih =>
      rcases hd with ⟨jj, v⟩
      rw [List.pairwise_cons] at hpw
      have hjj1 : 1 ≤ jj := hpos (jj, v) (List.mem_cons_self ..)
      have htl_pos : ∀ p ∈ tl, 1 ≤ p.1 := fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp)
      set fN : Nat := (jj * (g : ℤ)).toNat
      have hfN_z : (fN : ℤ) = jj * (g : ℤ) :=
        Int.toNat_of_nonneg (mul_nonneg (by omega) (by omega))
      have hfN_1 : 1 ≤ fN := by
        have : (1 : ℤ) ≤ jj * (g : ℤ) := one_le_mul_of_one_le_of_one_le hjj1 (by omega)
        omega
      have hfN_r : ((jj * (g : ℤ) : ℤ) : ℝ) = (fN : ℝ) := by exact_mod_cast hfN_z.symm
      have hcont_tl := continuous_evalBucketsSin g tl
      -- Orthogonality of `hd` against `tl`:
      have horth : ∫ t in (0 : ℝ)..(2 * Real.pi),
          (((v : ℝ) / 10000) * Real.sin ((fN : ℝ) * t)) * evalBucketsSin g tl t = 0 := by
        have hfn :
            (fun t : ℝ ↦ (((v : ℝ) / 10000) * Real.sin ((fN : ℝ) * t)) * evalBucketsSin g tl t) =
            fun t : ℝ ↦ (tl.map (fun p ↦
              (((v : ℝ) / 10000) * ((p.2 : ℝ) / 10000)) *
                (Real.sin ((fN : ℝ) * t) * Real.sin (((p.1 * (g : ℤ) : ℤ) : ℝ) * t)))).sum := by
          ext t; exact list_mul_evalBucketsSin _ fN g tl t
        have hint : ∀ p ∈ tl,
            IntervalIntegrable (fun t : ℝ ↦
              (((v : ℝ) / 10000) * ((p.2 : ℝ) / 10000)) *
                (Real.sin ((fN : ℝ) * t) * Real.sin (((p.1 * (g : ℤ) : ℤ) : ℝ) * t)))
              volume (0 : ℝ) (2 * Real.pi) := by
          intro p _; exact Continuous.intervalIntegrable (by fun_prop) _ _
        rw [hfn, integral_list_sum_two_pi _ _ hint]
        have hzero : ∀ p ∈ tl,
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              (((v : ℝ) / 10000) * ((p.2 : ℝ) / 10000)) *
                (Real.sin ((fN : ℝ) * t) * Real.sin (((p.1 * (g : ℤ) : ℤ) : ℝ) * t))) = 0 := by
          intro p hp
          have hne_j : jj ≠ p.1 := hpw.1 p hp
          have hp1 : 1 ≤ p.1 := htl_pos p hp
          set fN' : Nat := (p.1 * (g : ℤ)).toNat
          have hfN'_z : (fN' : ℤ) = p.1 * (g : ℤ) :=
            Int.toNat_of_nonneg (mul_nonneg (by omega) (by omega))
          have hfN'_1 : 1 ≤ fN' := by
            have : (1 : ℤ) ≤ p.1 * (g : ℤ) := one_le_mul_of_one_le_of_one_le hp1 (by omega)
            omega
          have hfN'_r : ((p.1 * (g : ℤ) : ℤ) : ℝ) = (fN' : ℝ) := by exact_mod_cast hfN'_z.symm
          have hne_N : fN ≠ fN' := by
            intro heq
            have hz : jj * (g : ℤ) = p.1 * (g : ℤ) := by omega
            exact hne_j (mul_right_cancel₀ (by omega : (g : ℤ) ≠ 0) hz)
          rw [intervalIntegral.integral_const_mul, hfN'_r,
            integral_sin_mul_sin_two_pi hfN_1 hfN'_1]
          simp [hne_N]
        rw [List.map_congr_left hzero]
        induction tl <;> simp [*]
      set f1 : ℝ → ℝ := fun t ↦ ((v : ℝ) / 10000) ^ 2 * (Real.sin ((fN : ℝ) * t) * Real.sin ((fN : ℝ) * t))
      set f2 : ℝ → ℝ := fun t ↦ 2 * ((((v : ℝ) / 10000) * Real.sin ((fN : ℝ) * t)) * evalBucketsSin g tl t)
      set f3 : ℝ → ℝ := fun t ↦ (evalBucketsSin g tl t) ^ 2
      have hexp : (fun t : ℝ ↦ (evalBucketsSin g ((jj, v) :: tl) t) ^ 2) =
          fun t : ℝ ↦ (f1 t + f2 t) + f3 t := by
        ext t; simp only [evalBucketsSin, List.map_cons, List.sum_cons, hfN_r, f1, f2, f3]; ring
      have hf1_cont : Continuous f1 := by dsimp [f1]; fun_prop
      have hf2_cont : Continuous f2 := by
        dsimp [f2]; exact continuous_const.mul ((by fun_prop : Continuous _).mul hcont_tl)
      have hf3_cont : Continuous f3 := hcont_tl.pow 2
      rw [hexp,
        integral_add_cont_two_pi (f := fun t ↦ f1 t + f2 t) (g := f3) (hf1_cont.add hf2_cont) hf3_cont,
        integral_add_cont_two_pi (f := f1) (g := f2) hf1_cont hf2_cont]
      dsimp only [f1, f2, f3]
      rw [intervalIntegral.integral_const_mul,
        integral_sin_mul_sin_two_pi hfN_1 hfN_1,
        intervalIntegral.integral_const_mul, horth, mul_zero, add_zero,
        ih hpw.2 htl_pos]
      simp only [↓reduceIte, List.map_cons, List.sum_cons, Int.cast_add, Int.cast_mul]
      ring

def gSpecRangeOk (sp : ℤ × ℤ × Bool) : Bool :=
  let (m, n, _) := sp
  (n == 0 && decide (2 ≤ m) && decide (m ≤ 4)) ||
    (decide (1 ≤ n) && decide (n ≤ 3) &&
      decide (-4 ≤ m) && decide (m ≤ 4) && decide (m < 2 * n))

private lemma gSpecs_range_all : gSpecs.all gSpecRangeOk = true := by decide

private lemma gSpecs_sin_nodup :
    (gSpecs.filter (fun sp ↦ sp.2.2)).Nodup := by decide

def gSpecFreqKey (p q : ℤ) (sp : ℤ × ℤ × Bool) : ℤ :=
  let (m, n, _) := sp
  if n == 0 then m * q else n * p - m * q

private lemma gSpecFreqKey_ge_q_add_one {p q : Nat} (hq1 : 1 ≤ q) (h2q : 2 * q < p)
    {sp : ℤ × ℤ × Bool} (hok : gSpecRangeOk sp = true) :
    (q : ℤ) + 1 ≤ gSpecFreqKey (p : ℤ) (q : ℤ) sp := by
  rcases sp with ⟨m, n, isSin⟩
  dsimp [gSpecRangeOk, gSpecFreqKey] at hok ⊢
  rcases Bool.or_eq_true_iff.mp hok with h0 | h1
  · obtain ⟨h01, _⟩ := Bool.and_eq_true_iff.mp h0
    obtain ⟨hn0, hm2⟩ := Bool.and_eq_true_iff.mp h01
    rw [hn0]; simp only [↓reduceIte]
    have : (2 : ℤ) ≤ m := of_decide_eq_true hm2
    nlinarith
  · obtain ⟨h1234, hm2n⟩ := Bool.and_eq_true_iff.mp h1
    obtain ⟨h123, _⟩ := Bool.and_eq_true_iff.mp h1234
    obtain ⟨h12, _⟩ := Bool.and_eq_true_iff.mp h123
    obtain ⟨hn1_b, _⟩ := Bool.and_eq_true_iff.mp h12
    have hn1 : (1 : ℤ) ≤ n := of_decide_eq_true hn1_b
    have hlt : m ≤ 2 * n - 1 := by
      have : m < 2 * n := of_decide_eq_true hm2n
      omega
    have hne0 : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hp_ge : 2 * (q : ℤ) + 1 ≤ (p : ℤ) := by omega
    nlinarith

private lemma gSpecFreqKey_inj_of_not_tenSlopes {p q : Nat}
    (hq1 : 1 ≤ q) (h2q : 2 * q < p) (hcop : Nat.Coprime p q)
    (hnone : findSlopeIdx p q 0 tenSlopes.toList = none)
    {sp₁ sp₂ : ℤ × ℤ × Bool}
    (hs₁ : sp₁.2.2 = true) (hs₂ : sp₂.2.2 = true)
    (hok₁ : gSpecRangeOk sp₁ = true) (hok₂ : gSpecRangeOk sp₂ = true)
    (hne : sp₁ ≠ sp₂) :
    gSpecFreqKey (p : ℤ) (q : ℤ) sp₁ ≠ gSpecFreqKey (p : ℤ) (q : ℤ) sp₂ := by
  rcases sp₁ with ⟨m₁, n₁, b₁⟩
  rcases sp₂ with ⟨m₂, n₂, b₂⟩
  dsimp only at hs₁ hs₂
  subst hs₁ hs₂
  set m₁' : ℤ := if n₁ == 0 then -m₁ else m₁
  set m₂' : ℤ := if n₂ == 0 then -m₂ else m₂
  have hkey₁ : gSpecFreqKey (p : ℤ) (q : ℤ) (m₁, n₁, true) = n₁ * (p : ℤ) - m₁' * (q : ℤ) := by
    dsimp [gSpecFreqKey, m₁']
    cases h : (n₁ == 0)
    · simp
    · have hn0 : n₁ = 0 := beq_iff_eq.mp h
      simp [hn0]
  have hkey₂ : gSpecFreqKey (p : ℤ) (q : ℤ) (m₂, n₂, true) = n₂ * (p : ℤ) - m₂' * (q : ℤ) := by
    dsimp [gSpecFreqKey, m₂']
    cases h : (n₂ == 0)
    · simp
    · have hn0 : n₂ = 0 := beq_iff_eq.mp h
      simp [hn0]
  have hbds : ∀ (m n : ℤ), gSpecRangeOk (m, n, true) = true →
      0 ≤ n ∧ n ≤ 3 ∧ |(if n == 0 then -m else m)| ≤ 4 := by
    intro m n hok
    dsimp [gSpecRangeOk] at hok
    rcases Bool.or_eq_true_iff.mp hok with h0 | h1
    · obtain ⟨h01, hm4_b⟩ := Bool.and_eq_true_iff.mp h0
      obtain ⟨hn0_b, hm2_b⟩ := Bool.and_eq_true_iff.mp h01
      have hn0 : n = 0 := beq_iff_eq.mp hn0_b
      have hm2 : 2 ≤ m := of_decide_eq_true hm2_b
      have hm4 : m ≤ 4 := of_decide_eq_true hm4_b
      subst hn0; simp; rw [abs_le]; omega
    · obtain ⟨h1234, _⟩ := Bool.and_eq_true_iff.mp h1
      obtain ⟨h123, hm4_b⟩ := Bool.and_eq_true_iff.mp h1234
      obtain ⟨h12, hmn4_b⟩ := Bool.and_eq_true_iff.mp h123
      obtain ⟨hn1_b, hn3_b⟩ := Bool.and_eq_true_iff.mp h12
      have hn1 : 1 ≤ n := of_decide_eq_true hn1_b
      have hn3 : n ≤ 3 := of_decide_eq_true hn3_b
      have hmn4 : -4 ≤ m := of_decide_eq_true hmn4_b
      have hm4 : m ≤ 4 := of_decide_eq_true hm4_b
      have hne0 : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      rw [hne0]; simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, hn3, ?_⟩; rw [abs_le]; omega
  obtain ⟨hn₁0, hn₁3, hm₁4⟩ := hbds m₁ n₁ hok₁
  obtain ⟨hn₂0, hn₂3, hm₂4⟩ := hbds m₂ n₂ hok₂
  change |m₁'| ≤ 4 at hm₁4
  change |m₂'| ≤ 4 at hm₂4
  intro heq
  rw [hkey₁, hkey₂] at heq
  have hlin : (m₂' - m₁') * (q : ℤ) + (n₁ - n₂) * (p : ℤ) = 0 := by linarith
  have hnz : m₂' - m₁' ≠ 0 ∨ n₁ - n₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    have hn_eq : n₁ = n₂ := by omega
    subst hn_eq
    have hm_eq : m₁ = m₂ := by
      dsimp [m₁', m₂'] at hboth
      cases h : (n₁ == 0) <;> simp [h] at hboth <;> omega
    exact hne (by simp [hm_eq])
  have hma_le : (m₂' - m₁').natAbs ≤ 8 := by
    have : |m₂' - m₁'| ≤ 8 := by
      rw [abs_le] at hm₁4 hm₂4 ⊢; omega
    have hz : ((m₂' - m₁').natAbs : ℤ) = |m₂' - m₁'| := Int.natCast_natAbs _
    omega
  have hnb_le : (n₁ - n₂).natAbs ≤ 4 := by
    have : |n₁ - n₂| ≤ 4 := by rw [abs_le]; omega
    have hz : ((n₁ - n₂).natAbs : ℤ) = |n₁ - n₂| := Int.natCast_natAbs _
    omega
  exact not_mem_tenSlopes_freq_ne_zero hq1 h2q hcop hnone hnz hma_le hnb_le hlin

noncomputable def evalGEvenList (g p q a0 b0 : Nat) :
    List ℤ → List (ℤ × ℤ × Bool) → ℝ → ℝ
  | gk :: grest, (m, n, isSin) :: srest, t =>
      (if isSin then 0
       else
         let jj : ℤ := if n == 0 then m * (q : ℤ) else n * (p : ℤ) - m * (q : ℤ)
         let ph : ℤ := if n == 0 then m * (a0 : ℤ) else m * (a0 : ℤ) - n * (b0 : ℤ)
         ((gk * paritySgn ph : ℤ) : ℝ) / 10000 * Real.cos (((jj * (g : ℤ) : ℤ) : ℝ) * t)) +
      evalGEvenList g p q a0 b0 grest srest t
  | _, _, _ => 0

private lemma continuous_evalGEvenList (g p q a0 b0 : Nat) :
    ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)),
      Continuous (evalGEvenList g p q a0 b0 gs sps)
  | [], _ => by dsimp [evalGEvenList]; exact continuous_const
  | _ :: _, [] => by dsimp [evalGEvenList]; exact continuous_const
  | gk :: grest, (m, n, isSin) :: srest => by
      have hrest := continuous_evalGEvenList g p q a0 b0 grest srest
      cases isSin
      · have hhd : Continuous (fun t : ℝ ↦
            let jj : ℤ := if n == 0 then m * (q : ℤ) else n * (p : ℤ) - m * (q : ℤ)
            let ph : ℤ := if n == 0 then m * (a0 : ℤ) else m * (a0 : ℤ) - n * (b0 : ℤ)
            ((gk * paritySgn ph : ℤ) : ℝ) / 10000 * Real.cos (((jj * (g : ℤ) : ℤ) : ℝ) * t)) := by
          fun_prop
        exact hhd.add hrest
      · exact continuous_const.add hrest

private lemma integral_evalGEvenList_mul_sin (g p q a0 b0 m_sin : Nat) :
    ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)),
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        evalGEvenList g p q a0 b0 gs sps t * Real.sin ((m_sin : ℝ) * t) = 0
  | [], _ => by simp [evalGEvenList]
  | _ :: _, [] => by simp [evalGEvenList]
  | gk :: grest, (m, n, isSin) :: srest => by
      have hcont_rest := continuous_evalGEvenList g p q a0 b0 grest srest
      set hd_fn : ℝ → ℝ := fun t ↦
        if isSin then 0
        else
          let jj : ℤ := if n == 0 then m * (q : ℤ) else n * (p : ℤ) - m * (q : ℤ)
          let ph : ℤ := if n == 0 then m * (a0 : ℤ) else m * (a0 : ℤ) - n * (b0 : ℤ)
          ((gk * paritySgn ph : ℤ) : ℝ) / 10000 * Real.cos (((jj * (g : ℤ) : ℤ) : ℝ) * t)
      have hcont_hd : Continuous hd_fn := by
        cases isSin
        · change Continuous (fun t : ℝ ↦
            let jj : ℤ := if n == 0 then m * (q : ℤ) else n * (p : ℤ) - m * (q : ℤ)
            let ph : ℤ := if n == 0 then m * (a0 : ℤ) else m * (a0 : ℤ) - n * (b0 : ℤ)
            ((gk * paritySgn ph : ℤ) : ℝ) / 10000 * Real.cos (((jj * (g : ℤ) : ℤ) : ℝ) * t))
          fun_prop
        · change Continuous (fun _ : ℝ ↦ (0 : ℝ)); exact continuous_const
      have hfn :
          (fun t : ℝ ↦ evalGEvenList g p q a0 b0 (gk :: grest) ((m, n, isSin) :: srest) t *
              Real.sin ((m_sin : ℝ) * t)) =
          fun t : ℝ ↦ hd_fn t * Real.sin ((m_sin : ℝ) * t) +
            evalGEvenList g p q a0 b0 grest srest t * Real.sin ((m_sin : ℝ) * t) := by
        ext t; dsimp [evalGEvenList, hd_fn]; ring
      rw [hfn, integral_add_cont_two_pi
          (f := fun t ↦ hd_fn t * Real.sin ((m_sin : ℝ) * t))
          (g := fun t ↦ evalGEvenList g p q a0 b0 grest srest t * Real.sin ((m_sin : ℝ) * t))
          (hcont_hd.mul (by fun_prop)) (hcont_rest.mul (by fun_prop)),
        integral_evalGEvenList_mul_sin g p q a0 b0 m_sin grest srest, add_zero]
      dsimp [hd_fn]
      cases isSin
      · simp only [Bool.false_eq_true, ↓reduceIte, mul_assoc]
        rw [intervalIntegral.integral_const_mul, integral_cos_mul_sin_two_pi, mul_zero]
      · simp

private lemma exactN2gBucketsAux_props (g p q a0 b0 : Nat)
    (hq1 : 1 ≤ q) (h2q : 2 * q < p) :
    ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)) (acc : List (ℤ × ℤ)),
      (∀ sp ∈ sps, gSpecRangeOk sp = true) →
      acc.Pairwise (fun a b ↦ a.1 ≠ b.1) →
      (∀ x ∈ acc, (q : ℤ) + 1 ≤ x.1) →
      let bkts := exactN2gBucketsAux (p : ℤ) (q : ℤ) (a0 : ℤ) (b0 : ℤ) gs sps acc
      bkts.Pairwise (fun a b ↦ a.1 ≠ b.1) ∧
      (∀ x ∈ bkts, (q : ℤ) + 1 ≤ x.1) ∧
      (∀ t : ℝ,
        evalGList gs sps
            (((q * g : Nat) : ℝ) * t + (a0 : ℝ) * Real.pi)
            (((p * g : Nat) : ℝ) * t + (b0 : ℝ) * Real.pi) +
          evalBucketsSin g acc t =
        evalGEvenList g p q a0 b0 gs sps t + evalBucketsSin g bkts t)
  | [], _, acc, _, hpw, hge => by
      refine ⟨hpw, hge, fun t ↦ ?_⟩
      simp [exactN2gBucketsAux, evalGList, evalGEvenList]
  | _ :: _, [], acc, _, hpw, hge => by
      refine ⟨hpw, hge, fun t ↦ ?_⟩
      simp [exactN2gBucketsAux, evalGList, evalGEvenList]
  | gk :: grest, (m, n, isSin) :: srest, acc, hsps, hpw, hge => by
      have hhd_ok : gSpecRangeOk (m, n, isSin) = true := hsps _ (List.mem_cons_self ..)
      have htl_ok : ∀ sp ∈ srest, gSpecRangeOk sp = true :=
        fun sp h ↦ hsps sp (List.mem_cons_of_mem _ h)
      have hkey_ge := gSpecFreqKey_ge_q_add_one hq1 h2q hhd_ok
      dsimp only [exactN2gBucketsAux]
      set acc' : List (ℤ × ℤ) :=
        if isSin && !(gk == 0) then
          if n == 0 then bucketAddInt (m * (q : ℤ)) (paritySgn (m * (a0 : ℤ)) * gk) acc
          else bucketAddInt (n * (p : ℤ) - m * (q : ℤ))
            (-paritySgn (m * (a0 : ℤ) + n * (b0 : ℤ)) * gk) acc
        else acc
      have hacc'_pw : acc'.Pairwise (fun a b ↦ a.1 ≠ b.1) := by
        dsimp [acc']
        split
        · split <;> exact bucketAddInt_pairwise _ _ acc hpw
        · exact hpw
      have hacc'_ge : ∀ x ∈ acc', (q : ℤ) + 1 ≤ x.1 := by
        dsimp [acc']
        split
        · cases hn0 : (n == 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            dsimp [gSpecFreqKey] at hkey_ge; rw [hn0] at hkey_ge
            exact bucketAddInt_key_ge _ _ _ hkey_ge acc hge
          · simp only [↓reduceIte]
            dsimp [gSpecFreqKey] at hkey_ge; rw [hn0] at hkey_ge
            exact bucketAddInt_key_ge _ _ _ hkey_ge acc hge
        · exact hge
      obtain ⟨hbk_pw, hbk_ge, hbk_ev⟩ :=
        exactN2gBucketsAux_props g p q a0 b0 hq1 h2q grest srest acc' htl_ok hacc'_pw hacc'_ge
      refine ⟨hbk_pw, hbk_ge, fun t ↦ ?_⟩
      specialize hbk_ev t
      dsimp only [evalGList, evalGEvenList, evalGSpec]
      cases isSin
      · have hacc_eq : acc' = acc := rfl
        rw [hacc_eq] at hbk_ev ⊢
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcos :
            ((gk : ℝ) / 10000) *
              Real.cos ((m : ℝ) * (((q * g : Nat) : ℝ) * t + (a0 : ℝ) * Real.pi) -
                (n : ℝ) * (((p * g : Nat) : ℝ) * t + (b0 : ℝ) * Real.pi)) =
            (let jj : ℤ := if n == 0 then m * (q : ℤ) else n * (p : ℤ) - m * (q : ℤ)
             let ph : ℤ := if n == 0 then m * (a0 : ℤ) else m * (a0 : ℤ) - n * (b0 : ℤ)
             ((gk * paritySgn ph : ℤ) : ℝ) / 10000 *
               Real.cos (((jj * (g : ℤ) : ℤ) : ℝ) * t)) := by
          cases hn0 : (n == 0)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hang :
                (m : ℝ) * (((q * g : Nat) : ℝ) * t + (a0 : ℝ) * Real.pi) -
                  (n : ℝ) * (((p * g : Nat) : ℝ) * t + (b0 : ℝ) * Real.pi) =
                (-((((n * (p : ℤ) - m * (q : ℤ)) * (g : ℤ) : ℤ) : ℝ) * t)) +
                  ((m * (a0 : ℤ) - n * (b0 : ℤ) : ℤ) : ℝ) * Real.pi := by
              push_cast; ring
            rw [hang, cos_add_int_mul_pi, Real.cos_neg]; push_cast; ring
          · have hnz : n = 0 := beq_iff_eq.mp hn0
            simp only [↓reduceIte]
            have hang :
                (m : ℝ) * (((q * g : Nat) : ℝ) * t + (a0 : ℝ) * Real.pi) -
                  (n : ℝ) * (((p * g : Nat) : ℝ) * t + (b0 : ℝ) * Real.pi) =
                (((m * (q : ℤ) * (g : ℤ) : ℤ) : ℝ) * t) +
                  ((m * (a0 : ℤ) : ℤ) : ℝ) * Real.pi := by
              rw [hnz]; push_cast; ring
            rw [hang, cos_add_int_mul_pi]; push_cast; ring
        linarith only [hbk_ev, hcos]
      · simp only [↓reduceIte, zero_add]
        have hsin_val :
            evalBucketsSin g acc' t =
              evalBucketsSin g acc t +
                ((gk : ℝ) / 10000) *
                  Real.sin ((m : ℝ) * (((q * g : Nat) : ℝ) * t + (a0 : ℝ) * Real.pi) -
                    (n : ℝ) * (((p * g : Nat) : ℝ) * t + (b0 : ℝ) * Real.pi)) := by
          dsimp [acc']
          cases hgk0 : (gk == 0)
          · simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
            cases hn0 : (n == 0)
            · simp only [Bool.false_eq_true, ↓reduceIte, bucketAddInt_eval]
              have hpar : paritySgn (m * (a0 : ℤ) - n * (b0 : ℤ)) =
                  paritySgn (m * (a0 : ℤ) + n * (b0 : ℤ)) := by
                have hsub : m * (a0 : ℤ) - n * (b0 : ℤ) = m * (a0 : ℤ) + (-(n * (b0 : ℤ))) := by ring
                rw [hsub, paritySgn_add, paritySgn_neg, ← paritySgn_add]
              have hang :
                  (m : ℝ) * (((q * g : Nat) : ℝ) * t + (a0 : ℝ) * Real.pi) -
                    (n : ℝ) * (((p * g : Nat) : ℝ) * t + (b0 : ℝ) * Real.pi) =
                  (-((((n * (p : ℤ) - m * (q : ℤ)) * (g : ℤ) : ℤ) : ℝ) * t)) +
                    ((m * (a0 : ℤ) - n * (b0 : ℤ) : ℤ) : ℝ) * Real.pi := by
                push_cast; ring
              rw [hang, sin_add_int_mul_pi, Real.sin_neg, hpar]; push_cast; ring
            · have hnz : n = 0 := beq_iff_eq.mp hn0
              simp only [↓reduceIte, bucketAddInt_eval]
              have hang :
                  (m : ℝ) * (((q * g : Nat) : ℝ) * t + (a0 : ℝ) * Real.pi) -
                    (n : ℝ) * (((p * g : Nat) : ℝ) * t + (b0 : ℝ) * Real.pi) =
                  (((m * (q : ℤ) * (g : ℤ) : ℤ) : ℝ) * t) +
                    ((m * (a0 : ℤ) : ℤ) : ℝ) * Real.pi := by
                rw [hnz]; push_cast; ring
              rw [hang, sin_add_int_mul_pi]; push_cast; ring
          · have hgz : gk = 0 := beq_iff_eq.mp hgk0
            simp [hgz]
        linarith only [hbk_ev, hsin_val]

private lemma exactN2gBucketsAux_sq_le_of_not_tenSlopes (p q a0 b0 : Nat)
    (hq1 : 1 ≤ q) (h2q : 2 * q < p) (hcop : Nat.Coprime p q)
    (hnone : findSlopeIdx p q 0 tenSlopes.toList = none) :
    ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)) (acc : List (ℤ × ℤ)),
      (∀ sp ∈ sps, gSpecRangeOk sp = true) →
      (sps.filter (fun sp ↦ sp.2.2)).Nodup →
      (∀ y ∈ acc, ∀ sp ∈ sps, sp.2.2 = true → y.1 ≠ gSpecFreqKey (p : ℤ) (q : ℤ) sp) →
      ((exactN2gBucketsAux (p : ℤ) (q : ℤ) (a0 : ℤ) (b0 : ℤ) gs sps acc).map
        (fun x ↦ x.2 * x.2)).sum ≤
      (acc.map (fun x ↦ x.2 * x.2)).sum + (gs.map (fun x ↦ x * x)).sum
  | [], _, acc, _, _, _ => by simp [exactN2gBucketsAux]
  | gk :: grest, [], acc, _, _, _ => by
      dsimp [exactN2gBucketsAux]
      have hnn : 0 ≤ gk * gk + (grest.map (fun x ↦ x * x)).sum :=
        add_nonneg (mul_self_nonneg gk) (List.sum_nonneg (by
          intro y hy
          obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
          exact mul_self_nonneg z))
      simp only [List.map_cons, List.sum_cons]; omega
  | gk :: grest, (m, n, isSin) :: srest, acc, hsps, hnodup, hdisj => by
      have hhd_ok : gSpecRangeOk (m, n, isSin) = true := hsps _ (List.mem_cons_self ..)
      have htl_ok : ∀ sp ∈ srest, gSpecRangeOk sp = true :=
        fun sp h ↦ hsps sp (List.mem_cons_of_mem _ h)
      dsimp only [exactN2gBucketsAux]
      cases isSin
      · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
        dsimp [List.filter] at hnodup
        have hdisj' : ∀ y ∈ acc, ∀ sp ∈ srest, sp.2.2 = true →
            y.1 ≠ gSpecFreqKey (p : ℤ) (q : ℤ) sp :=
          fun y hy sp hsp hs ↦ hdisj y hy sp (List.mem_cons_of_mem _ hsp) hs
        have hih := exactN2gBucketsAux_sq_le_of_not_tenSlopes p q a0 b0 hq1 h2q hcop hnone
          grest srest acc htl_ok hnodup hdisj'
        have hgk2 : 0 ≤ gk * gk := mul_self_nonneg gk
        omega
      · dsimp [List.filter] at hnodup
        rw [List.nodup_cons] at hnodup
        cases hgk0 : (gk == 0)
        · simp only [Bool.not_false, Bool.and_self, ↓reduceIte, List.map_cons, List.sum_cons]
          set key_hd : ℤ := gSpecFreqKey (p : ℤ) (q : ℤ) (m, n, true)
          set val_hd : ℤ :=
            if n == 0 then paritySgn (m * (a0 : ℤ)) * gk
            else -paritySgn (m * (a0 : ℤ) + n * (b0 : ℤ)) * gk
          have hbucket_eq :
              (if n == 0 then bucketAddInt (m * (q : ℤ)) (paritySgn (m * (a0 : ℤ)) * gk) acc
               else bucketAddInt (n * (p : ℤ) - m * (q : ℤ))
                 (-paritySgn (m * (a0 : ℤ) + n * (b0 : ℤ)) * gk) acc) =
              bucketAddInt key_hd val_hd acc := by
            dsimp [key_hd, val_hd, gSpecFreqKey]
            cases hn0 : (n == 0) <;> simp
          rw [hbucket_eq]
          have hfresh : ∀ y ∈ acc, y.1 ≠ key_hd :=
            fun y hy ↦ hdisj y hy (m, n, true) (List.mem_cons_self ..) rfl
          have hdisj' : ∀ y ∈ bucketAddInt key_hd val_hd acc,
              ∀ sp ∈ srest, sp.2.2 = true → y.1 ≠ gSpecFreqKey (p : ℤ) (q : ℤ) sp := by
            intro y hy sp hsp hs
            rcases bucketAddInt_mem_keys hy with hy1 | ⟨z, hz, hyz⟩
            · rw [hy1]
              have hne_sp : (m, n, true) ≠ sp := by
                intro heq
                subst heq
                exact hnodup.1 (List.mem_filter.mpr ⟨hsp, hs⟩)
              exact gSpecFreqKey_inj_of_not_tenSlopes hq1 h2q hcop hnone
                rfl hs hhd_ok (htl_ok sp hsp) hne_sp
            · rw [hyz]
              exact hdisj z hz sp (List.mem_cons_of_mem _ hsp) hs
          have hih := exactN2gBucketsAux_sq_le_of_not_tenSlopes p q a0 b0 hq1 h2q hcop hnone
            grest srest (bucketAddInt key_hd val_hd acc) htl_ok hnodup.2 hdisj'
          rw [bucketAddInt_sq_sum_of_fresh key_hd val_hd acc hfresh] at hih
          have hval_sq : val_hd * val_hd = gk * gk := by
            have hpar_sq : ∀ e : ℤ, paritySgn e * paritySgn e = 1 := by
              intro e; dsimp [paritySgn]; cases h : (e % 2 == 0) <;> simp
            dsimp [val_hd]
            cases hn0 : (n == 0)
            · simp only [Bool.false_eq_true, ↓reduceIte]
              calc (-paritySgn (m * (a0 : ℤ) + n * (b0 : ℤ)) * gk) *
                    (-paritySgn (m * (a0 : ℤ) + n * (b0 : ℤ)) * gk)
                  = (paritySgn (m * (a0 : ℤ) + n * (b0 : ℤ)) *
                      paritySgn (m * (a0 : ℤ) + n * (b0 : ℤ))) * (gk * gk) := by ring
                _ = gk * gk := by rw [hpar_sq, one_mul]
            · simp only [↓reduceIte]
              calc (paritySgn (m * (a0 : ℤ)) * gk) * (paritySgn (m * (a0 : ℤ)) * gk)
                  = (paritySgn (m * (a0 : ℤ)) * paritySgn (m * (a0 : ℤ))) * (gk * gk) := by ring
                _ = gk * gk := by rw [hpar_sq, one_mul]
          rw [hval_sq] at hih
          linarith
        · have hgz : gk = 0 := beq_iff_eq.mp hgk0
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            List.map_cons, List.sum_cons, hgz, mul_zero, zero_add]
          exact exactN2gBucketsAux_sq_le_of_not_tenSlopes p q a0 b0 hq1 h2q hcop hnone
            grest srest acc htl_ok hnodup.2
            (fun y hy sp hsp hs ↦ hdisj y hy sp (List.mem_cons_of_mem _ hsp) hs)

private lemma integral_finset_sin_sq (S : Finset ℕ) (hpos : ∀ m ∈ S, 1 ≤ m) (c : ℕ → ℝ) :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (∑ m ∈ S, c m * Real.sin ((m : ℝ) * t)) ^ 2 =
    Real.pi * ∑ m ∈ S, (c m) ^ 2 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have ha1 : 1 ≤ a := hpos a (Finset.mem_insert_self a s)
      have hs_pos : ∀ m ∈ s, 1 ≤ m := fun m hm ↦ hpos m (Finset.mem_insert_of_mem hm)
      have horth : ∫ t in (0 : ℝ)..(2 * Real.pi),
          (c a * Real.sin ((a : ℝ) * t)) * (∑ m ∈ s, c m * Real.sin ((m : ℝ) * t)) = 0 := by
        have hfn :
            (fun t : ℝ ↦ (c a * Real.sin ((a : ℝ) * t)) * (∑ m ∈ s, c m * Real.sin ((m : ℝ) * t))) =
            fun t : ℝ ↦ ∑ m ∈ s, (c a * c m) * (Real.sin ((a : ℝ) * t) * Real.sin ((m : ℝ) * t)) := by
          ext t; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hfn, intervalIntegral.integral_finsetSum]
        · refine Finset.sum_eq_zero fun m hm ↦ ?_
          have hne : a ≠ m := fun h ↦ ha (h ▸ hm)
          rw [intervalIntegral.integral_const_mul,
            integral_sin_mul_sin_two_pi ha1 (hs_pos m hm)]
          simp [hne]
        · intro m _; exact Continuous.intervalIntegrable (by fun_prop) _ _
      have hcont_s : Continuous (fun t : ℝ ↦ ∑ m ∈ s, c m * Real.sin ((m : ℝ) * t)) :=
        continuous_finsetSum s (fun m _ ↦ by fun_prop)
      set f1 : ℝ → ℝ := fun t ↦ (c a) ^ 2 * (Real.sin ((a : ℝ) * t) * Real.sin ((a : ℝ) * t))
      set f2 : ℝ → ℝ := fun t ↦ 2 * ((c a * Real.sin ((a : ℝ) * t)) * (∑ m ∈ s, c m * Real.sin ((m : ℝ) * t)))
      set f3 : ℝ → ℝ := fun t ↦ (∑ m ∈ s, c m * Real.sin ((m : ℝ) * t)) ^ 2
      have hexp :
          (fun t : ℝ ↦ (∑ m ∈ insert a s, c m * Real.sin ((m : ℝ) * t)) ^ 2) =
          fun t : ℝ ↦ (f1 t + f2 t) + f3 t := by
        ext t; rw [Finset.sum_insert ha]; dsimp [f1, f2, f3]; ring
      have hf1_cont : Continuous f1 := by dsimp [f1]; fun_prop
      have hf2_cont : Continuous f2 := by
        dsimp [f2]; exact continuous_const.mul ((by fun_prop : Continuous _).mul hcont_s)
      have hf3_cont : Continuous f3 := hcont_s.pow 2
      rw [hexp,
        integral_add_cont_two_pi (f := fun t ↦ f1 t + f2 t) (g := f3) (hf1_cont.add hf2_cont) hf3_cont,
        integral_add_cont_two_pi (f := f1) (g := f2) hf1_cont hf2_cont]
      dsimp only [f1, f2, f3]
      rw [intervalIntegral.integral_const_mul,
        integral_sin_mul_sin_two_pi ha1 ha1,
        intervalIntegral.integral_const_mul, horth, mul_zero, add_zero,
        ih hs_pos, Finset.sum_insert ha]
      simp only [↓reduceIte]; ring

/-- **Finite-Truncation Fourier Orthogonality & Young Bound on `[0, 2π]`**:
bounds `∫_0^{2π} (G(α(t), β₀(t)) * x_N(t) + C2 * x_N(t)²) dt` uniformly in `N : ℕ`. -/
private lemma integral_g_x_and_x_sq_finite_bound
    {d k a0 b0 : Nat} (hk1 : 1 ≤ k) (h2k : 2 * k < d) (ha0 : a0 < 2) (hb0 : b0 < 2)
    (ψ : ℕ → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (pk0 : ℝ) {C2 : ℝ} (hC2 : 0 < C2) {lam_k : ℤ} (hlam_k : 0 < lam_k)
    (gc_k : List ℤ)
    {E_low E_tail : ℝ} (hE_low : E_low = ∑ m ∈ Finset.Ico 1 k, (ψ m) ^ 2)
    {N : ℕ} (hE_tail : (∑ n ∈ Finset.range N, r ^ (2 * (k + 1 + n)) * (ψ (k + 1 + n)) ^ 2) ≤ E_tail) :
    let ε : ℝ := ((paritySgn (a0 : ℤ) : ℤ) : ℝ)
    let ψ_k' : ℝ := ε * ψ k
    let α : ℝ → ℝ := fun t ↦ (k : ℝ) * t + (a0 : ℝ) * Real.pi
    let β₀ : ℝ → ℝ := fun t ↦ (d : ℝ) * t + (b0 : ℝ) * Real.pi
    let x_low : ℝ → ℝ := fun t ↦
      2 * (∑ m ∈ Finset.Ico 1 k, r ^ m * ψ m * Real.sin ((m : ℝ) * t)) +
        2 * (r ^ k * ψ_k' - pk0) * Real.sin (α t)
    let x_tail : ℝ → ℝ := fun t ↦
      2 * ∑ n ∈ Finset.range N,
        r ^ (k + 1 + n) * ψ (k + 1 + n) * Real.sin (((k + 1 + n : ℕ) : ℝ) * t)
    let x_N : ℝ → ℝ := fun t ↦ x_low t + x_tail t
    let mm : Nat := activeResonantMode d k a0 b0
    let lam : ℝ := (lam_k : ℝ) / 10000
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        (evalGList gc_k gSpecs (α t) (β₀ t) * x_N t + C2 * (x_N t) ^ 2) ≤
      (2 * Real.pi) *
        ((exactN2gNumK2 mm gc_k : ℝ) / (8 * (lam_k : ℝ) * 10000) +
         2 * C2 * E_low +
         2 * (C2 + lam) * E_tail +
         2 * C2 * (r ^ k * ψ_k' - pk0) ^ 2) := by
  intro ε ψ_k' α β₀ x_low x_tail x_N mm lam
  obtain ⟨hg1, hd_eq, hk_eq, hq1, h2q, hcop, hmode⟩ :=
    activeResonantMode_spec hk1 h2k ha0 hb0
  set g := Nat.gcd d k
  set p := d / g
  set q := k / g
  set coeffX : ℕ → ℝ := fun m ↦
    if m < k then 2 * r ^ m * ψ m
    else if m = k then 2 * (r ^ k * ψ_k' - pk0) * ε
    else 2 * r ^ m * ψ m
  have hx_low_eq : ∀ t : ℝ,
      x_low t = ∑ m ∈ Finset.Ico 1 (k + 1), coeffX m * Real.sin ((m : ℝ) * t) := by
    intro t
    have hsplit : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hsin_α : Real.sin (α t) = ε * Real.sin ((k : ℝ) * t) := by
      dsimp [α, ε]; exact sin_add_int_mul_pi ((k : ℝ) * t) (a0 : ℤ)
    have hlow_sum :
        (∑ m ∈ Finset.Ico 1 k, coeffX m * Real.sin ((m : ℝ) * t)) =
          2 * ∑ m ∈ Finset.Ico 1 k, r ^ m * ψ m * Real.sin ((m : ℝ) * t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hlt : m < k := (Finset.mem_Ico.mp hm).2
      dsimp [coeffX]; simp only [hlt, ↓reduceIte]; ring
    have hk_term : coeffX k * Real.sin ((k : ℝ) * t) =
        2 * (r ^ k * ψ_k' - pk0) * Real.sin (α t) := by
      dsimp [coeffX]; simp only [lt_irrefl k, ↓reduceIte]; rw [hsin_α]; ring
    rw [hk_term, hlow_sum]; dsimp [x_low]; ring
  have hx_tail_eq : ∀ t : ℝ,
      x_tail t = ∑ m ∈ Finset.Ico (k + 1) (k + 1 + N), coeffX m * Real.sin ((m : ℝ) * t) := by
    intro t
    dsimp [x_tail]
    rw [Finset.mul_sum]
    symm
    refine Finset.sum_bij (fun m _ ↦ m - (k + 1)) ?_ ?_ ?_ ?_
    · intro m hm; have := Finset.mem_Ico.mp hm; simp only [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ _; have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega
    · intro n hn; have := Finset.mem_range.mp hn
      exact ⟨k + 1 + n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro m hm
      have hm' := Finset.mem_Ico.mp hm
      have hsub : k + 1 + (m - (k + 1)) = m := by omega
      rw [hsub]; dsimp [coeffX]
      have h1 : ¬ m < k := by omega
      have h2 : m ≠ k := by omega
      simp only [h1, h2, ↓reduceIte]; ring
  have hx_N_eq : ∀ t : ℝ,
      x_N t = ∑ m ∈ Finset.Ico 1 (k + 1 + N), coeffX m * Real.sin ((m : ℝ) * t) := by
    intro t
    dsimp [x_N]
    rw [hx_low_eq t, hx_tail_eq t, ← Finset.sum_union]
    · congr 1
      ext m; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]
      intro m hm1 hm2
      have h1 := Finset.mem_Ico.mp hm1; have h2 := Finset.mem_Ico.mp hm2; omega
  have hint_xN_sq :
      ∫ t in (0 : ℝ)..(2 * Real.pi), (x_N t) ^ 2 ≤
        (2 * Real.pi) * (2 * E_low + 2 * (r ^ k * ψ_k' - pk0) ^ 2 + 2 * E_tail) := by
    have hfn : (fun t : ℝ ↦ (x_N t) ^ 2) =
        fun t : ℝ ↦ (∑ m ∈ Finset.Ico 1 (k + 1 + N), coeffX m * Real.sin ((m : ℝ) * t)) ^ 2 := by
      ext t; rw [hx_N_eq t]
    rw [hfn, integral_finset_sin_sq _ (fun m hm ↦ (Finset.mem_Ico.mp hm).1)]
    have hunion : Finset.Ico 1 (k + 1 + N) =
        insert k (Finset.Ico 1 k) ∪ Finset.Ico (k + 1) (k + 1 + N) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_insert]; omega
    rw [hunion, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_insert, Finset.mem_Ico] at hm1 hm2; omega),
      Finset.sum_insert (by simp)]
    have hk_sq : (coeffX k) ^ 2 = 4 * (r ^ k * ψ_k' - pk0) ^ 2 := by
      dsimp [coeffX]; simp only [lt_irrefl k, ↓reduceIte]
      have hε2 : ε ^ 2 = 1 := paritySgn_sq (a0 : ℤ)
      calc (2 * (r ^ k * ψ_k' - pk0) * ε) ^ 2
          = 4 * (r ^ k * ψ_k' - pk0) ^ 2 * ε ^ 2 := by ring
        _ = 4 * (r ^ k * ψ_k' - pk0) ^ 2 := by rw [hε2, mul_one]
    have hlow_sq : (∑ m ∈ Finset.Ico 1 k, (coeffX m) ^ 2) ≤ 4 * E_low := by
      rw [hE_low, Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm ↦ ?_
      have hlt : m < k := (Finset.mem_Ico.mp hm).2
      dsimp [coeffX]; simp only [hlt, ↓reduceIte]
      have hr2m : r ^ (2 * m) ≤ 1 := pow_le_one₀ hr0 hr1.le
      have hid : (2 * r ^ m * ψ m) ^ 2 = 4 * r ^ (2 * m) * (ψ m) ^ 2 := by
        rw [pow_mul]; ring
      rw [hid]; nlinarith [sq_nonneg (ψ m)]
    have htail_sq : (∑ m ∈ Finset.Ico (k + 1) (k + 1 + N), (coeffX m) ^ 2) ≤ 4 * E_tail := by
      have hbij :
          (∑ m ∈ Finset.Ico (k + 1) (k + 1 + N), (coeffX m) ^ 2) =
            4 * ∑ n ∈ Finset.range N, r ^ (2 * (k + 1 + n)) * (ψ (k + 1 + n)) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun m _ ↦ m - (k + 1)) ?_ ?_ ?_ ?_
        · intro m hm; have := Finset.mem_Ico.mp hm; simp only [Finset.mem_range]; omega
        · intro m₁ hm₁ m₂ hm₂ _; have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega
        · intro n hn; have := Finset.mem_range.mp hn
          exact ⟨k + 1 + n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro m hm
          have hm' := Finset.mem_Ico.mp hm
          have hsub : k + 1 + (m - (k + 1)) = m := by omega
          rw [hsub]; dsimp [coeffX]
          have h1 : ¬ m < k := by omega
          have h2 : m ≠ k := by omega
          simp only [h1, h2, ↓reduceIte, pow_mul]; ring
      rw [hbij]; linarith only [hE_tail]
    rw [hk_sq]; nlinarith [Real.pi_pos, hlow_sq, htail_sq]
  have hint_xtail_sq :
      ∫ t in (0 : ℝ)..(2 * Real.pi), (x_tail t) ^ 2 ≤ (2 * Real.pi) * (2 * E_tail) := by
    have hfn : (fun t : ℝ ↦ (x_tail t) ^ 2) =
        fun t : ℝ ↦ (∑ m ∈ Finset.Ico (k + 1) (k + 1 + N), coeffX m * Real.sin ((m : ℝ) * t)) ^ 2 := by
      ext t; rw [hx_tail_eq t]
    rw [hfn, integral_finset_sin_sq _ (fun m hm ↦ by have := Finset.mem_Ico.mp hm; omega)]
    have hbij :
        (∑ m ∈ Finset.Ico (k + 1) (k + 1 + N), (coeffX m) ^ 2) =
          4 * ∑ n ∈ Finset.range N, r ^ (2 * (k + 1 + n)) * (ψ (k + 1 + n)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ ↦ m - (k + 1)) ?_ ?_ ?_ ?_
      · intro m hm; have := Finset.mem_Ico.mp hm; simp only [Finset.mem_range]; omega
      · intro m₁ hm₁ m₂ hm₂ _; have := Finset.mem_Ico.mp hm₁; have := Finset.mem_Ico.mp hm₂; omega
      · intro n hn; have := Finset.mem_range.mp hn
        exact ⟨k + 1 + n, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro m hm
        have hm' := Finset.mem_Ico.mp hm
        have hsub : k + 1 + (m - (k + 1)) = m := by omega
        rw [hsub]; dsimp [coeffX]
        have h1 : ¬ m < k := by omega
        have h2 : m ≠ k := by omega
        simp only [h1, h2, ↓reduceIte, pow_mul]; ring
    rw [hbij]; nlinarith [Real.pi_pos, hE_tail]
  set bkts := exactN2gBucketsAux (p : ℤ) (q : ℤ) (a0 : ℤ) (b0 : ℤ) gc_k gSpecs []
  obtain ⟨hbk_pw, hbk_ge, hG_split⟩ :=
    exactN2gBucketsAux_props g p q a0 b0 hq1 h2q gc_k gSpecs []
      (List.all_eq_true.mp gSpecs_range_all) List.Pairwise.nil (by simp)
  have hG_eq : ∀ t : ℝ,
      evalGList gc_k gSpecs (α t) (β₀ t) =
        evalGEvenList g p q a0 b0 gc_k gSpecs t + evalBucketsSin g bkts t := by
    intro t
    have h := hG_split t
    simp only [evalBucketsSin, List.map_nil, List.sum_nil, add_zero] at h
    dsimp [α, β₀]
    rw [hd_eq, hk_eq]
    exact h
  have hcont_Geven := continuous_evalGEvenList g p q a0 b0 gc_k gSpecs
  have hcont_Godd := continuous_evalBucketsSin g bkts
  have hcont_xlow : Continuous x_low := by
    have : x_low = fun t ↦ ∑ m ∈ Finset.Ico 1 (k + 1), coeffX m * Real.sin ((m : ℝ) * t) :=
      funext hx_low_eq
    rw [this]; exact continuous_finsetSum _ (fun m _ ↦ by fun_prop)
  have hcont_xtail : Continuous x_tail := by
    have : x_tail = fun t ↦ ∑ m ∈ Finset.Ico (k + 1) (k + 1 + N), coeffX m * Real.sin ((m : ℝ) * t) :=
      funext hx_tail_eq
    rw [this]; exact continuous_finsetSum _ (fun m _ ↦ by fun_prop)
  have hcont_xN : Continuous x_N := hcont_xlow.add hcont_xtail
  have hGeven_orth : ∫ t in (0 : ℝ)..(2 * Real.pi),
      evalGEvenList g p q a0 b0 gc_k gSpecs t * x_N t = 0 := by
    have hfn :
        (fun t : ℝ ↦ evalGEvenList g p q a0 b0 gc_k gSpecs t * x_N t) =
        fun t : ℝ ↦ ∑ m ∈ Finset.Ico 1 (k + 1 + N),
          coeffX m * (evalGEvenList g p q a0 b0 gc_k gSpecs t * Real.sin ((m : ℝ) * t)) := by
      ext t; rw [hx_N_eq t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfn, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [intervalIntegral.integral_const_mul,
        integral_evalGEvenList_mul_sin, mul_zero]
    · intro m _
      exact Continuous.intervalIntegrable ((continuous_const.mul (hcont_Geven.mul (by fun_prop)))) _ _
  have hGodd_low_orth : ∫ t in (0 : ℝ)..(2 * Real.pi),
      evalBucketsSin g bkts t * x_low t = 0 := by
    have hfn :
        (fun t : ℝ ↦ evalBucketsSin g bkts t * x_low t) =
        fun t : ℝ ↦ ∑ m ∈ Finset.Ico 1 (k + 1),
          coeffX m * (evalBucketsSin g bkts t * Real.sin ((m : ℝ) * t)) := by
      ext t; rw [hx_low_eq t, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfn, intervalIntegral.integral_finsetSum]
    · refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hmk : m ≤ k := by have := Finset.mem_Ico.mp hm; omega
      rw [intervalIntegral.integral_const_mul,
        integral_evalBucketsSin_mul_sin hg1 bkts, mul_zero]
      intro pr hpr
      have hpr_ge : (q : ℤ) + 1 ≤ pr.1 := hbk_ge pr hpr
      have hmul : ((q : ℤ) + 1) * (g : ℤ) ≤ pr.1 * (g : ℤ) :=
        mul_le_mul_of_nonneg_right hpr_ge (by omega)
      have hkg : (k : ℤ) + 1 ≤ ((q : ℤ) + 1) * (g : ℤ) := by
        rw [hk_eq]; push_cast; nlinarith [show (1 : ℤ) ≤ (g : ℤ) by omega]
      omega
    · intro m _
      exact Continuous.intervalIntegrable ((continuous_const.mul (hcont_Godd.mul (by fun_prop)))) _ _
  have hlam_pos : (0 : ℝ) < lam := by
    dsimp [lam]
    have : (0 : ℝ) < (lam_k : ℝ) := by exact_mod_cast hlam_k
    positivity
  have hyoung_int :
      ∫ t in (0 : ℝ)..(2 * Real.pi), evalBucketsSin g bkts t * x_tail t ≤
        (1 / (4 * lam)) * (∫ t in (0 : ℝ)..(2 * Real.pi), (evalBucketsSin g bkts t) ^ 2) +
          lam * (∫ t in (0 : ℝ)..(2 * Real.pi), (x_tail t) ^ 2) := by
    have hrhs_eq :
        (1 / (4 * lam)) * (∫ t in (0 : ℝ)..(2 * Real.pi), (evalBucketsSin g bkts t) ^ 2) +
          lam * (∫ t in (0 : ℝ)..(2 * Real.pi), (x_tail t) ^ 2) =
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          ((1 / (4 * lam)) * (evalBucketsSin g bkts t) ^ 2 + lam * (x_tail t) ^ 2) := by
      rw [integral_add_cont_two_pi
          (f := fun t ↦ (1 / (4 * lam)) * (evalBucketsSin g bkts t) ^ 2)
          (g := fun t ↦ lam * (x_tail t) ^ 2)
          (continuous_const.mul (hcont_Godd.pow 2))
          (continuous_const.mul (hcont_xtail.pow 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hrhs_eq]
    refine intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (hcont_Godd.mul hcont_xtail) _ _)
      (Continuous.intervalIntegrable
        ((continuous_const.mul (hcont_Godd.pow 2)).add
          (continuous_const.mul (hcont_xtail.pow 2))) _ _) ?_
    intro t _
    have hid :
        (1 / (4 * lam)) * (evalBucketsSin g bkts t) ^ 2 + lam * (x_tail t) ^ 2 -
          evalBucketsSin g bkts t * x_tail t =
        (evalBucketsSin g bkts t - 2 * lam * x_tail t) ^ 2 / (4 * lam) := by
      field_simp [hlam_pos.ne']; ring
    have hnn : 0 ≤ (evalBucketsSin g bkts t - 2 * lam * x_tail t) ^ 2 / (4 * lam) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith only [hid, hnn]
  have hbkts_sq_le :
      ((bkts.map (fun x ↦ x.2 * x.2)).sum : ℤ) ≤ exactN2gNumK2 mm gc_k := by
    dsimp [exactN2gNumK2]
    rcases hmode with ⟨hmm0, hnone⟩ | ⟨hmm1, hlbl⟩
    · have hmm0' : mm = 0 := hmm0
      rw [hmm0']; simp only [beq_self_eq_true, ↓reduceIte]
      have hle := exactN2gBucketsAux_sq_le_of_not_tenSlopes p q a0 b0
        hq1 h2q hcop hnone gc_k gSpecs []
        (List.all_eq_true.mp gSpecs_range_all) gSpecs_sin_nodup (by simp)
      simpa [bkts] using hle
    · have hne0 : (mm == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
      have hlbl' : modeLabel mm = some (p, q, a0, b0) := hlbl
      rw [hne0, hlbl']; simp [bkts]
  have hGodd_sq_int :
      ∫ t in (0 : ℝ)..(2 * Real.pi), (evalBucketsSin g bkts t) ^ 2 ≤
        Real.pi * ((exactN2gNumK2 mm gc_k : ℝ) / 100000000) := by
    rw [integral_evalBucketsSin_sq hg1 bkts hbk_pw
      (fun pr hpr ↦ by have := hbk_ge pr hpr; omega)]
    have hle_r : (((bkts.map (fun x ↦ x.2 * x.2)).sum : ℤ) : ℝ) ≤
        (exactN2gNumK2 mm gc_k : ℝ) := by exact_mod_cast hbkts_sq_le
    nlinarith [Real.pi_pos, hle_r]
  have hcont_G : Continuous (fun t : ℝ ↦ evalGList gc_k gSpecs (α t) (β₀ t)) := by
    have : (fun t : ℝ ↦ evalGList gc_k gSpecs (α t) (β₀ t)) =
        fun t ↦ evalGEvenList g p q a0 b0 gc_k gSpecs t + evalBucketsSin g bkts t :=
      funext hG_eq
    rw [this]; exact hcont_Geven.add hcont_Godd
  have hint_split1 :
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        (evalGList gc_k gSpecs (α t) (β₀ t) * x_N t + C2 * (x_N t) ^ 2) =
      (∫ t in (0 : ℝ)..(2 * Real.pi), evalGList gc_k gSpecs (α t) (β₀ t) * x_N t) +
        C2 * (∫ t in (0 : ℝ)..(2 * Real.pi), (x_N t) ^ 2) := by
    rw [integral_add_cont_two_pi
        (f := fun t ↦ evalGList gc_k gSpecs (α t) (β₀ t) * x_N t)
        (g := fun t ↦ C2 * (x_N t) ^ 2)
        (hcont_G.mul hcont_xN)
        (continuous_const.mul (hcont_xN.pow 2)),
      intervalIntegral.integral_const_mul]
  have hint_split2 :
      ∫ t in (0 : ℝ)..(2 * Real.pi), evalGList gc_k gSpecs (α t) (β₀ t) * x_N t =
        ∫ t in (0 : ℝ)..(2 * Real.pi), evalBucketsSin g bkts t * x_tail t := by
    have hfn :
        (fun t : ℝ ↦ evalGList gc_k gSpecs (α t) (β₀ t) * x_N t) =
        fun t : ℝ ↦
          (evalGEvenList g p q a0 b0 gc_k gSpecs t * x_N t +
            evalBucketsSin g bkts t * x_low t) +
          evalBucketsSin g bkts t * x_tail t := by
      ext t; rw [hG_eq t]; dsimp [x_N]; ring
    rw [hfn,
      integral_add_cont_two_pi
        (f := fun t ↦ evalGEvenList g p q a0 b0 gc_k gSpecs t * x_N t + evalBucketsSin g bkts t * x_low t)
        (g := fun t ↦ evalBucketsSin g bkts t * x_tail t)
        ((hcont_Geven.mul hcont_xN).add (hcont_Godd.mul hcont_xlow))
        (hcont_Godd.mul hcont_xtail),
      integral_add_cont_two_pi
        (f := fun t ↦ evalGEvenList g p q a0 b0 gc_k gSpecs t * x_N t)
        (g := fun t ↦ evalBucketsSin g bkts t * x_low t)
        (hcont_Geven.mul hcont_xN)
        (hcont_Godd.mul hcont_xlow),
      hGeven_orth, hGodd_low_orth, add_zero, zero_add]
  rw [hint_split1, hint_split2]
  have h1 := mul_le_mul_of_nonneg_left hGodd_sq_int (by positivity : (0 : ℝ) ≤ 1 / (4 * lam))
  have h2 := mul_le_mul_of_nonneg_left hint_xtail_sq hlam_pos.le
  have h3 := mul_le_mul_of_nonneg_left hint_xN_sq hC2.le
  have hlam_r_ne : (lam_k : ℝ) ≠ 0 := by exact_mod_cast hlam_k.ne'
  have hdiv_id :
      (1 / (4 * lam)) * (Real.pi * ((exactN2gNumK2 mm gc_k : ℝ) / 100000000)) =
        (2 * Real.pi) * ((exactN2gNumK2 mm gc_k : ℝ) / (8 * (lam_k : ℝ) * 10000)) := by
    dsimp [lam]; field_simp [hlam_r_ne]; ring
  linarith only [hyoung_int, h1, h2, h3, hdiv_id]



/-! ### Subsection 6B Part 2c: 85-Basis Analytic Evaluation, Radial Limit, and `compileFullCert_sound` -/

/-- Unit-circle integer power `u^n` (`u^n` for `n ≥ 0`, `(conj u)^|n|` for `n < 0`), globally
continuous on all of `ℂ` and agreeing with `e^{i n θ}` on `u = e^{i θ}`. -/
noncomputable def uZPow (u : ℂ) (n : ℤ) : ℂ :=
  if 0 ≤ n then u ^ n.natAbs else (starRingEnd ℂ u) ^ n.natAbs

private lemma continuous_uZPow (n : ℤ) : Continuous (fun u : ℂ ↦ uZPow u n) := by
  dsimp [uZPow]
  split <;> fun_prop

private lemma norm_uZPow_eq_one {u : ℂ} (hu : ‖u‖ = 1) (n : ℤ) : ‖uZPow u n‖ = 1 := by
  dsimp [uZPow]
  split
  · rw [norm_pow, hu, one_pow]
  · rw [norm_pow, RCLike.norm_conj, hu, one_pow]

private lemma uZPow_exp_I (θ : ℝ) (n : ℤ) :
    uZPow (Complex.exp (Complex.I * (θ : ℂ))) n =
      Complex.exp (Complex.I * (((n : ℝ) * θ : ℝ) : ℂ)) := by
  dsimp [uZPow]
  by_cases hn : 0 ≤ n
  · simp only [hn, ↓reduceIte]
    rw [← Complex.exp_nat_mul]
    congr 1
    have hnat_c : ((n.natAbs : ℕ) : ℂ) = (n : ℂ) := by
      simpa using congrArg (Int.cast : ℤ → ℂ) (Int.natAbs_of_nonneg hn)
    rw [hnat_c]; push_cast; ring
  · simp only [hn, ↓reduceIte]
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * (θ : ℂ))) =
        Complex.exp (-Complex.I * (θ : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp
    rw [hconj, ← Complex.exp_nat_mul]
    congr 1
    have hnat_c : ((n.natAbs : ℕ) : ℂ) = -(n : ℂ) := by
      simpa using congrArg (Int.cast : ℤ → ℂ) (Int.ofNat_natAbs_of_nonpos (by omega : n ≤ 0))
    rw [hnat_c]; push_cast; ring

noncomputable def evalTrig3TermC (t : Trig3Term) (u₁ u₂ u₃ : ℂ) : ℝ :=
  let (da, db, dc, ac, bs) := t
  ((((ac : ℂ) - Complex.I * (bs : ℂ)) *
    (uZPow u₁ da * uZPow u₂ db * uZPow u₃ dc))).re

noncomputable def evalTrig3StC (st : ℤ × List Trig3Term) (u₁ u₂ u₃ : ℂ) : ℝ :=
  (st.1 : ℝ) + (st.2.map (fun t ↦ evalTrig3TermC t u₁ u₂ u₃)).sum

noncomputable def evalFCertC (fc : FullCertData) (u₁ u₂ u₃ : ℂ) : ℝ :=
  evalTrig3StC (buildFExactS2 fc.ca0_m fc.cb0_m fc.cn_k) u₁ u₂ u₃ / (sosScaleS2 : ℝ)

private lemma evalTrig3TermC_exp_I (t : Trig3Term) (θ₁ θ₂ θ₃ : ℝ) :
    evalTrig3TermC t
        (Complex.exp (Complex.I * (θ₁ : ℂ)))
        (Complex.exp (Complex.I * (θ₂ : ℂ)))
        (Complex.exp (Complex.I * (θ₃ : ℂ))) =
      evalTrig3Term t θ₁ θ₂ θ₃ := by
  rcases t with ⟨da, db, dc, ac, bs⟩
  dsimp [evalTrig3TermC, evalTrig3Term]
  rw [uZPow_exp_I, uZPow_exp_I, uZPow_exp_I, ← Complex.exp_add, ← Complex.exp_add]
  set ω : ℝ := (da : ℝ) * θ₁ + (db : ℝ) * θ₂ + (dc : ℝ) * θ₃
  have hexp :
      Complex.I * (((da : ℝ) * θ₁ : ℝ) : ℂ) +
        Complex.I * (((db : ℝ) * θ₂ : ℝ) : ℂ) +
        Complex.I * (((dc : ℝ) * θ₃ : ℝ) : ℂ) =
      ((ω : ℝ) : ℂ) * Complex.I := by
    dsimp [ω]; push_cast; ring
  rw [hexp, Complex.exp_mul_I]
  have hcos : (Complex.cos (ω : ℂ)).re = Real.cos ω := by
    rw [← Complex.ofReal_cos]; rfl
  have hcos_im : (Complex.cos (ω : ℂ)).im = 0 := by
    rw [← Complex.ofReal_cos]; rfl
  have hsin : (Complex.sin (ω : ℂ)).re = Real.sin ω := by
    rw [← Complex.ofReal_sin]; rfl
  have hsin_im : (Complex.sin (ω : ℂ)).im = 0 := by
    rw [← Complex.ofReal_sin]; rfl
  simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    hcos, hcos_im, hsin, hsin_im]

private lemma evalTrig3StC_exp_I (st : ℤ × List Trig3Term) (θ₁ θ₂ θ₃ : ℝ) :
    evalTrig3StC st
        (Complex.exp (Complex.I * (θ₁ : ℂ)))
        (Complex.exp (Complex.I * (θ₂ : ℂ)))
        (Complex.exp (Complex.I * (θ₃ : ℂ))) =
      evalTrig3St st θ₁ θ₂ θ₃ := by
  dsimp [evalTrig3StC, evalTrig3St, evalTrig3]
  simp only [evalTrig3TermC_exp_I]

private lemma exp_I_arg_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.exp (Complex.I * (u.arg : ℂ)) = u := by
  have h := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul, mul_comm] at h
  exact h

private lemma evalTrig3StC_addTerm_of_unimod (st : ℤ × List Trig3Term)
    (da db dc ac bs : ℤ) {u₁ u₂ u₃ : ℂ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    evalTrig3StC (trig3AddTerm st da db dc ac bs) u₁ u₂ u₃ =
      evalTrig3StC st u₁ u₂ u₃ + evalTrig3TermC (da, db, dc, ac, bs) u₁ u₂ u₃ := by
  conv_lhs => rw [← exp_I_arg_of_norm_one hu₁, ← exp_I_arg_of_norm_one hu₂, ← exp_I_arg_of_norm_one hu₃]
  conv_rhs => rw [← exp_I_arg_of_norm_one hu₁, ← exp_I_arg_of_norm_one hu₂, ← exp_I_arg_of_norm_one hu₃]
  rw [evalTrig3StC_exp_I, evalTrig3StC_exp_I, evalTrig3TermC_exp_I, evalTrig3St_addTerm]
  dsimp [evalTrig3Term]

private lemma abs_evalTrig3TermC_le_of_unimod (t : Trig3Term) {u₁ u₂ u₃ : ℂ}
    (hu₁ : ‖u₁‖ = 1) (hu₂ : ‖u₂‖ = 1) (hu₃ : ‖u₃‖ = 1) :
    |evalTrig3TermC t u₁ u₂ u₃| ≤ |(t.2.2.2.1 : ℝ)| + |(t.2.2.2.2 : ℝ)| := by
  rcases t with ⟨da, db, dc, ac, bs⟩
  dsimp [evalTrig3TermC]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_mul, norm_mul,
    norm_uZPow_eq_one hu₁, norm_uZPow_eq_one hu₂, norm_uZPow_eq_one hu₃,
    mul_one, mul_one, mul_one]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, Complex.norm_intCast]

private lemma abs_evalFCertC_le_bound (fc : FullCertData) :
    ∃ M_F : ℝ, 0 ≤ M_F ∧
      ∀ {u₁ u₂ u₃ : ℂ}, ‖u₁‖ = 1 → ‖u₂‖ = 1 → ‖u₃‖ = 1 →
        |evalFCertC fc u₁ u₂ u₃| ≤ M_F := by
  set st := buildFExactS2 fc.ca0_m fc.cb0_m fc.cn_k
  set B : ℝ :=
    (|(st.1 : ℝ)| +
      (st.2.map (fun t ↦ |(t.2.2.2.1 : ℝ)| + |(t.2.2.2.2 : ℝ)|)).sum) / (sosScaleS2 : ℝ)
  have hS2 : (0 : ℝ) < (sosScaleS2 : ℝ) := by norm_num [sosScaleS2]
  have hB_nn : 0 ≤ B := by
    refine div_nonneg (add_nonneg (abs_nonneg _) (List.sum_nonneg ?_)) hS2.le
    intro x hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
    positivity
  refine ⟨B, hB_nn, fun {u₁ u₂ u₃} hu₁ hu₂ hu₃ ↦ ?_⟩
  dsimp [evalFCertC, evalTrig3StC, B]
  rw [abs_div, abs_of_pos hS2]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add_right ?_ _)) hS2.le
  induction st.2 with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (abs_add_le _ _).trans
        (add_le_add (abs_evalTrig3TermC_le_of_unimod hd hu₁ hu₂ hu₃) ih)

private lemma continuous_evalFCertC_comp {f₁ f₂ f₃ : ℝ → ℂ}
    (fc : FullCertData) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) :
    Continuous (fun t : ℝ ↦ evalFCertC fc (f₁ t) (f₂ t) (f₃ t)) := by
  dsimp [evalFCertC, evalTrig3StC]
  refine (continuous_const.add (continuous_list_sum_local _ _ ?_)).div_const _
  intro x _
  rcases x with ⟨da, db, dc, ac, bs⟩
  dsimp [evalTrig3TermC]
  exact Complex.continuous_re.comp
    (continuous_const.mul
      ((((continuous_uZPow da).comp hf₁).mul ((continuous_uZPow db).comp hf₂)).mul
        ((continuous_uZPow dc).comp hf₃)))

/-! #### Declarative 85-Element Basis Classifier & Exact `SubgoldenAnalyticSystem` Evaluation -/

noncomputable def evalSpecItemC (sp : ℤ × List (ℤ × ℤ × ℤ × ℤ)) (u₁ u₂ u₃ : ℂ) : ℝ :=
  let (np_, tlist) := sp
  (tlist.map (fun q ↦
    (((((q.1 : ℝ) + Complex.I * (q.2.1 : ℝ)) / 1000000) *
      (uZPow u₁ q.2.2.1 * uZPow u₂ q.2.2.2 * uZPow u₃ np_))).re)).sum

noncomputable def evalFSpecsListC :
    List ℤ → List (ℤ × List (ℤ × ℤ × ℤ × ℤ)) → ℂ → ℂ → ℂ → ℝ
  | ck :: crest, sp :: srest, u₁, u₂, u₃ =>
      ((ck : ℝ) / 10000) * evalSpecItemC sp u₁ u₂ u₃ + evalFSpecsListC crest srest u₁ u₂ u₃
  | _, _, _, _, _ => 0

private lemma buildFExactS2Aux_evalC :
    ∀ (cs : List ℤ) (sps : List (ℤ × List (ℤ × ℤ × ℤ × ℤ))) (st : ℤ × List Trig3Term)
      {u₁ u₂ u₃ : ℂ},
      ‖u₁‖ = 1 → ‖u₂‖ = 1 → ‖u₃‖ = 1 →
      evalTrig3StC (buildFExactS2Aux cs sps st) u₁ u₂ u₃ =
        evalTrig3StC st u₁ u₂ u₃ + (sosScaleS2 : ℝ) * evalFSpecsListC cs sps u₁ u₂ u₃
  | [], _, st, _, _, _, _, _, _ => by simp [buildFExactS2Aux, evalFSpecsListC]
  | _ :: _, [], st, _, _, _, _, _, _ => by simp [buildFExactS2Aux, evalFSpecsListC]
  | ck :: crest, (np_, tlist) :: srest, st, u₁, u₂, u₃, hu₁, hu₂, hu₃ => by
      dsimp only [buildFExactS2Aux, evalFSpecsListC]
      set st' :=
        if ck == 0 then st
        else
          tlist.foldl (fun acc (re6, im6, ma, ng) ↦
            trig3AddTerm acc ma ng np_ (ck * re6 * 576) (-ck * im6 * 576)) st
      rw [buildFExactS2Aux_evalC crest srest st' hu₁ hu₂ hu₃]
      suffices hst' :
          evalTrig3StC st' u₁ u₂ u₃ =
            evalTrig3StC st u₁ u₂ u₃ +
              (sosScaleS2 : ℝ) * (((ck : ℝ) / 10000) * evalSpecItemC (np_, tlist) u₁ u₂ u₃) by
        linarith only [hst']
      dsimp [st']
      cases hck0 : (ck == 0)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        dsimp [evalSpecItemC]
        clear crest srest hck0
        induction tlist generalizing st with
        | nil => simp
        | cons q qt ih =>
            rcases q with ⟨re6, im6, ma, ng⟩
            simp only [List.foldl_cons, List.map_cons, List.sum_cons]
            rw [ih, evalTrig3StC_addTerm_of_unimod _ _ _ _ _ _ hu₁ hu₂ hu₃]
            dsimp [evalTrig3TermC, sosScaleS2]
            set U : ℂ := uZPow u₁ ma * uZPow u₂ ng * uZPow u₃ np_
            have hre :
                ((((ck * re6 * 576 : ℤ) : ℂ) - Complex.I * ((-ck * im6 * 576 : ℤ) : ℂ)) * U).re =
                  (5760000000000 : ℝ) *
                    (((ck : ℝ) / 10000) *
                      ((((re6 : ℝ) + Complex.I * (im6 : ℝ)) / 1000000) * U).re) := by
              have hc :
                  (((ck * re6 * 576 : ℤ) : ℂ) - Complex.I * ((-ck * im6 * 576 : ℤ) : ℂ)) * U =
                    (((5760000000000 : ℝ) * ((ck : ℝ) / 10000) : ℝ) : ℂ) *
                      ((((re6 : ℝ) + Complex.I * (im6 : ℝ)) / 1000000) * U) := by
                push_cast; ring
              rw [hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              ring
            rw [hre]; push_cast; ring
      · have hcz : ck = 0 := beq_iff_eq.mp hck0
        simp [hcz]

private inductive FBasisTag where
  | constB1 (r n : Nat)
  | constB2 (r n : Nat)
  | posB1 (r n m : Nat)
  | posB2 (r n m : Nat)
  | kPhi
  | kB1
  | kB2
  | kB1Sq
  | kB2Sq
  | kDiff (r n : Nat)
  | schShift (m orient : Nat)
  | schCross (orient : Nat)
  deriving Inhabited

private def orientSpecRow (orient : Nat) (zs : List (ℤ × ℤ × ℤ)) :
    List (ℤ × ℤ × ℤ × ℤ) :=
  match orient with
  | 0 => zs.map (fun (c, ma, ng) ↦ (c, 0, ma, ng))
  | 1 => zs.map (fun (c, ma, ng) ↦ (-c, 0, ma, ng))
  | 2 => zs.map (fun (c, ma, ng) ↦ (0, -c, ma, ng))
  | _ => zs.map (fun (c, ma, ng) ↦ (0, c, ma, ng))

private def tagToSpec (ca0_m cb0_m : ℤ) : FBasisTag → ℤ × List (ℤ × ℤ × ℤ × ℤ)
  | .constB1 r n => ((n : ℤ), [(1000000, 0, 0, (r : ℤ))])
  | .constB2 r n => ((n : ℤ), [(1000000, 0, 0, -((r + n : Nat) : ℤ))])
  | .posB1 r n m => ((n : ℤ), [(1000000, 0, (m : ℤ), (r : ℤ))])
  | .posB2 r n m => ((n : ℤ), [(1000000, 0, -(m : ℤ), -((r + n : Nat) : ℤ))])
  | .kPhi => (0, [(1000000, 0, 1, -1)])
  | .kB1 => (1, [(1000000, 0, -1, 0)])
  | .kB2 => (1, [(1000000, 0, 1, -1)])
  | .kB1Sq => (2, [(1000000, 0, -1, 0)])
  | .kB2Sq => (2, [(1000000, 0, 1, -2)])
  | .kDiff r n => ((n : ℤ), [(1000000, 0, -1, (r : ℤ)), (-1000000, 0, 1, -((r + n : Nat) : ℤ))])
  | .schShift m o =>
      (1, orientSpecRow o [(1000000, -((m + 1 : Nat) : ℤ), 0), (ca0_m * 1000, -(m : ℤ), 0)])
  | .schCross o =>
      (2, orientSpecRow o [(1000000 + ca0_m * cb0_m, 0, -1), (ca0_m * 1000, 1, -1), (cb0_m * 1000, -1, -1)])

private def fBasisTags : List FBasisTag :=
  [.constB2 1 0, .kPhi, .posB2 1 0 1, .posB2 1 0 2, .posB2 1 0 3, .posB2 1 0 4,
   .constB2 2 0, .posB2 2 0 1, .posB2 2 0 2, .posB2 2 0 3, .posB2 2 0 4,
   .constB2 3 0, .posB2 3 0 1, .posB2 3 0 2, .posB2 3 0 3, .posB2 3 0 4,
   .constB1 0 1, .kB1, .posB1 0 1 1, .posB1 0 1 2, .posB1 0 1 3, .posB1 0 1 4,
   .constB2 0 1, .kB2, .posB2 0 1 1, .posB2 0 1 2, .posB2 0 1 3, .posB2 0 1 4,
   .constB1 1 1, .constB2 1 1, .kDiff 1 1,
   .posB1 1 1 1, .posB2 1 1 1, .posB1 1 1 2, .posB2 1 1 2, .posB1 1 1 3, .posB2 1 1 3,
   .schShift 1 0, .schShift 1 1, .schShift 1 2, .schShift 1 3,
   .schShift 2 0, .schShift 2 1, .schShift 2 2, .schShift 2 3,
   .schShift 3 0, .schShift 3 1, .schShift 3 2, .schShift 3 3,
   .constB1 0 2, .kB1Sq, .posB1 0 2 1, .posB1 0 2 2, .posB1 0 2 3, .posB1 0 2 4,
   .constB2 0 2, .kB2Sq, .posB2 0 2 1, .posB2 0 2 2, .posB2 0 2 3, .posB2 0 2 4,
   .constB1 1 2, .constB2 1 2, .kDiff 1 2,
   .posB1 1 2 1, .posB2 1 2 1, .posB1 1 2 2, .posB2 1 2 2, .posB1 1 2 3, .posB2 1 2 3,
   .schCross 0, .schCross 1, .schCross 2, .schCross 3,
   .constB1 0 3, .constB2 0 3, .kDiff 0 3,
   .posB1 0 3 1, .posB2 0 3 1, .posB1 0 3 2, .posB2 0 3 2,
   .posB1 0 3 3, .posB2 0 3 3, .posB1 0 3 4, .posB2 0 3 4]

private lemma fBasisTags_map_eq (ca0_m cb0_m : ℤ) :
    fBasisTags.map (tagToSpec ca0_m cb0_m) = fBasisSpecs ca0_m cb0_m := rfl


private noncomputable def tagLowerTerm
    (M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num : ℝ)
    (ck : ℤ) (tag : FBasisTag) : ℝ :=
  let c : ℝ := (ck : ℝ) / 10000
  let phik_num : ℝ := 2 * h_k' + a_r + b_r + σ'
  match tag with
  | .constB1 r n => c / M ^ (2 * r + n)
  | .constB2 r n => c / M ^ (2 * r + n)
  | .posB1 _ _ _ => 0
  | .posB2 _ _ _ => 0
  | .kPhi => c * (phik_num / M ^ 2)
  | .kB1 => c * ((h_k' + a_r) / M)
  | .kB2 => c * ((h_k' + b_r) / M)
  | .kB1Sq => c * ((phik_num + (a_r - b_r)) / M ^ 2)
  | .kB2Sq => c * ((phik_num - (a_r - b_r)) / M ^ 2)
  | .kDiff r n => c * (((n : ℝ) * (a_r - b_r)) / M ^ (2 * r + n))
  | .schShift _ _ => c * (-err_sh_num / M)
  | .schCross 0 => c * ((cen_num - err_cross_num) / M ^ 2)
  | .schCross 1 => c * ((-cen_num - err_cross_num) / M ^ 2)
  | .schCross _ => c * (-err_cross_num / M ^ 2)

private def tagNeedsNonneg : FBasisTag → Bool
  | .schShift _ _ => true
  | .schCross _ => true
  | _ => false

private def tagValidParams : FBasisTag → Bool
  | .posB1 _ _ m => decide (1 ≤ m)
  | .posB2 _ _ m => decide (1 ≤ m)
  | .kDiff _ n => decide (1 ≤ n)
  | .schShift m o => decide (1 ≤ m) && decide (o < 4)
  | .schCross o => decide (o < 4)
  | _ => true

private lemma fBasisTags_valid_all : fBasisTags.all tagValidParams = true := by decide

private lemma uZPow_zero (u : ℂ) : uZPow u 0 = 1 := rfl
private lemma uZPow_one (u : ℂ) : uZPow u 1 = u := by simp [uZPow]
private lemma uZPow_two (u : ℂ) : uZPow u 2 = u ^ 2 := by simp [uZPow]
private lemma uZPow_neg_one (u : ℂ) : uZPow u (-1) = starRingEnd ℂ u := by simp [uZPow]
private lemma uZPow_neg_two (u : ℂ) : uZPow u (-2) = (starRingEnd ℂ u) ^ 2 := by simp [uZPow]

private lemma uZPow_nat (u : ℂ) (m : Nat) : uZPow u (m : ℤ) = u ^ m := by
  simp [uZPow]

private lemma uZPow_neg_nat (u : ℂ) (m : Nat) :
    uZPow u (-(m : ℤ)) = (starRingEnd ℂ u) ^ m := by
  cases m with
  | zero => simp [uZPow]
  | succ m' =>
      dsimp [uZPow]
      have hneg : ¬ (0 : ℤ) ≤ -((m' : ℤ) + 1) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ (hneg h).elim)]
      have hna : (-((m' : ℤ) + 1)).natAbs = m' + 1 := by omega
      rw [hna]

private lemma uZPow_neg_succ_nat (u : ℂ) (m : Nat) :
    uZPow u (-((m : ℤ) + 1)) = (starRingEnd ℂ u) ^ (m + 1) := by
  have h : -((m : ℤ) + 1) = -(((m + 1 : Nat) : ℤ)) := by push_cast; ring
  rw [h, uZPow_neg_nat]

private lemma uZPow_neg_add_nat (u : ℂ) (r n : Nat) :
    uZPow u (-((r : ℤ) + (n : ℤ))) = (starRingEnd ℂ u) ^ (r + n) := by
  have h : -((r : ℤ) + (n : ℤ)) = -(((r + n : Nat) : ℤ)) := by push_cast; ring
  rw [h, uZPow_neg_nat]

private lemma conj_mul_self_of_norm_one {u : ℂ} (hu : ‖u‖ = 1) :
    starRingEnd ℂ u * u = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu, one_pow, Complex.ofReal_one]

private lemma conj_prod_pow_mul_pow {b₁ b₂ : ℂ} (hb₁ : ‖b₁‖ = 1) (r n : Nat) :
    (starRingEnd ℂ (b₁ * b₂)) ^ (r + n) * b₁ ^ n =
      starRingEnd ℂ ((b₁ * b₂) ^ r * b₂ ^ n) := by
  rw [pow_add, mul_assoc]
  have hcancel : (starRingEnd ℂ (b₁ * b₂)) ^ n * b₁ ^ n = (starRingEnd ℂ b₂) ^ n := by
    calc (starRingEnd ℂ (b₁ * b₂)) ^ n * b₁ ^ n
        = (starRingEnd ℂ b₂) ^ n * (starRingEnd ℂ b₁ * b₁) ^ n := by
            rw [map_mul, mul_pow, mul_pow]; ring
      _ = (starRingEnd ℂ b₂) ^ n := by
            rw [conj_mul_self_of_norm_one hb₁, one_pow, mul_one]
  rw [hcancel, ← map_pow, ← map_pow, ← map_mul]

private lemma circleAverage_re_of_cont {f : ℂ → ℂ}
    (hf : Continuous (fun t : ℝ ↦ f (circleMap 0 1 t))) :
    (2 * Real.pi)⁻¹ * (∫ t in (0 : ℝ)..(2 * Real.pi), (f (circleMap 0 1 t)).re) =
      (circleAverage f 0 1).re := by
  rw [Real.circleAverage_def]
  simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  congr 1
  change ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.reCLM (f (circleMap 0 1 t)) =
    Complex.reCLM (∫ θ in (0 : ℝ)..(2 * Real.pi), f (circleMap 0 1 θ))
  exact (Complex.reCLM.intervalIntegral_comp_comm
    (hf.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)))

private noncomputable def orientMult : Nat → ℂ
  | 0 => 1
  | 1 => -1
  | 2 => -Complex.I
  | _ => Complex.I

private lemma orientSpecRow_eval {o : Nat} (ho : o < 4)
    (zs : List (ℤ × ℤ × ℤ)) (np_ : ℤ) (u₁ u₂ u₃ : ℂ) :
    evalSpecItemC (np_, orientSpecRow o zs) u₁ u₂ u₃ =
      (orientMult o *
        ((zs.map (fun x ↦
          (((x.1 : ℝ) / 1000000 : ℝ) : ℂ) *
            (uZPow u₁ x.2.1 * uZPow u₂ x.2.2 * uZPow u₃ np_))).sum)).re := by
  interval_cases o <;>
  · simp only [evalSpecItemC, orientSpecRow, orientMult]
    induction zs with
    | nil => simp
    | cons hd tl ih =>
        rcases hd with ⟨c, ma, ng⟩
        simp only [List.map_cons, List.sum_cons, mul_add, Complex.add_re]
        rw [ih]
        congr 1
        apply congrArg Complex.re
        push_cast; ring

private lemma orientMult_re_ge_neg_norm {o : Nat} (ho : o < 4) (w : ℂ) :
    -‖w‖ ≤ (orientMult o * w).re := by
  have hnorm : ‖orientMult o‖ = 1 := by
    interval_cases o <;> simp [orientMult]
  have h1 : |(orientMult o * w).re| ≤ ‖orientMult o * w‖ := Complex.abs_re_le_norm _
  rw [norm_mul, hnorm, one_mul] at h1
  linarith [neg_le_of_abs_le h1]

private lemma orientMult_cross_re_ge {o : Nat} (ho : o < 4) (w : ℂ) (cen err : ℝ)
    (hbd : ‖w - (cen : ℂ)‖ ≤ err) :
    (if o = 0 then cen - err else if o = 1 then -cen - err else -err) ≤
      (orientMult o * w).re := by
  have h1 := orientMult_re_ge_neg_norm ho (w - (cen : ℂ))
  have h2 : -err ≤ -(‖w - (cen : ℂ)‖) := neg_le_neg hbd
  have h3 : -err ≤ (orientMult o * (w - (cen : ℂ))).re := h2.trans h1
  interval_cases o
  · simp only [↓reduceIte, orientMult, one_mul, Complex.sub_re, Complex.ofReal_re] at h3 ⊢
    linarith
  · simp only [Nat.one_ne_zero, ↓reduceIte, orientMult, neg_one_mul, Complex.neg_re,
      Complex.sub_re, Complex.ofReal_re] at h3 ⊢
    linarith
  · simp only [Nat.reduceEqDiff, ↓reduceIte, orientMult] at h3 ⊢
    have hre : (-Complex.I * (w - (cen : ℂ))).re = (-Complex.I * w).re := by
      simp [mul_sub]
    linarith
  · simp only [Nat.reduceEqDiff, ↓reduceIte, orientMult] at h3 ⊢
    have hre : (Complex.I * (w - (cen : ℂ))).re = (Complex.I * w).re := by
      simp [mul_sub]
    linarith

private lemma tag_avg_lower_bound
    {P₀ : ℤ[X]} {k a0 : Nat} {a_i b_i ca0_m cb0_m : ℤ} {τ_c τ_s : ℝ}
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (ha_norm : paritySgn (a0 : ℤ) * (P₀.coeff 0 * P₀.coeff k) = a_i)
    (hb_norm : paritySgn (a0 : ℤ) * (P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)) = b_i)
    (hτc : 0 < τ_c) (hτs : 0 < τ_s)
    (sys : SubgoldenAnalyticSystem P₀ k)
    {ck : ℤ} {tag : FBasisTag}
    (hvalid : tagValidParams tag = true)
    (hck_nn : tagNeedsNonneg tag = true → 0 ≤ ck) :
    let ε : ℝ := ((paritySgn (a0 : ℤ) : ℤ) : ℝ)
    let M : ℝ := (P₀.map (Int.castRingHom ℂ)).mahlerMeasure
    let a_r : ℝ := (a_i : ℝ)
    let b_r : ℝ := (b_i : ℝ)
    let h_k' : ℝ := ε * sys.h k
    let σ' : ℝ := ε * sys.σ
    let ca0 : ℝ := (ca0_m : ℝ) / 1000
    let cb0 : ℝ := (cb0_m : ℝ) / 1000
    let d1_sq : ℝ := (1 + ca0 ^ 2) * M ^ 2 - 1 - sys.H_low - (h_k' + a_r + ca0) ^ 2
    let d2_sq : ℝ := (1 + cb0 ^ 2) * M ^ 2 - 1 - sys.H_low - (h_k' + b_r + cb0) ^ 2
    let cen_num : ℝ := 1 + sys.H_low + (h_k' + a_r + ca0) * (h_k' + b_r + cb0)
    let err_cross_num : ℝ := (τ_c * d1_sq + d2_sq / τ_c) / 2
    let err_sh_num : ℝ := (τ_s * d1_sq + 1 / τ_s) / 2
    tagLowerTerm M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num ck tag ≤
      ((ck : ℝ) / 10000) *
        ((2 * Real.pi)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            evalSpecItemC (tagToSpec ca0_m cb0_m tag)
              ((ε : ℂ) * (circleMap 0 1 t) ^ k)
              (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
              (sys.B₁ (circleMap 0 1 t))) := by
  intro ε M a_r b_r h_k' σ' ca0 cb0 d1_sq d2_sq cen_num err_cross_num err_sh_num
  have hM_pos : 0 < M := zero_lt_one.trans hM1
  have hε_sq : ε ^ 2 = 1 := paritySgn_sq (a0 : ℤ)
  have hε_c_conj : starRingEnd ℂ (ε : ℂ) = (ε : ℂ) := Complex.conj_ofReal ε
  set a_raw : ℝ := ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)
  set b_raw : ℝ := ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)
  have ha_r_eq : a_r = ε * a_raw := by
    have h : (a_i : ℝ) = ((paritySgn (a0 : ℤ) * (P₀.coeff 0 * P₀.coeff k) : ℤ) : ℝ) := by
      exact_mod_cast ha_norm.symm
    dsimp [a_r, ε, a_raw]; push_cast at h ⊢; exact h
  have hb_r_eq : b_r = ε * b_raw := by
    have h : (b_i : ℝ) =
        ((paritySgn (a0 : ℤ) * (P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)) : ℤ) : ℝ) := by
      exact_mod_cast hb_norm.symm
    dsimp [b_r, ε, b_raw]; push_cast at h ⊢; exact h
  have hphik_eq : (2 * h_k' + a_r + b_r + σ') / M ^ 2 = ε * sys.Φ_k := by
    have hdef := sys.hΦ_k_def
    change M ^ 2 * sys.Φ_k = 2 * sys.h k + a_raw + b_raw + sys.σ at hdef
    have hnum : 2 * h_k' + a_r + b_r + σ' = ε * (M ^ 2 * sys.Φ_k) := by
      rw [hdef, ha_r_eq, hb_r_eq]; dsimp [h_k', σ']; ring
    rw [hnum]; field_simp [hM_pos.ne']
  have hB₁_cm : Continuous (fun t : ℝ ↦ sys.B₁ (circleMap 0 1 t)) :=
    sys.hB₁_cont.comp_continuous (continuous_circleMap 0 1)
      (fun t ↦ by simp [Metric.mem_closedBall, dist_zero_right])
  have hB₂_cm : Continuous (fun t : ℝ ↦ sys.B₂ (circleMap 0 1 t)) :=
    sys.hB₂_cont.comp_continuous (continuous_circleMap 0 1)
      (fun t ↦ by simp [Metric.mem_closedBall, dist_zero_right])
  have hcm : Continuous (circleMap (0 : ℂ) 1) := continuous_circleMap 0 1
  have hunimod₁ : ∀ t : ℝ, ‖sys.B₁ (circleMap 0 1 t)‖ = 1 :=
    fun t ↦ sys.hB₁_unimod _ (by simp)
  have hd1_id :
      (1 + (ε * ca0) ^ 2) * M ^ 2 - 1 - sys.H_low - (sys.h k + a_raw + ε * ca0) ^ 2 = d1_sq := by
    have hsq1 : (ε * ca0) ^ 2 = ca0 ^ 2 := by
      calc (ε * ca0) ^ 2 = ε ^ 2 * ca0 ^ 2 := by ring
        _ = ca0 ^ 2 := by rw [hε_sq, one_mul]
    have hlin1 : ε * (sys.h k + a_raw + ε * ca0) = h_k' + a_r + ca0 := by
      calc ε * (sys.h k + a_raw + ε * ca0)
          = ε * sys.h k + ε * a_raw + ε ^ 2 * ca0 := by ring
        _ = h_k' + a_r + ca0 := by rw [hε_sq, one_mul, ← ha_r_eq]
    have hsq2 : (h_k' + a_r + ca0) ^ 2 = (sys.h k + a_raw + ε * ca0) ^ 2 := by
      rw [← hlin1]; calc (ε * (sys.h k + a_raw + ε * ca0)) ^ 2
          = ε ^ 2 * (sys.h k + a_raw + ε * ca0) ^ 2 := by ring
        _ = (sys.h k + a_raw + ε * ca0) ^ 2 := by rw [hε_sq, one_mul]
    dsimp [d1_sq]; rw [hsq1, hsq2]
  have hd2_id :
      (1 + (ε * cb0) ^ 2) * M ^ 2 - 1 - sys.H_low - (sys.h k + b_raw + ε * cb0) ^ 2 = d2_sq := by
    have hsq1 : (ε * cb0) ^ 2 = cb0 ^ 2 := by
      calc (ε * cb0) ^ 2 = ε ^ 2 * cb0 ^ 2 := by ring
        _ = cb0 ^ 2 := by rw [hε_sq, one_mul]
    have hlin2 : ε * (sys.h k + b_raw + ε * cb0) = h_k' + b_r + cb0 := by
      calc ε * (sys.h k + b_raw + ε * cb0)
          = ε * sys.h k + ε * b_raw + ε ^ 2 * cb0 := by ring
        _ = h_k' + b_r + cb0 := by rw [hε_sq, one_mul, ← hb_r_eq]
    have hsq2 : (h_k' + b_r + cb0) ^ 2 = (sys.h k + b_raw + ε * cb0) ^ 2 := by
      rw [← hlin2]; calc (ε * (sys.h k + b_raw + ε * cb0)) ^ 2
          = ε ^ 2 * (sys.h k + b_raw + ε * cb0) ^ 2 := by ring
        _ = (sys.h k + b_raw + ε * cb0) ^ 2 := by rw [hε_sq, one_mul]
    dsimp [d2_sq]; rw [hsq1, hsq2]
  cases tag with
  | constB1 r n =>
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m (.constB1 r n))
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) =
          (M ^ (2 * r + n))⁻¹ by
        rw [havg]; dsimp [tagLowerTerm]; exact le_of_eq (by ring)
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m (.constB1 r n))
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
            (sys.B₁ (circleMap 0 1 t)) ^ n).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_zero, uZPow_nat _ r, uZPow_nat _ n]
        norm_num
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (sys.B₁ z * sys.B₂ z) ^ r * (sys.B₁ z) ^ n)
        (((hB₁_cm.mul hB₂_cm).pow r).mul (hB₁_cm.pow n))]
      rw [sys.havg_B₁ r n, Complex.ofReal_re]
  | constB2 r n =>
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m (.constB2 r n))
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) =
          (M ^ (2 * r + n))⁻¹ by
        rw [havg]; dsimp [tagLowerTerm]; exact le_of_eq (by ring)
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m (.constB2 r n))
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
            (sys.B₂ (circleMap 0 1 t)) ^ n).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_zero, uZPow_neg_add_nat _ r n, uZPow_nat _ n, one_mul,
          conj_prod_pow_mul_pow (hunimod₁ t) r n]
        simp only [Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero]
        have h1c : (1000000 : ℂ) / 1000000 = 1 := by norm_num
        rw [h1c, one_mul, Complex.conj_re]
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (sys.B₁ z * sys.B₂ z) ^ r * (sys.B₂ z) ^ n)
        (((hB₁_cm.mul hB₂_cm).pow r).mul (hB₂_cm.pow n))]
      rw [sys.havg_B₂ r n, Complex.ofReal_re]
  | posB1 r n m =>
      have hm1 : 1 ≤ m := of_decide_eq_true hvalid
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m (.posB1 r n m))
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) = 0 by
        rw [havg, mul_zero]; dsimp [tagLowerTerm]; exact le_rfl
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m (.posB1 r n m))
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((ε : ℂ) ^ m *
            ((circleMap 0 1 t) ^ (m * k) *
              ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
                (sys.B₁ (circleMap 0 1 t)) ^ n))).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_nat _ m, uZPow_nat _ r, uZPow_nat _ n, mul_pow, ← pow_mul, Nat.mul_comm k m]
        simp only [Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero]
        have h1c : (1000000 : ℂ) / 1000000 = 1 := by norm_num
        rw [h1c, one_mul]; congr 1; ring
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (ε : ℂ) ^ m * (z ^ (m * k) * ((sys.B₁ z * sys.B₂ z) ^ r * (sys.B₁ z) ^ n)))
        (continuous_const.mul ((hcm.pow _).mul (((hB₁_cm.mul hB₂_cm).pow r).mul (hB₁_cm.pow n))))]
      have hpull :
          circleAverage (fun z ↦ (ε : ℂ) ^ m * (z ^ (m * k) * ((sys.B₁ z * sys.B₂ z) ^ r * (sys.B₁ z) ^ n))) 0 1 =
          (ε : ℂ) ^ m * circleAverage (fun z ↦ z ^ (m * k) * ((sys.B₁ z * sys.B₂ z) ^ r * (sys.B₁ z) ^ n)) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull, sys.havg_pos_B₁ r n m hm1, mul_zero, Complex.zero_re]
  | posB2 r n m =>
      have hm1 : 1 ≤ m := of_decide_eq_true hvalid
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m (.posB2 r n m))
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) = 0 by
        rw [havg, mul_zero]; dsimp [tagLowerTerm]; exact le_rfl
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m (.posB2 r n m))
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((ε : ℂ) ^ m *
            ((circleMap 0 1 t) ^ (m * k) *
              ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
                (sys.B₂ (circleMap 0 1 t)) ^ n))).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_neg_nat _ m, uZPow_neg_add_nat _ r n, uZPow_nat _ n,
          mul_assoc, conj_prod_pow_mul_pow (hunimod₁ t) r n]
        simp only [Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero]
        have h1c : (1000000 : ℂ) / 1000000 = 1 := by norm_num
        rw [h1c, one_mul]
        have hconj_eq :
            (starRingEnd ℂ ((ε : ℂ) * (circleMap 0 1 t) ^ k)) ^ m *
              starRingEnd ℂ ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
                (sys.B₂ (circleMap 0 1 t)) ^ n) =
            starRingEnd ℂ ((ε : ℂ) ^ m *
              ((circleMap 0 1 t) ^ (m * k) *
                ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
                  (sys.B₂ (circleMap 0 1 t)) ^ n))) := by
          simp only [map_mul, map_pow, hε_c_conj, mul_pow]; rw [← pow_mul, Nat.mul_comm k m]; ring
        rw [hconj_eq, Complex.conj_re]
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (ε : ℂ) ^ m * (z ^ (m * k) * ((sys.B₁ z * sys.B₂ z) ^ r * (sys.B₂ z) ^ n)))
        (continuous_const.mul ((hcm.pow _).mul (((hB₁_cm.mul hB₂_cm).pow r).mul (hB₂_cm.pow n))))]
      have hpull :
          circleAverage (fun z ↦ (ε : ℂ) ^ m * (z ^ (m * k) * ((sys.B₁ z * sys.B₂ z) ^ r * (sys.B₂ z) ^ n))) 0 1 =
          (ε : ℂ) ^ m * circleAverage (fun z ↦ z ^ (m * k) * ((sys.B₁ z * sys.B₂ z) ^ r * (sys.B₂ z) ^ n)) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull, sys.havg_pos_B₂ r n m hm1, mul_zero, Complex.zero_re]
  | kPhi =>
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m .kPhi)
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) =
          (2 * h_k' + a_r + b_r + σ') / M ^ 2 by
        rw [havg]; dsimp [tagLowerTerm]; exact le_rfl
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m .kPhi)
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k *
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)))).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_one, uZPow_neg_one, uZPow_zero, mul_one]
        simp only [Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero]
        have h1c : (1000000 : ℂ) / 1000000 = 1 := by norm_num
        rw [h1c, one_mul]
        have hc : (ε : ℂ) * (circleMap 0 1 t) ^ k *
            starRingEnd ℂ (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) =
            starRingEnd ℂ ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k *
              (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)))) := by
          simp only [map_mul, map_pow, hε_c_conj, starRingEnd_self_apply]; ring
        rw [hc, Complex.conj_re]
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * (sys.B₁ z * sys.B₂ z)))
        (continuous_const.mul (((Complex.continuous_conj.comp hcm).pow k).mul (hB₁_cm.mul hB₂_cm)))]
      have hpull :
          circleAverage (fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * (sys.B₁ z * sys.B₂ z))) 0 1 =
          (ε : ℂ) * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (sys.B₁ z * sys.B₂ z)) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull, sys.havg_k_Φ, ← Complex.ofReal_mul, Complex.ofReal_re, hphik_eq]
  | kB1 =>
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m .kB1)
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) =
          (h_k' + a_r) / M by
        rw [havg]; dsimp [tagLowerTerm]; exact le_rfl
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m .kB1)
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k * sys.B₁ (circleMap 0 1 t))).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_neg_one, uZPow_zero, uZPow_one, map_mul, hε_c_conj, map_pow]
        simp only [Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero]
        have h1c : (1000000 : ℂ) / 1000000 = 1 := by norm_num
        rw [h1c, one_mul]; congr 1; ring
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * sys.B₁ z))
        (continuous_const.mul (((Complex.continuous_conj.comp hcm).pow k).mul hB₁_cm))]
      have hpull :
          circleAverage (fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * sys.B₁ z)) 0 1 =
          (ε : ℂ) * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * sys.B₁ z) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull, sys.havg_k_B₁, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp [h_k', M]; rw [ha_r_eq]; ring
  | kB2 =>
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m .kB2)
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) =
          (h_k' + b_r) / M by
        rw [havg]; dsimp [tagLowerTerm]; exact le_rfl
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m .kB2)
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k * sys.B₂ (circleMap 0 1 t))).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_one, uZPow_neg_one, uZPow_one, mul_assoc]
        have h11 : starRingEnd ℂ (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) *
            sys.B₁ (circleMap 0 1 t) = starRingEnd ℂ (sys.B₂ (circleMap 0 1 t)) := by
          simpa using conj_prod_pow_mul_pow (hunimod₁ t) 0 1
        rw [h11]
        simp only [Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero]
        have h1c : (1000000 : ℂ) / 1000000 = 1 := by norm_num
        rw [h1c, one_mul]
        have hc : (ε : ℂ) * (circleMap 0 1 t) ^ k * starRingEnd ℂ (sys.B₂ (circleMap 0 1 t)) =
            starRingEnd ℂ ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k * sys.B₂ (circleMap 0 1 t))) := by
          simp only [map_mul, map_pow, hε_c_conj, starRingEnd_self_apply]; ring
        rw [hc, Complex.conj_re]
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * sys.B₂ z))
        (continuous_const.mul (((Complex.continuous_conj.comp hcm).pow k).mul hB₂_cm))]
      have hpull :
          circleAverage (fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * sys.B₂ z)) 0 1 =
          (ε : ℂ) * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * sys.B₂ z) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull, sys.havg_k_B₂, ← Complex.ofReal_mul, Complex.ofReal_re]
      dsimp [h_k', M]; rw [hb_r_eq]; ring
  | kB1Sq =>
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m .kB1Sq)
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) =
          ((2 * h_k' + a_r + b_r + σ') + (a_r - b_r)) / M ^ 2 by
        rw [havg]; dsimp [tagLowerTerm]; exact le_rfl
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m .kB1Sq)
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k * (sys.B₁ (circleMap 0 1 t)) ^ 2)).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_neg_one, uZPow_zero, uZPow_two, map_mul, hε_c_conj, map_pow]
        simp only [Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero]
        have h1c : (1000000 : ℂ) / 1000000 = 1 := by norm_num
        rw [h1c, one_mul]; congr 1; ring
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * (sys.B₁ z) ^ 2))
        (continuous_const.mul (((Complex.continuous_conj.comp hcm).pow k).mul (hB₁_cm.pow 2)))]
      have hpull :
          circleAverage (fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * (sys.B₁ z) ^ 2)) 0 1 =
          (ε : ℂ) * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (sys.B₁ z) ^ 2) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull, sys.havg_k_B₁_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      change ε * (sys.Φ_k + (a_raw - b_raw) / M ^ 2) = _
      have hsplit : ((2 * h_k' + a_r + b_r + σ') + (a_r - b_r)) / M ^ 2 =
          (2 * h_k' + a_r + b_r + σ') / M ^ 2 + (a_r - b_r) / M ^ 2 := by ring
      rw [hsplit, hphik_eq, ha_r_eq, hb_r_eq]; ring
  | kB2Sq =>
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m .kB2Sq)
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) =
          ((2 * h_k' + a_r + b_r + σ') - (a_r - b_r)) / M ^ 2 by
        rw [havg]; dsimp [tagLowerTerm]; exact le_rfl
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m .kB2Sq)
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k * (sys.B₂ (circleMap 0 1 t)) ^ 2)).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_one, uZPow_neg_two, uZPow_two, mul_assoc]
        have h22 : (starRingEnd ℂ (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))) ^ 2 *
            (sys.B₁ (circleMap 0 1 t)) ^ 2 = starRingEnd ℂ ((sys.B₂ (circleMap 0 1 t)) ^ 2) := by
          simpa using conj_prod_pow_mul_pow (hunimod₁ t) 0 2
        rw [h22]
        simp only [Int.cast_ofNat, Int.cast_zero, mul_zero, add_zero]
        have h1c : (1000000 : ℂ) / 1000000 = 1 := by norm_num
        rw [h1c, one_mul]
        have hc : (ε : ℂ) * (circleMap 0 1 t) ^ k * starRingEnd ℂ ((sys.B₂ (circleMap 0 1 t)) ^ 2) =
            starRingEnd ℂ ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k * (sys.B₂ (circleMap 0 1 t)) ^ 2)) := by
          simp only [map_mul, map_pow, hε_c_conj, starRingEnd_self_apply]; ring
        rw [hc, Complex.conj_re]
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * (sys.B₂ z) ^ 2))
        (continuous_const.mul (((Complex.continuous_conj.comp hcm).pow k).mul (hB₂_cm.pow 2)))]
      have hpull :
          circleAverage (fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * (sys.B₂ z) ^ 2)) 0 1 =
          (ε : ℂ) * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * (sys.B₂ z) ^ 2) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull, sys.havg_k_B₂_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      change ε * (sys.Φ_k - (a_raw - b_raw) / M ^ 2) = _
      have hsplit : ((2 * h_k' + a_r + b_r + σ') - (a_r - b_r)) / M ^ 2 =
          (2 * h_k' + a_r + b_r + σ') / M ^ 2 - (a_r - b_r) / M ^ 2 := by ring
      rw [hsplit, hphik_eq, ha_r_eq, hb_r_eq]; ring
  | kDiff r n =>
      have hn1 : 1 ≤ n := of_decide_eq_true hvalid
      suffices havg :
          (2 * Real.pi)⁻¹ *
            (∫ t in (0 : ℝ)..(2 * Real.pi),
              evalSpecItemC (tagToSpec ca0_m cb0_m (.kDiff r n))
                ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                (sys.B₁ (circleMap 0 1 t))) =
          ((n : ℝ) * (a_r - b_r)) / M ^ (2 * r + n) by
        rw [havg]; dsimp [tagLowerTerm]; exact le_rfl
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m (.kDiff r n))
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ ((ε : ℂ) *
            ((starRingEnd ℂ (circleMap 0 1 t)) ^ k *
              ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
                ((sys.B₁ (circleMap 0 1 t)) ^ n - (sys.B₂ (circleMap 0 1 t)) ^ n)))).re := by
        ext t; dsimp [tagToSpec, evalSpecItemC]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_neg_one, uZPow_nat _ r, uZPow_nat _ n,
          uZPow_one, uZPow_neg_add_nat _ r n,
          mul_assoc ((ε : ℂ) * (circleMap 0 1 t) ^ k),
          conj_prod_pow_mul_pow (hunimod₁ t) r n]
        simp only [Int.cast_ofNat, Int.cast_zero, Int.cast_neg, mul_zero, add_zero]
        have h1c : (1000000 : ℂ) / 1000000 = 1 := by norm_num
        have hm1c : (-1000000 : ℂ) / 1000000 = -1 := by norm_num
        rw [h1c, hm1c, one_mul, neg_one_mul, Complex.neg_re, map_mul, hε_c_conj, map_pow]
        have hc2 :
            ((ε : ℂ) * (circleMap 0 1 t) ^ k *
              starRingEnd ℂ ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
                (sys.B₂ (circleMap 0 1 t)) ^ n)).re =
            ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k *
              ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
                (sys.B₂ (circleMap 0 1 t)) ^ n))).re := by
          have hconj :
              (ε : ℂ) * (circleMap 0 1 t) ^ k *
                starRingEnd ℂ ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
                  (sys.B₂ (circleMap 0 1 t)) ^ n) =
              starRingEnd ℂ ((ε : ℂ) * ((starRingEnd ℂ (circleMap 0 1 t)) ^ k *
                ((sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)) ^ r *
                  (sys.B₂ (circleMap 0 1 t)) ^ n))) := by
            simp only [map_mul, map_pow, hε_c_conj, starRingEnd_self_apply]; ring
          rw [hconj, Complex.conj_re]
        rw [hc2, ← Complex.neg_re, ← Complex.add_re]
        congr 1; ring
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * ((sys.B₁ z * sys.B₂ z) ^ r * ((sys.B₁ z) ^ n - (sys.B₂ z) ^ n))))
        (continuous_const.mul (((Complex.continuous_conj.comp hcm).pow k).mul
          (((hB₁_cm.mul hB₂_cm).pow r).mul ((hB₁_cm.pow n).sub (hB₂_cm.pow n)))))]
      have hpull :
          circleAverage (fun z ↦ (ε : ℂ) * ((starRingEnd ℂ z) ^ k * ((sys.B₁ z * sys.B₂ z) ^ r * ((sys.B₁ z) ^ n - (sys.B₂ z) ^ n)))) 0 1 =
          (ε : ℂ) * circleAverage (fun z ↦ (starRingEnd ℂ z) ^ k * ((sys.B₁ z * sys.B₂ z) ^ r * ((sys.B₁ z) ^ n - (sys.B₂ z) ^ n))) 0 1 := by
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull, sys.havg_diff r n hn1, ← Complex.ofReal_mul, Complex.ofReal_re]
      change ε * (((n : ℝ) * (a_raw - b_raw)) / M ^ (2 * r + n)) = _
      rw [ha_r_eq, hb_r_eq]; ring
  | schShift m o =>
      dsimp [tagValidParams] at hvalid
      obtain ⟨hm1_b, ho4_b⟩ := Bool.and_eq_true_iff.mp hvalid
      have hm1 : 1 ≤ m := of_decide_eq_true hm1_b
      have ho4 : o < 4 := of_decide_eq_true ho4_b
      have hck0 : (0 : ℝ) ≤ (ck : ℝ) / 10000 :=
        div_nonneg (by exact_mod_cast hck_nn rfl) (by norm_num)
      suffices havg :
          -err_sh_num / M ≤
            (2 * Real.pi)⁻¹ *
              (∫ t in (0 : ℝ)..(2 * Real.pi),
                evalSpecItemC (tagToSpec ca0_m cb0_m (.schShift m o))
                  ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                  (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                  (sys.B₁ (circleMap 0 1 t))) by
        dsimp [tagLowerTerm]; exact mul_le_mul_of_nonneg_left havg hck0
      have hε2_c : (ε : ℂ) * (ε : ℂ) = 1 := by
        have hε2_r : ε * ε = 1 := by linear_combination hε_sq
        rw [← Complex.ofReal_mul]; exact_mod_cast hε2_r
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m (.schShift m o))
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ (orientMult o * ((ε : ℂ) ^ (m + 1) *
            (((starRingEnd ℂ (circleMap 0 1 t)) ^ ((m + 1) * k) +
              (((ε * ca0 : ℝ) : ℂ)) * (starRingEnd ℂ (circleMap 0 1 t)) ^ (m * k)) *
              sys.B₁ (circleMap 0 1 t)))).re := by
        ext t; dsimp [tagToSpec]
        rw [orientSpecRow_eval ho4]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        rw [uZPow_neg_succ_nat _ m, uZPow_neg_nat _ m, uZPow_zero, uZPow_one]
        simp only [mul_one, map_mul, hε_c_conj, map_pow, mul_pow, ← pow_mul,
          Nat.mul_comm k (m + 1), Nat.mul_comm k m]
        congr 2
        dsimp [ca0]; push_cast
        rw [pow_succ (ε : ℂ) m]
        calc ((1000000 : ℂ) / 1000000) *
                ((ε : ℂ) ^ m * (ε : ℂ) * (starRingEnd ℂ (circleMap 0 1 t)) ^ ((m + 1) * k) *
                  sys.B₁ (circleMap 0 1 t)) +
              (((ca0_m : ℂ) * 1000 / 1000000)) *
                ((ε : ℂ) ^ m * (starRingEnd ℂ (circleMap 0 1 t)) ^ (m * k) *
                  sys.B₁ (circleMap 0 1 t))
            = (ε : ℂ) ^ m * (ε : ℂ) *
                ((starRingEnd ℂ (circleMap 0 1 t)) ^ ((m + 1) * k) * sys.B₁ (circleMap 0 1 t)) +
              ((ε : ℂ) ^ m * ((ε : ℂ) * (ε : ℂ))) * (((ca0_m : ℂ) / 1000) *
                ((starRingEnd ℂ (circleMap 0 1 t)) ^ (m * k) * sys.B₁ (circleMap 0 1 t))) := by
                  rw [hε2_c]; norm_num; ring
          _ = ((ε : ℂ) ^ m * (ε : ℂ)) *
                (((starRingEnd ℂ (circleMap 0 1 t)) ^ ((m + 1) * k) +
                  (ε : ℂ) * ((ca0_m : ℂ) / 1000) * (starRingEnd ℂ (circleMap 0 1 t)) ^ (m * k)) *
                  sys.B₁ (circleMap 0 1 t)) := by ring
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ orientMult o * ((ε : ℂ) ^ (m + 1) *
          (((starRingEnd ℂ z) ^ ((m + 1) * k) + (((ε * ca0 : ℝ) : ℂ)) * (starRingEnd ℂ z) ^ (m * k)) * sys.B₁ z)))
        (continuous_const.mul (continuous_const.mul
          ((((Complex.continuous_conj.comp hcm).pow _).add
            (continuous_const.mul ((Complex.continuous_conj.comp hcm).pow _))).mul hB₁_cm)))]
      set I_sh := circleAverage
        (fun z ↦ ((starRingEnd ℂ z) ^ ((m + 1) * k) + (((ε * ca0 : ℝ) : ℂ)) * (starRingEnd ℂ z) ^ (m * k)) * sys.B₁ z) 0 1
      have hpull :
          circleAverage (fun z ↦ orientMult o * ((ε : ℂ) ^ (m + 1) *
            (((starRingEnd ℂ z) ^ ((m + 1) * k) + (((ε * ca0 : ℝ) : ℂ)) * (starRingEnd ℂ z) ^ (m * k)) * sys.B₁ z))) 0 1 =
          orientMult o * ((ε : ℂ) ^ (m + 1) * I_sh) := by
        dsimp [I_sh]
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull]
      have hge := orientMult_re_ge_neg_norm ho4 ((ε : ℂ) ^ (m + 1) * I_sh)
      have hε_norm : ‖(ε : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact paritySgn_abs (a0 : ℤ)
      rw [norm_mul, norm_pow, hε_norm, one_pow, one_mul] at hge
      have hsch := sys.hschur_shift_B₁ m hm1 (ε * ca0) τ_s hτs
      dsimp only at hsch
      change 2 * ‖(M : ℂ) * I_sh‖ ≤
        τ_s * ((1 + (ε * ca0) ^ 2) * M ^ 2 - 1 - sys.H_low - (sys.h k + a_raw + ε * ca0) ^ 2) + 1 / τ_s at hsch
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos, hd1_id] at hsch
      have hI_le : ‖I_sh‖ ≤ err_sh_num / M := by
        rw [le_div_iff₀ hM_pos]; dsimp [err_sh_num]; linarith only [hsch]
      rw [neg_div]; linarith only [hge, hI_le]
  | schCross o =>
      dsimp [tagValidParams] at hvalid
      have ho4 : o < 4 := of_decide_eq_true hvalid
      have hck0 : (0 : ℝ) ≤ (ck : ℝ) / 10000 :=
        div_nonneg (by exact_mod_cast hck_nn rfl) (by norm_num)
      have hfn :
          (fun t : ℝ ↦ evalSpecItemC (tagToSpec ca0_m cb0_m (.schCross o))
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
            (sys.B₁ (circleMap 0 1 t))) =
          fun t : ℝ ↦ (orientMult o *
            ((((1 + (ε * ca0) * (ε * cb0) : ℝ) : ℂ) +
              (((ε * ca0 : ℝ) : ℂ)) * (circleMap 0 1 t) ^ k +
              (((ε * cb0 : ℝ) : ℂ)) * (starRingEnd ℂ (circleMap 0 1 t)) ^ k) *
              sys.B₁ (circleMap 0 1 t) * starRingEnd ℂ (sys.B₂ (circleMap 0 1 t)))).re := by
        ext t; dsimp [tagToSpec]
        rw [orientSpecRow_eval ho4]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
          uZPow_zero, uZPow_one, uZPow_neg_one, uZPow_two,
          one_mul, map_mul, hε_c_conj, map_pow]
        have hunim_cancel :
            (starRingEnd ℂ (sys.B₁ (circleMap 0 1 t)) * starRingEnd ℂ (sys.B₂ (circleMap 0 1 t))) *
              (sys.B₁ (circleMap 0 1 t)) ^ 2 =
            sys.B₁ (circleMap 0 1 t) * starRingEnd ℂ (sys.B₂ (circleMap 0 1 t)) := by
          calc (starRingEnd ℂ (sys.B₁ (circleMap 0 1 t)) * starRingEnd ℂ (sys.B₂ (circleMap 0 1 t))) *
                (sys.B₁ (circleMap 0 1 t)) ^ 2
              = (starRingEnd ℂ (sys.B₁ (circleMap 0 1 t)) * sys.B₁ (circleMap 0 1 t)) *
                  (sys.B₁ (circleMap 0 1 t) * starRingEnd ℂ (sys.B₂ (circleMap 0 1 t))) := by ring
            _ = sys.B₁ (circleMap 0 1 t) * starRingEnd ℂ (sys.B₂ (circleMap 0 1 t)) := by
                rw [conj_mul_self_of_norm_one (hunimod₁ t), one_mul]
        congr 2
        have hε2_c : (ε : ℂ) * (ε : ℂ) = 1 := by
          have hε2_r : ε * ε = 1 := by linear_combination hε_sq
          rw [← Complex.ofReal_mul]; exact_mod_cast hε2_r
        dsimp [ca0, cb0]; push_cast
        simp only [mul_assoc, hunim_cancel]
        have hprod_ε : (ε : ℂ) * (((ca0_m : ℂ) / 1000) * ((ε : ℂ) * ((cb0_m : ℂ) / 1000))) =
            ((ca0_m : ℂ) * (cb0_m : ℂ)) / 1000000 := by
          calc (ε : ℂ) * (((ca0_m : ℂ) / 1000) * ((ε : ℂ) * ((cb0_m : ℂ) / 1000)))
              = ((ε : ℂ) * (ε : ℂ)) * (((ca0_m : ℂ) * (cb0_m : ℂ)) / 1000000) := by ring
            _ = ((ca0_m : ℂ) * (cb0_m : ℂ)) / 1000000 := by rw [hε2_c, one_mul]
        rw [hprod_ε]; ring
      rw [hfn, circleAverage_re_of_cont
        (f := fun z ↦ orientMult o *
          ((((1 + (ε * ca0) * (ε * cb0) : ℝ) : ℂ) +
            (((ε * ca0 : ℝ) : ℂ)) * z ^ k + (((ε * cb0 : ℝ) : ℂ)) * (starRingEnd ℂ z) ^ k) *
            sys.B₁ z * starRingEnd ℂ (sys.B₂ z)))
        (continuous_const.mul
          ((((continuous_const.add (continuous_const.mul (hcm.pow k))).add
            (continuous_const.mul ((Complex.continuous_conj.comp hcm).pow k))).mul hB₁_cm).mul
            (Complex.continuous_conj.comp hB₂_cm)))]
      set I_cr := circleAverage
        (fun z ↦ (((1 + (ε * ca0) * (ε * cb0) : ℝ) : ℂ) +
          (((ε * ca0 : ℝ) : ℂ)) * z ^ k + (((ε * cb0 : ℝ) : ℂ)) * (starRingEnd ℂ z) ^ k) *
          sys.B₁ z * starRingEnd ℂ (sys.B₂ z)) 0 1
      have hpull :
          circleAverage (fun z ↦ orientMult o *
            ((((1 + (ε * ca0) * (ε * cb0) : ℝ) : ℂ) +
              (((ε * ca0 : ℝ) : ℂ)) * z ^ k + (((ε * cb0 : ℝ) : ℂ)) * (starRingEnd ℂ z) ^ k) *
              sys.B₁ z * starRingEnd ℂ (sys.B₂ z))) 0 1 =
          orientMult o * I_cr := by
        dsimp [I_cr]
        simp only [Real.circleAverage_def, Complex.real_smul, intervalIntegral.integral_const_mul]; ring
      rw [hpull]
      have hsch := sys.hschur_cross (ε * ca0) (ε * cb0) τ_c hτc
      dsimp only at hsch
      change 2 * ‖((M ^ 2 : ℝ) : ℂ) * I_cr -
          ((1 + sys.H_low + (sys.h k + a_raw + ε * ca0) * (sys.h k + b_raw + ε * cb0) : ℝ) : ℂ)‖ ≤
        τ_c * ((1 + (ε * ca0) ^ 2) * M ^ 2 - 1 - sys.H_low - (sys.h k + a_raw + ε * ca0) ^ 2) +
          ((1 + (ε * cb0) ^ 2) * M ^ 2 - 1 - sys.H_low - (sys.h k + b_raw + ε * cb0) ^ 2) / τ_c at hsch
      have hcen_id :
          1 + sys.H_low + (sys.h k + a_raw + ε * ca0) * (sys.h k + b_raw + ε * cb0) = cen_num := by
        have hlin1 : ε * (sys.h k + a_raw + ε * ca0) = h_k' + a_r + ca0 := by
          calc ε * (sys.h k + a_raw + ε * ca0)
              = ε * sys.h k + ε * a_raw + ε ^ 2 * ca0 := by ring
            _ = h_k' + a_r + ca0 := by rw [hε_sq, one_mul, ← ha_r_eq]
        have hlin2 : ε * (sys.h k + b_raw + ε * cb0) = h_k' + b_r + cb0 := by
          calc ε * (sys.h k + b_raw + ε * cb0)
              = ε * sys.h k + ε * b_raw + ε ^ 2 * cb0 := by ring
            _ = h_k' + b_r + cb0 := by rw [hε_sq, one_mul, ← hb_r_eq]
        have hprod : (h_k' + a_r + ca0) * (h_k' + b_r + cb0) =
            (sys.h k + a_raw + ε * ca0) * (sys.h k + b_raw + ε * cb0) := by
          rw [← hlin1, ← hlin2]
          calc (ε * (sys.h k + a_raw + ε * ca0)) * (ε * (sys.h k + b_raw + ε * cb0))
              = ε ^ 2 * ((sys.h k + a_raw + ε * ca0) * (sys.h k + b_raw + ε * cb0)) := by ring
            _ = (sys.h k + a_raw + ε * ca0) * (sys.h k + b_raw + ε * cb0) := by rw [hε_sq, one_mul]
        dsimp [cen_num]; rw [hprod]
      rw [hcen_id, hd1_id, hd2_id] at hsch
      have hM2_pos : 0 < M ^ 2 := sq_pos_of_pos hM_pos
      have hI_bd : ‖I_cr - (((cen_num / M ^ 2 : ℝ) : ℂ))‖ ≤ err_cross_num / M ^ 2 := by
        rw [le_div_iff₀ hM2_pos]
        have hfactor :
            ((M ^ 2 : ℝ) : ℂ) * (I_cr - (((cen_num / M ^ 2 : ℝ) : ℂ))) =
              ((M ^ 2 : ℝ) : ℂ) * I_cr - (cen_num : ℂ) := by
          push_cast; field_simp [hM_pos.ne']
        have hn : ‖((M ^ 2 : ℝ) : ℂ) * (I_cr - (((cen_num / M ^ 2 : ℝ) : ℂ)))‖ =
            ‖I_cr - (((cen_num / M ^ 2 : ℝ) : ℂ))‖ * M ^ 2 := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM2_pos, mul_comm]
        rw [← hn, hfactor]; dsimp [err_cross_num]; linarith only [hsch]
      have hre_ge := orientMult_cross_re_ge ho4 I_cr (cen_num / M ^ 2) (err_cross_num / M ^ 2) hI_bd
      interval_cases o
      · simp only [↓reduceIte, tagLowerTerm] at hre_ge ⊢
        have hrw : (cen_num - err_cross_num) / M ^ 2 = cen_num / M ^ 2 - err_cross_num / M ^ 2 :=
          sub_div _ _ _
        rw [hrw]; exact mul_le_mul_of_nonneg_left hre_ge hck0
      · simp only [Nat.one_ne_zero, ↓reduceIte, tagLowerTerm] at hre_ge ⊢
        have hrw : (-cen_num - err_cross_num) / M ^ 2 = -(cen_num / M ^ 2) - err_cross_num / M ^ 2 := by
          ring
        rw [hrw]; exact mul_le_mul_of_nonneg_left hre_ge hck0
      · simp only [Nat.reduceEqDiff, ↓reduceIte, tagLowerTerm] at hre_ge ⊢
        have hrw : -err_cross_num / M ^ 2 = -(err_cross_num / M ^ 2) := neg_div _ _
        rw [hrw]; exact mul_le_mul_of_nonneg_left hre_ge hck0
      · simp only [Nat.reduceEqDiff, ↓reduceIte, tagLowerTerm] at hre_ge ⊢
        have hrw : -err_cross_num / M ^ 2 = -(err_cross_num / M ^ 2) := neg_div _ _
        rw [hrw]; exact mul_le_mul_of_nonneg_left hre_ge hck0

private noncomputable def sumTagLower
    (M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num : ℝ) :
    List ℤ → List FBasisTag → ℝ
  | ck :: cs, t :: ts =>
      tagLowerTerm M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num ck t +
        sumTagLower M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num cs ts
  | _, _ => 0

private lemma continuous_evalSpecItemC_comp {f₁ f₂ f₃ : ℝ → ℂ}
    (sp : ℤ × List (ℤ × ℤ × ℤ × ℤ))
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) :
    Continuous (fun t : ℝ ↦ evalSpecItemC sp (f₁ t) (f₂ t) (f₃ t)) := by
  rcases sp with ⟨np_, tlist⟩
  dsimp [evalSpecItemC]
  refine continuous_list_sum_local _ _ (fun q _ ↦ ?_)
  exact Complex.continuous_re.comp
    (continuous_const.mul
      ((((continuous_uZPow q.2.2.1).comp hf₁).mul ((continuous_uZPow q.2.2.2).comp hf₂)).mul
        ((continuous_uZPow np_).comp hf₃)))

private lemma continuous_evalFSpecsListC_comp {f₁ f₂ f₃ : ℝ → ℂ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) :
    ∀ (cs : List ℤ) (sps : List (ℤ × List (ℤ × ℤ × ℤ × ℤ))),
      Continuous (fun t : ℝ ↦ evalFSpecsListC cs sps (f₁ t) (f₂ t) (f₃ t))
  | [], _ => by dsimp [evalFSpecsListC]; exact continuous_const
  | _ :: _, [] => by dsimp [evalFSpecsListC]; exact continuous_const
  | ck :: cs, sp :: sps => by
      dsimp [evalFSpecsListC]
      exact (continuous_const.mul (continuous_evalSpecItemC_comp sp hf₁ hf₂ hf₃)).add
        (continuous_evalFSpecsListC_comp hf₁ hf₂ hf₃ cs sps)

private lemma sumTagLower_le_avg_evalFSpecsListC
    {P₀ : ℤ[X]} {k a0 : Nat} {a_i b_i ca0_m cb0_m : ℤ} {τ_c τ_s : ℝ}
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (ha_norm : paritySgn (a0 : ℤ) * (P₀.coeff 0 * P₀.coeff k) = a_i)
    (hb_norm : paritySgn (a0 : ℤ) * (P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)) = b_i)
    (hτc : 0 < τ_c) (hτs : 0 < τ_s)
    (sys : SubgoldenAnalyticSystem P₀ k) :
    let ε : ℝ := ((paritySgn (a0 : ℤ) : ℤ) : ℝ)
    let M : ℝ := (P₀.map (Int.castRingHom ℂ)).mahlerMeasure
    let a_r : ℝ := (a_i : ℝ)
    let b_r : ℝ := (b_i : ℝ)
    let h_k' : ℝ := ε * sys.h k
    let σ' : ℝ := ε * sys.σ
    let ca0 : ℝ := (ca0_m : ℝ) / 1000
    let cb0 : ℝ := (cb0_m : ℝ) / 1000
    let d1_sq : ℝ := (1 + ca0 ^ 2) * M ^ 2 - 1 - sys.H_low - (h_k' + a_r + ca0) ^ 2
    let d2_sq : ℝ := (1 + cb0 ^ 2) * M ^ 2 - 1 - sys.H_low - (h_k' + b_r + cb0) ^ 2
    let cen_num : ℝ := 1 + sys.H_low + (h_k' + a_r + ca0) * (h_k' + b_r + cb0)
    let err_cross_num : ℝ := (τ_c * d1_sq + d2_sq / τ_c) / 2
    let err_sh_num : ℝ := (τ_s * d1_sq + 1 / τ_s) / 2
    ∀ (cs : List ℤ) (ts : List FBasisTag),
      cs.length = ts.length →
      (∀ tag ∈ ts, tagValidParams tag = true) →
      (∀ i : Nat, i < ts.length → tagNeedsNonneg (ts[i]!) = true → 0 ≤ cs[i]!) →
      sumTagLower M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num cs ts ≤
        (2 * Real.pi)⁻¹ *
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            evalFSpecsListC cs (ts.map (tagToSpec ca0_m cb0_m))
              ((ε : ℂ) * (circleMap 0 1 t) ^ k)
              (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
              (sys.B₁ (circleMap 0 1 t)) := by
  intro ε M a_r b_r h_k' σ' ca0 cb0 d1_sq d2_sq cen_num err_cross_num err_sh_num
  have hB₁_cm : Continuous (fun t : ℝ ↦ sys.B₁ (circleMap 0 1 t)) :=
    sys.hB₁_cont.comp_continuous (continuous_circleMap 0 1)
      (fun t ↦ by simp [Metric.mem_closedBall, dist_zero_right])
  have hB₂_cm : Continuous (fun t : ℝ ↦ sys.B₂ (circleMap 0 1 t)) :=
    sys.hB₂_cont.comp_continuous (continuous_circleMap 0 1)
      (fun t ↦ by simp [Metric.mem_closedBall, dist_zero_right])
  have hu₁_cm : Continuous (fun t : ℝ ↦ (ε : ℂ) * (circleMap 0 1 t) ^ k) :=
    continuous_const.mul ((continuous_circleMap 0 1).pow k)
  intro cs
  induction cs with
  | nil =>
      intro ts hlen _ _
      cases ts with
      | nil => simp [sumTagLower, evalFSpecsListC]
      | cons _ _ => simp at hlen
  | cons ck crest ih =>
      intro ts hlen hval hnn
      cases ts with
      | nil => simp at hlen
      | cons tag trest =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          dsimp [sumTagLower, evalFSpecsListC]
          have hhd := tag_avg_lower_bound (ca0_m := ca0_m) (cb0_m := cb0_m)
            hM1 ha_norm hb_norm hτc hτs sys (ck := ck) (tag := tag)
            (hval tag (List.mem_cons_self ..))
            (fun hneed ↦ by simpa using hnn 0 (by simp) (by simpa using hneed))
          have htl := ih trest hlen
            (fun t ht ↦ hval t (List.mem_cons_of_mem _ ht))
            (fun i hi hneed ↦ by
              have hi' : i + 1 < (tag :: trest).length := by simp; omega
              have hget_t : (tag :: trest)[i + 1]! = trest[i]! := by
                rw [getElem!_pos (tag :: trest) (i + 1) hi', List.getElem_cons_succ,
                  getElem!_pos trest i hi]
              have hget_c : (ck :: crest)[i + 1]! = crest[i]! := by
                have hic : i < crest.length := by omega
                have hic' : i + 1 < (ck :: crest).length := by simp; omega
                rw [getElem!_pos (ck :: crest) (i + 1) hic', List.getElem_cons_succ,
                  getElem!_pos crest i hic]
              rw [← hget_c]; exact hnn (i + 1) hi' (by rwa [hget_t]))
          simp only [List.map_cons, evalFSpecsListC]
          rw [integral_add_cont_two_pi
              (f := fun t ↦ ((ck : ℝ) / 10000) *
                evalSpecItemC (tagToSpec ca0_m cb0_m tag)
                  ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                  (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                  (sys.B₁ (circleMap 0 1 t)))
              (g := fun t ↦ evalFSpecsListC crest (trest.map (tagToSpec ca0_m cb0_m))
                  ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                  (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
                  (sys.B₁ (circleMap 0 1 t)))
              (continuous_const.mul
                (continuous_evalSpecItemC_comp _ hu₁_cm (hB₁_cm.mul hB₂_cm) hB₁_cm))
              (continuous_evalFSpecsListC_comp hu₁_cm (hB₁_cm.mul hB₂_cm) hB₁_cm
                crest (trest.map (tagToSpec ca0_m cb0_m))),
            intervalIntegral.integral_const_mul]
          dsimp only at hhd
          linarith only [hhd, htl]

private noncomputable def sumTagLowerArr
    (M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num : ℝ)
    (arr : Array ℤ) : Nat → List FBasisTag → ℝ
  | idx, t :: ts =>
      tagLowerTerm M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num (arr[idx]!) t +
        sumTagLowerArr M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num arr (idx + 1) ts
  | _, [] => 0

private lemma sumTagLower_eq_sumTagLowerArr_aux
    (M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num : ℝ)
    (arr : Array ℤ) :
    ∀ (idx : Nat) (cs : List ℤ) (ts : List FBasisTag),
      cs.length = ts.length →
      (∀ j : Nat, j < ts.length → cs[j]! = arr[idx + j]!) →
      sumTagLower M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num cs ts =
        sumTagLowerArr M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num arr idx ts
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h, _ => by simp at h
  | _, _ :: _, [], h, _ => by simp at h
  | idx, ck :: crest, tag :: trest, hlen, hget => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      dsimp [sumTagLower, sumTagLowerArr]
      have h0 : ck = arr[idx]! := by
        simpa using hget 0 (by simp)
      rw [h0, sumTagLower_eq_sumTagLowerArr_aux _ _ _ _ _ _ _ _ arr (idx + 1) crest trest hlen]
      intro j hj
      have hj' : j + 1 < (tag :: trest).length := by simp; omega
      have hcj : j < crest.length := by omega
      have hcj' : j + 1 < (ck :: crest).length := by simp; omega
      have hstep := hget (j + 1) hj'
      rw [getElem!_pos (ck :: crest) (j + 1) hcj', List.getElem_cons_succ,
        ← getElem!_pos crest j hcj] at hstep
      have hadd : idx + (j + 1) = (idx + 1) + j := by omega
      rwa [hadd] at hstep

private lemma sumTagLower_eq_grouped_lhs
    {a_i b_i pk0_m ca0_m cb0_m C2_k lam_k : ℤ} {cn_k : List ℤ}
    {rhs_41 : Array (Option ℤ)} {gc : GroupedCertSigma}
    (hbuild : buildGroupedCertSigma a_i b_i pk0_m ca0_m cb0_m C2_k lam_k cn_k rhs_41 = some gc)
    (M h_k' σ' err_sh_num cen_num err_cross_num : ℝ) :
    let D : ℝ := (boxScaleD : ℝ)
    let a_r : ℝ := (gc.a_i : ℝ)
    let b_r : ℝ := (gc.b_i : ℝ)
    let num1 : ℝ := (gc.c_invM1 : ℝ) / D + (gc.c_hka : ℝ) / D * (h_k' + a_r) +
      (gc.c_hkb : ℝ) / D * (h_k' + b_r) - (gc.c_sch_shift_tot : ℝ) / D * err_sh_num
    let num2 : ℝ := (gc.c_invM2 : ℝ) / D +
      (gc.c_Phik : ℝ) / D * (2 * h_k' + a_r + b_r + σ') +
      ((gc.c_sch_lb - gc.c_sch_ub : ℤ) : ℝ) / D * cen_num -
      (gc.c_sch_rad_tot : ℝ) / D * err_cross_num
    let lhs : ℝ := num1 / M + num2 / M ^ 2 + ((gc.c_invM3 : ℝ) / D) / M ^ 3 +
      ((gc.c_invM4 : ℝ) / D) / M ^ 4 + ((gc.c_invM6 : ℝ) / D) / M ^ 6
    (∀ i : Nat, i < 85 → tagNeedsNonneg (fBasisTags[i]!) = true → 0 ≤ cn_k[i]!) ∧
    gc.a_i = a_i ∧ gc.b_i = b_i ∧
    gc.pk0_u = pk0_m * 1000 ∧ gc.ca0_u = ca0_m * 1000 ∧ gc.cb0_u = cb0_m * 1000 ∧
    gc.C2_u = C2_k * 100 ∧ gc.lam_u = lam_k * 100 ∧
    sumTagLower M a_r b_r h_k' σ' err_sh_num cen_num err_cross_num cn_k fBasisTags = lhs := by
  dsimp [buildGroupedCertSigma] at hbuild
  cases hlen_b : (cn_k.length == 85)
  · rw [hlen_b] at hbuild; simp at hbuild
  · rw [hlen_b] at hbuild; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hbuild
    have hlen : cn_k.length = 85 := beq_iff_eq.mp hlen_b
    set arr := cn_k.toArray
    set okSch : Bool :=
      (List.range 12).all (fun i ↦ decide (0 ≤ arr[37 + i]!)) &&
      (List.range 4).all (fun i ↦ decide (0 ≤ arr[70 + i]!))
    cases hsch : okSch
    · rw [hsch] at hbuild; simp at hbuild
    · rw [hsch] at hbuild; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.some.injEq] at hbuild
      subst hbuild
      obtain ⟨hsh12, hcr4⟩ := Bool.and_eq_true_iff.mp hsch
      have harr_get : ∀ i : Nat, arr[i]! = cn_k[i]! := fun i ↦ Array.getElem!_toList.symm
      have hnn : ∀ i : Nat, i < 85 → tagNeedsNonneg (fBasisTags[i]!) = true → 0 ≤ cn_k[i]! := by
        intro i hi85 hneed
        have h12 := List.all_eq_true.mp hsh12
        have h4 := List.all_eq_true.mp hcr4
        have hcases : (37 ≤ i ∧ i < 49) ∨ (70 ≤ i ∧ i < 74) := by
          revert hneed; interval_cases i <;> decide
        rcases hcases with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · have hj : i - 37 ∈ List.range 12 := List.mem_range.mpr (by omega)
          have h0 : 0 ≤ arr[37 + (i - 37)]! := of_decide_eq_true (h12 (i - 37) hj)
          have hid : 37 + (i - 37) = i := by omega
          rw [hid, harr_get] at h0; exact h0
        · have hj : i - 70 ∈ List.range 4 := List.mem_range.mpr (by omega)
          have h0 : 0 ≤ arr[70 + (i - 70)]! := of_decide_eq_true (h4 (i - 70) hj)
          have hid : 70 + (i - 70) = i := by omega
          rw [hid, harr_get] at h0; exact h0
      refine ⟨hnn, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      have hft_len : fBasisTags.length = 85 := rfl
      rw [sumTagLower_eq_sumTagLowerArr_aux _ _ _ _ _ _ _ _ arr 0 cn_k fBasisTags
        (hlen.trans hft_len.symm) (fun j _ ↦ by simpa using (harr_get j).symm)]
      dsimp only [boxScaleD, sumTagLowerArr, fBasisTags, tagLowerTerm, Nat.reduceAdd,
        List.range, List.range.loop, List.map, List.sum, List.foldr]
      push_cast
      ring

private lemma rhsD2Ceil_ge_real {u_s2 n2g_k2 lam_k : ℤ} (hlam : 0 < lam_k) :
    (u_s2 : ℝ) / (sosScaleS2 : ℝ) +
      (n2g_k2 : ℝ) / (8 * (lam_k : ℝ) * 10000) ≤
    (rhsD2Ceil u_s2 n2g_k2 lam_k : ℝ) / (boxScaleD2 : ℝ) := by
  dsimp [rhsD2Ceil]
  rw [Int.cast_add, add_div]
  have hu : (u_s2 : ℝ) / (sosScaleS2 : ℝ) ≤
      ((((25 * u_s2 + 143) / 144 : ℤ) : ℝ)) / (boxScaleD2 : ℝ) := by
    have h1 := div_le_int_ceil_ediv (25 * u_s2) (by decide : (0 : ℤ) < 144)
    have h143 : (25 * u_s2 + 144 - 1 : ℤ) = 25 * u_s2 + 143 := by omega
    rw [h143] at h1
    have hdiv := div_le_div_of_nonneg_right h1 (by norm_num [boxScaleD2] : (0 : ℝ) ≤ (boxScaleD2 : ℝ))
    have hid : ((25 * u_s2 : ℤ) : ℝ) / (144 : ℝ) / (boxScaleD2 : ℝ) =
        (u_s2 : ℝ) / (sosScaleS2 : ℝ) := by
      dsimp [boxScaleD2, sosScaleS2]; push_cast; ring
    linarith only [hdiv, hid]
  have hg : (n2g_k2 : ℝ) / (8 * (lam_k : ℝ) * 10000) ≤
      ((((100000000 * n2g_k2 + 8 * lam_k - 1) / (8 * lam_k) : ℤ) : ℝ)) / (boxScaleD2 : ℝ) := by
    have h8 : 0 < 8 * lam_k := by omega
    have h8_r : (0 : ℝ) < (8 * (lam_k : ℝ)) := by
      have : (0 : ℝ) < (lam_k : ℝ) := by exact_mod_cast hlam
      positivity
    have h1 := div_le_int_ceil_ediv (100000000 * n2g_k2) h8
    have hdiv := div_le_div_of_nonneg_right h1 (by norm_num [boxScaleD2] : (0 : ℝ) ≤ (boxScaleD2 : ℝ))
    have hid : ((100000000 * n2g_k2 : ℤ) : ℝ) / ((8 * lam_k : ℤ) : ℝ) / (boxScaleD2 : ℝ) =
        (n2g_k2 : ℝ) / (8 * (lam_k : ℝ) * 10000) := by
      dsimp [boxScaleD2]; push_cast; field_simp [h8_r.ne']; ring
    linarith only [hdiv, hid]
  linarith only [hu, hg]

private noncomputable def rRadialSeq (m : ℕ) : ℝ :=
  1 - 1 / ((m : ℝ) + 2)

private lemma rRadialSeq_bounds (m : ℕ) : 0 ≤ rRadialSeq m ∧ rRadialSeq m < 1 := by
  dsimp [rRadialSeq]
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hden : (2 : ℝ) ≤ (m : ℝ) + 2 := by linarith
  have hdiv_pos : (0 : ℝ) < 1 / ((m : ℝ) + 2) := div_pos zero_lt_one (by linarith)
  have hdiv_le : 1 / ((m : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_rRadialSeq_nhdsWithin :
    Filter.Tendsto rRadialSeq Filter.atTop (nhdsWithin 1 (Set.Iio 1)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within rRadialSeq ?_
    (Filter.Eventually.of_forall fun m ↦ (rRadialSeq_bounds m).2)
  have h1 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have h0 : Filter.Tendsto (fun m : ℕ ↦ 1 / ((m : ℝ) + 2)) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_zero.comp h1
  have hsub : Filter.Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 2)) Filter.atTop (nhds (1 - 0)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  rw [sub_zero] at hsub
  exact hsub

set_option maxHeartbeats 400000 in
/-- **Analytic Soundness of `compileFullCert`**: a kernel-verified certificate `compileFullCert fc = some gc`
refutes `CertifiesModeAt gc (activeResonantMode P₀.natDegree k a0 b0)` on every genuine
`SubgoldenAnalyticSystem P₀ k` matching the normalized edge and endpoint signs. -/
theorem compileFullCert_sound
    {P₀ : ℤ[X]} {k a0 b0 : Nat} {fc : FullCertData} {gc : GroupedCertSigma}
    (hcomp : compileFullCert fc = some gc)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (ha0 : a0 < 2) (hb0 : b0 < 2)
    (ha_norm : paritySgn (a0 : ℤ) * (P₀.coeff 0 * P₀.coeff k) = fc.a_i)
    (hb_norm : paritySgn (a0 : ℤ) * (P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)) = fc.b_i)
    (hb0_end : paritySgn (b0 : ℤ) = P₀.coeff 0 * P₀.leadingCoeff)
    (sys : SubgoldenAnalyticSystem P₀ k) :
    let ε : ℝ := ((paritySgn (a0 : ℤ) : ℤ) : ℝ)
    let M : ℝ := (P₀.map (Int.castRingHom ℂ)).mahlerMeasure
    ¬ CertifiesModeAt gc (activeResonantMode P₀.natDegree k a0 b0)
        M sys.E_low sys.E_tail sys.H_low (ε * sys.h k) (ε * sys.ψ k) (ε * sys.σ) := by
  intro ε M hcert
  rcases hcert with ⟨rhs_base, τ_c, τ_s, hget_rhs, hτc, hτs, hstrict⟩
  dsimp only at hstrict
  obtain ⟨hcn_len, _hgc_len, hC2_pos, hlam_pos, hp_rng, hbuild_gc, hbranch⟩ :=
    compileFullCert_spec hcomp
  obtain ⟨hnn_cn, hgc_a, hgc_b, hgc_pk0, hgc_ca0, hgc_cb0, hgc_C2, hgc_lam, hsum_lhs⟩ :=
    sumTagLower_eq_grouped_lhs hbuild_gc M (ε * sys.h k) (ε * sys.σ)
      ((τ_s * ((1 + ((gc.ca0_u : ℝ) / (boxScaleD : ℝ)) ^ 2) * M ^ 2 - 1 - sys.H_low -
        (ε * sys.h k + (gc.a_i : ℝ) + (gc.ca0_u : ℝ) / (boxScaleD : ℝ)) ^ 2) + 1 / τ_s) / 2)
      (1 + sys.H_low +
        (ε * sys.h k + (gc.a_i : ℝ) + (gc.ca0_u : ℝ) / (boxScaleD : ℝ)) *
        (ε * sys.h k + (gc.b_i : ℝ) + (gc.cb0_u : ℝ) / (boxScaleD : ℝ)))
      ((τ_c * ((1 + ((gc.ca0_u : ℝ) / (boxScaleD : ℝ)) ^ 2) * M ^ 2 - 1 - sys.H_low -
          (ε * sys.h k + (gc.a_i : ℝ) + (gc.ca0_u : ℝ) / (boxScaleD : ℝ)) ^ 2) +
        ((1 + ((gc.cb0_u : ℝ) / (boxScaleD : ℝ)) ^ 2) * M ^ 2 - 1 - sys.H_low -
          (ε * sys.h k + (gc.b_i : ℝ) + (gc.cb0_u : ℝ) / (boxScaleD : ℝ)) ^ 2) / τ_c) / 2)
  set d : Nat := P₀.natDegree
  set mm : Nat := activeResonantMode d k a0 b0
  set D : ℝ := (boxScaleD : ℝ)
  set D2 : ℝ := (boxScaleD2 : ℝ)
  set pk0 : ℝ := (fc.pk0_m : ℝ) / 1000
  set C2 : ℝ := (fc.C2_k : ℝ) / 10000
  set lam : ℝ := (fc.lam_k : ℝ) / 10000
  have hpk0_eq : (gc.pk0_u : ℝ) / D = pk0 := by
    rw [hgc_pk0]; dsimp [D, boxScaleD, pk0]; push_cast; ring
  have hca0_eq : (gc.ca0_u : ℝ) / D = (fc.ca0_m : ℝ) / 1000 := by
    rw [hgc_ca0]; dsimp [D, boxScaleD]; push_cast; ring
  have hcb0_eq : (gc.cb0_u : ℝ) / D = (fc.cb0_m : ℝ) / 1000 := by
    rw [hgc_cb0]; dsimp [D, boxScaleD]; push_cast; ring
  have hC2_eq : (gc.C2_u : ℝ) / D = C2 := by
    rw [hgc_C2]; dsimp [D, boxScaleD, C2]; push_cast; ring
  have hlam_eq : (gc.lam_u : ℝ) / D = lam := by
    rw [hgc_lam]; dsimp [D, boxScaleD, lam]; push_cast; ring
  have hC2_r_pos : 0 < C2 := by
    dsimp [C2]
    have h : (0 : ℝ) < (fc.C2_k : ℝ) := by exact_mod_cast hC2_pos
    exact div_pos h (by norm_num)
  -- Step 1: Lower bound `lhs ≤ I_lim`, where `I_lim` is the circle average of `evalFCertC`:
  set I_lim : ℝ :=
    (2 * Real.pi)⁻¹ *
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        evalFCertC fc
          ((ε : ℂ) * (circleMap 0 1 t) ^ k)
          (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
          (sys.B₁ (circleMap 0 1 t))
  have hlhs_le_Ilim :
      sumTagLower M (gc.a_i : ℝ) (gc.b_i : ℝ) (ε * sys.h k) (ε * sys.σ)
        ((τ_s * ((1 + ((gc.ca0_u : ℝ) / D) ^ 2) * M ^ 2 - 1 - sys.H_low -
          (ε * sys.h k + (gc.a_i : ℝ) + (gc.ca0_u : ℝ) / D) ^ 2) + 1 / τ_s) / 2)
        (1 + sys.H_low +
          (ε * sys.h k + (gc.a_i : ℝ) + (gc.ca0_u : ℝ) / D) *
          (ε * sys.h k + (gc.b_i : ℝ) + (gc.cb0_u : ℝ) / D))
        ((τ_c * ((1 + ((gc.ca0_u : ℝ) / D) ^ 2) * M ^ 2 - 1 - sys.H_low -
            (ε * sys.h k + (gc.a_i : ℝ) + (gc.ca0_u : ℝ) / D) ^ 2) +
          ((1 + ((gc.cb0_u : ℝ) / D) ^ 2) * M ^ 2 - 1 - sys.H_low -
            (ε * sys.h k + (gc.b_i : ℝ) + (gc.cb0_u : ℝ) / D) ^ 2) / τ_c) / 2)
        fc.cn_k fBasisTags ≤ I_lim := by
    rw [hgc_a, hgc_b, hca0_eq, hcb0_eq]
    have h1 := sumTagLower_le_avg_evalFSpecsListC (ca0_m := fc.ca0_m) (cb0_m := fc.cb0_m)
      hM1 ha_norm hb_norm hτc hτs sys fc.cn_k fBasisTags
      (hcn_len.trans (rfl : fBasisTags.length = 85).symm)
      (List.all_eq_true.mp fBasisTags_valid_all) hnn_cn
    have hfn_eq :
        (fun t : ℝ ↦ evalFSpecsListC fc.cn_k (fBasisTags.map (tagToSpec fc.ca0_m fc.cb0_m))
          ((ε : ℂ) * (circleMap 0 1 t) ^ k)
          (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
          (sys.B₁ (circleMap 0 1 t))) =
        fun t : ℝ ↦ evalFCertC fc
          ((ε : ℂ) * (circleMap 0 1 t) ^ k)
          (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
          (sys.B₁ (circleMap 0 1 t)) := by
      ext t
      rw [fBasisTags_map_eq]
      dsimp [evalFCertC, buildFExactS2]
      have hu₁ : ‖(ε : ℂ) * (circleMap 0 1 t) ^ k‖ = 1 := by
        rw [norm_mul, norm_pow, norm_circleMap_zero, abs_one, one_pow, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact paritySgn_abs (a0 : ℤ)
      have hu₂ : ‖sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t)‖ = 1 := by
        rw [norm_mul, sys.hB₁_unimod _ (by simp), sys.hB₂_unimod _ (by simp), one_mul]
      have hu₃ : ‖sys.B₁ (circleMap 0 1 t)‖ = 1 := sys.hB₁_unimod _ (by simp)
      rw [buildFExactS2Aux_evalC _ _ (0, []) hu₁ hu₂ hu₃]
      have h0 : evalTrig3StC (0, [])
          ((ε : ℂ) * (circleMap 0 1 t) ^ k)
          (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
          (sys.B₁ (circleMap 0 1 t)) = 0 := by
        simp [evalTrig3StC]
      have hS2_ne : (sosScaleS2 : ℝ) ≠ 0 := by norm_num [sosScaleS2]
      rw [h0, zero_add, mul_div_cancel_left₀ _ hS2_ne]
    dsimp only [I_lim, M, ε]
    rw [← hfn_eq]
    exact h1
  -- Fold `hlhs_le_Ilim` into `lhs_val ≤ I_lim` immediately and clear `hsum_lhs` to keep context tiny:
  rw [hsum_lhs] at hlhs_le_Ilim
  clear hsum_lhs hnn_cn hbuild_gc
  -- Step 2: Upper bound `I_lim ≤ (rhs_base : ℝ) / D2 + var_term` via `N → ∞` and `r_m → 1⁻`:
  set α : ℝ → ℝ := fun t ↦ (k : ℝ) * t + (a0 : ℝ) * Real.pi
  set β₀ : ℝ → ℝ := fun t ↦ (d : ℝ) * t + (b0 : ℝ) * Real.pi
  set ψ_k' : ℝ := ε * sys.ψ k
  obtain ⟨M_F, _hMF_nn, hMF_bd⟩ := abs_evalFCertC_le_bound fc
  have hu₁_eq : ∀ t : ℝ, Complex.exp (Complex.I * (α t : ℂ)) = (ε : ℂ) * (circleMap 0 1 t) ^ k := by
    intro t
    dsimp [α]
    push_cast
    rw [mul_add, Complex.exp_add]
    have h1 : Complex.exp (Complex.I * ((k : ℂ) * (t : ℂ))) = (circleMap 0 1 t) ^ k := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have h2 : Complex.exp (Complex.I * ((a0 : ℂ) * (Real.pi : ℂ))) = (ε : ℂ) := by
      have : Complex.I * ((a0 : ℂ) * (Real.pi : ℂ)) = (((a0 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      have ha0_z : (a0 : ℝ) = ((a0 : ℤ) : ℝ) := by push_cast; rfl
      rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        ha0_z, cos_int_mul_pi (a0 : ℤ), Real.sin_int_mul_pi (a0 : ℤ)]
      simp [ε]
    rw [h1, h2, mul_comm]
  have hB₁_cm : Continuous (fun t : ℝ ↦ sys.B₁ (circleMap 0 1 t)) :=
    sys.hB₁_cont.comp_continuous (continuous_circleMap 0 1)
      (fun t ↦ by simp [Metric.mem_closedBall, dist_zero_right])
  have hB₂_cm : Continuous (fun t : ℝ ↦ sys.B₂ (circleMap 0 1 t)) :=
    sys.hB₂_cont.comp_continuous (continuous_circleMap 0 1)
      (fun t ↦ by simp [Metric.mem_closedBall, dist_zero_right])
  have hu₁_cm : Continuous (fun t : ℝ ↦ (ε : ℂ) * (circleMap 0 1 t) ^ k) :=
    continuous_const.mul ((continuous_circleMap 0 1).pow k)
  -- For fixed `r ∈ [0, 1)`, bound the radial integral before `r → 1⁻`:
  have hradial_int_bound : ∀ {r : ℝ}, 0 ≤ r → r < 1 →
      let γ_r : ℝ → ℝ := fun t ↦
        (d : ℝ) * t + (b0 : ℝ) * Real.pi +
          2 * ∑' n : ℕ, r ^ (n + 1) * sys.ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)
      ∫ t in (0 : ℝ)..(2 * Real.pi),
          evalFCertC fc
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (Complex.exp (Complex.I * (γ_r t : ℂ)))
            (sys.B₁ (circleMap 0 1 t)) ≤
        (2 * Real.pi) *
          ((rhs_base : ℝ) / D2 +
           2 * C2 * sys.E_low +
           2 * (C2 + lam) * sys.E_tail +
           2 * C2 * (r ^ k * ψ_k' - pk0) ^ 2) := by
    intro r hr0 hr1 γ_r
    obtain ⟨hsum_abs, hsum_tail⟩ := sys.hψ_radial r hr0 hr1
    set x_low : ℝ → ℝ := fun t ↦
      2 * (∑ m ∈ Finset.Ico 1 k, r ^ m * sys.ψ m * Real.sin ((m : ℝ) * t)) +
        2 * (r ^ k * ψ_k' - pk0) * Real.sin (α t)
    set x_tail_N : ℕ → ℝ → ℝ := fun N t ↦
      2 * ∑ n ∈ Finset.range N,
        r ^ (k + 1 + n) * sys.ψ (k + 1 + n) * Real.sin (((k + 1 + n : ℕ) : ℝ) * t)
    set γ_N : ℕ → ℝ → ℝ := fun N t ↦ β₀ t + (x_low t + x_tail_N N t) + 2 * pk0 * Real.sin (α t)
    -- Finite-`N` bound for every `N : ℕ`:
    have hN_bound : ∀ N : ℕ,
        ∫ t in (0 : ℝ)..(2 * Real.pi),
            evalFCertC fc
              ((ε : ℂ) * (circleMap 0 1 t) ^ k)
              (Complex.exp (Complex.I * (γ_N N t : ℂ)))
              (sys.B₁ (circleMap 0 1 t)) ≤
          (2 * Real.pi) *
            ((rhs_base : ℝ) / D2 +
             2 * C2 * sys.E_low +
             2 * (C2 + lam) * sys.E_tail +
             2 * C2 * (r ^ k * ψ_k' - pk0) ^ 2) := by
      intro N
      have htail_N_le :
          (∑ n ∈ Finset.range N, r ^ (2 * (k + 1 + n)) * (sys.ψ (k + 1 + n)) ^ 2) ≤ sys.E_tail := by
        refine le_trans ?_ hsum_tail
        have hsumm_sq : Summable (fun n : ℕ ↦ r ^ (2 * (k + 1 + n)) * (sys.ψ (k + 1 + n)) ^ 2) := by
          have h1 : Summable (fun n : ℕ ↦ r ^ (k + 1 + n) * |sys.ψ (k + 1 + n)|) := by
            have hsh := (summable_nat_add_iff k).mpr hsum_abs
            convert hsh using 1; ext n; ring_nf
          have hto0 := h1.tendsto_atTop_zero
          have hev : ∀ᶠ n in Filter.atTop, r ^ (k + 1 + n) * |sys.ψ (k + 1 + n)| ≤ 1 := by
            have hmem : Set.Iio (1 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds zero_lt_one
            filter_upwards [hto0 hmem] with n hn using le_of_lt hn
          have h3 : Summable (fun n : ℕ ↦ (r ^ (k + 1 + n) * |sys.ψ (k + 1 + n)|) ^ 2) := by
            refine Summable.of_norm_bounded_eventually_nat h1 ?_
            filter_upwards [hev] with n hn
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have hnn : 0 ≤ r ^ (k + 1 + n) * |sys.ψ (k + 1 + n)| :=
              mul_nonneg (pow_nonneg hr0 _) (abs_nonneg _)
            nlinarith
          refine h3.congr fun n ↦ ?_
          rw [mul_pow, sq_abs, ← pow_mul]; ring_nf
        exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity) hsumm_sq
      have hg_x_bd := integral_g_x_and_x_sq_finite_bound hk1 h2k ha0 hb0
        sys.ψ hr0 hr1 pk0 hC2_r_pos hlam_pos fc.gc_k sys.hE_low_def htail_N_le
      dsimp only at hg_x_bd
      change ∫ t in (0 : ℝ)..(2 * Real.pi),
          (evalGList fc.gc_k gSpecs (α t) (β₀ t) * (x_low t + x_tail_N N t) +
            C2 * (x_low t + x_tail_N N t) ^ 2) ≤
        (2 * Real.pi) *
          ((exactN2gNumK2 mm fc.gc_k : ℝ) / (8 * (fc.lam_k : ℝ) * 10000) +
           2 * C2 * sys.E_low +
           2 * (C2 + lam) * sys.E_tail +
           2 * C2 * (r ^ k * ψ_k' - pk0) ^ 2) at hg_x_bd
      have hfcert_eq : ∀ t : ℝ,
          evalFCertC fc
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (Complex.exp (Complex.I * (γ_N N t : ℂ)))
            (sys.B₁ (circleMap 0 1 t)) =
          evalFCert fc (α t) (γ_N N t) (sys.B₁ (circleMap 0 1 t)).arg := by
        intro t
        have hu₃_arg : sys.B₁ (circleMap 0 1 t) =
            Complex.exp (Complex.I * (((sys.B₁ (circleMap 0 1 t)).arg : ℝ) : ℂ)) :=
          (exp_I_arg_of_norm_one (sys.hB₁_unimod _ (by simp))).symm
        conv_lhs => rw [← hu₁_eq t, hu₃_arg]
        dsimp [evalFCertC, evalFCert]
        rw [evalTrig3StC_exp_I]
      have hcont_lhs : Continuous (fun t : ℝ ↦
          evalFCertC fc
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (Complex.exp (Complex.I * (γ_N N t : ℂ)))
            (sys.B₁ (circleMap 0 1 t))) := by
        refine continuous_evalFCertC_comp fc hu₁_cm ?_ hB₁_cm
        have hcont_γ : Continuous (γ_N N) := by
          dsimp [γ_N, β₀, α, x_low, x_tail_N]
          refine (((by fun_prop : Continuous _).add
            (((continuous_const.mul (continuous_finsetSum _ (fun _ _ ↦ by fun_prop))).add
              (by fun_prop)).add
              (continuous_const.mul (continuous_finsetSum _ (fun _ _ ↦ by fun_prop))))).add
            (by fun_prop))
        exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hcont_γ))
      have hcont_gx : Continuous (fun t : ℝ ↦
          evalGList fc.gc_k gSpecs (α t) (β₀ t) * (x_low t + x_tail_N N t) +
            C2 * (x_low t + x_tail_N N t) ^ 2) := by
        have hcG : Continuous (fun t : ℝ ↦ evalGList fc.gc_k gSpecs (α t) (β₀ t)) := by
          clear hbranch hg_x_bd
          have hgen : ∀ (gs : List ℤ) (sps : List (ℤ × ℤ × Bool)),
              Continuous (fun t : ℝ ↦ evalGList gs sps (α t) (β₀ t)) := by
            intro gs; induction gs with
            | nil => intro _; dsimp [evalGList]; exact continuous_const
            | cons g1 gr ih =>
                intro sps; cases sps with
                | nil => dsimp [evalGList]; exact continuous_const
                | cons sp1 spr =>
                    rcases sp1 with ⟨m1, n1, b1⟩
                    dsimp [evalGList, evalGSpec, α, β₀]
                    refine Continuous.add ?_ (ih spr)
                    cases b1 <;> [ (simp only [Bool.false_eq_true, ↓reduceIte]; fun_prop);
                                   (simp only [↓reduceIte]; fun_prop) ]
          exact hgen fc.gc_k gSpecs
        have hcx : Continuous (fun t : ℝ ↦ x_low t + x_tail_N N t) := by
          dsimp [x_low, x_tail_N, α]
          exact ((continuous_const.mul (continuous_finsetSum _ (fun _ _ ↦ by fun_prop))).add
            (by fun_prop)).add
            (continuous_const.mul (continuous_finsetSum _ (fun _ _ ↦ by fun_prop)))
        exact (hcG.mul hcx).add (continuous_const.mul (hcx.pow 2))
      rcases hbranch with ⟨his2d, hrhs_2d, hpt_2d⟩ | ⟨his1d, p_n, q_n, a0_n, b0_n, hlbl_1d, hrhs_1d, hpt_1d⟩
      · -- 2D branch:
        have hrhs_eq : rhs_base = rhsD2Ceil (u2dModeS2 fc mm) (exactN2gNumK2 mm fc.gc_k) fc.lam_k := by
          have h1 := hrhs_2d mm (activeResonantMode_lt_41 d k a0 b0)
          rw [hget_rhs] at h1
          exact Option.some.inj (Option.some.inj h1)
        have hint_p := integral_evalP2DCert_two_pi his2d hp_rng hk1 h2k ha0 hb0
        have hcont_p : Continuous (fun t : ℝ ↦ evalP2DCert fc (α t) (β₀ t)) := by
          dsimp [evalP2DCert, α, β₀]
          refine (continuous_const.add (continuous_list_sum_local _ _ ?_)).div_const _
          intro x _; rcases x with ⟨ma, nb, ac, bs⟩; fun_prop
        have hmono :
            ∫ t in (0 : ℝ)..(2 * Real.pi),
                evalFCertC fc
                  ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                  (Complex.exp (Complex.I * (γ_N N t : ℂ)))
                  (sys.B₁ (circleMap 0 1 t)) ≤
              (∫ t in (0 : ℝ)..(2 * Real.pi), evalP2DCert fc (α t) (β₀ t)) +
                ∫ t in (0 : ℝ)..(2 * Real.pi),
                  (evalGList fc.gc_k gSpecs (α t) (β₀ t) * (x_low t + x_tail_N N t) +
                    C2 * (x_low t + x_tail_N N t) ^ 2) := by
          rw [← integral_add_cont_two_pi hcont_p hcont_gx]
          refine intervalIntegral.integral_mono_on (by positivity)
            (hcont_lhs.intervalIntegrable _ _) ((hcont_p.add hcont_gx).intervalIntegrable _ _) ?_
          intro t _
          rw [hfcert_eq t]
          have hpt := hpt_2d (α t) (β₀ t) (sys.B₁ (circleMap 0 1 t)).arg (x_low t + x_tail_N N t)
          dsimp only at hpt
          linarith only [hpt]
        have hrhs_ge := rhsD2Ceil_ge_real (u_s2 := u2dModeS2 fc mm)
          (n2g_k2 := exactN2gNumK2 mm fc.gc_k) hlam_pos
        rw [← hrhs_eq] at hrhs_ge
        have hrhs_ge_2pi := mul_le_mul_of_nonneg_left hrhs_ge (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        change ∫ t in (0 : ℝ)..(2 * Real.pi),
            evalP2DCert fc (α t) (β₀ t) =
          (2 * Real.pi) * ((u2dModeS2 fc mm : ℝ) / (sosScaleS2 : ℝ)) at hint_p
        dsimp [D2] at hrhs_ge_2pi ⊢
        have hcomb :
            (2 * Real.pi) * ((u2dModeS2 fc mm : ℝ) / (sosScaleS2 : ℝ)) +
              (2 * Real.pi) *
                ((exactN2gNumK2 mm fc.gc_k : ℝ) / (8 * (fc.lam_k : ℝ) * 10000) +
                 2 * C2 * sys.E_low +
                 2 * (C2 + lam) * sys.E_tail +
                 2 * C2 * (r ^ k * ψ_k' - pk0) ^ 2) ≤
            (2 * Real.pi) *
              ((rhs_base : ℝ) / (boxScaleD2 : ℝ) +
               2 * C2 * sys.E_low +
               2 * (C2 + lam) * sys.E_tail +
               2 * C2 * (r ^ k * ψ_k' - pk0) ^ 2) := by
          linarith only [hrhs_ge_2pi]
        linarith only [hmono, hint_p, hg_x_bd, hcomb]
      · -- 1D branch:
        obtain ⟨hmm_eq, hrhs_eq⟩ := hrhs_1d mm rhs_base hget_rhs
        obtain ⟨hg1, hd_eq, hk_eq, _hq1, _h2q, _hcop, hmode⟩ :=
          activeResonantMode_spec hk1 h2k ha0 hb0
        set g := Nat.gcd d k
        have hlbl_act : modeLabel mm = some (d / g, k / g, a0, b0) := by
          rcases hmode with ⟨hmm0, _⟩ | ⟨_, hlbl⟩
          · change mm = 0 at hmm0
            rw [hmm0] at hmm_eq
            rw [← hmm_eq] at hlbl_1d; simp [modeLabel] at hlbl_1d
          · exact hlbl
        rw [hmm_eq, hlbl_1d] at hlbl_act
        injection hlbl_act with hprod_eq
        rcases Prod.mk.inj hprod_eq with ⟨hp_eq, hrest1⟩
        rcases Prod.mk.inj hrest1 with ⟨hq_eq, hrest2⟩
        rcases Prod.mk.inj hrest2 with ⟨ha0_eq, hb0_eq⟩
        subst p_n q_n a0_n b0_n
        rw [← hmm_eq] at hrhs_eq
        have hint_p := integral_evalP1DCert_two_pi his1d hp_rng hg1
        have hcont_p : Continuous (fun t : ℝ ↦ evalP1DCert fc ((g : ℝ) * t)) := by
          dsimp [evalP1DCert]
          refine (continuous_const.add (continuous_list_sum_local _ _ ?_)).div_const _
          intro x _; rcases x with ⟨mt, nb, ac, bs⟩; fun_prop
        have hα_1d : ∀ t : ℝ, ((k / g : Nat) : ℝ) * ((g : ℝ) * t) + (a0 : ℝ) * Real.pi = α t := by
          intro t; dsimp [α]; conv_rhs => rw [hk_eq]
          push_cast; ring
        have hβ_1d : ∀ t : ℝ, ((d / g : Nat) : ℝ) * ((g : ℝ) * t) + (b0 : ℝ) * Real.pi = β₀ t := by
          intro t; dsimp [β₀]; conv_rhs => rw [hd_eq]
          push_cast; ring
        have hmono :
            ∫ t in (0 : ℝ)..(2 * Real.pi),
                evalFCertC fc
                  ((ε : ℂ) * (circleMap 0 1 t) ^ k)
                  (Complex.exp (Complex.I * (γ_N N t : ℂ)))
                  (sys.B₁ (circleMap 0 1 t)) ≤
              (∫ t in (0 : ℝ)..(2 * Real.pi), evalP1DCert fc ((g : ℝ) * t)) +
                ∫ t in (0 : ℝ)..(2 * Real.pi),
                  (evalGList fc.gc_k gSpecs (α t) (β₀ t) * (x_low t + x_tail_N N t) +
                    C2 * (x_low t + x_tail_N N t) ^ 2) := by
          rw [← integral_add_cont_two_pi hcont_p hcont_gx]
          refine intervalIntegral.integral_mono_on (by positivity)
            (hcont_lhs.intervalIntegrable _ _) ((hcont_p.add hcont_gx).intervalIntegrable _ _) ?_
          intro t _
          rw [hfcert_eq t]
          have hpt := hpt_1d ((g : ℝ) * t) (sys.B₁ (circleMap 0 1 t)).arg (x_low t + x_tail_N N t)
          dsimp only at hpt
          rw [hα_1d t, hβ_1d t] at hpt
          linarith only [hpt]
        have hrhs_ge := rhsD2Ceil_ge_real (u_s2 := fc.p0_s2)
          (n2g_k2 := exactN2gNumK2 mm fc.gc_k) hlam_pos
        rw [← hrhs_eq] at hrhs_ge
        have hrhs_ge_2pi := mul_le_mul_of_nonneg_left hrhs_ge (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
        dsimp [D2] at hrhs_ge_2pi ⊢
        have hcomb :
            (2 * Real.pi) * ((fc.p0_s2 : ℝ) / (sosScaleS2 : ℝ)) +
              (2 * Real.pi) *
                ((exactN2gNumK2 mm fc.gc_k : ℝ) / (8 * (fc.lam_k : ℝ) * 10000) +
                 2 * C2 * sys.E_low +
                 2 * (C2 + lam) * sys.E_tail +
                 2 * C2 * (r ^ k * ψ_k' - pk0) ^ 2) ≤
            (2 * Real.pi) *
              ((rhs_base : ℝ) / (boxScaleD2 : ℝ) +
               2 * C2 * sys.E_low +
               2 * (C2 + lam) * sys.E_tail +
               2 * C2 * (r ^ k * ψ_k' - pk0) ^ 2) := by
          linarith only [hrhs_ge_2pi]
        linarith only [hmono, hint_p, hg_x_bd, hcomb]
    -- Pass `N → ∞` via Dominated Convergence on `[0, 2π]`:
    have hγ_tendsto : ∀ t : ℝ, Filter.Tendsto (fun N ↦ γ_N N t) Filter.atTop (nhds (γ_r t)) := by
      intro t
      have hsumm_t : Summable (fun n : ℕ ↦ r ^ (n + 1) * sys.ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) := by
        refine Summable.of_norm_bounded hsum_abs (fun n ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
        exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
      have hpartial : ∀ N : ℕ,
          γ_N N t =
            (d : ℝ) * t + (b0 : ℝ) * Real.pi +
              2 * ∑ n ∈ Finset.range (k + N),
                r ^ (n + 1) * sys.ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t) := by
        intro N
        have hsin_α : Real.sin (α t) = ε * Real.sin ((k : ℝ) * t) :=
          sin_add_int_mul_pi ((k : ℝ) * t) (a0 : ℤ)
        have hε2 : ε * ε = 1 := by
          have := paritySgn_sq (a0 : ℤ); dsimp [ε]; nlinarith
        have hk_cancel :
            2 * (r ^ k * ψ_k' - pk0) * Real.sin (α t) + 2 * pk0 * Real.sin (α t) =
              2 * (r ^ k * sys.ψ k * Real.sin ((k : ℝ) * t)) := by
          dsimp [ψ_k']; rw [hsin_α]
          calc 2 * (r ^ k * (ε * sys.ψ k) - pk0) * (ε * Real.sin ((k : ℝ) * t)) +
                2 * pk0 * (ε * Real.sin ((k : ℝ) * t))
              = 2 * (ε * ε) * (r ^ k * sys.ψ k * Real.sin ((k : ℝ) * t)) := by ring
            _ = 2 * (r ^ k * sys.ψ k * Real.sin ((k : ℝ) * t)) := by rw [hε2, mul_one]
        have hsplit_rng :
            (∑ n ∈ Finset.range (k + N),
              r ^ (n + 1) * sys.ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)) =
            (∑ m ∈ Finset.Ico 1 k, r ^ m * sys.ψ m * Real.sin ((m : ℝ) * t)) +
              (r ^ k * sys.ψ k * Real.sin ((k : ℝ) * t)) +
              (∑ n ∈ Finset.range N,
                r ^ (k + 1 + n) * sys.ψ (k + 1 + n) * Real.sin (((k + 1 + n : ℕ) : ℝ) * t)) := by
          rw [Finset.sum_range_add]
          congr 1
          · have hrng_k : Finset.range k = Finset.range ((k - 1) + 1) :=
              congrArg Finset.range (by omega)
            rw [hrng_k, Finset.sum_range_succ]
            have hsub1 : (k - 1) + 1 = k := by omega
            rw [hsub1]
            congr 1
            refine Finset.sum_bij (fun n _ ↦ n + 1) ?_ ?_ ?_ ?_
            · intro n hn; have := Finset.mem_range.mp hn; simp only [Finset.mem_Ico]; omega
            · intro n₁ _ n₂ _ h; omega
            · intro m hm; have := Finset.mem_Ico.mp hm
              exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
            · intro n _; rfl
          · refine Finset.sum_congr rfl fun n _ ↦ ?_
            have hidx : k + n + 1 = k + 1 + n := by omega
            rw [hidx]
        dsimp [γ_N, β₀, x_low, x_tail_N]
        rw [hsplit_rng]; linarith only [hk_cancel]
      simp_rw [hpartial, Nat.add_comm k]
      have hts : Filter.Tendsto
          (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + k),
            r ^ (n + 1) * sys.ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t))
          Filter.atTop
          (nhds (∑' n : ℕ, r ^ (n + 1) * sys.ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t))) :=
        hsumm_t.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat k)
      exact tendsto_const_nhds.add (hts.const_mul 2)
    have hint_tendsto_N :
        Filter.Tendsto
          (fun N : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
            evalFCertC fc
              ((ε : ℂ) * (circleMap 0 1 t) ^ k)
              (Complex.exp (Complex.I * (γ_N N t : ℂ)))
              (sys.B₁ (circleMap 0 1 t)))
          Filter.atTop
          (nhds (∫ t in (0 : ℝ)..(2 * Real.pi),
            evalFCertC fc
              ((ε : ℂ) * (circleMap 0 1 t) ^ k)
              (Complex.exp (Complex.I * (γ_r t : ℂ)))
              (sys.B₁ (circleMap 0 1 t)))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ : ℝ ↦ M_F) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_
      · refine Filter.Eventually.of_forall fun N ↦ ?_
        have hcont_γ : Continuous (γ_N N) := by
          dsimp [γ_N, β₀, α, x_low, x_tail_N]
          exact (((by fun_prop : Continuous _).add
            (((continuous_const.mul (continuous_finsetSum _ (fun _ _ ↦ by fun_prop))).add
              (by fun_prop)).add
              (continuous_const.mul (continuous_finsetSum _ (fun _ _ ↦ by fun_prop))))).add
            (by fun_prop))
        exact (continuous_evalFCertC_comp fc hu₁_cm
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hcont_γ)))
          hB₁_cm).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun N ↦ Filter.Eventually.of_forall fun t _ ↦ ?_
        rw [Real.norm_eq_abs]
        refine hMF_bd ?_ ?_ (sys.hB₁_unimod _ (by simp))
        · rw [norm_mul, norm_pow, norm_circleMap_zero, abs_one, one_pow, mul_one,
            Complex.norm_real, Real.norm_eq_abs]; exact paritySgn_abs (a0 : ℤ)
        · have : Complex.I * (γ_N N t : ℂ) = (γ_N N t : ℂ) * Complex.I := mul_comm _ _
          rw [this, Complex.norm_exp_ofReal_mul_I]
      · refine Filter.Eventually.of_forall fun t _ ↦ ?_
        have hcont_pt : Continuous (fun w : ℂ ↦
            evalFCertC fc ((ε : ℂ) * (circleMap 0 1 t) ^ k) w (sys.B₁ (circleMap 0 1 t))) := by
          dsimp [evalFCertC, evalTrig3StC]
          refine (continuous_const.add ?_).div_const _
          clear hN_bound hγ_tendsto
          induction (buildFExactS2 fc.ca0_m fc.cb0_m fc.cn_k).2 with
          | nil => simp; exact continuous_const
          | cons hd tl ih =>
              rcases hd with ⟨da, db, dc, ac, bs⟩
              simp only [List.map_cons, List.sum_cons]
              refine Continuous.add ?_ ih
              dsimp [evalTrig3TermC]
              exact Complex.continuous_re.comp
                (continuous_const.mul
                  ((continuous_const.mul (continuous_uZPow db)).mul continuous_const))
        exact (hcont_pt.continuousAt.tendsto).comp
          ((Complex.continuous_exp.continuousAt.tendsto).comp
            (((continuous_const.mul Complex.continuous_ofReal).continuousAt.tendsto).comp
              (hγ_tendsto t)))
    exact le_of_tendsto hint_tendsto_N (Filter.Eventually.of_forall hN_bound)
  -- Now pass `m → ∞` along `rRadialSeq m → 1⁻`!
  set γ_seq : ℕ → ℝ → ℝ := fun m t ↦
    (d : ℝ) * t + (b0 : ℝ) * Real.pi +
      2 * ∑' n : ℕ, (rRadialSeq m) ^ (n + 1) * sys.ψ (n + 1) * Real.sin (((n + 1 : ℕ) : ℝ) * t)
  have hcont_γ_seq : ∀ m : ℕ, Continuous (γ_seq m) := by
    intro m
    obtain ⟨hr0, hr1⟩ := rRadialSeq_bounds m
    obtain ⟨hsum_abs, _⟩ := sys.hψ_radial (rRadialSeq m) hr0 hr1
    refine (by fun_prop : Continuous (fun t : ℝ ↦ (d : ℝ) * t + (b0 : ℝ) * Real.pi)).add
      (continuous_const.mul (continuous_tsum (fun n ↦ by fun_prop) hsum_abs (fun n t ↦ ?_)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hr0 _)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hint_tendsto_r :
      Filter.Tendsto
        (fun m : ℕ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
          evalFCertC fc
            ((ε : ℂ) * (circleMap 0 1 t) ^ k)
            (Complex.exp (Complex.I * (γ_seq m t : ℂ)))
            (sys.B₁ (circleMap 0 1 t)))
        Filter.atTop
        (nhds ((2 * Real.pi) * I_lim)) := by
    have hgoal_int :
        (2 * Real.pi) * I_lim =
          ∫ t in (0 : ℝ)..(2 * Real.pi),
            evalFCertC fc
              ((ε : ℂ) * (circleMap 0 1 t) ^ k)
              (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))
              (sys.B₁ (circleMap 0 1 t)) := by
      dsimp [I_lim]; rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    rw [hgoal_int]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ M_F) ?_ ?_ (continuous_const.intervalIntegrable _ _) ?_
    · refine Filter.Eventually.of_forall fun m ↦ ?_
      exact (continuous_evalFCertC_comp fc hu₁_cm
        (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (hcont_γ_seq m))))
        hB₁_cm).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun m ↦ Filter.Eventually.of_forall fun t _ ↦ ?_
      rw [Real.norm_eq_abs]
      refine hMF_bd ?_ ?_ (sys.hB₁_unimod _ (by simp))
      · rw [norm_mul, norm_pow, norm_circleMap_zero, abs_one, one_pow, mul_one,
          Complex.norm_real, Real.norm_eq_abs]; exact paritySgn_abs (a0 : ℤ)
      · have : Complex.I * (γ_seq m t : ℂ) = (γ_seq m t : ℂ) * Complex.I := mul_comm _ _
        rw [this, Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [sys.hradial_ae] with t ht huIoc
      have ht_icc : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        rw [Set.uIoc_of_le (by positivity)] at huIoc
        exact ⟨le_of_lt huIoc.1, huIoc.2⟩
      have hrad_t := (ht ht_icc).comp tendsto_rRadialSeq_nhdsWithin
      have hconj_t := (Complex.continuous_conj.continuousAt.tendsto).comp hrad_t
      rw [starRingEnd_self_apply] at hconj_t
      have hexp_eq : ∀ m : ℕ,
          starRingEnd ℂ
            ((((P₀.coeff 0 * P₀.leadingCoeff : ℤ) : ℂ)) *
              Complex.exp (-Complex.I * ((((d : ℕ) : ℝ) * t +
                2 * ∑' n : ℕ, (rRadialSeq m) ^ (n + 1) * sys.ψ (n + 1) *
                  Real.sin (((n + 1 : ℕ) : ℝ) * t)) : ℝ))) =
          Complex.exp (Complex.I * (γ_seq m t : ℂ)) := by
        intro m
        rw [map_mul, map_intCast, ← hb0_end, ← Complex.exp_conj]
        have hb0_exp : ((paritySgn (b0 : ℤ) : ℤ) : ℂ) =
            Complex.exp (Complex.I * (((b0 : ℝ) * Real.pi : ℝ) : ℂ)) := by
          have : Complex.I * (((b0 : ℝ) * Real.pi : ℝ) : ℂ) =
              (((b0 : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := mul_comm _ _
          have hb0_z : (b0 : ℝ) = ((b0 : ℤ) : ℝ) := by push_cast; rfl
          rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            hb0_z, cos_int_mul_pi (b0 : ℤ), Real.sin_int_mul_pi (b0 : ℤ)]
          simp
        rw [hb0_exp, ← Complex.exp_add]
        congr 1
        dsimp [γ_seq]
        simp only [map_mul, map_neg, Complex.conj_I, neg_neg, Complex.conj_ofReal]
        push_cast; ring
      have hexp_tendsto :
          Filter.Tendsto (fun m : ℕ ↦ Complex.exp (Complex.I * (γ_seq m t : ℂ)))
            Filter.atTop
            (nhds (sys.B₁ (circleMap 0 1 t) * sys.B₂ (circleMap 0 1 t))) := by
        dsimp only [d] at hexp_eq
        simpa only [Function.comp_def, hexp_eq] using hconj_t
      have hcont_pt : Continuous (fun w : ℂ ↦
          evalFCertC fc ((ε : ℂ) * (circleMap 0 1 t) ^ k) w (sys.B₁ (circleMap 0 1 t))) := by
        dsimp [evalFCertC, evalTrig3StC]
        refine (continuous_const.add ?_).div_const _
        induction (buildFExactS2 fc.ca0_m fc.cb0_m fc.cn_k).2 with
        | nil => simp; exact continuous_const
        | cons hd tl ih =>
            rcases hd with ⟨da, db, dc, ac, bs⟩
            simp only [List.map_cons, List.sum_cons]
            refine Continuous.add ?_ ih
            dsimp [evalTrig3TermC]
            exact Complex.continuous_re.comp
              (continuous_const.mul
                ((continuous_const.mul (continuous_uZPow db)).mul continuous_const))
      exact (hcont_pt.continuousAt.tendsto).comp hexp_tendsto
  have hrhs_tendsto :
      Filter.Tendsto
        (fun m : ℕ ↦ (2 * Real.pi) *
          ((rhs_base : ℝ) / D2 +
           2 * C2 * sys.E_low +
           2 * (C2 + lam) * sys.E_tail +
           2 * C2 * ((rRadialSeq m) ^ k * ψ_k' - pk0) ^ 2))
        Filter.atTop
        (nhds ((2 * Real.pi) *
          ((rhs_base : ℝ) / D2 +
           2 * C2 * sys.E_low +
           2 * (C2 + lam) * sys.E_tail +
           2 * C2 * (ψ_k' - pk0) ^ 2))) := by
    have hr1 : Filter.Tendsto rRadialSeq Filter.atTop (nhds 1) :=
      tendsto_nhds_of_tendsto_nhdsWithin tendsto_rRadialSeq_nhdsWithin
    have hrk : Filter.Tendsto (fun m : ℕ ↦ (rRadialSeq m) ^ k) Filter.atTop (nhds 1) := by
      simpa using hr1.pow k
    have hsq : Filter.Tendsto (fun m : ℕ ↦ ((rRadialSeq m) ^ k * ψ_k' - pk0) ^ 2)
        Filter.atTop (nhds ((ψ_k' - pk0) ^ 2)) := by
      simpa using ((hrk.mul_const ψ_k').sub_const pk0).pow 2
    exact (tendsto_const_nhds.add (hsq.const_mul (2 * C2))).const_mul (2 * Real.pi)
  have h2pi_le := le_of_tendsto_of_tendsto hint_tendsto_r hrhs_tendsto
    (Filter.Eventually.of_forall fun m ↦
      hradial_int_bound (rRadialSeq_bounds m).1 (rRadialSeq_bounds m).2)
  have hIlim_le :
      I_lim ≤ (rhs_base : ℝ) / D2 +
        (2 * C2 * sys.E_low + 2 * (C2 + lam) * (sys.E_tail + (ψ_k' - pk0) ^ 2)) := by
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have h1 : I_lim ≤
        (rhs_base : ℝ) / D2 +
          2 * C2 * sys.E_low +
          2 * (C2 + lam) * sys.E_tail +
          2 * C2 * (ψ_k' - pk0) ^ 2 :=
      le_of_mul_le_mul_left (by linarith only [h2pi_le]) h2pi_pos
    have hnn_lam_sq : 0 ≤ 2 * lam * (ψ_k' - pk0) ^ 2 := by
      have hlam_r : (0 : ℝ) < lam := by
        dsimp [lam]
        have h : (0 : ℝ) < (fc.lam_k : ℝ) := by exact_mod_cast hlam_pos
        exact div_pos h (by norm_num)
      positivity
    linarith only [h1, hnn_lam_sq]
  -- Combine `lhs ≤ I_lim ≤ (rhs_base : ℝ) / D2 + var_term` against `hstrict`!
  rw [hpk0_eq, hC2_eq, hlam_eq] at hstrict
  linarith only [hlhs_le_Ilim, hIlim_le, hstrict]


/-! ### Subsection 6B Part 2d: Sharded Packed Stream Verifier, Reciprocal Symmetry, and Branch Reduction -/

/-- Recursive maximum of `rem` consecutive `Option ℤ` entries starting at `idx`. -/
def maxRhsFrom (arr : Array (Option ℤ)) : Nat → Nat → ℤ → Option ℤ
  | _, 0, acc => some acc
  | idx, rem + 1, acc =>
      match arr[idx]? with
      | some (some r) => maxRhsFrom arr (idx + 1) rem (max acc r)
      | _ => none

/-- Worst-case `rhs_41_d2` entry across all `41` resonant modes (or `none` if any mode is `none`). -/
def maxAll41Rhs (arr : Array (Option ℤ)) : Option ℤ :=
  match arr[0]? with
  | some (some r0) => maxRhsFrom arr 1 40 r0
  | _ => none

private lemma maxRhsFrom_spec (arr : Array (Option ℤ)) :
    ∀ (rem idx : Nat) (acc mx : ℤ),
      maxRhsFrom arr idx rem acc = some mx →
      acc ≤ mx ∧
      ∀ j : Nat, idx ≤ j → j < idx + rem →
        ∃ r : ℤ, arr[j]? = some (some r) ∧ r ≤ mx := by
  intro rem
  induction rem with
  | zero =>
      intro idx acc mx h
      dsimp [maxRhsFrom] at h
      injection h with hEq
      subst hEq
      refine ⟨le_rfl, fun j h1 h2 ↦ by omega⟩
  | succ rem ih =>
      intro idx acc mx h
      dsimp [maxRhsFrom] at h
      cases hget : arr[idx]? with
      | none => rw [hget] at h; cases h
      | some opt =>
          rw [hget] at h
          cases opt with
          | none => cases h
          | some r =>
              dsimp only at h
              obtain ⟨hmax_le, htail⟩ := ih (idx + 1) (max acc r) mx h
              refine ⟨(le_max_left acc r).trans hmax_le, fun j hlo hhi ↦ ?_⟩
              rcases eq_or_lt_of_le hlo with rfl | hgt
              · exact ⟨r, hget, (le_max_right acc r).trans hmax_le⟩
              · exact htail j (by omega) (by omega)

private lemma maxAll41Rhs_spec {arr : Array (Option ℤ)} {mx : ℤ}
    (h : maxAll41Rhs arr = some mx) {m_idx : Nat} (hm : m_idx < 41) :
    ∃ r : ℤ, arr[m_idx]? = some (some r) ∧ r ≤ mx := by
  dsimp [maxAll41Rhs] at h
  cases h0 : arr[0]? with
  | none => rw [h0] at h; cases h
  | some opt0 =>
      rw [h0] at h
      cases opt0 with
      | none => cases h
      | some r0 =>
          dsimp only at h
          obtain ⟨hr0_le, htail⟩ := maxRhsFrom_spec arr 40 1 r0 mx h
          rcases Nat.eq_zero_or_pos m_idx with rfl | hpos
          · exact ⟨r0, h0, hr0_le⟩
          · exact htail m_idx hpos (by omega)

private lemma evalCertSigmaMarginCoreD2_anti {gc : GroupedCertSigma} {r₁ r₂ : ℤ}
    (hle : r₁ ≤ r₂) (b : Box5Sigma) (aux : BoxAuxSigma) (hLb tc ts : ℤ) :
    evalCertSigmaMarginCoreD2 gc r₂ b aux hLb tc ts ≤
      evalCertSigmaMarginCoreD2 gc r₁ b aux hLb tc ts := by
  dsimp only [evalCertSigmaMarginCoreD2]
  omega

private lemma evalCertSigmaMarginD2_pos_of_maxAll41Rhs
    {gc : GroupedCertSigma} {mx : ℤ} {b : Box5Sigma} {aux : BoxAuxSigma} {hLb tc ts : ℤ}
    (hmx : maxAll41Rhs gc.rhs_41_d2 = some mx)
    (htc : 0 < tc) (hts : 0 < ts)
    (hpos : 0 < evalCertSigmaMarginCoreD2 gc mx b aux hLb tc ts)
    {m_idx : Nat} (hm : m_idx < 41) :
    0 < evalCertSigmaMarginD2 gc m_idx b aux hLb tc ts := by
  obtain ⟨r, hr_get, hr_le⟩ := maxAll41Rhs_spec hmx hm
  dsimp [evalCertSigmaMarginD2]
  rw [hr_get]
  have htc_f : decide (tc ≤ 0) = false := decide_eq_false (by omega)
  have hts_f : decide (ts ≤ 0) = false := decide_eq_false (by omega)
  rw [htc_f, hts_f]
  dsimp only
  exact lt_of_lt_of_le hpos (evalCertSigmaMarginCoreD2_anti hr_le b aux hLb tc ts)

/-- Unpack `(c_idx, tc, ts)` from a single packed per-mode witness word. -/
def unpackModeWord (mw : ℕ) : Nat × ℤ × ℤ :=
  (mw &&& 1023, (((mw >>> 10) &&& 1048575 : Nat) : ℤ), ((mw >>> 30 : Nat) : ℤ))

/-- Unpack `(coord, mid)` from a `tag = 0` split word. -/
def unpackSplitWord (w : ℕ) : Nat × ℤ :=
  ((w >>> 3) &&& 7, (((w >>> 6 : Nat) : ℤ)) - 16777216)

/-- Unpack `(u_m, rho_m)` from a `tag ∈ {2, 3, 4}` leaf word. -/
def unpackTanWord (w : ℕ) : ℤ × ℤ :=
  (((((w >>> 3) &&& 8191 : Nat) : ℤ)) - 4096,
   ((((w >>> 16) &&& 16777215 : Nat) : ℤ)) - 8388608)

/-- Unpack `(c_idx, tc, ts)` from a `tag = 3` uniform-certificate leaf word. -/
def unpackUniformCertWord (w : ℕ) : Nat × ℤ × ℤ :=
  ((w >>> 40) &&& 1023, ((((w >>> 50) &&& 1048575 : Nat) : ℤ)), (((w >>> 70 : Nat) : ℤ)))

/-- Verify `rem` consecutive packed per-mode witnesses starting at `idx` from a word stream `ws`. -/
def checkPackedModesSigma (certs : Array GroupedCertSigma) (b : Box5Sigma) (aux : BoxAuxSigma)
    (hLb : ℤ) : Nat → Nat → List ℕ → Option (List ℕ)
  | _, 0, ws => some ws
  | _, _ + 1, [] => none
  | idx, rem + 1, mw :: rest =>
      let (c_idx, tc, ts) := unpackModeWord mw
      match certs[c_idx]? with
      | none => none
      | some gc =>
          if decide (0 < evalCertSigmaMarginD2 gc idx b aux hLb tc ts) then
            checkPackedModesSigma certs b aux hLb (idx + 1) rem rest
          else none

private lemma checkPackedModesSigma_get (certs : Array GroupedCertSigma) (b : Box5Sigma)
    (aux : BoxAuxSigma) (hLb : ℤ) :
    ∀ (rem idx : Nat) (ws rest : List ℕ),
      checkPackedModesSigma certs b aux hLb idx rem ws = some rest →
      ∀ m_idx : Nat, idx ≤ m_idx → m_idx < idx + rem →
        ∃ (c_idx : Nat) (gc : GroupedCertSigma) (tc ts : ℤ),
          certs[c_idx]? = some gc ∧
          0 < evalCertSigmaMarginD2 gc m_idx b aux hLb tc ts := by
  intro rem
  induction rem with
  | zero =>
      intro idx ws rest _ m_idx h1 h2; omega
  | succ rem ih =>
      intro idx ws rest h m_idx hlo hhi
      cases ws with
      | nil => simp [checkPackedModesSigma] at h
      | cons mw tl =>
          dsimp only [checkPackedModesSigma] at h
          rcases hmw : unpackModeWord mw with ⟨c_idx, tc, ts⟩
          rw [hmw] at h; dsimp only at h
          cases hgc : certs[c_idx]? with
          | none => rw [hgc] at h; cases h
          | some gc =>
              rw [hgc] at h; dsimp only at h
              by_cases hmpos : 0 < evalCertSigmaMarginD2 gc idx b aux hLb tc ts
              · simp only [decide_eq_true hmpos, ↓reduceIte] at h
                rcases eq_or_lt_of_le hlo with rfl | hgt
                · exact ⟨c_idx, gc, tc, ts, hgc, hmpos⟩
                · exact ih (idx + 1) tl rest h m_idx (by omega) (by omega)
              · simp [decide_eq_false hmpos] at h

/-- Depth-fuel recursive pre-order packed `List ℕ` stream verifier for a 5D K-d subtree shard. -/
def checkPackedStreamSigma (certs : Array GroupedCertSigma) (rhsMax : Array (Option ℤ))
    (a_i b_i : ℤ) : Nat → Box5Sigma → List ℕ → Option (List ℕ)
  | 0, _, _ => none
  | _ + 1, _, [] => none
  | fuel + 1, b, w :: rest =>
      let tag : Nat := w &&& 7
      if tag == 0 then
        let (coord, mid) := unpackSplitWord w
        match boxUpdateLeftSigma b coord mid, boxUpdateRightSigma b coord mid with
        | some bl, some br =>
            match checkPackedStreamSigma certs rhsMax a_i b_i fuel bl rest with
            | none => none
            | some rest1 => checkPackedStreamSigma certs rhsMax a_i b_i fuel br rest1
        | _, _ => none
      else if tag == 1 then
        let reason : Nat := w >>> 3
        match boxAuxSigma b a_i b_i with
        | Sum.inl r_act => if r_act == reason then some rest else none
        | Sum.inr _ => none
      else if tag == 2 then
        let (u_m, rho_m) := unpackTanWord w
        if !(Nat.ble u_m.natAbs 1000) then none
        else
          match boxAuxSigma b a_i b_i with
          | Sum.inl _ => none
          | Sum.inr aux =>
              if decide (hTanBoxInt b u_m rho_m > aux.H_max) then some rest else none
      else if tag == 3 then
        let (u_m, rho_m) := unpackTanWord w
        let (c_idx, tc, ts) := unpackUniformCertWord w
        if !(Nat.ble u_m.natAbs 1000) || decide (tc ≤ 0) || decide (ts ≤ 0) then none
        else
          match certs[c_idx]?, rhsMax[c_idx]? with
          | some gc, some (some mx) =>
              match boxAuxSigma b a_i b_i with
              | Sum.inl _ => none
              | Sum.inr aux =>
                  let hLb : ℤ := max 0 (hTanBoxInt b u_m rho_m)
                  if decide (0 < evalCertSigmaMarginCoreD2 gc mx b aux hLb tc ts) then
                    some rest
                  else none
          | _, _ => none
      else if tag == 4 then
        let (u_m, rho_m) := unpackTanWord w
        if !(Nat.ble u_m.natAbs 1000) then none
        else
          match boxAuxSigma b a_i b_i with
          | Sum.inl _ => none
          | Sum.inr aux =>
              let hLb : ℤ := max 0 (hTanBoxInt b u_m rho_m)
              checkPackedModesSigma certs b aux hLb 0 41 rest
      else none

private lemma checkPackedStreamSigma_sound
    {certs : Array GroupedCertSigma} {rhsMax : Array (Option ℤ)} {a_i b_i : ℤ}
    (hmeta_of : ∀ {c_idx : Nat} {gc : GroupedCertSigma},
      certs[c_idx]? = some gc → checkGroupedCertMeta gc a_i b_i = true)
    (hrhs_of : ∀ {c_idx : Nat} {gc : GroupedCertSigma} {mx : ℤ},
      certs[c_idx]? = some gc → rhsMax[c_idx]? = some (some mx) →
      maxAll41Rhs gc.rhs_41_d2 = some mx)
    {M E_low E_tail H_low W_low h_k' ψ_k' σ' : ℝ}
    (hfeas : StateFeasibleSigma a_i b_i M E_low E_tail H_low W_low h_k' ψ_k' σ')
    {m_idx : Nat} (hm_idx : m_idx < 41) :
    ∀ (fuel : Nat) (b : Box5Sigma) (ws rest_out : List ℕ),
      checkPackedStreamSigma certs rhsMax a_i b_i fuel b ws = some rest_out →
      InBox5Sigma b M E_low h_k' ψ_k' σ' →
      ∃ (c_idx : Nat) (gc : GroupedCertSigma),
        certs[c_idx]? = some gc ∧
        CertifiesModeAt gc m_idx M E_low E_tail H_low h_k' ψ_k' σ' := by
  intro fuel
  induction fuel with
  | zero =>
      intro b ws rest_out h _; simp [checkPackedStreamSigma] at h
  | succ fuel ih =>
      intro b ws rest_out hchk hbox
      cases ws with
      | nil => simp [checkPackedStreamSigma] at hchk
      | cons w rest =>
          dsimp only [checkPackedStreamSigma] at hchk
          set tag : Nat := w &&& 7
          by_cases ht0 : (tag == 0) = true
          · simp only [ht0, ↓reduceIte] at hchk
            rcases hsp : unpackSplitWord w with ⟨coord, mid⟩
            rw [hsp] at hchk; dsimp only at hchk
            cases hL : boxUpdateLeftSigma b coord mid with
            | none => rw [hL] at hchk; cases hchk
            | some bl =>
                rw [hL] at hchk
                cases hR : boxUpdateRightSigma b coord mid with
                | none => rw [hR] at hchk; cases hchk
                | some br =>
                    rw [hR] at hchk; dsimp only at hchk
                    cases hsubL : checkPackedStreamSigma certs rhsMax a_i b_i fuel bl rest with
                    | none => rw [hsubL] at hchk; cases hchk
                    | some rest1 =>
                        rw [hsubL] at hchk; dsimp only at hchk
                        rcases boxUpdateSigma_cover hL hR hbox with hboxL | hboxR
                        · exact ih bl rest rest1 hsubL hboxL
                        · exact ih br rest1 rest_out hchk hboxR
          · simp only [ht0, Bool.false_eq_true, ↓reduceIte] at hchk
            by_cases ht1 : (tag == 1) = true
            · simp only [ht1, ↓reduceIte] at hchk
              obtain ⟨aux, haux_eq, _⟩ := boxAuxSigma_sound hbox hfeas
              rw [haux_eq] at hchk; cases hchk
            · simp only [ht1, Bool.false_eq_true, ↓reduceIte] at hchk
              by_cases ht2 : (tag == 2) = true
              · simp only [ht2, ↓reduceIte] at hchk
                rcases htw : unpackTanWord w with ⟨u_m, rho_m⟩
                rw [htw] at hchk; dsimp only at hchk
                by_cases hum : Nat.ble u_m.natAbs 1000 = true
                · simp only [hum, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                  obtain ⟨aux, haux_eq, _, _, _, _, hH_max, _⟩ := boxAuxSigma_sound hbox hfeas
                  rw [haux_eq] at hchk; dsimp only at hchk
                  by_cases hgt : hTanBoxInt b u_m rho_m > aux.H_max
                  · have htan := hTanBoxInt_le_H_low hbox hfeas (Nat.le_of_ble_eq_true hum) rho_m
                    have hgt_r : (aux.H_max : ℝ) < ((hTanBoxInt b u_m rho_m : ℤ) : ℝ) := by
                      exact_mod_cast hgt
                    linarith
                  · simp [decide_eq_false hgt] at hchk
                · simp [hum] at hchk
              · simp only [ht2, Bool.false_eq_true, ↓reduceIte] at hchk
                by_cases ht3 : (tag == 3) = true
                · simp only [ht3, ↓reduceIte] at hchk
                  rcases htw : unpackTanWord w with ⟨u_m, rho_m⟩
                  rcases huw : unpackUniformCertWord w with ⟨c_idx, tc, ts⟩
                  rw [htw, huw] at hchk; dsimp only at hchk
                  by_cases hguard :
                      (!(Nat.ble u_m.natAbs 1000) || decide (tc ≤ 0) || decide (ts ≤ 0)) = true
                  · simp only [hguard, ↓reduceIte] at hchk; cases hchk
                  · simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hchk
                    have hum : Nat.ble u_m.natAbs 1000 = true := by
                      revert hguard; cases Nat.ble u_m.natAbs 1000 <;> simp
                    have htc_pos : 0 < tc := by
                      have : decide (tc ≤ 0) = false := by
                        revert hguard; cases decide (tc ≤ 0) <;> simp
                      have := of_decide_eq_false this; omega
                    have hts_pos : 0 < ts := by
                      have : decide (ts ≤ 0) = false := by
                        revert hguard; cases decide (ts ≤ 0) <;> simp
                      have := of_decide_eq_false this; omega
                    cases hgc : certs[c_idx]? with
                    | none => rw [hgc] at hchk; cases hchk
                    | some gc =>
                        rw [hgc] at hchk
                        cases hrm : rhsMax[c_idx]? with
                        | none => rw [hrm] at hchk; cases hchk
                        | some opt_mx =>
                            rw [hrm] at hchk
                            cases opt_mx with
                            | none => cases hchk
                            | some mx =>
                                dsimp only at hchk
                                obtain ⟨aux, haux_eq, hebud, _, _, hm2_hi, _, _⟩ :=
                                  boxAuxSigma_sound hbox hfeas
                                rw [haux_eq] at hchk; dsimp only at hchk
                                set hLb : ℤ := max 0 (hTanBoxInt b u_m rho_m)
                                by_cases hcpos :
                                    0 < evalCertSigmaMarginCoreD2 gc mx b aux hLb tc ts
                                · have hmpos := evalCertSigmaMarginD2_pos_of_maxAll41Rhs
                                    (hrhs_of hgc hrm) htc_pos hts_pos hcpos hm_idx
                                  have htan := hTanBoxInt_le_H_low hbox hfeas
                                    (Nat.le_of_ble_eq_true hum) rho_m
                                  have hhLb_le : (hLb : ℝ) ≤ (boxScaleD : ℝ) * H_low := by
                                    dsimp [hLb]; rw [Int.cast_max, Int.cast_zero]
                                    exact max_le (mul_nonneg (by norm_num [boxScaleD])
                                      hfeas.hH_low_nn) htan
                                  exact ⟨c_idx, gc, hgc,
                                    evalCertSigmaMarginD2_sound (hmeta_of hgc) hbox hfeas
                                      hebud hm2_hi hhLb_le hmpos⟩
                                · simp [decide_eq_false hcpos] at hchk
                · simp only [ht3, Bool.false_eq_true, ↓reduceIte] at hchk
                  by_cases ht4 : (tag == 4) = true
                  · simp only [ht4, ↓reduceIte] at hchk
                    rcases htw : unpackTanWord w with ⟨u_m, rho_m⟩
                    rw [htw] at hchk; dsimp only at hchk
                    by_cases hum : Nat.ble u_m.natAbs 1000 = true
                    · simp only [hum, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
                      obtain ⟨aux, haux_eq, hebud, _, _, hm2_hi, _, _⟩ :=
                        boxAuxSigma_sound hbox hfeas
                      rw [haux_eq] at hchk; dsimp only at hchk
                      set hLb : ℤ := max 0 (hTanBoxInt b u_m rho_m)
                      obtain ⟨c_idx, gc, tc, ts, hget, hmpos⟩ :=
                        checkPackedModesSigma_get certs b aux hLb 41 0 rest rest_out hchk
                          m_idx (Nat.zero_le _) (by omega)
                      have htan := hTanBoxInt_le_H_low hbox hfeas
                        (Nat.le_of_ble_eq_true hum) rho_m
                      have hhLb_le : (hLb : ℝ) ≤ (boxScaleD : ℝ) * H_low := by
                        dsimp [hLb]; rw [Int.cast_max, Int.cast_zero]
                        exact max_le (mul_nonneg (by norm_num [boxScaleD]) hfeas.hH_low_nn) htan
                      exact ⟨c_idx, gc, hget,
                        evalCertSigmaMarginD2_sound (hmeta_of hget) hbox hfeas
                          hebud hm2_hi hhLb_le hmpos⟩
                    · simp [hum] at hchk
                  · simp only [ht4, Bool.false_eq_true, ↓reduceIte] at hchk; cases hchk

/-- Sharded K-d tree spine gluing independently kernel-verified `checkPackedStreamSigma` shards. -/
inductive SpineProofSigma (certs : Array GroupedCertSigma) (rhsMax : Array (Option ℤ))
    (a_i b_i : ℤ) : Box5Sigma → Prop where
  | split {b bl br : Box5Sigma} (coord : Nat) (mid : ℤ)
      (hL : boxUpdateLeftSigma b coord mid = some bl)
      (hR : boxUpdateRightSigma b coord mid = some br)
      (pL : SpineProofSigma certs rhsMax a_i b_i bl)
      (pR : SpineProofSigma certs rhsMax a_i b_i br) :
      SpineProofSigma certs rhsMax a_i b_i b
  | shard {b : Box5Sigma} (fuel : Nat) (ws : List ℕ)
      (hok : checkPackedStreamSigma certs rhsMax a_i b_i fuel b ws = some []) :
      SpineProofSigma certs rhsMax a_i b_i b

theorem SpineProofSigma_sound
    {certs : Array GroupedCertSigma} {rhsMax : Array (Option ℤ)} {a_i b_i : ℤ} {root : Box5Sigma}
    (hall_meta : certs.toList.all (fun gc ↦ checkGroupedCertMeta gc a_i b_i) = true)
    (hrhs_eq : rhsMax = certs.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2))
    (hspine : SpineProofSigma certs rhsMax a_i b_i root)
    {M E_low E_tail H_low W_low h_k' ψ_k' σ' : ℝ}
    (hroot : InBox5Sigma root M E_low h_k' ψ_k' σ')
    (hfeas : StateFeasibleSigma a_i b_i M E_low E_tail H_low W_low h_k' ψ_k' σ')
    {m_idx : Nat} (hm_idx : m_idx < 41) :
    ∃ (c_idx : Nat) (gc : GroupedCertSigma),
      certs[c_idx]? = some gc ∧
      CertifiesModeAt gc m_idx M E_low E_tail H_low h_k' ψ_k' σ' := by
  have hmeta_of : ∀ {c_idx : Nat} {gc : GroupedCertSigma},
      certs[c_idx]? = some gc → checkGroupedCertMeta gc a_i b_i = true := by
    intro c_idx gc hget
    have hlt : c_idx < certs.size := by
      by_contra hge
      have : certs[c_idx]? = none := Array.getElem?_eq_none (by omega)
      rw [this] at hget; cases hget
    rw [Array.getElem?_eq_getElem hlt, Option.some.injEq] at hget
    subst hget
    exact (List.all_eq_true.mp hall_meta) _ (Array.getElem_mem_toList hlt)
  have hrhs_of : ∀ {c_idx : Nat} {gc : GroupedCertSigma} {mx : ℤ},
      certs[c_idx]? = some gc → rhsMax[c_idx]? = some (some mx) →
      maxAll41Rhs gc.rhs_41_d2 = some mx := by
    intro c_idx gc mx hgc hrm
    rw [hrhs_eq, Array.getElem?_map, hgc] at hrm
    simpa using hrm
  induction hspine with
  | split coord mid hL hR _ _ ihL ihR =>
      rcases boxUpdateSigma_cover hL hR hroot with hboxL | hboxR
      · exact ihL hboxL
      · exact ihR hboxR
  | shard fuel ws hok =>
      exact checkPackedStreamSigma_sound hmeta_of hrhs_of hfeas hm_idx fuel _ ws [] hok hroot

/-- Extract `StateFeasibleSigma` for the `ε`-normalized analytic system under
`intHigherMahlerMeasure 2 P₀ ≤ 30737 / 100000`. -/
private lemma stateFeasibleSigma_of_analyticSystem
    {P₀ : ℤ[X]} {k a0 : Nat} {a_i b_i : ℤ}
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hm2_le : intHigherMahlerMeasure 2 P₀ ≤ (30737 : ℝ) / 100000)
    (ha_norm : paritySgn (a0 : ℤ) * (P₀.coeff 0 * P₀.coeff k) = a_i)
    (hb_norm : paritySgn (a0 : ℤ) * (P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)) = b_i)
    (sys : SubgoldenAnalyticSystem P₀ k) :
    let ε : ℝ := ((paritySgn (a0 : ℤ) : ℤ) : ℝ)
    let M : ℝ := (P₀.map (Int.castRingHom ℂ)).mahlerMeasure
    StateFeasibleSigma a_i b_i M sys.E_low sys.E_tail sys.H_low sys.W_low
      (ε * sys.h k) (ε * sys.ψ k) (ε * sys.σ) := by
  intro ε M
  have hε_sq : ε ^ 2 = 1 := paritySgn_sq (a0 : ℤ)
  have hε_abs : |ε| = 1 := paritySgn_abs (a0 : ℤ)
  set a_raw : ℝ := ((P₀.coeff 0 * P₀.coeff k : ℤ) : ℝ)
  set b_raw : ℝ := ((P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) : ℤ) : ℝ)
  have ha_r_eq : (a_i : ℝ) = ε * a_raw := by
    have h : (a_i : ℝ) = ((paritySgn (a0 : ℤ) * (P₀.coeff 0 * P₀.coeff k) : ℤ) : ℝ) := by
      exact_mod_cast ha_norm.symm
    dsimp [ε, a_raw]; push_cast at h ⊢; exact h
  have hb_r_eq : (b_i : ℝ) = ε * b_raw := by
    have h : (b_i : ℝ) =
        ((paritySgn (a0 : ℤ) * (P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)) : ℤ) : ℝ) := by
      exact_mod_cast hb_norm.symm
    dsimp [ε, b_raw]; push_cast at h ⊢; exact h
  have hψ_sq : (ε * sys.ψ k) ^ 2 = (sys.ψ k) ^ 2 := by
    calc (ε * sys.ψ k) ^ 2 = ε ^ 2 * (sys.ψ k) ^ 2 := by ring
      _ = (sys.ψ k) ^ 2 := by rw [hε_sq, one_mul]
  have hσ_sq : (ε * sys.σ) ^ 2 = sys.σ ^ 2 := by
    calc (ε * sys.σ) ^ 2 = ε ^ 2 * sys.σ ^ 2 := by ring
      _ = sys.σ ^ 2 := by rw [hε_sq, one_mul]
  have hdh_sq : (ε * sys.h k - ε * sys.ψ k) ^ 2 = (sys.h k - sys.ψ k) ^ 2 := by
    calc (ε * sys.h k - ε * sys.ψ k) ^ 2 = ε ^ 2 * (sys.h k - sys.ψ k) ^ 2 := by ring
      _ = (sys.h k - sys.ψ k) ^ 2 := by rw [hε_sq, one_mul]
  refine
    { hM1 := hM1
      hbud := by
        have h := sys.hm2_eq
        change intHigherMahlerMeasure 2 P₀ =
          (Real.log M) ^ 2 + (1 / 2) * (sys.E_low + (sys.ψ k) ^ 2 + sys.E_tail) at h
        rw [hψ_sq]; linarith
      hE_low_nn := sys.hE_low_nonneg
      hE_tail_nn := sys.hE_tail_nonneg
      hH_low_nn := sys.hH_low_nonneg
      hW_low_nn := sys.hW_low_nonneg
      hσ_abs := by
        rw [abs_mul, hε_abs, one_mul]; exact sys.hσ_abs
      hcs_coupled := by
        rw [hdh_sq, hσ_sq]; exact sys.hcs_coupled
      hcs_wk := by
        have hc := sys.hcs_wk
        have hf := sys.hΦ_k_def
        change (M ^ 2 * sys.Φ_k - (2 * sys.ψ k + a_raw + b_raw)) ^ 2 ≤
          4 * sys.E_low * sys.W_low at hc
        change M ^ 2 * sys.Φ_k = 2 * sys.h k + a_raw + b_raw + sys.σ at hf
        rw [hf] at hc
        have hid : (2 * (ε * sys.h k - ε * sys.ψ k) + ε * sys.σ) ^ 2 =
            ((2 * sys.h k + a_raw + b_raw + sys.σ) - (2 * sys.ψ k + a_raw + b_raw)) ^ 2 := by
          calc (2 * (ε * sys.h k - ε * sys.ψ k) + ε * sys.σ) ^ 2
              = ε ^ 2 * (2 * (sys.h k - sys.ψ k) + sys.σ) ^ 2 := by ring
            _ = ((2 * sys.h k + a_raw + b_raw + sys.σ) - (2 * sys.ψ k + a_raw + b_raw)) ^ 2 := by
                rw [hε_sq, one_mul]; ring
        rw [hid]; exact hc
      hH_a := by
        have hid : (ε * sys.h k + (a_i : ℝ)) ^ 2 = (sys.h k + a_raw) ^ 2 := by
          rw [ha_r_eq]
          calc (ε * sys.h k + ε * a_raw) ^ 2 = ε ^ 2 * (sys.h k + a_raw) ^ 2 := by ring
            _ = (sys.h k + a_raw) ^ 2 := by rw [hε_sq, one_mul]
        rw [hid]; exact sys.hH_a
      hH_b := by
        have hid : (ε * sys.h k + (b_i : ℝ)) ^ 2 = (sys.h k + b_raw) ^ 2 := by
          rw [hb_r_eq]
          calc (ε * sys.h k + ε * b_raw) ^ 2 = ε ^ 2 * (sys.h k + b_raw) ^ 2 := by ring
            _ = (sys.h k + b_raw) ^ 2 := by rw [hε_sq, one_mul]
        rw [hid]; exact sys.hH_b
      hW_plus := by
        have hw := sys.hW_plus
        have hf := sys.hΦ_k_def
        change sys.W_low + (M ^ 4 / (M ^ 4 - 1)) * (M ^ 2 * sys.Φ_k + (a_raw - b_raw)) ^ 2 ≤
          M ^ 4 - 1 at hw
        change M ^ 2 * sys.Φ_k = 2 * sys.h k + a_raw + b_raw + sys.σ at hf
        rw [hf] at hw
        have hid :
            (2 * (ε * sys.h k) + ((a_i + b_i : ℤ) : ℝ) + ε * sys.σ + ((a_i - b_i : ℤ) : ℝ)) ^ 2 =
              ((2 * sys.h k + a_raw + b_raw + sys.σ) + (a_raw - b_raw)) ^ 2 := by
          push_cast; rw [ha_r_eq, hb_r_eq]
          calc (2 * (ε * sys.h k) + (ε * a_raw + ε * b_raw) + ε * sys.σ +
                  (ε * a_raw - ε * b_raw)) ^ 2
              = ε ^ 2 * ((2 * sys.h k + a_raw + b_raw + sys.σ) + (a_raw - b_raw)) ^ 2 := by ring
            _ = ((2 * sys.h k + a_raw + b_raw + sys.σ) + (a_raw - b_raw)) ^ 2 := by
                rw [hε_sq, one_mul]
        rw [hid]; exact hw
      hW_minus := by
        have hw := sys.hW_minus
        have hf := sys.hΦ_k_def
        change sys.W_low + (M ^ 4 / (M ^ 4 - 1)) * (M ^ 2 * sys.Φ_k - (a_raw - b_raw)) ^ 2 ≤
          M ^ 4 - 1 at hw
        change M ^ 2 * sys.Φ_k = 2 * sys.h k + a_raw + b_raw + sys.σ at hf
        rw [hf] at hw
        have hid :
            (2 * (ε * sys.h k) + ((a_i + b_i : ℤ) : ℝ) + ε * sys.σ - ((a_i - b_i : ℤ) : ℝ)) ^ 2 =
              ((2 * sys.h k + a_raw + b_raw + sys.σ) - (a_raw - b_raw)) ^ 2 := by
          push_cast; rw [ha_r_eq, hb_r_eq]
          calc (2 * (ε * sys.h k) + (ε * a_raw + ε * b_raw) + ε * sys.σ -
                  (ε * a_raw - ε * b_raw)) ^ 2
              = ε ^ 2 * ((2 * sys.h k + a_raw + b_raw + sys.σ) - (a_raw - b_raw)) ^ 2 := by ring
            _ = ((2 * sys.h k + a_raw + b_raw + sys.σ) - (a_raw - b_raw)) ^ 2 := by
                rw [hε_sq, one_mul]
        rw [hid]; exact hw }

/-- Every subgolden feasible state with `a_i = 1` and `(m_lo : ℝ) ≤ D * M` lies inside the
5D box `[m_lo, 1618035] × [0, 614740] × [-2100000, 100000] × [-1000000, 1000000] × [-1618100, 1618100]`. -/
private lemma inBox5Sigma_of_subgolden_feasible
    {m_lo b_i : ℤ} {M E_low E_tail H_low W_low h_k' ψ_k' σ' : ℝ}
    (hm_gt : boxScaleD < m_lo)
    (hm_lo : (m_lo : ℝ) ≤ (boxScaleD : ℝ) * M)
    (hMφ : M < Real.goldenRatio)
    (hfeas : StateFeasibleSigma 1 b_i M E_low E_tail H_low W_low h_k' ψ_k' σ') :
    InBox5Sigma
      { m_lo := m_lo, m_hi := 1618035, e_lo := 0, e_hi := 614740,
        h_lo := -2100000, h_hi := 100000, p_lo := -1000000, p_hi := 1000000,
        s_lo := -1618100, s_hi := 1618100 }
      M E_low h_k' ψ_k' σ' := by
  have hM1 := hfeas.hM1
  have hφ_lt : Real.goldenRatio < (1618035 : ℝ) / 1000000 := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hM_lt_hi : M < (1618035 : ℝ) / 1000000 := hMφ.trans hφ_lt
  have hbud_sum : E_low + ψ_k' ^ 2 + E_tail ≤ (614740 : ℝ) / 1000000 := by
    linarith [hfeas.hbud, sq_nonneg (Real.log M)]
  have hE_hi : E_low ≤ (614740 : ℝ) / 1000000 := by
    linarith [hbud_sum, sq_nonneg ψ_k', hfeas.hE_tail_nn]
  have hψ_sq : ψ_k' ^ 2 ≤ 1 := by
    linarith [hbud_sum, hfeas.hE_low_nn, hfeas.hE_tail_nn]
  have hψ_lo : -1 ≤ ψ_k' := by nlinarith [sq_nonneg (ψ_k' + 1)]
  have hψ_hi : ψ_k' ≤ 1 := by nlinarith [sq_nonneg (ψ_k' - 1)]
  -- From `M < φ` and `φ^2 = φ + 1`, `M^2 - 1 < M`, so `(h_k' + 1)^2 < 1`, giving `-2 < h_k' < 0`!
  have hM2m1_pos : 0 < M ^ 2 - 1 := by nlinarith
  have hM2m1_lt_M : M ^ 2 - 1 < M := by
    nlinarith [Real.goldenRatio_sq, Real.one_lt_goldenRatio]
  have hHa := hfeas.hH_a
  have hmul_Ha : M ^ 2 * (h_k' + 1) ^ 2 ≤ (M ^ 2 - 1) ^ 2 := by
    have h1 : (M ^ 2 / (M ^ 2 - 1)) * (h_k' + 1) ^ 2 ≤ M ^ 2 - 1 := by
      have : ((1 : ℤ) : ℝ) = 1 := Int.cast_one
      rw [this] at hHa
      linarith [hfeas.hH_low_nn]
    have h2 := mul_le_mul_of_nonneg_left h1 hM2m1_pos.le
    have hsimp : (M ^ 2 - 1) * ((M ^ 2 / (M ^ 2 - 1)) * (h_k' + 1) ^ 2) =
        M ^ 2 * (h_k' + 1) ^ 2 := by
      field_simp [hM2m1_pos.ne']
    rw [hsimp] at h2
    nlinarith
  have hhk1_sq : (h_k' + 1) ^ 2 < 1 := by
    have hM2_pos : 0 < M ^ 2 := by positivity
    have hsq_lt : (M ^ 2 - 1) ^ 2 < M ^ 2 := by nlinarith
    have : M ^ 2 * (h_k' + 1) ^ 2 < M ^ 2 * 1 := by linarith
    exact lt_of_mul_lt_mul_left this hM2_pos.le
  have hh_lo : -2 < h_k' := by nlinarith [sq_nonneg (h_k' + 2)]
  have hh_hi : h_k' < 0 := by nlinarith [sq_nonneg h_k']
  have hH_le_M : H_low < (1618100 : ℝ) / 1000000 := by
    have hnn : 0 ≤ (M ^ 2 / (M ^ 2 - 1)) * (h_k' + ((1 : ℤ) : ℝ)) ^ 2 :=
      mul_nonneg (div_nonneg (sq_nonneg M) hM2m1_pos.le) (sq_nonneg _)
    have hH_le : H_low ≤ M ^ 2 - 1 := by linarith
    linarith
  have hs_abs := abs_le.mp hfeas.hσ_abs
  have hE_nn := hfeas.hE_low_nn
  dsimp [InBox5Sigma, boxScaleD]
  refine ⟨hm_gt, by decide, hm_lo, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num <;> linarith

/-- Master eliminator for a single certified normalized edge branch `(1, b_i)` (`b_i ∈ {1, 0}`). -/
theorem subgolden_branch_certified_lt
    {b_i m_lo : ℤ} {certs : Array GroupedCertSigma}
    (hm_gt : boxScaleD < m_lo)
    (hall_meta : certs.toList.all (fun gc ↦ checkGroupedCertMeta gc 1 b_i) = true)
    (hspine :
      SpineProofSigma certs (certs.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2)) 1 b_i
        { m_lo := m_lo, m_hi := 1618035, e_lo := 0, e_hi := 614740,
          h_lo := -2100000, h_hi := 100000, p_lo := -1000000, p_hi := 1000000,
          s_lo := -1618100, s_hi := 1618100 })
    (hcompiled : ∀ (c_idx : Nat) (gc : GroupedCertSigma),
      certs[c_idx]? = some gc →
      ∃ fc : FullCertData, compileFullCert fc = some gc ∧ fc.a_i = 1 ∧ fc.b_i = b_i)
    {P₀ : ℤ[X]} {k : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hMφ : (P₀.map (Int.castRingHom ℂ)).mahlerMeasure < Real.goldenRatio)
    (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0)
    (hedge :
      (P₀.coeff 0 * P₀.coeff k = 1 ∧ P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) = b_i) ∨
      (P₀.coeff 0 * P₀.coeff k = -1 ∧ P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) = -b_i))
    (hm_lo_of_bud :
      intHigherMahlerMeasure 2 P₀ ≤ (30737 : ℝ) / 100000 →
      (m_lo : ℝ) ≤ (boxScaleD : ℝ) * (P₀.map (Int.castRingHom ℂ)).mahlerMeasure) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀ := by
  by_contra hnot_lt
  have hle_gold : intHigherMahlerMeasure 2 P₀ ≤
      intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) := le_of_not_gt hnot_lt
  have hm2_le : intHigherMahlerMeasure 2 P₀ ≤ (30737 : ℝ) / 100000 :=
    hle_gold.trans intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_30737.le
  have hm_lo : (m_lo : ℝ) ≤ (boxScaleD : ℝ) * (P₀.map (Int.castRingHom ℂ)).mahlerMeasure :=
    hm_lo_of_bud hm2_le
  obtain ⟨sys⟩ := blaschke_taylor_and_parseval_system hc0 hcd hM1 hk1 h2k hgap
  -- Choose `a0 < 2` normalizing `(a, b)` to `(1, b_i)` and `b0 < 2` matching endpoint parity:
  have hex_a0 : ∃ a0 : Nat, a0 < 2 ∧
      paritySgn (a0 : ℤ) * (P₀.coeff 0 * P₀.coeff k) = 1 ∧
      paritySgn (a0 : ℤ) * (P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)) = b_i := by
    rcases hedge with ⟨ha1, hb1⟩ | ⟨ham1, hbm1⟩
    · refine ⟨0, by decide, ?_, ?_⟩
      · rw [ha1]; decide
      · rw [hb1]; simp [paritySgn]
    · refine ⟨1, by decide, ?_, ?_⟩
      · rw [ham1]; decide
      · rw [hbm1]; change (-1 : ℤ) * (-b_i) = b_i; ring
  have hex_b0 : ∃ b0 : Nat, b0 < 2 ∧
      paritySgn (b0 : ℤ) = P₀.coeff 0 * P₀.leadingCoeff := by
    have hprod_abs : |P₀.coeff 0 * P₀.leadingCoeff| = 1 := by
      rw [abs_mul, hc0, hcd, mul_one]
    rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp hprod_abs with hp1 | hpm1
    · exact ⟨0, by decide, by rw [hp1]; decide⟩
    · exact ⟨1, by decide, by rw [hpm1]; decide⟩
  obtain ⟨a0, ha0, ha_norm, hb_norm⟩ := hex_a0
  obtain ⟨b0, hb0, hb0_end⟩ := hex_b0
  have hfeas := stateFeasibleSigma_of_analyticSystem hM1 hm2_le ha_norm hb_norm sys
  have hbox := inBox5Sigma_of_subgolden_feasible hm_gt hm_lo hMφ hfeas
  obtain ⟨c_idx, gc, hget_gc, hcert⟩ :=
    SpineProofSigma_sound hall_meta rfl hspine hbox hfeas
      (activeResonantMode_lt_41 P₀.natDegree k a0 b0)
  obtain ⟨fc, hcomp, hfc_a, hfc_b⟩ := hcompiled c_idx gc hget_gc
  exact compileFullCert_sound hcomp hM1 hk1 h2k ha0 hb0
    (by rw [hfc_a]; exact ha_norm) (by rw [hfc_b]; exact hb_norm) hb0_end sys hcert

/-- Reciprocal reflection `P₀ ↦ P₀.reverse` preserves `natDegree`, unit endpoints, `mahlerMeasure`,
`intHigherMahlerMeasure 2`, and the two-sided `k`-gap while swapping `(a, b) ↔ (b, a)`. -/
private lemma reverse_subgolden_symm {P₀ : ℤ[X]} {k : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0) :
    P₀.reverse.natDegree = P₀.natDegree ∧
    |P₀.reverse.coeff 0| = 1 ∧
    |P₀.reverse.leadingCoeff| = 1 ∧
    (P₀.reverse.map (Int.castRingHom ℂ)).mahlerMeasure =
      (P₀.map (Int.castRingHom ℂ)).mahlerMeasure ∧
    intHigherMahlerMeasure 2 P₀.reverse = intHigherMahlerMeasure 2 P₀ ∧
    (∀ i : ℕ, 1 ≤ i → i < k →
      P₀.reverse.coeff i = 0 ∧ P₀.reverse.coeff (P₀.reverse.natDegree - i) = 0) ∧
    P₀.reverse.coeff 0 * P₀.reverse.coeff k =
      P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k) ∧
    P₀.reverse.leadingCoeff * P₀.reverse.coeff (P₀.reverse.natDegree - k) =
      P₀.coeff 0 * P₀.coeff k := by
  set d : ℕ := P₀.natDegree
  have hc0_ne : P₀.coeff 0 ≠ 0 := fun h ↦ by simp [h] at hc0
  have hcd_ne : P₀.leadingCoeff ≠ 0 := fun h ↦ by simp [h] at hcd
  have hdeg_rev : P₀.reverse.natDegree = d := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [Polynomial.coeff_reverse, Polynomial.revAt_eq_self_of_lt hn]
      exact Polynomial.coeff_eq_zero_of_natDegree_lt hn
    · apply Polynomial.le_natDegree_of_ne_zero
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (le_refl d), Nat.sub_self]
      exact hc0_ne
  have hrev_c0 : P₀.reverse.coeff 0 = P₀.leadingCoeff := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (Nat.zero_le d), Nat.sub_zero,
      Polynomial.coeff_natDegree]
  have hrev_lc : P₀.reverse.leadingCoeff = P₀.coeff 0 := by
    rw [← Polynomial.coeff_natDegree, hdeg_rev, Polynomial.coeff_reverse,
      Polynomial.revAt_le (le_refl d), Nat.sub_self]
  have hrev_ck : P₀.reverse.coeff k = P₀.coeff (d - k) := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega : k ≤ d)]
  have hrev_cdk : P₀.reverse.coeff (d - k) = P₀.coeff k := by
    rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega : d - k ≤ d)]
    congr 1; omega
  have hmahler_eq :
      (P₀.reverse.map (Int.castRingHom ℂ)).mahlerMeasure =
        (P₀.map (Int.castRingHom ℂ)).mahlerMeasure := by
    have hinj : Function.Injective (Int.castRingHom ℂ) := RingHom.injective_int _
    have hrev_map : (P₀.reverse).map (Int.castRingHom ℂ) =
        (P₀.map (Int.castRingHom ℂ)).reverse := by
      ext m
      simp [Polynomial.coeff_reverse, Polynomial.natDegree_map_eq_of_injective hinj]
    set p : ℂ[X] := P₀.map (Int.castRingHom ℂ)
    set q : ℂ[X] := (P₀.reverse).map (Int.castRingHom ℂ)
    have hM_pos : 0 < p.mahlerMeasure := zero_lt_one.trans hM1
    have hq_ne : q ≠ 0 := by
      intro h0
      have hc := congr_arg (fun f : ℂ[X] ↦ f.coeff 0) h0
      simp only [q, Polynomial.coeff_map, Polynomial.coeff_zero, hrev_c0] at hc
      exact hcd_ne (hinj (by simpa using hc))
    have hq_pos : 0 < q.mahlerMeasure := Polynomial.mahlerMeasure_pos_of_ne_zero hq_ne
    have hlog_eq : q.logMahlerMeasure = p.logMahlerMeasure := by
      rw [← higherMahlerMeasure_one q, ← higherMahlerMeasure_one p, hrev_map,
        higherMahlerMeasure_reverse]
    rw [← Real.exp_log hq_pos, ← Real.exp_log hM_pos,
      ← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure,
      ← Polynomial.logMahlerMeasure_eq_log_MahlerMeasure, hlog_eq]
  refine ⟨hdeg_rev, by rw [hrev_c0]; exact hcd, by rw [hrev_lc]; exact hc0,
    hmahler_eq, intHigherMahlerMeasure_reverse 2 P₀, ?_, ?_, ?_⟩
  · intro i hi1 hik
    rw [hdeg_rev]
    have h1 : P₀.reverse.coeff i = P₀.coeff (d - i) := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega : i ≤ d)]
    have h2 : P₀.reverse.coeff (d - i) = P₀.coeff i := by
      rw [Polynomial.coeff_reverse, Polynomial.revAt_le (by omega : d - i ≤ d)]
      congr 1; omega
    rw [h1, h2]
    exact ⟨(hgap i hi1 hik).2, (hgap i hi1 hik).1⟩
  · rw [hrev_c0, hrev_ck]
  · rw [hdeg_rev, hrev_lc, hrev_cdk]

/-- Lower window `(1280776 : ℝ) ≤ 10⁶ * M(P₀)` whenever `|a - b| = 1`. -/
private lemma m_lo_B_le_mahlerMeasure {P₀ : ℤ[X]} {k : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0)
    (hdiff1 : |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| = 1) :
    ((1280776 : ℤ) : ℝ) ≤ (boxScaleD : ℝ) * (P₀.map (Int.castRingHom ℂ)).mahlerMeasure := by
  have h17 := (one_add_sqrt_17_div_four_le_mahlerMeasure_of_edge_diff_eq_one
    (by omega) hc0 hcd hM1 hk1 (by omega) hgap hdiff1).1
  have hsqrt : (4123104 : ℝ) / 1000000 ≤ Real.sqrt 17 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  dsimp [boxScaleD]; push_cast; linarith

/-- Master dispatch reducing `intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_of_subgolden_four_le_sum_sq`
to the two certified normalized branches `A2` (`a_i = 1, b_i = 1, m_lo = 1187500`) and
`B` (`a_i = 1, b_i = 0, m_lo = 1280776`). -/
theorem subgolden_four_term_of_certified_branches
    {certsA2 certsB : Array GroupedCertSigma}
    (hmetaA2 : certsA2.toList.all (fun gc ↦ checkGroupedCertMeta gc 1 1) = true)
    (hspineA2 :
      SpineProofSigma certsA2 (certsA2.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2)) 1 1
        { m_lo := 1187500, m_hi := 1618035, e_lo := 0, e_hi := 614740,
          h_lo := -2100000, h_hi := 100000, p_lo := -1000000, p_hi := 1000000,
          s_lo := -1618100, s_hi := 1618100 })
    (hcompA2 : ∀ (c_idx : Nat) (gc : GroupedCertSigma),
      certsA2[c_idx]? = some gc →
      ∃ fc : FullCertData, compileFullCert fc = some gc ∧ fc.a_i = 1 ∧ fc.b_i = 1)
    (hmetaB : certsB.toList.all (fun gc ↦ checkGroupedCertMeta gc 1 0) = true)
    (hspineB :
      SpineProofSigma certsB (certsB.map (fun gc ↦ maxAll41Rhs gc.rhs_41_d2)) 1 0
        { m_lo := 1280776, m_hi := 1618035, e_lo := 0, e_hi := 614740,
          h_lo := -2100000, h_hi := 100000, p_lo := -1000000, p_hi := 1000000,
          s_lo := -1618100, s_hi := 1618100 })
    (hcompB : ∀ (c_idx : Nat) (gc : GroupedCertSigma),
      certsB[c_idx]? = some gc →
      ∃ fc : FullCertData, compileFullCert fc = some gc ∧ fc.a_i = 1 ∧ fc.b_i = 0)
    {P₀ : ℤ[X]} {k : ℕ}
    (hc0 : |P₀.coeff 0| = 1) (hcd : |P₀.leadingCoeff| = 1)
    (hM1 : 1 < (P₀.map (Int.castRingHom ℂ)).mahlerMeasure)
    (hMφ : (P₀.map (Int.castRingHom ℂ)).mahlerMeasure < Real.goldenRatio)
    (hk1 : 1 ≤ k) (h2k : 2 * k < P₀.natDegree)
    (hgap : ∀ i : ℕ, 1 ≤ i → i < k → P₀.coeff i = 0 ∧ P₀.coeff (P₀.natDegree - i) = 0)
    (hdiff : |P₀.coeff 0 * P₀.coeff k - P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)| ≤ 1)
    (hsum : 1 ≤ |P₀.coeff 0 * P₀.coeff k + P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)|) :
    intHigherMahlerMeasure 2 (X ^ 2 - X - 1 : ℤ[X]) < intHigherMahlerMeasure 2 P₀ := by
  set a : ℤ := P₀.coeff 0 * P₀.coeff k
  set b : ℤ := P₀.leadingCoeff * P₀.coeff (P₀.natDegree - k)
  by_cases hsum3 : 3 ≤ |a + b|
  · exact subgolden_subcase_A1 hc0 hcd hM1 hMφ hk1 h2k hgap hdiff hsum3
  · have hdiff_lin : -(1 : ℤ) ≤ a - b ∧ a - b ≤ 1 := abs_le.mp hdiff
    have hsum_le2 : |a + b| ≤ 2 := by omega
    have hsum_lin : -(2 : ℤ) ≤ a + b ∧ a + b ≤ 2 := abs_le.mp hsum_le2
    have hsum_ne0 : a + b ≠ 0 := by
      intro h0
      have : |a + b| = 0 := by rw [h0, abs_zero]
      omega
    have h6 :
        ((a = 1 ∧ b = 1) ∨ (a = -1 ∧ b = -1)) ∨
        ((a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0)) ∨
        ((a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1)) := by
      omega
    rcases h6 with hA2 | hB_dir | hB_rev
    · exact subgolden_branch_certified_lt (by decide) hmetaA2 hspineA2 hcompA2
        hc0 hcd hM1 hMφ hk1 h2k hgap (by simpa [a, b] using hA2)
        (fun hm2_le ↦ by
          have hw := mahler_dilog_lower_window (by omega) hc0 hcd hM1 hm2_le
          dsimp [boxScaleD]; push_cast; linarith)
    · have hdiff1 : |a - b| = 1 := by
        rcases hB_dir with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · simp [ha, hb]
        · simp [ha, hb]
      exact subgolden_branch_certified_lt (by decide) hmetaB hspineB hcompB
        hc0 hcd hM1 hMφ hk1 h2k hgap (by simpa [a, b] using hB_dir)
        (fun _ ↦ m_lo_B_le_mahlerMeasure hc0 hcd hM1 hk1 h2k hgap hdiff1)
    · obtain ⟨hdeg_r, hc0_r, hcd_r, hM_r, hm2_r, hgap_r, ha_r, hb_r⟩ :=
        reverse_subgolden_symm hc0 hcd hM1 hk1 h2k hgap
      rw [← hm2_r]
      have hM1_r : 1 < (P₀.reverse.map (Int.castRingHom ℂ)).mahlerMeasure := by
        rw [hM_r]; exact hM1
      have hMφ_r : (P₀.reverse.map (Int.castRingHom ℂ)).mahlerMeasure < Real.goldenRatio := by
        rw [hM_r]; exact hMφ
      have h2k_r : 2 * k < P₀.reverse.natDegree := by rw [hdeg_r]; exact h2k
      have hB_rev' :
          (P₀.reverse.coeff 0 * P₀.reverse.coeff k = 1 ∧
            P₀.reverse.leadingCoeff * P₀.reverse.coeff (P₀.reverse.natDegree - k) = 0) ∨
          (P₀.reverse.coeff 0 * P₀.reverse.coeff k = -1 ∧
            P₀.reverse.leadingCoeff * P₀.reverse.coeff (P₀.reverse.natDegree - k) = -0) := by
        rw [ha_r, hb_r]
        rcases hB_rev with ⟨ha0, hb1⟩ | ⟨ha0, hbm1⟩
        · dsimp only [a, b] at ha0 hb1; exact Or.inl ⟨hb1, ha0⟩
        · dsimp only [a, b] at ha0 hbm1; exact Or.inr ⟨hbm1, by rw [ha0]; norm_num⟩
      have hdiff1_r :
          |P₀.reverse.coeff 0 * P₀.reverse.coeff k -
            P₀.reverse.leadingCoeff * P₀.reverse.coeff (P₀.reverse.natDegree - k)| = 1 := by
        rw [ha_r, hb_r]
        rcases hB_rev with ⟨ha0, hb1⟩ | ⟨ha0, hbm1⟩
        · dsimp only [a, b] at ha0 hb1; rw [hb1, ha0]; norm_num
        · dsimp only [a, b] at ha0 hbm1; rw [hbm1, ha0]; norm_num
      exact subgolden_branch_certified_lt (by decide) hmetaB hspineB hcompB
        hc0_r hcd_r hM1_r hMφ_r hk1 h2k_r hgap_r hB_rev'
        (fun _ ↦ m_lo_B_le_mahlerMeasure hc0_r hcd_r hM1_r hk1 h2k_r hgap_r hdiff1_r)


end TruthMines.HigherMahlerMeasure
