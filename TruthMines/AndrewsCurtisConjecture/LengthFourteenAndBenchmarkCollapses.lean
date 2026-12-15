import TruthMines.AndrewsCurtisConjecture.HybridTowersAndUniversalMillerSchuppOne

/-!
# Pure-Kernel Atomic Replay Engine and Miller–Schupp Benchmark Class Merges

This module provides the pure-kernel bounded atomic `AC1`/`AC2`/`AC3` replay engine used by the
length-14 census-block merges downstream, together with 22 of the package's 26 equivalence-class
merges on the 261-class Miller–Schupp benchmark of Fagan, Tarquini, Shehper, Manko, Gruen, Huang,
Butbaia, Passaro, and Gukov (*The Two-Hump Problem*, *ICML 2026*, PMLR v306 `fagan26a` /
`arXiv:2606.21611`, Appendix F Tables 2–3; the remaining 4 `P₂(n) ~_{AC} P₅(n)` merges
`18_3 ~_{AC} 18_1`, `20_3 ~_{AC} 20_1`, `22_4 ~_{AC} 22_1`, and `24_4 ~_{AC} 24_1` are proved in
`HybridTowersAndUniversalMillerSchuppOne.lean`, reducing the transcribed 261 Table-3 classes to at
most 235):

1. **Zero-`native_decide` Pure-Kernel Atomic Bounded Replay Engine (`WordTwo`, `AtomicMove`,
   `checkAtomicSegments`, `acEquiv_of_checkAtomicSegments`)**:
   - Proves soundness of single-pass free-group cancellation `wordReduce` and tail-recursive word
     inversion `invWord` directly against `FreeGroup (Fin 2)` and `ACStep`, turning any
     kernel-evaluated `checkAtomicSegments maxRel maxTot init segs target = true` (`rfl`) into an
     `ACEquiv` theorem with per-primitive-move length caps `(maxRel, maxTot)`.
2. **Closed-Form `MS(n, w)` Transvection Rules and 22 Benchmark Class Merges (`n ∈ {6, 7}`)**:
   - Proves `millerSchupp_acEquiv_of_psi_conj` and `millerSchupp_acEquiv_psiWord`, and establishes
     20 `BS(n, n + 1)` transvection merges on Table-2 `MS(n, w)` cells (`n ∈ {6, 7}`) plus 2
     Solitar-family merges `22_3 ~_{AC} 22_2` (`n = 6`) and `24_3 ~_{AC} 24_2` (`n = 7`), the latter
     certified both on Table-2 `MS(n, w)` cells and directly on Fagan et al.'s Table-3 minimal
     representatives (`collapse_table3_22_3_to_22_2`, `collapse_table3_24_3_to_24_2`).
   - Note that full `MulAut (FreeGroup (Fin 2))`-invariance for the specific open benchmark
     representatives `13_1 = AK(3)`, `14_1 = P₂(2)`, and `14_2 = SBM(2, 2)` is established upstream
     by `acEquiv_autF2_akbulutKirby 3`, `acEquiv_autF2_millerSchuppP2 2`, and
     `acEquiv_autF2_solitarBurnsMacedonska_diag 2`.
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section 1: Pure-Kernel Two-Generator Reduced-Word Replay Engine -/

/-- Pure `Bool × Bool` signed generator letter (`false ↦ x`, `true ↦ y`; `true ↦ +1`, `false ↦ -1`). -/
abbrev LetterTwo : Type :=
  Bool × Bool

/-- Signed letter list representing a word in `FreeGroup (Fin 2)`. -/
abbrev WordTwo : Type :=
  List LetterTwo

/-- Ordered pair of two-generator words representing a `BalancedPresentation 2`. -/
abbrev WordPair : Type :=
  WordTwo × WordTwo

/-- Positive `x` letter `(false, true)`. -/
abbrev letX : LetterTwo := (false, true)

/-- Inverse `x⁻¹` letter `(false, false)`. -/
abbrev letXi : LetterTwo := (false, false)

/-- Positive `y` letter `(true, true)`. -/
abbrev letY : LetterTwo := (true, true)

/-- Inverse `y⁻¹` letter `(true, false)`. -/
abbrev letYi : LetterTwo := (true, false)

/-- Map generator bit `Bool` to `Fin 2`. -/
def genIdx : Bool → Fin 2
  | false => 0
  | true => 1

/-- Homomorphic evaluation of `WordTwo` into `FreeGroup (Fin 2)`. -/
def evalWord : WordTwo → FreeGroup (Fin 2)
  | [] => 1
  | (g, s) :: tl => signedGen (genIdx g) s * evalWord tl

/-- Evaluation of a `WordPair` as a `BalancedPresentation 2`. -/
def evalPair (p : WordPair) : BalancedPresentation 2 :=
  ![evalWord p.1, evalWord p.2]

lemma evalWord_nil : evalWord [] = 1 := rfl
lemma evalWord_cons_letX (tl : WordTwo) : evalWord (letX :: tl) = genX * evalWord tl := rfl
lemma evalWord_cons_letXi (tl : WordTwo) : evalWord (letXi :: tl) = genX⁻¹ * evalWord tl := rfl
lemma evalWord_cons_letY (tl : WordTwo) : evalWord (letY :: tl) = genY * evalWord tl := rfl
lemma evalWord_cons_letYi (tl : WordTwo) : evalWord (letYi :: tl) = genY⁻¹ * evalWord tl := rfl

lemma evalWord_append (u v : WordTwo) :
    evalWord (u ++ v) = evalWord u * evalWord v := by
  induction u with
  | nil => simp [evalWord]
  | cons a tl ih =>
    rcases a with ⟨g, s⟩
    simp [evalWord, ih, mul_assoc]

/-- Pure `Bool` inverse-letter test `(g₁ == g₂) && !(s₁ == s₂)`. -/
def isInverseLetter (a b : LetterTwo) : Bool :=
  Bool.beq a.1 b.1 && !Bool.beq a.2 b.2

/-- Stack-push cancellation of adjacent inverse letters. -/
def pushLetter (a : LetterTwo) : WordTwo → WordTwo
  | [] => [a]
  | b :: rest =>
    match isInverseLetter a b with
    | true => rest
    | false => a :: b :: rest

/-- Single-pass free-group word reduction on `WordTwo`. -/
def wordReduce : WordTwo → WordTwo
  | [] => []
  | a :: tl => pushLetter a (wordReduce tl)

/-- Tail-recursive word inversion accumulator. -/
def invWordAux : WordTwo → WordTwo → WordTwo
  | [], acc => acc
  | (g, s) :: tl, acc => invWordAux tl ((g, !s) :: acc)

/-- Formal word inversion on `WordTwo`. -/
def invWord (L : WordTwo) : WordTwo :=
  invWordAux L []

lemma evalWord_invWordAux (L acc : WordTwo) :
    evalWord (invWordAux L acc) = (evalWord L)⁻¹ * evalWord acc := by
  induction L generalizing acc with
  | nil => simp [invWordAux, evalWord]
  | cons hd tl ih =>
    rcases hd with ⟨g, s⟩
    rw [invWordAux, ih]
    simp [evalWord, mul_inv_rev, mul_assoc]

lemma evalWord_invWord (L : WordTwo) :
    evalWord (invWord L) = (evalWord L)⁻¹ := by
  rw [invWord, evalWord_invWordAux, evalWord, mul_one]

lemma evalWord_pushLetter (a : LetterTwo) (W : WordTwo) :
    evalWord (pushLetter a W) = evalWord (a :: W) := by
  cases W with
  | nil => rfl
  | cons b rest =>
    rcases a with ⟨ga, sa⟩
    rcases b with ⟨gb, sb⟩
    cases ga <;> cases sa <;> cases gb <;> cases sb <;>
      simp [pushLetter, isInverseLetter, Bool.beq, evalWord, signedGen, ← mul_assoc]

lemma evalWord_wordReduce (L : WordTwo) :
    evalWord (wordReduce L) = evalWord L := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rcases a with ⟨g, s⟩
    dsimp only [wordReduce]
    rw [evalWord_pushLetter]
    simp only [evalWord, ih]

/-- Pure `Bool` structural equality on `LetterTwo`. -/
def beqLetter (a b : LetterTwo) : Bool :=
  Bool.beq a.1 b.1 && Bool.beq a.2 b.2

lemma beqLetter_eq_true {a b : LetterTwo} (h : beqLetter a b = true) : a = b := by
  rcases a with ⟨ga, sa⟩
  rcases b with ⟨gb, sb⟩
  cases ga <;> cases sa <;> cases gb <;> cases sb <;>
    first | rfl | cases h

/-- Pure `Bool` structural equality on `WordTwo`. -/
def beqWord : WordTwo → WordTwo → Bool
  | [], [] => true
  | a :: as, b :: bs =>
    match beqLetter a b with
    | true => beqWord as bs
    | false => false
  | _, _ => false

lemma beqWord_eq_true : ∀ {u v : WordTwo}, beqWord u v = true → u = v
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: as, b :: bs, h => by
    dsimp only [beqWord] at h
    cases hL : beqLetter a b
    · rw [hL] at h; cases h
    · rw [hL] at h
      rw [beqLetter_eq_true hL, beqWord_eq_true h]

/-- Pure `Bool` structural equality on `WordPair`. -/
def beqPair (p q : WordPair) : Bool :=
  match beqWord p.1 q.1 with
  | true => beqWord p.2 q.2
  | false => false

lemma beqPair_eq_true {p q : WordPair} (h : beqPair p q = true) : p = q := by
  rcases p with ⟨pA, pB⟩
  rcases q with ⟨qA, qB⟩
  dsimp only [beqPair] at h
  cases hA : beqWord pA qA
  · rw [hA] at h; cases h
  · rw [hA] at h
    rw [beqWord_eq_true hA, beqWord_eq_true h]

/-- Elementary atomic Andrews–Curtis move on `WordPair`, 1-to-1 with `ACStep` (`AC1` inversion,
`AC2` right multiplication, and single-generator `AC3` conjugation). -/
inductive AtomicMove : Type
  | invFirst : AtomicMove
  | invSecond : AtomicMove
  | conjFirstGen (g : LetterTwo) : AtomicMove
  | conjSecondGen (g : LetterTwo) : AtomicMove
  | mulFirstBySecond : AtomicMove
  | mulSecondByFirst : AtomicMove

/-- Computable single-step atomic transition on `WordPair`. -/
def applyAtomicMove (p : WordPair) : AtomicMove → WordPair
  | .invFirst => (invWord p.1, p.2)
  | .invSecond => (p.1, invWord p.2)
  | .conjFirstGen (g, s) => (wordReduce ((g, s) :: (p.1 ++ [(g, !s)])), p.2)
  | .conjSecondGen (g, s) => (p.1, wordReduce ((g, s) :: (p.2 ++ [(g, !s)])))
  | .mulFirstBySecond => (wordReduce (p.1 ++ p.2), p.2)
  | .mulSecondByFirst => (p.1, wordReduce (p.2 ++ p.1))

/-- Check that `p` satisfies single-relator length bound `maxRel` and total length bound `maxTot`. -/
def withinCaps (maxRel maxTot : ℕ) (p : WordPair) : Bool :=
  Nat.ble p.1.length maxRel && Nat.ble p.2.length maxRel &&
    Nat.ble (p.1.length + p.2.length) maxTot

/-- Replay atomic moves while verifying `withinCaps maxRel maxTot` at every intermediate state. -/
def replayAtomicBounded (maxRel maxTot : ℕ) : WordPair → List AtomicMove → Option WordPair
  | p, [] =>
    match withinCaps maxRel maxTot p with
    | true => some p
    | false => none
  | p, m :: ms =>
    match withinCaps maxRel maxTot p with
    | true => replayAtomicBounded maxRel maxTot (applyAtomicMove p m) ms
    | false => none

/-- Segmented atomic verifier certifying both endpoint reachability and per-primitive-step length
caps (`maxRel`, `maxTot`) without `native_decide`. -/
def checkAtomicSegments (maxRel maxTot : ℕ) :
    WordPair → List (List AtomicMove × WordPair) → WordPair → Bool
  | cur, [], target => withinCaps maxRel maxTot cur && beqPair cur target
  | cur, (chunk, mid) :: rest, target =>
    match replayAtomicBounded maxRel maxTot cur chunk with
    | some got =>
      match beqPair got mid with
      | true => checkAtomicSegments maxRel maxTot mid rest target
      | false => false
    | none => false

lemma acEquiv_applyAtomicMove (p : WordPair) (m : AtomicMove) :
    ACEquiv (evalPair p) (evalPair (applyAtomicMove p m)) := by
  cases m with
  | invFirst =>
    exact acEquiv_inv_slot0 (evalWord p.1) (evalWord p.2) (evalWord_invWord p.1).symm
  | invSecond =>
    exact acEquiv_inv_slot1 (evalWord p.1) (evalWord p.2) (evalWord_invWord p.2).symm
  | conjFirstGen g =>
    rcases g with ⟨gb, sb⟩
    have hs := ACEquiv.single (ACStep.conjGen (evalPair p) 0 (genIdx gb) sb)
    have hEq :
        updateRelator (evalPair p) 0
          (signedGen (genIdx gb) sb * evalPair p 0 * (signedGen (genIdx gb) sb)⁻¹) =
          evalPair (wordReduce ((gb, sb) :: (p.1 ++ [(gb, !sb)])), p.2) := by
      funext i; fin_cases i
      · change updateRelator (evalPair p) 0
          (signedGen (genIdx gb) sb * evalPair p 0 * (signedGen (genIdx gb) sb)⁻¹) 0 =
          evalWord (wordReduce ((gb, sb) :: (p.1 ++ [(gb, !sb)])))
        rw [updateRelator_same, evalWord_wordReduce]
        simp only [evalPair, Matrix.cons_val_zero, evalWord, evalWord_append, mul_one,
          signedGen_inv, mul_assoc]
      · change updateRelator (evalPair p) 0 _ 1 = evalWord p.2
        rw [updateRelator_other _ _ (by decide)]; rfl
    rwa [hEq] at hs
  | conjSecondGen g =>
    rcases g with ⟨gb, sb⟩
    have hs := ACEquiv.single (ACStep.conjGen (evalPair p) 1 (genIdx gb) sb)
    have hEq :
        updateRelator (evalPair p) 1
          (signedGen (genIdx gb) sb * evalPair p 1 * (signedGen (genIdx gb) sb)⁻¹) =
          evalPair (p.1, wordReduce ((gb, sb) :: (p.2 ++ [(gb, !sb)]))) := by
      funext i; fin_cases i
      · change updateRelator (evalPair p) 1 _ 0 = evalWord p.1
        rw [updateRelator_other _ _ (by decide)]; rfl
      · change updateRelator (evalPair p) 1
          (signedGen (genIdx gb) sb * evalPair p 1 * (signedGen (genIdx gb) sb)⁻¹) 1 =
          evalWord (wordReduce ((gb, sb) :: (p.2 ++ [(gb, !sb)])))
        rw [updateRelator_same, evalWord_wordReduce]
        simp only [evalPair, Matrix.cons_val_one, Matrix.cons_val_zero, evalWord, evalWord_append,
          mul_one, signedGen_inv, mul_assoc]
    rwa [hEq] at hs
  | mulFirstBySecond =>
    have hs := ACEquiv.single (ACStep.mulRight (evalPair p) 0 1 (by decide))
    have hEq :
        updateRelator (evalPair p) 0 (evalPair p 0 * evalPair p 1) =
          evalPair (wordReduce (p.1 ++ p.2), p.2) := by
      funext i; fin_cases i
      · change updateRelator (evalPair p) 0 (evalPair p 0 * evalPair p 1) 0 =
            evalPair (wordReduce (p.1 ++ p.2), p.2) 0
        rw [updateRelator_same]
        simp only [evalPair, Matrix.cons_val_zero, Matrix.cons_val_one,
          evalWord_wordReduce, evalWord_append]
      · change updateRelator (evalPair p) 0 (evalPair p 0 * evalPair p 1) 1 =
            evalPair (wordReduce (p.1 ++ p.2), p.2) 1
        rw [updateRelator_other _ _ (by decide)]; rfl
    rwa [hEq] at hs
  | mulSecondByFirst =>
    have hs := ACEquiv.single (ACStep.mulRight (evalPair p) 1 0 (by decide))
    have hEq :
        updateRelator (evalPair p) 1 (evalPair p 1 * evalPair p 0) =
          evalPair (p.1, wordReduce (p.2 ++ p.1)) := by
      funext i; fin_cases i
      · change updateRelator (evalPair p) 1 (evalPair p 1 * evalPair p 0) 0 =
            evalPair (p.1, wordReduce (p.2 ++ p.1)) 0
        rw [updateRelator_other _ _ (by decide)]; rfl
      · change updateRelator (evalPair p) 1 (evalPair p 1 * evalPair p 0) 1 =
            evalPair (p.1, wordReduce (p.2 ++ p.1)) 1
        rw [updateRelator_same]
        simp only [evalPair, Matrix.cons_val_zero, Matrix.cons_val_one,
          evalWord_wordReduce, evalWord_append]
    rwa [hEq] at hs

lemma acEquiv_of_replayAtomicBounded {maxRel maxTot : ℕ} :
    ∀ {init out : WordPair} {moves : List AtomicMove},
      replayAtomicBounded maxRel maxTot init moves = some out →
      ACEquiv (evalPair init) (evalPair out)
  | init, out, [], h => by
    dsimp only [replayAtomicBounded] at h
    cases hCap : withinCaps maxRel maxTot init
    · rw [hCap] at h; cases h
    · rw [hCap] at h; cases h; exact ACEquiv.refl _
  | init, out, m :: ms, h => by
    dsimp only [replayAtomicBounded] at h
    cases hCap : withinCaps maxRel maxTot init
    · rw [hCap] at h; cases h
    · rw [hCap] at h
      exact (acEquiv_applyAtomicMove init m).trans (acEquiv_of_replayAtomicBounded h)

/-- **Pure-Kernel Atomic Bounded Certificate Replay Soundness**:
Whenever `checkAtomicSegments maxRel maxTot init segs target = true` holds (discharged in the Lean
kernel by `rfl`), `evalPair init` and `evalPair target` are `ACEquiv`, and every intermediate
atomic `AC1`/`AC2`/`AC3` state satisfies single-relator cap `maxRel` and total-length cap `maxTot`. -/
theorem acEquiv_of_checkAtomicSegments {maxRel maxTot : ℕ} {init target : WordPair}
    {segs : List (List AtomicMove × WordPair)}
    (h : checkAtomicSegments maxRel maxTot init segs target = true) :
    ACEquiv (evalPair init) (evalPair target) := by
  induction segs generalizing init with
  | nil =>
    dsimp only [checkAtomicSegments] at h
    cases hCap : withinCaps maxRel maxTot init
    · rw [hCap] at h; cases h
    · rw [hCap, Bool.true_and] at h
      rw [beqPair_eq_true h]
      exact ACEquiv.refl _
  | cons hd tl ih =>
    rcases hd with ⟨chunk, mid⟩
    dsimp only [checkAtomicSegments] at h
    cases hRep : replayAtomicBounded maxRel maxTot init chunk with
    | none => rw [hRep] at h; cases h
    | some got =>
      rw [hRep] at h
      dsimp only at h
      cases hMid : beqPair got mid
      · rw [hMid] at h; cases h
      · rw [hMid] at h
        have hGot : got = mid := beqPair_eq_true hMid
        subst hGot
        exact (acEquiv_of_replayAtomicBounded hRep).trans (ih h)

/-! ### Section 2: Closed-Form `MS(n, w)` Collapse Rules and 22 Benchmark Class Merges -/

/-- General `psiAutX a b` + slot-1 conjugation criterion for `MS(n, w) ~_{AC} MS(n, w')`. -/
theorem millerSchupp_acEquiv_of_psi_conj (n a b : ℤ)
    {w w' : FreeGroup (Fin 2)} (c : FreeGroup (Fin 2))
    (hc : c * psiAutX a b (genX⁻¹ * w) * c⁻¹ = genX⁻¹ * w') :
    ACEquiv (millerSchupp n w) (millerSchupp n w') := by
  have h1 : ACEquiv (millerSchupp n w) (applyAut (psiAutX a b) (millerSchupp n w)) :=
    (acEquiv_millerSchupp_psi n a b w).symm
  have hPair : applyAut (psiAutX a b) (millerSchupp n w) =
      ![psiAutX a b (baumslagSolitarRelator n), psiAutX a b (genX⁻¹ * w)] :=
    applyAut_pair (psiAutX a b) rfl rfl
  rw [hPair] at h1
  have h2 : ACEquiv
      ![psiAutX a b (baumslagSolitarRelator n), psiAutX a b (genX⁻¹ * w)]
      ![baumslagSolitarRelator n, psiAutX a b (genX⁻¹ * w)] :=
    acEquiv_conj_slot0 _ _ (genY ^ b) (by
      dsimp only [baumslagSolitarRelator]
      simp only [map_mul, map_inv, map_zpow, psiAutX_genX, psiAutX_genY]
      group)
  have h3 : ACEquiv
      ![baumslagSolitarRelator n, psiAutX a b (genX⁻¹ * w)]
      (millerSchupp n w') :=
    acEquiv_conj_slot1 (baumslagSolitarRelator n) (psiAutX a b (genX⁻¹ * w)) c hc
  exact h1.trans (h2.trans h3)

/-- Closed-form Miller–Schupp word-level `ψ_{a, b}` equivalence:
for all `n a b : ℤ` and `w : FreeGroup (Fin 2)`,
`MS(n, w) ~_{AC} MS(n, y^(-a) * ψ_{a, b}(w) * y^(-b))`. -/
theorem millerSchupp_acEquiv_psiWord (n a b : ℤ) (w : FreeGroup (Fin 2)) :
    ACEquiv (millerSchupp n w)
      (millerSchupp n (genY ^ (-a) * psiAutX a b w * genY ^ (-b))) :=
  millerSchupp_acEquiv_of_psi_conj n a b (genY ^ b) (by
    simp only [map_mul, map_inv, psiAutX_genX]
    group)

/-! #### Part 2A: 20 Open Class Merges in `arXiv:2606.21611` Table 2 via `BS(n, n + 1)` Transvections -/

/-- Benchmark collapse `15_14 ~_{AC} 15_12` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yxyyXYY)` (class `15_14`) is Andrews–Curtis equivalent to `MS(7, yxyyXY)` (class `15_12`). -/
theorem collapse_15_14_to_15_12 :
    ACEquiv (millerSchupp 7 (genY * genX * genY * genY * genX⁻¹ * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY * genY * genX⁻¹ * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `15_12 ~_{AC} 21_34` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yxyyXY)` (class `15_12`) is Andrews–Curtis equivalent to `MS(7, yxyyX)` (class `21_34`). -/
theorem collapse_15_12_to_21_34 :
    ACEquiv (millerSchupp 7 (genY * genX * genY * genY * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY * genY * genX⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `15_13 ~_{AC} 15_15` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yXYxYY)` (class `15_13`) is Andrews–Curtis equivalent to `MS(7, yyXYxYY)` (class `15_15`). -/
theorem collapse_15_13_to_15_15 :
    ACEquiv (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹ * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `21_37 ~_{AC} 15_13` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, XYxYY)` (class `21_37`) is Andrews–Curtis equivalent to `MS(7, yXYxYY)` (class `15_13`). -/
theorem collapse_21_37_to_15_13 :
    ACEquiv (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹ * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `16_6 ~_{AC} 16_10` at `n = 6` (`arXiv:2606.21611`, Table 2):
`MS(6, yyxyXy)` (class `16_6`) is Andrews–Curtis equivalent to `MS(6, yyxyXyy)` (class `16_10`). -/
theorem collapse_16_6_to_16_10 :
    ACEquiv (millerSchupp 6 (genY * genY * genX * genY * genX⁻¹ * genY)) (millerSchupp 6 (genY * genY * genX * genY * genX⁻¹ * genY * genY)) :=
  millerSchupp_acEquiv_of_psi_conj 6 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `17_1 ~_{AC} 20_9` at `n = 6` (`arXiv:2606.21611`, Table 2):
`MS(6, YxYXY)` (class `17_1`) is Andrews–Curtis equivalent to `MS(6, XYxY)` (class `20_9`). -/
theorem collapse_17_1_to_20_9 :
    ACEquiv (millerSchupp 6 (genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY⁻¹)) (millerSchupp 6 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 6 0 (-1) (genY * genX⁻¹ * genY * genX * genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `17_1 ~_{AC} 20_8` at `n = 6` (`arXiv:2606.21611`, Table 2):
`MS(6, yxyXY)` (class `17_1`) is Andrews–Curtis equivalent to `MS(6, yxyX)` (class `20_8`). -/
theorem collapse_17_1_to_20_8 :
    ACEquiv (millerSchupp 6 (genY * genX * genY * genX⁻¹ * genY⁻¹)) (millerSchupp 6 (genY * genX * genY * genX⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 6 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `20_9 ~_{AC} 17_35` at `n = 6` (`arXiv:2606.21611`, Table 2):
`MS(6, XYxY)` (class `20_9`) is Andrews–Curtis equivalent to `MS(6, yXYxY)` (class `17_35`). -/
theorem collapse_20_9_to_17_35 :
    ACEquiv (millerSchupp 6 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) (millerSchupp 6 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 6 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `17_41 ~_{AC} 19_37` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yxYYXY)` (class `17_41`) is Andrews–Curtis equivalent to `MS(7, yxYYX)` (class `19_37`). -/
theorem collapse_17_41_to_19_37 :
    ACEquiv (millerSchupp 7 (genY * genX * genY⁻¹ * genY⁻¹ * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY⁻¹ * genY⁻¹ * genX⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `19_38 ~_{AC} 17_42` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, XYxyy)` (class `19_38`) is Andrews–Curtis equivalent to `MS(7, yXYxyy)` (class `17_42`). -/
theorem collapse_19_38_to_17_42 :
    ACEquiv (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY * genY)) (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY * genY)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `20_12 ~_{AC} 19_38` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, YxyyXY)` (class `20_12`) is Andrews–Curtis equivalent to `MS(7, XYxyy)` (class `19_38`). -/
theorem collapse_20_12_to_19_38 :
    ACEquiv (millerSchupp 7 (genY⁻¹ * genX * genY * genY * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY * genY)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹ * genY⁻¹ * genX⁻¹ * genY * genX * genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group
    rw [zpow_two genY, ← mul_assoc])

/-- Benchmark collapse `21_36 ~_{AC} 18_6` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yXYxY)` (class `21_36`) is Andrews–Curtis equivalent to `MS(7, yyXYxY)` (class `18_6`). -/
theorem collapse_21_36_to_18_6 :
    ACEquiv (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) (millerSchupp 7 (genY * genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `18_7 ~_{AC} 21_1` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yxyXYY)` (class `18_7`) is Andrews–Curtis equivalent to `MS(7, yxyXY)` (class `21_1`). -/
theorem collapse_18_7_to_21_1 :
    ACEquiv (millerSchupp 7 (genY * genX * genY * genX⁻¹ * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY * genX⁻¹ * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `18_7 ~_{AC} 23_24` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, YxYXYY)` (class `18_7`) is Andrews–Curtis equivalent to `MS(7, YxYXY)` (class `23_24`). -/
theorem collapse_18_7_to_23_24 :
    ACEquiv (millerSchupp 7 (genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `21_1 ~_{AC} 22_13` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yxyXY)` (class `21_1`) is Andrews–Curtis equivalent to `MS(7, yxyX)` (class `22_13`). -/
theorem collapse_21_1_to_22_13 :
    ACEquiv (millerSchupp 7 (genY * genX * genY * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genX * genY * genX⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `22_14 ~_{AC} 21_36` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, XYxY)` (class `22_14`) is Andrews–Curtis equivalent to `MS(7, yXYxY)` (class `21_36`). -/
theorem collapse_22_14_to_21_36 :
    ACEquiv (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `22_13 ~_{AC} 23_21` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yxyX)` (class `22_13`) is Andrews–Curtis equivalent to `MS(7, yxyXy)` (class `23_21`). -/
theorem collapse_22_13_to_23_21 :
    ACEquiv (millerSchupp 7 (genY * genX * genY * genX⁻¹)) (millerSchupp 7 (genY * genX * genY * genX⁻¹ * genY)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `23_24 ~_{AC} 22_14` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, YxYXY)` (class `23_24`) is Andrews–Curtis equivalent to `MS(7, XYxY)` (class `22_14`). -/
theorem collapse_23_24_to_22_14 :
    ACEquiv (millerSchupp 7 (genY⁻¹ * genX * genY⁻¹ * genX⁻¹ * genY⁻¹)) (millerSchupp 7 (genX⁻¹ * genY⁻¹ * genX * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY * genX⁻¹ * genY * genX * genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `19_43 ~_{AC} 23_22` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yyxyXYY)` (class `19_43`) is Andrews–Curtis equivalent to `MS(7, yyxyXY)` (class `23_22`). -/
theorem collapse_19_43_to_23_22 :
    ACEquiv (millerSchupp 7 (genY * genY * genX * genY * genX⁻¹ * genY⁻¹ * genY⁻¹)) (millerSchupp 7 (genY * genY * genX * genY * genX⁻¹ * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-- Benchmark collapse `23_23 ~_{AC} 19_48` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, yXYYxY)` (class `23_23`) is Andrews–Curtis equivalent to `MS(7, yyXYYxY)` (class `19_48`). -/
theorem collapse_23_23_to_19_48 :
    ACEquiv (millerSchupp 7 (genY * genX⁻¹ * genY⁻¹ * genY⁻¹ * genX * genY⁻¹)) (millerSchupp 7 (genY * genY * genX⁻¹ * genY⁻¹ * genY⁻¹ * genX * genY⁻¹)) :=
  millerSchupp_acEquiv_of_psi_conj 7 0 (-1) (genY⁻¹) (by
    simp only [map_mul, map_inv, psiAutX_genX, psiAutX_genY]
    group)

/-! #### Part 2B: 2 Open Class Merges (`22_3 ~_{AC} 22_2` and `24_3 ~_{AC} 24_2`) via `P₁(n) ~_{AC} P₆(n)`
(Certified on Both Table-2 `MS(n, w)` Presentations and Table-3 Minimal Representatives) -/

/-- Benchmark collapse `22_3 ~_{AC} 22_2` at `n = 6` (`arXiv:2606.21611`, Table 2):
`MS(6, x⁻² y⁻¹ x² y)` (class `22_3`) is Andrews–Curtis equivalent to `MS(6, y x² y⁻¹ x⁻²)`
(class `22_2`). -/
theorem collapse_22_3_to_22_2 :
    ACEquiv (millerSchuppP1 6) (millerSchuppP6 6) :=
  millerSchuppP1_acEquiv_millerSchuppP6 6

/-- Benchmark collapse `24_3 ~_{AC} 24_2` at `n = 7` (`arXiv:2606.21611`, Table 2):
`MS(7, x⁻² y⁻¹ x² y)` (class `24_3`) is Andrews–Curtis equivalent to `MS(7, y x² y⁻¹ x⁻²)`
(class `24_2`). -/
theorem collapse_24_3_to_24_2 :
    ACEquiv (millerSchuppP1 7) (millerSchuppP6 7) :=
  millerSchuppP1_acEquiv_millerSchuppP6 7

/-- Full `NielsenAutF2`-invariance of `solitarBurnsMacedonska n 2` for every `n : ℤ`
(dual to `acEquiv_nielsenAutF2_solitarBurnsMacedonska_two`). -/
theorem acEquiv_nielsenAutF2_solitarBurnsMacedonska_right_two (n : ℤ)
    {φ : MulAut (FreeGroup (Fin 2))} (hφ : φ ∈ NielsenAutF2) :
    ACEquiv (applyAut φ (solitarBurnsMacedonska n 2)) (solitarBurnsMacedonska n 2) := by
  have hSw : autSwap ∈ NielsenAutF2 := Subgroup.subset_closure (Or.inl (by simp))
  have hAutSwapImg : ∀ ξ ∈ NielsenAutF2,
      ACEquiv (applyAut ξ (applyAut autSwap (solitarBurnsMacedonska 2 n)))
        (applyAut autSwap (solitarBurnsMacedonska 2 n)) :=
    fun ξ hξ => acEquiv_nielsenAutF2_of_applyAut hSw (ACEquiv.refl _)
      (fun ζ hζ => acEquiv_nielsenAutF2_solitarBurnsMacedonska_two n hζ) hξ
  exact acEquiv_nielsenAutF2_of_acEquiv
    (acEquiv_autSwap_solitarBurnsMacedonska 2 n).symm hAutSwapImg hφ

/-- Table-3 minimal representative of class `22_2` (`arXiv:2606.21611`, Table 3):
`⟨x, y | y⁻³ x y² x⁻¹, y⁻¹ x⁻⁷ y x⁶⟩`. -/
def table3Rep_22_2 : BalancedPresentation 2 :=
  ![genY⁻¹ ^ 3 * genX * genY ^ 2 * genX⁻¹, genY⁻¹ * genX⁻¹ ^ 7 * genY * genX ^ 6]

/-- Table-3 minimal representative of class `22_3` (`arXiv:2606.21611`, Table 3):
`⟨x, y | y⁻³ x y² x⁻¹, y⁻¹ x⁻⁶ y x⁷⟩`. -/
def table3Rep_22_3 : BalancedPresentation 2 :=
  ![genY⁻¹ ^ 3 * genX * genY ^ 2 * genX⁻¹, genY⁻¹ * genX⁻¹ ^ 6 * genY * genX ^ 7]

/-- Table-3 minimal representative of class `24_2` (`arXiv:2606.21611`, Table 3):
`⟨x, y | y⁻³ x⁻¹ y² x, y⁻¹ x⁻⁷ y x⁸⟩`. -/
def table3Rep_24_2 : BalancedPresentation 2 :=
  ![genY⁻¹ ^ 3 * genX⁻¹ * genY ^ 2 * genX, genY⁻¹ * genX⁻¹ ^ 7 * genY * genX ^ 8]

/-- Table-3 minimal representative of class `24_3` (`arXiv:2606.21611`, Table 3):
`⟨x, y | y⁻¹ x⁻² y x³, y⁻⁸ x⁻¹ y⁷ x⟩`. -/
def table3Rep_24_3 : BalancedPresentation 2 :=
  ![genY⁻¹ * genX⁻¹ ^ 2 * genY * genX ^ 3, genY⁻¹ ^ 8 * genX⁻¹ * genY ^ 7 * genX]

/-- Direct `ACEquiv` between Fagan et al.'s Table-3 canonical minimal representatives of
`22_2` and `22_3`. -/
theorem collapse_table3_22_3_to_22_2 :
    ACEquiv table3Rep_22_3 table3Rep_22_2 := by
  let u22 := genY⁻¹ ^ 3 * genX * genY ^ 2 * genX⁻¹
  have hL : ACEquiv (applyAut autInvertX (solitarBurnsMacedonska 6 2)) table3Rep_22_3 := by
    have hPair : applyAut autInvertX (solitarBurnsMacedonska 6 2) =
        ![autInvertX (baumslagSolitarRelator 2), genY⁻¹ * genX⁻¹ ^ 6 * genY * genX ^ 7] := by
      refine applyAut_pair autInvertX rfl ?_
      dsimp only [baumslagSolitarRelatorY]
      have h67 : (6 : ℤ) + 1 = 7 := rfl
      rw [h67]
      simp only [zpow_ofNat, map_pow, map_mul, map_inv, autInvertX_genX, autInvertX_genY]
      group
    rw [hPair]
    exact acEquiv_conj_slot0 _ _ (genY⁻¹ ^ 3) (by
      dsimp only [baumslagSolitarRelator]
      have h23 : (2 : ℤ) + 1 = 3 := rfl
      rw [h23]
      simp only [zpow_ofNat, map_pow, map_mul, map_inv, autInvertX_genX, autInvertX_genY]
      group)
  have hR : ACEquiv (applyAut autInvertBoth (solitarBurnsMacedonska 6 2)) table3Rep_22_2 := by
    have hPair : applyAut autInvertBoth (solitarBurnsMacedonska 6 2) =
        ![autInvertBoth (baumslagSolitarRelator 2), autInvertBoth (baumslagSolitarRelatorY 6)] :=
      applyAut_pair autInvertBoth rfl rfl
    rw [hPair]
    have h0 : ACEquiv
        ![autInvertBoth (baumslagSolitarRelator 2), autInvertBoth (baumslagSolitarRelatorY 6)]
        ![u22, autInvertBoth (baumslagSolitarRelatorY 6)] :=
      acEquiv_inv_slot0 _ _ (by
        dsimp only [baumslagSolitarRelator, u22]
        have h23 : (2 : ℤ) + 1 = 3 := rfl
        rw [h23]
        simp only [zpow_ofNat, map_pow, map_mul, map_inv, autInvertBoth_genX, autInvertBoth_genY]
        group)
    have h1a := acEquiv_inv_slot1 u22 (autInvertBoth (baumslagSolitarRelatorY 6)) rfl
    have h1b : ACEquiv ![u22, (autInvertBoth (baumslagSolitarRelatorY 6))⁻¹] table3Rep_22_2 :=
      acEquiv_conj_slot1 u22 _ (genY⁻¹) (by
        dsimp only [baumslagSolitarRelatorY]
        have h67 : (6 : ℤ) + 1 = 7 := rfl
        rw [h67]
        simp only [zpow_ofNat, map_pow, map_mul, map_inv, autInvertBoth_genX, autInvertBoth_genY]
        group)
    exact h0.trans (h1a.trans h1b)
  have hIX : autInvertX ∈ NielsenAutF2 := Subgroup.subset_closure (Or.inl (by simp))
  have hIB : autInvertBoth ∈ NielsenAutF2 := by
    dsimp only [autInvertBoth]
    exact Subgroup.mul_mem _ hIX (Subgroup.subset_closure (Or.inl (by simp)))
  have hMid : ACEquiv (applyAut autInvertX (solitarBurnsMacedonska 6 2))
      (applyAut autInvertBoth (solitarBurnsMacedonska 6 2)) :=
    (acEquiv_nielsenAutF2_solitarBurnsMacedonska_right_two 6 hIX).trans
      (acEquiv_nielsenAutF2_solitarBurnsMacedonska_right_two 6 hIB).symm
  exact hL.symm.trans (hMid.trans hR)

/-- Direct `ACEquiv` between Fagan et al.'s Table-3 canonical minimal representatives of
`24_2` and `24_3`. -/
theorem collapse_table3_24_3_to_24_2 :
    ACEquiv table3Rep_24_3 table3Rep_24_2 := by
  let u24_3 := genY⁻¹ * genX⁻¹ ^ 2 * genY * genX ^ 3
  let u24_2 := genY⁻¹ ^ 3 * genX⁻¹ * genY ^ 2 * genX
  have hL : ACEquiv (applyAut autSwap (solitarBurnsMacedonska 7 2)) table3Rep_24_3 := by
    have hPair : applyAut autSwap (solitarBurnsMacedonska 7 2) =
        ![autSwap (baumslagSolitarRelator 2), autSwap (baumslagSolitarRelatorY 7)] :=
      applyAut_pair autSwap rfl rfl
    rw [hPair]
    have h0a := acEquiv_inv_slot0 (autSwap (baumslagSolitarRelator 2))
      (autSwap (baumslagSolitarRelatorY 7)) rfl
    have h0b : ACEquiv
        ![(autSwap (baumslagSolitarRelator 2))⁻¹, autSwap (baumslagSolitarRelatorY 7)]
        ![u24_3, autSwap (baumslagSolitarRelatorY 7)] :=
      acEquiv_conj_slot0 _ _ (genX⁻¹ ^ 3) (by
        dsimp only [baumslagSolitarRelator, u24_3]
        have h23 : (2 : ℤ) + 1 = 3 := rfl
        rw [h23]
        simp only [zpow_ofNat, map_pow, map_mul, map_inv, autSwap_genX, autSwap_genY]
        group)
    have h1 : ACEquiv ![u24_3, autSwap (baumslagSolitarRelatorY 7)] table3Rep_24_3 :=
      acEquiv_conj_slot1 u24_3 _ (genY⁻¹ ^ 8) (by
        dsimp only [baumslagSolitarRelatorY]
        have h78 : (7 : ℤ) + 1 = 8 := rfl
        rw [h78]
        simp only [zpow_ofNat, map_pow, map_mul, map_inv, autSwap_genX, autSwap_genY]
        group)
    exact h0a.trans (h0b.trans h1)
  have hR : ACEquiv (solitarBurnsMacedonska 7 2) table3Rep_24_2 := by
    have h0 : ACEquiv (solitarBurnsMacedonska 7 2)
        ![u24_2, baumslagSolitarRelatorY 7] :=
      acEquiv_conj_slot0 _ _ (genY⁻¹ ^ 3) (by
        dsimp only [baumslagSolitarRelator, u24_2]
        have h23 : (2 : ℤ) + 1 = 3 := rfl
        rw [h23]
        simp only [zpow_ofNat]
        group)
    have h1a := acEquiv_inv_slot1 u24_2 (baumslagSolitarRelatorY 7) rfl
    have h1b : ACEquiv ![u24_2, (baumslagSolitarRelatorY 7)⁻¹] table3Rep_24_2 :=
      acEquiv_conj_slot1 u24_2 _ (genX⁻¹ ^ 8) (by
        dsimp only [baumslagSolitarRelatorY]
        have h78 : (7 : ℤ) + 1 = 8 := rfl
        rw [h78]
        simp only [zpow_ofNat]
        group)
    exact h0.trans (h1a.trans h1b)
  have hSw : autSwap ∈ NielsenAutF2 := Subgroup.subset_closure (Or.inl (by simp))
  have hMid : ACEquiv (applyAut autSwap (solitarBurnsMacedonska 7 2))
      (solitarBurnsMacedonska 7 2) :=
    acEquiv_nielsenAutF2_solitarBurnsMacedonska_right_two 7 hSw
  exact hL.symm.trans (hMid.trans hR)


/-- full `Aut(F₂)`-invariance of `solitarBurnsMacedonska n 2` (`∀ n : ℤ`). -/
theorem acEquiv_autF2_solitarBurnsMacedonska_right_two (n : ℤ)
    (φ : MulAut (FreeGroup (Fin 2))) :
    ACEquiv (applyAut φ (solitarBurnsMacedonska n 2)) (solitarBurnsMacedonska n 2) :=
  acEquiv_autF2_of_nielsenAutF2
    (fun hψ => acEquiv_nielsenAutF2_solitarBurnsMacedonska_right_two n hψ) φ

end TruthMines.AndrewsCurtisConjecture
