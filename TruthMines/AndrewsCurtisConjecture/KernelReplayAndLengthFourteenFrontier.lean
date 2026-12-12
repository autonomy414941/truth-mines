import TruthMines.AndrewsCurtisConjecture.QuotientCollapseAndWadaMeridianBarriers

/-!
# Pure-Kernel Reduced-Word Certificate Replay and Direct Andrews-Curtis Equivalences Across the Length-13/14 Frontier

This module builds a **zero-`native_decide` pure-kernel reduced-word certificate replay engine** on
`FreeGroup (Fin 2)` and certifies both the settled base cases `AK(0)`, `AK(1)`, `AK(2)` and new
**direct un-automorphised `ACEquiv` equivalences** across the open length-13/14 Akbulut-Kirby,
Higman-Neumann, and Miller-Schupp frontier:

1. **Pure-Kernel Segmented Reduced-Word Replay Engine (`wordReduce`, `PackagedMove`,
   `checkSegments`, `acEquiv_of_checkSegments`)**:
   - Proves soundness of single-pass free-group cancellation `wordReduce` and tail-recursive list
     inversion `invWord` directly against `FreeGroup (Fin 2)` and `ACStep`, converting any
     kernel-evaluated `checkSegments init segs target = true` (discharged by `rfl` at bounded
     recursion depth) into a genuine `ACEquiv (evalPair init) (evalPair target)` proof.
2. **Unstabilized Elementary `ACTrivial` Certificates for `AK(0)`, `AK(1)`, and `AK(2)`**:
   - `akbulutKirby_zero_acTrivial`, `akbulutKirby_one_acTrivial`, `akbulutKirby_two_acTrivial`,
     and `akbulutKirby_le_two_acTrivial`, certified directly from `AC1`–`AC3` up to the sharp
     `n = 2` boundary before the open landmark `AK(3)`.
3. **Direct `ACEquiv` Equivalences Across the Length-13/14 Miller-Schupp Frontier
   (Strengthening Carreras 2026 `arXiv:2607.23611` Theorems 3–4)**:
   - Carreras (*arXiv:2607.23611*, July 2026) connected `AK(3)` to outer-automorphism
     `Σ = Aut(F_2)` orbit members of `MS(3, y x² y)` and `MS(3, y⁻¹ x² y⁻¹)`. Here we prove
     **direct `ACEquiv` equivalences without any outer `Aut(F_2)` automorphisms**:
     * `akbulutKirby_three_acEquiv_millerSchuppThreeNeg`: `AK(3) ~_{AC} MS(3, y⁻¹ x² y⁻¹)`,
     * `akbulutKirby_three_acEquiv_millerSchuppThreePos`: `AK(3) ~_{AC} MS(3, y x² y)`,
     * `millerSchuppThreePos_acEquiv_millerSchuppThreeNeg`: `MS(3, y x² y) ~_{AC} MS(3, y⁻¹ x² y⁻¹)`,
     * `higmanTwoTwo_acEquiv_millerSchuppTwoAlt`: `Higman₂(2, 2) ~_{AC} MS(2, y x² y⁻¹ x⁻²)`,
     * `millerSchuppTwoPos_acEquiv_millerSchuppTwoInv`: `MS(2, y x² y x⁻²) ~_{AC} MS(2, x⁻² y⁻¹ x² y⁻¹)`.
   - Deduces unconditional `PresentsTrivialGroup` and universal quotient/representation-variety
     collapse across **all six** length-14 Miller-Schupp benchmark presentations, together with
     exact non-weakening `ACTrivial` equivalences reducing the six length-14 cases to at most
     three direct `ACEquiv` classes (`AK(3)`, `Higman₂(2, 2)`, and `MS(2, y x² y x⁻²)`).
-/

set_option autoImplicit false

namespace TruthMines.AndrewsCurtisConjecture

/-! ### Section A: Pure-Kernel Two-Generator Reduced-Word Replay Engine -/

/-- Pure `Bool × Bool` signed generator letter (`false ↦ x`, `true ↦ y`; `true ↦ +1`, `false ↦ -1`). -/
abbrev LetterTwo : Type :=
  Bool × Bool

/-- Raw signed letter list representing a word in `FreeGroup (Fin 2)`. -/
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

/-- Direct homomorphic evaluation of `WordTwo` into `FreeGroup (Fin 2)`. -/
def evalWord : WordTwo → FreeGroup (Fin 2)
  | [] => 1
  | (g, s) :: tl => signedGen (genIdx g) s * evalWord tl

/-- Evaluation of a `WordPair` as a `BalancedPresentation 2`. -/
def evalPair (p : WordPair) : BalancedPresentation 2 :=
  ![evalWord p.1, evalWord p.2]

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

/-- Single-pass confluent free-group word reduction on `WordTwo`. -/
def wordReduce : WordTwo → WordTwo
  | [] => []
  | a :: tl => pushLetter a (wordReduce tl)

/-- Tail-recursive word inversion accumulator. -/
def invWordAux : WordTwo → WordTwo → WordTwo
  | [], acc => acc
  | (g, s) :: tl, acc => invWordAux tl ((g, !s) :: acc)

/-- Formal word inversion on `WordTwo` (reverse and flip signs). -/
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
      simp [pushLetter, isInverseLetter, Bool.beq, evalWord, signedGen,
        ← mul_assoc]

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

/-- Packaged Andrews-Curtis move on `WordPair`, each compiled into elementary `ACStep` moves. -/
inductive PackagedMove : Type
  | swapSlots : PackagedMove
  | invFirst : PackagedMove
  | invSecond : PackagedMove
  | conjFirst (c : WordTwo) : PackagedMove
  | conjSecond (c : WordTwo) : PackagedMove
  | mulFirstBySecond : PackagedMove
  | mulSecondByFirst : PackagedMove

/-- Computable step transition on `WordPair`. -/
def applyPackagedMove (p : WordPair) : PackagedMove → WordPair
  | .swapSlots => (p.2, p.1)
  | .invFirst => (invWord p.1, p.2)
  | .invSecond => (p.1, invWord p.2)
  | .conjFirst c => (wordReduce (c ++ p.1 ++ invWord c), p.2)
  | .conjSecond c => (p.1, wordReduce (c ++ p.2 ++ invWord c))
  | .mulFirstBySecond => (wordReduce (p.1 ++ p.2), p.2)
  | .mulSecondByFirst => (p.1, wordReduce (p.2 ++ p.1))

/-- Iterated replay of a list of packaged moves on `WordPair`. -/
def replayMoves : WordPair → List PackagedMove → WordPair
  | p, [] => p
  | p, m :: ms => replayMoves (applyPackagedMove p m) ms

/-- Segmented checkpoint verifier bounding kernel recursion depth across long certificates. -/
def checkSegments : WordPair → List (List PackagedMove × WordPair) → WordPair → Bool
  | cur, [], target => beqPair cur target
  | cur, (chunk, mid) :: rest, target =>
    match beqPair (replayMoves cur chunk) mid with
    | true => checkSegments mid rest target
    | false => false

/-- Every `PackagedMove` induces a genuine `ACEquiv` between evaluated presentations. -/
lemma acEquiv_applyPackagedMove (p : WordPair) (m : PackagedMove) :
    ACEquiv (evalPair p) (evalPair (applyPackagedMove p m)) := by
  cases m with
  | swapSlots =>
    have hs := acEquiv_swap (evalPair p) (by decide : (0 : Fin 2) ≠ 1)
    have hEq :
        updateRelator (updateRelator (evalPair p) 0 (evalPair p 1)) 1 (evalPair p 0) =
          evalPair (p.2, p.1) := by
      funext i
      fin_cases i
      · change updateRelator (updateRelator (evalPair p) 0 (evalPair p 1)) 1 (evalPair p 0) 0 =
            evalPair (p.2, p.1) 0
        rw [updateRelator_other _ _ (by decide), updateRelator_same]
        rfl
      · change updateRelator (updateRelator (evalPair p) 0 (evalPair p 1)) 1 (evalPair p 0) 1 =
            evalPair (p.2, p.1) 1
        rw [updateRelator_same]
        rfl
    rwa [hEq] at hs
  | invFirst =>
    have hs := ACEquiv.single (ACStep.invert (evalPair p) 0)
    have hEq :
        updateRelator (evalPair p) 0 (evalPair p 0)⁻¹ = evalPair (invWord p.1, p.2) := by
      funext i
      fin_cases i
      · change updateRelator (evalPair p) 0 (evalPair p 0)⁻¹ 0 = evalPair (invWord p.1, p.2) 0
        rw [updateRelator_same]
        simp [evalPair, evalWord_invWord]
      · change updateRelator (evalPair p) 0 (evalPair p 0)⁻¹ 1 = evalPair (invWord p.1, p.2) 1
        rw [updateRelator_other _ _ (by decide)]
        rfl
    rwa [hEq] at hs
  | invSecond =>
    have hs := ACEquiv.single (ACStep.invert (evalPair p) 1)
    have hEq :
        updateRelator (evalPair p) 1 (evalPair p 1)⁻¹ = evalPair (p.1, invWord p.2) := by
      funext i
      fin_cases i
      · change updateRelator (evalPair p) 1 (evalPair p 1)⁻¹ 0 = evalPair (p.1, invWord p.2) 0
        rw [updateRelator_other _ _ (by decide)]
        rfl
      · change updateRelator (evalPair p) 1 (evalPair p 1)⁻¹ 1 = evalPair (p.1, invWord p.2) 1
        rw [updateRelator_same]
        simp [evalPair, evalWord_invWord]
    rwa [hEq] at hs
  | conjFirst c =>
    have hs := acEquiv_conjWord (evalPair p) 0 (evalWord c)
    have hEq :
        updateRelator (evalPair p) 0 (evalWord c * evalPair p 0 * (evalWord c)⁻¹) =
          evalPair (wordReduce (c ++ p.1 ++ invWord c), p.2) := by
      funext i
      fin_cases i
      · change updateRelator (evalPair p) 0 (evalWord c * evalPair p 0 * (evalWord c)⁻¹) 0 =
            evalPair (wordReduce (c ++ p.1 ++ invWord c), p.2) 0
        rw [updateRelator_same]
        simp only [evalPair, Matrix.cons_val_zero, evalWord_wordReduce, evalWord_append,
          evalWord_invWord]
      · change updateRelator (evalPair p) 0 (evalWord c * evalPair p 0 * (evalWord c)⁻¹) 1 =
            evalPair (wordReduce (c ++ p.1 ++ invWord c), p.2) 1
        rw [updateRelator_other _ _ (by decide)]
        rfl
    rwa [hEq] at hs
  | conjSecond c =>
    have hs := acEquiv_conjWord (evalPair p) 1 (evalWord c)
    have hEq :
        updateRelator (evalPair p) 1 (evalWord c * evalPair p 1 * (evalWord c)⁻¹) =
          evalPair (p.1, wordReduce (c ++ p.2 ++ invWord c)) := by
      funext i
      fin_cases i
      · change updateRelator (evalPair p) 1 (evalWord c * evalPair p 1 * (evalWord c)⁻¹) 0 =
            evalPair (p.1, wordReduce (c ++ p.2 ++ invWord c)) 0
        rw [updateRelator_other _ _ (by decide)]
        rfl
      · change updateRelator (evalPair p) 1 (evalWord c * evalPair p 1 * (evalWord c)⁻¹) 1 =
            evalPair (p.1, wordReduce (c ++ p.2 ++ invWord c)) 1
        rw [updateRelator_same]
        simp only [evalPair, Matrix.cons_val_one, Matrix.cons_val_zero, evalWord_wordReduce,
          evalWord_append, evalWord_invWord]
    rwa [hEq] at hs
  | mulFirstBySecond =>
    have hs := ACEquiv.single (ACStep.mulRight (evalPair p) 0 1 (by decide))
    have hEq :
        updateRelator (evalPair p) 0 (evalPair p 0 * evalPair p 1) =
          evalPair (wordReduce (p.1 ++ p.2), p.2) := by
      funext i
      fin_cases i
      · change updateRelator (evalPair p) 0 (evalPair p 0 * evalPair p 1) 0 =
            evalPair (wordReduce (p.1 ++ p.2), p.2) 0
        rw [updateRelator_same]
        simp only [evalPair, Matrix.cons_val_zero, Matrix.cons_val_one,
          evalWord_wordReduce, evalWord_append]
      · change updateRelator (evalPair p) 0 (evalPair p 0 * evalPair p 1) 1 =
            evalPair (wordReduce (p.1 ++ p.2), p.2) 1
        rw [updateRelator_other _ _ (by decide)]
        rfl
    rwa [hEq] at hs
  | mulSecondByFirst =>
    have hs := ACEquiv.single (ACStep.mulRight (evalPair p) 1 0 (by decide))
    have hEq :
        updateRelator (evalPair p) 1 (evalPair p 1 * evalPair p 0) =
          evalPair (p.1, wordReduce (p.2 ++ p.1)) := by
      funext i
      fin_cases i
      · change updateRelator (evalPair p) 1 (evalPair p 1 * evalPair p 0) 0 =
            evalPair (p.1, wordReduce (p.2 ++ p.1)) 0
        rw [updateRelator_other _ _ (by decide)]
        rfl
      · change updateRelator (evalPair p) 1 (evalPair p 1 * evalPair p 0) 1 =
            evalPair (p.1, wordReduce (p.2 ++ p.1)) 1
        rw [updateRelator_same]
        simp only [evalPair, Matrix.cons_val_zero, Matrix.cons_val_one,
          evalWord_wordReduce, evalWord_append]
    rwa [hEq] at hs

lemma acEquiv_replayMoves (init : WordPair) (moves : List PackagedMove) :
    ACEquiv (evalPair init) (evalPair (replayMoves init moves)) := by
  induction moves generalizing init with
  | nil => exact ACEquiv.refl _
  | cons m ms ih => exact (acEquiv_applyPackagedMove init m).trans (ih (applyPackagedMove init m))

/-- **Pure-Kernel Segmented Certificate Replay Soundness**:
Whenever `checkSegments init segs target = true` holds (discharged in the Lean kernel by `rfl`),
`evalPair init` and `evalPair target` are `ACEquiv`. -/
theorem acEquiv_of_checkSegments {init target : WordPair}
    {segs : List (List PackagedMove × WordPair)}
    (h : checkSegments init segs target = true) :
    ACEquiv (evalPair init) (evalPair target) := by
  induction segs generalizing init with
  | nil =>
    rw [beqPair_eq_true h]
    exact ACEquiv.refl _
  | cons hd tl ih =>
    rcases hd with ⟨chunk, mid⟩
    dsimp only [checkSegments] at h
    cases hEq : beqPair (replayMoves init chunk) mid
    · rw [hEq] at h; cases h
    · rw [hEq] at h
      have hMid : replayMoves init chunk = mid := beqPair_eq_true hEq
      have hStep : ACEquiv (evalPair init) (evalPair mid) := by
        rw [← hMid]
        exact acEquiv_replayMoves init chunk
      exact hStep.trans (ih h)

lemma evalPair_eq_of_slots {p : WordPair} {P : BalancedPresentation 2}
    (hZero : evalWord p.1 = P 0) (hOne : evalWord p.2 = P 1) :
    evalPair p = P := by
  funext i
  fin_cases i
  · exact hZero
  · exact hOne

/-! ### Section B: Pure-Kernel `ACTrivial` Certificates for `AK(0)`, `AK(1)`, and `AK(2)` -/

def akbulutKirbyZeroSegs : List (List PackagedMove × WordPair) := [
  ([
    .swapSlots, .invFirst, .swapSlots, .mulFirstBySecond, .conjFirst [letYi, letXi]
  ], ([letX], [letY]))
]

def akbulutKirbyOneSegs : List (List PackagedMove × WordPair) := [
  ([
    .invSecond, .mulFirstBySecond, .conjFirst [letXi], .invFirst, .conjFirst [letY],
    .swapSlots, .invFirst, .swapSlots, .invSecond, .mulFirstBySecond, .conjFirst [letXi],
    .invFirst, .swapSlots, .invFirst, .swapSlots
  ], ([letX, letYi], [letX, letYi, letYi])),
  ([
    .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi], .invFirst, .swapSlots, .mulFirstBySecond
  ], ([letX], [letY]))
]

def akbulutKirbyTwoSegs : List (List PackagedMove × WordPair) := [
  ([
    .swapSlots, .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi], .invFirst, .conjFirst [letY, letY, letXi], .swapSlots, .invSecond,
    .mulFirstBySecond, .conjFirst [letXi], .invFirst
  ], ([letY, letXi, letYi, letX, letY, letXi], [letY, letY, letXi, letY, letX, letYi, letXi])),
  ([
    .conjFirst [letY, letX, letYi], .swapSlots, .invFirst, .swapSlots, .swapSlots,
    .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letX, letYi, letXi], .conjFirst [letY], .swapSlots, .swapSlots,
    .conjSecond [letX, letYi, letX, letYi, letXi]
  ], ([letX, letYi, letX, letYi, letYi], [letYi, letX, letY, letXi, letY, letXi])),
  ([
    .mulFirstBySecond, .swapSlots, .conjFirst [letY], .swapSlots,
    .conjFirst [letY, letXi, letY, letXi], .conjFirst [letY, letY], .swapSlots, .swapSlots,
    .conjSecond [letX, letYi, letXi], .mulFirstBySecond, .swapSlots,
    .conjFirst [letY, letX, letYi], .swapSlots, .conjFirst [letX, letY, letXi], .invFirst
  ], ([letY], [letX, letY, letXi, letY, letXi, letYi])),
  ([
    .swapSlots, .mulFirstBySecond, .conjFirst [letXi], .invFirst, .conjFirst [letY],
    .mulFirstBySecond, .mulFirstBySecond
  ], ([letX], [letY]))
]

def akbulutKirbyThreeToMillerSchuppThreeNegSegs : List (List PackagedMove × WordPair) := [
  ([
    .swapSlots, .invSecond, .conjSecond [letX, letYi, letXi, letYi], .mulFirstBySecond,
    .conjFirst [letXi], .swapSlots, .invFirst, .conjFirst [letY, letX, letY, letXi],
    .swapSlots, .invSecond, .conjSecond [letX, letYi, letXi, letYi], .mulFirstBySecond,
    .swapSlots, .invFirst, .conjFirst [letY, letX, letY, letXi]
  ], ([letX, letY, letX, letYi, letXi, letYi], [letX, letX, letYi, letYi, letYi, letYi, letYi, letXi, letY, letY, letX, letY, letXi])),
  ([
    .swapSlots, .conjFirst [letXi],
    .conjFirst [letYi, letYi, letX, letY, letY, letY, letY, letY, letXi], .swapSlots,
    .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letY, letXi, letYi, letXi], .invFirst, .conjFirst [letY, letY, letY, letX],
    .swapSlots, .invSecond
  ], ([letX, letY, letX, letYi, letXi, letYi], [letY, letY, letY, letX, letYi, letYi, letYi, letYi, letXi])),
  ([
    .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots, .conjFirst [letYi, letXi],
    .invFirst, .conjFirst [letY, letY, letX, letYi, letYi, letYi], .swapSlots, .swapSlots,
    .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letYi, letXi]
  ], ([letXi, letY, letY, letY, letXi, letY, letX, letYi, letYi, letYi], [letX, letY, letY, letY, letY, letXi, letYi, letYi, letYi])),
  ([
    .invFirst, .conjFirst [letY, letY, letY, letXi, letY, letX, letYi, letYi, letYi],
    .swapSlots, .invSecond, .mulFirstBySecond, .conjFirst [letYi, letYi, letYi, letXi],
    .invFirst, .conjFirst [letY, letX], .swapSlots, .invFirst, .swapSlots, .swapSlots,
    .conjFirst [letYi, letYi, letYi, letXi], .mulFirstBySecond, .swapSlots
  ], ([letX, letX, letYi, letXi, letYi], [letXi, letYi, letX, letYi, letYi, letYi, letX, letY, letY, letY, letX, letX, letYi, letXi, letYi])),
  ([
    .swapSlots, .conjFirst [letYi, letYi, letYi, letXi, letY, letY, letY, letXi, letY, letX],
    .swapSlots, .swapSlots, .conjFirst [letX, letY, letXi, letXi], .invSecond,
    .conjSecond [letYi, letXi, letYi], .mulFirstBySecond,
    .conjFirst [letXi, letY, letX, letY], .invFirst, .swapSlots, .invFirst,
    .conjFirst [letY, letX, letY], .swapSlots, .swapSlots
  ], ([letX, letX, letYi, letXi, letYi], [letX, letX, letY, letXi, letXi, letYi, letYi, letYi, letXi, letY, letY, letY])),
  ([
    .conjSecond [letX, letX, letYi, letXi, letXi], .mulFirstBySecond, .swapSlots,
    .conjFirst [letYi, letYi, letYi, letX, letY, letY, letY], .swapSlots,
    .conjFirst [letX, letY, letXi, letXi], .invFirst, .conjFirst [letY, letY, letY, letX],
    .swapSlots, .conjSecond [letX, letYi, letYi, letYi, letYi, letXi], .mulFirstBySecond,
    .conjFirst [letXi], .invFirst, .conjFirst [letY], .swapSlots
  ], ([letYi, letYi, letYi, letX, letY, letY, letY, letY, letXi], [letX, letX, letYi, letXi, letYi])),
  ([
    .conjFirst [letY, letY, letY], .swapSlots, .swapSlots, .invFirst,
    .conjFirst [letY, letY, letY, letY, letXi, letYi, letYi, letYi], .swapSlots,
    .conjFirst [letY, letXi, letXi], .swapSlots
  ], ([letXi, letY, letY, letY, letX, letYi, letYi, letYi, letYi], [letXi, letYi, letX, letX, letYi]))
]

def akbulutKirbyThreeToMillerSchuppThreePosSegs : List (List PackagedMove × WordPair) := [
  ([
    .swapSlots, .invSecond, .mulFirstBySecond, .conjFirst [letXi], .swapSlots, .invFirst,
    .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi], .conjFirst [letY, letY, letY, letXi], .swapSlots
  ], ([letX, letY, letX, letYi, letXi, letYi], [letX, letY, letY, letXi, letYi, letX, letYi, letYi, letYi])),
  ([
    .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letYi, letXi], .invFirst, .conjFirst [letY, letY, letXi, letY, letX, letYi],
    .swapSlots, .invSecond, .mulFirstBySecond, .conjFirst [letYi, letXi], .invFirst,
    .conjFirst [letY, letX, letYi, letX], .swapSlots
  ], ([letY, letY, letXi, letY, letX, letYi, letX, letYi, letXi], [letX, letY, letXi, letY, letX, letYi, letXi, letY, letXi, letYi])),
  ([
    .invFirst, .swapSlots, .invSecond, .mulFirstBySecond,
    .conjFirst [letYi, letX, letYi, letXi],
    .conjFirst [letYi, letX, letYi, letX, letYi, letX, letY, letXi], .swapSlots, .invFirst,
    .swapSlots, .swapSlots, .conjSecond [letX, letY, letXi, letXi], .mulFirstBySecond,
    .swapSlots, .conjFirst [letYi, letX, letYi, letX, letYi], .swapSlots
  ], ([letX, letY, letXi, letY, letXi, letYi, letX, letYi, letXi, letY, letXi, letY, letX, letX, letYi, letXi], [letX, letX, letYi, letXi, letY, letXi, letY, letXi, letY])),
  ([
    .conjFirst [letX, letYi, letXi], .invFirst, .conjFirst [letY, letXi, letY, letX],
    .swapSlots, .conjSecond [letX, letY, letXi, letYi, letX, letYi, letXi],
    .mulFirstBySecond, .swapSlots, .conjFirst [letY, letXi, letY], .swapSlots,
    .conjFirst [letXi], .invFirst, .conjFirst [letY, letY, letXi, letY, letX, letYi],
    .swapSlots, .invSecond, .mulFirstBySecond
  ], ([letX, letY, letXi, letY, letX, letYi, letXi, letYi, letX, letY, letXi, letY, letX, letYi, letX, letYi, letXi], [letY, letY, letXi, letY, letX, letYi, letX, letYi, letXi])),
  ([
    .conjFirst [letYi, letX, letYi, letXi],
    .conjFirst [letYi, letX, letYi, letXi, letY, letX, letY, letXi], .swapSlots, .invFirst,
    .swapSlots, .swapSlots, .invSecond, .conjSecond [letX, letY, letXi, letY],
    .mulFirstBySecond, .conjFirst [letYi, letX, letYi, letXi], .invFirst,
    .conjFirst [letYi, letX, letYi, letX, letY, letXi, letXi], .swapSlots, .invFirst,
    .conjFirst [letYi, letX, letYi, letXi]
  ], ([letX, letX, letYi, letXi, letYi, letX, letY, letXi, letY], [letX, letX, letX, letYi, letXi, letY, letXi, letY])),
  ([
    .swapSlots, .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi, letXi], .conjFirst [letY, letX, letY], .swapSlots,
    .conjSecond [letX, letY, letX, letYi, letXi, letXi], .mulFirstBySecond, .swapSlots,
    .conjFirst [letY], .swapSlots
  ], ([letX, letX, letX, letYi, letXi, letY, letX, letY, letXi, letYi, letXi], [letX, letX, letY, letXi, letYi, letXi, letYi])),
  ([
    .conjFirst [letXi], .swapSlots, .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots,
    .invFirst, .swapSlots, .conjFirst [letXi, letXi], .conjFirst [letYi, letX, letY],
    .swapSlots, .conjSecond [letX, letY, letY, letXi, letYi, letYi, letXi],
    .mulFirstBySecond, .swapSlots, .conjFirst [letYi]
  ], ([letX, letY, letY, letX, letYi, letYi, letXi, letY], [letX, letX, letY, letXi, letY, letX, letYi, letYi, letXi])),
  ([
    .swapSlots, .conjFirst [letXi], .swapSlots,
    .conjSecond [letY, letXi, letYi, letX, letYi, letXi], .mulFirstBySecond, .swapSlots,
    .conjFirst [letY], .swapSlots, .swapSlots,
    .conjSecond [letX, letY, letXi, letYi, letYi, letXi], .mulFirstBySecond, .swapSlots,
    .conjFirst [letY, letXi, letYi], .swapSlots, .conjFirst [letX, letYi, letXi]
  ], ([letY, letX, letYi, letX, letYi, letX, letY, letY], [letX, letY, letY, letX, letYi, letXi, letY, letX, letYi])),
  ([
    .conjFirst [letY, letXi, letY, letXi, letYi], .swapSlots, .invSecond,
    .conjSecond [letX, letYi], .mulFirstBySecond, .conjFirst [letXi], .invFirst,
    .conjFirst [letY], .swapSlots, .invFirst, .conjFirst [letY, letXi], .swapSlots,
    .conjSecond [letXi], .mulFirstBySecond,
    .conjFirst [letY, letXi, letXi, letYi, letYi, letXi]
  ], ([letX, letX, letY, letY, letX, letX, letYi], [letY, letY, letY, letX, letYi, letX, letYi, letX])),
  ([
    .swapSlots, .conjFirst [letY, letXi, letY, letXi, letYi, letYi, letYi], .swapSlots,
    .invSecond, .conjSecond [letX, letYi], .mulFirstBySecond, .conjFirst [letXi], .swapSlots,
    .invFirst, .conjFirst [letY, letXi], .swapSlots, .swapSlots, .conjFirst [letYi, letXi],
    .invSecond, .conjSecond [letY, letY, letX, letYi, letYi, letYi, letXi, letY]
  ], ([letY, letY, letX, letYi, letX, letYi, letX, letY], [letXi, letYi, letX, letY, letY, letY, letXi, letYi, letYi])),
  ([
    .mulFirstBySecond, .conjFirst [letY, letXi, letYi, letYi],
    .conjFirst [letY, letX, letYi, letXi, letY, letXi], .swapSlots, .invFirst,
    .conjFirst [letYi, letX, letY, letY, letY, letXi, letYi, letYi], .swapSlots, .invSecond,
    .mulFirstBySecond, .conjFirst [letY, letXi, letYi, letYi, letXi],
    .conjFirst [letY, letY, letX, letYi, letXi], .swapSlots, .invFirst, .swapSlots,
    .invSecond
  ], ([letX, letY, letY, letX, letY, letXi, letYi, letYi], [letYi, letX, letY, letY, letY, letXi, letYi, letYi, letXi])),
  ([
    .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi, letYi, letYi, letXi], .conjFirst [letY, letY, letY, letX, letYi],
    .swapSlots, .conjFirst [letXi],
    .conjSecond [letY, letY, letX, letYi, letYi, letYi, letYi, letXi], .mulFirstBySecond,
    .swapSlots, .conjFirst [letY], .swapSlots,
    .conjFirst [letY, letY, letY, letXi, letYi, letYi], .conjFirst [letY, letXi, letYi, letX]
  ], ([letX, letY, letXi, letY, letX, letYi], [letX, letY, letY, letY, letY, letXi, letYi, letYi, letYi])),
  ([
    .swapSlots, .swapSlots, .conjSecond [letYi, letYi, letYi, letXi], .mulFirstBySecond,
    .conjFirst [letY, letY, letX, letYi, letXi], .swapSlots,
    .conjFirst [letY, letY, letY, letX, letYi], .swapSlots, .swapSlots, .conjSecond [letXi],
    .mulFirstBySecond,
    .conjFirst [letY, letY, letX, letYi, letYi, letYi, letYi, letYi, letXi], .swapSlots,
    .conjFirst [letY, letY, letX, letYi, letXi, letYi, letYi, letYi], .swapSlots
  ], ([letX, letX, letY, letY, letY, letY, letY, letXi, letYi, letYi], [letX, letY, letY, letY, letX, letY, letXi, letYi, letYi])),
  ([
    .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi], .invFirst, .swapSlots, .invSecond, .conjSecond [letYi],
    .mulFirstBySecond, .swapSlots, .invFirst, .conjFirst [letY]
  ], ([letX, letY, letY, letY, letY, letXi, letYi, letYi, letYi], [letX, letX, letY, letXi, letY])),
  ([
    .swapSlots, .swapSlots, .invFirst,
    .conjFirst [letY, letY, letY, letY, letXi, letYi, letYi, letYi], .swapSlots,
    .conjFirst [letYi, letXi, letXi], .swapSlots
  ], ([letXi, letY, letY, letY, letX, letYi, letYi, letYi, letYi], [letXi, letY, letX, letX, letY]))
]

def higmanTwoTwoToMillerSchuppTwoAltSegs : List (List PackagedMove × WordPair) := [
  ([
    .swapSlots, .invFirst, .swapSlots, .invFirst,
    .conjFirst [letY, letY, letX, letYi, letYi, letYi], .swapSlots, .swapSlots,
    .conjSecond [letX, letY, letXi, letXi, letXi], .mulFirstBySecond,
    .conjFirst [letYi, letXi], .conjFirst [letYi, letX, letY, letY, letX, letYi, letYi],
    .swapSlots, .conjFirst [letYi, letX], .swapSlots, .swapSlots
  ], ([letX, letX, letX, letYi, letXi, letXi, letY], [letX, letX, letX, letY, letY, letXi, letYi, letYi, letXi, letY])),
  ([
    .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi, letXi, letXi], .invFirst, .conjFirst [letY, letY, letX, letYi, letYi],
    .swapSlots, .conjSecond [letY, letX, letYi, letYi, letYi, letXi], .mulFirstBySecond,
    .swapSlots, .conjFirst [letY], .swapSlots, .invSecond
  ], ([letX, letX, letX, letY, letY, letXi, letY, letXi, letYi], [letY, letY, letX, letYi, letYi, letYi, letXi])),
  ([
    .mulFirstBySecond, .conjFirst [letXi], .swapSlots, .invFirst, .swapSlots, .invSecond,
    .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots, .conjFirst [letXi], .swapSlots,
    .swapSlots, .invSecond, .mulFirstBySecond
  ], ([letX, letY, letY, letXi, letY, letXi, letY, letX, letYi, letX, letYi, letX, letYi, letYi, letYi, letXi], [letY, letY, letX, letYi, letYi, letYi, letXi])),
  ([
    .swapSlots, .invFirst, .swapSlots, .conjFirst [letYi, letYi, letXi], .invFirst,
    .conjFirst [letY, letXi, letY, letX, letYi, letX, letYi, letX, letYi], .swapSlots,
    .swapSlots, .invSecond, .mulFirstBySecond, .conjFirst [letYi, letXi],
    .conjFirst [letY, letX, letYi, letX, letYi, letX], .swapSlots, .invFirst, .swapSlots
  ], ([letX, letY, letX, letYi, letYi, letXi, letY, letXi, letY, letXi, letYi], [letX, letY, letY, letY, letXi, letYi, letYi])),
  ([
    .swapSlots, .conjSecond [letX, letY, letY, letXi, letYi, letXi], .mulFirstBySecond,
    .conjFirst [letYi, letYi, letXi],
    .conjFirst [letY, letX, letYi, letX, letY, letX, letYi], .swapSlots,
    .conjFirst [letY, letX, letYi, letX, letYi], .swapSlots, .swapSlots,
    .conjSecond [letX, letY, letX, letYi, letXi, letYi, letXi], .mulFirstBySecond,
    .conjFirst [letY, letXi, letYi, letXi], .invFirst, .conjFirst [letYi, letX, letY, letX],
    .swapSlots
  ], ([letY, letXi, letYi, letX, letY, letX, letY, letXi, letYi, letXi], [letX, letX, letYi, letX, letYi, letX, letY, letXi, letYi, letXi, letY])),
  ([
    .conjFirst [letY, letX, letYi], .swapSlots, .invSecond, .conjSecond [letXi, letYi],
    .mulFirstBySecond, .conjFirst [letYi, letX, letY, letY, letXi, letY, letXi, letXi],
    .swapSlots, .invFirst, .conjFirst [letY, letX], .swapSlots, .swapSlots,
    .conjSecond [letX, letY, letY, letXi, letY, letXi, letXi, letXi], .mulFirstBySecond,
    .swapSlots, .conjFirst [letYi]
  ], ([letX, letX, letX, letYi, letX, letYi, letYi, letXi, letY], [letX, letY, letX, letY, letXi, letYi, letXi, letY, letX, letX, letYi, letX, letYi, letYi, letXi])),
  ([
    .swapSlots, .conjFirst [letYi, letXi],
    .conjFirst [letYi, letX, letY, letX, letYi, letXi], .swapSlots, .swapSlots, .invSecond,
    .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots, .conjFirst [letXi, letXi],
    .conjFirst [letY, letXi, letY], .swapSlots, .swapSlots, .conjFirst [letXi]
  ], ([letY, letXi, letY, letXi, letY, letXi, letYi, letX, letYi, letX], [letX, letX, letX, letYi, letX, letYi, letYi, letXi, letY])),
  ([
    .conjSecond [letY, letXi, letY, letXi, letXi, letXi], .mulFirstBySecond, .swapSlots,
    .conjFirst [letYi, letX, letY], .swapSlots, .conjFirst [letX, letYi, letX, letYi],
    .conjFirst [letYi, letX, letY, letXi, letY, letXi, letY, letX, letYi], .swapSlots,
    .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi, letXi], .invFirst
  ], ([letY, letXi, letYi, letX, letYi, letX, letY, letXi, letY, letXi], [letX, letX, letY, letXi, letYi, letX, letYi, letX, letYi, letXi, letY])),
  ([
    .conjFirst [letY, letXi, letY, letX, letYi], .swapSlots,
    .conjSecond [letXi, letY, letX, letYi, letX, letYi, letX, letYi, letXi],
    .mulFirstBySecond, .conjFirst [letY, letX, letX, letYi, letXi, letXi], .swapSlots,
    .conjFirst [letY], .swapSlots, .swapSlots,
    .conjFirst [letYi, letX, letYi, letX, letYi, letXi], .invSecond,
    .conjSecond [letXi, letYi], .mulFirstBySecond, .swapSlots, .invFirst
  ], ([letXi, letYi, letX, letX, letX, letY, letXi], [letXi, letYi, letX, letYi, letX, letY, letXi, letY, letXi, letY, letX, letYi, letXi, letXi, letXi, letY, letX])),
  ([
    .conjFirst [letY, letX], .swapSlots, .conjFirst [letXi, letY, letX], .invFirst,
    .swapSlots, .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi, letXi],
    .conjFirst [letYi, letYi, letX, letY, letXi, letY, letXi, letY, letX, letYi], .swapSlots,
    .swapSlots
  ], ([letX, letX, letYi, letXi, letY, letXi, letYi, letX, letYi, letX, letYi, letXi, letY, letY], [letX, letX, letX, letY, letXi, letXi, letYi])),
  ([
    .conjFirst [letYi, letX, letY, letXi, letXi], .invSecond, .conjSecond [letXi, letYi],
    .mulFirstBySecond, .swapSlots, .invFirst, .conjFirst [letY, letX], .swapSlots,
    .conjFirst [letXi, letY, letX], .invFirst, .swapSlots, .swapSlots,
    .conjSecond [letX, letX, letYi, letXi, letXi, letXi], .mulFirstBySecond, .swapSlots
  ], ([letYi, letX, letX, letX, letY, letXi, letXi], [letX, letX, letY, letXi, letYi, letX, letY, letXi, letXi, letYi, letYi, letX, letY, letX, letX, letY, letXi, letXi])),
  ([
    .conjFirst [letY], .swapSlots, .conjFirst [letXi, letXi],
    .conjFirst [letYi, letXi, letY, letY, letX, letX, letYi, letXi, letY, letX, letYi],
    .swapSlots, .swapSlots, .conjFirst [letY, letX, letYi, letYi, letXi, letXi], .invSecond,
    .conjSecond [letX, letY, letXi, letXi, letYi], .mulFirstBySecond, .swapSlots, .invFirst,
    .conjFirst [letY, letX, letX, letYi, letXi], .swapSlots,
    .conjFirst [letY, letX, letX, letYi, letXi]
  ], ([letYi, letX, letY, letX, letX, letY, letY, letXi, letYi, letXi, letXi], [letX, letX, letX, letY, letXi, letXi, letYi])),
  ([
    .invFirst, .swapSlots, .swapSlots, .conjSecond [letX, letX, letYi, letXi, letXi, letXi],
    .mulFirstBySecond, .swapSlots, .conjFirst [letY], .swapSlots, .conjFirst [letXi, letXi],
    .conjFirst [letY, letX, letX, letY, letY, letXi, letYi], .swapSlots, .swapSlots,
    .invSecond, .mulFirstBySecond, .swapSlots
  ], ([letY, letX, letX, letYi, letXi, letXi, letXi], [letX, letX, letY, letY, letX, letYi, letYi, letYi, letXi, letXi, letXi])),
  ([
    .invFirst, .swapSlots, .conjFirst [letXi, letXi], .invFirst, .swapSlots, .swapSlots,
    .invFirst, .conjFirst [letY, letY, letY, letXi, letYi, letYi], .swapSlots, .invFirst,
    .conjFirst [letX, letX, letY, letXi, letXi, letYi], .swapSlots
  ], ([letXi, letY, letY, letX, letYi, letYi, letYi], [letXi, letY, letX, letX, letYi, letXi, letXi]))
]

def millerSchuppTwoPosToMillerSchuppTwoInvSegs : List (List PackagedMove × WordPair) := [
  ([
    .swapSlots, .invFirst, .conjFirst [letY, letX, letX, letY, letXi, letXi], .swapSlots,
    .invFirst, .conjFirst [letY, letY, letX, letYi, letYi, letYi], .swapSlots, .swapSlots,
    .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots, .conjFirst [letXi],
    .conjFirst [letY, letX, letYi, letYi, letYi]
  ], ([letX, letX, letY, letXi, letXi, letY, letY, letY, letXi, letYi], [letX, letX, letX, letYi, letXi, letXi, letYi])),
  ([
    .swapSlots, .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi, letXi], .invFirst, .conjFirst [letY, letY, letY, letX, letY, letXi],
    .swapSlots, .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots
  ], ([letY, letX, letX, letY, letXi, letXi, letXi], [letX, letX, letYi, letX, letYi, letXi, letYi, letYi, letX, letX, letY, letXi, letXi, letXi])),
  ([
    .invFirst, .swapSlots, .conjFirst [letXi, letXi],
    .conjFirst [letY, letY, letX, letY, letXi, letY], .swapSlots, .invSecond,
    .mulFirstBySecond, .conjFirst [letXi, letXi], .invFirst,
    .conjFirst [letY, letX, letY, letXi, letY, letX, letYi], .swapSlots, .invFirst,
    .swapSlots, .swapSlots, .invSecond
  ], ([letX, letX, letY, letXi, letYi, letX, letYi, letXi, letYi, letYi], [letY, letX, letY, letXi, letY, letX, letYi, letX, letYi, letXi, letXi])),
  ([
    .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letX, letYi, letXi, letXi], .conjFirst [letY, letX, letY, letXi, letY],
    .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi], .swapSlots, .swapSlots
  ], ([letX, letY, letXi, letY, letXi, letY, letXi, letYi, letX, letYi], [letX, letY, letXi, letY, letX, letYi, letYi, letX, letYi, letXi, letYi])),
  ([
    .conjSecond [letX, letY, letXi, letY, letY, letXi, letYi, letX, letYi, letXi],
    .mulFirstBySecond, .conjFirst [letYi, letX, letYi, letXi],
    .conjFirst [letY, letY, letXi, letY, letX, letYi, letX], .swapSlots, .conjFirst [letY],
    .swapSlots, .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letY, letXi, letYi, letX, letYi, letXi], .invFirst
  ], ([letXi, letY, letXi, letYi, letX, letYi, letX, letY, letXi, letY], [letX, letY, letXi, letY, letX, letYi, letXi, letY, letXi, letYi, letX, letYi, letYi])),
  ([
    .conjFirst [letY, letXi, letY, letX, letYi, letX], .swapSlots, .invSecond,
    .mulFirstBySecond, .conjFirst [letYi, letX, letYi, letXi],
    .conjFirst [letY, letXi, letYi, letX, letY, letXi, letY, letX, letYi, letX, letY, letXi],
    .swapSlots, .invFirst, .swapSlots, .swapSlots,
    .conjSecond [letX, letY, letXi, letY, letX, letYi, letX, letY, letXi, letXi],
    .mulFirstBySecond, .conjFirst [letYi, letX, letYi, letXi],
    .conjFirst [letY, letX, letYi, letX], .swapSlots
  ], ([letY, letX, letYi, letX, letX, letYi, letXi, letY, letXi, letYi, letX, letYi, letXi], [letX, letX, letYi, letX, letX, letYi, letXi, letY, letXi, letXi, letY, letXi, letYi])),
  ([
    .conjFirst [letY, letXi, letYi], .swapSlots, .swapSlots,
    .conjSecond [letX, letX, letYi, letX, letY, letXi, letXi, letY, letXi, letXi],
    .mulFirstBySecond, .conjFirst [letY, letXi, letXi], .invFirst,
    .conjFirst [letY, letXi, letYi, letX, letYi, letX, letYi, letX, letX, letYi, letXi],
    .swapSlots, .conjFirst [letY, letX, letYi], .swapSlots, .swapSlots,
    .conjSecond [letX, letYi, letX, letYi, letX, letX, letYi, letXi, letXi],
    .mulFirstBySecond, .swapSlots
  ], ([letY, letX, letYi, letX, letX, letY, letXi, letXi, letY, letXi, letY, letXi], [letX, letX, letYi, letX, letX, letYi, letXi, letY, letY, letXi, letXi, letY, letXi, letY, letXi])),
  ([
    .conjFirst [letY, letXi, letYi], .swapSlots, .conjFirst [letXi],
    .conjFirst [letY, letXi], .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots,
    .invFirst, .swapSlots, .conjFirst [letXi, letXi], .invFirst,
    .conjFirst [letY, letX, letYi, letYi, letX, letY], .swapSlots,
    .conjSecond [letYi, letX, letY, letY, letXi, letXi]
  ], ([letX, letX, letYi, letXi, letY, letY, letXi, letXi, letY, letXi, letY, letX, letYi], [letY, letXi, letYi, letX, letX, letYi, letYi, letXi, letY])),
  ([
    .mulFirstBySecond, .swapSlots, .conjFirst [letY, letX, letYi], .swapSlots, .swapSlots,
    .conjSecond [letX, letX, letYi, letYi, letX, letY, letXi, letXi], .mulFirstBySecond,
    .conjFirst [letY, letY, letXi, letXi], .invFirst,
    .conjFirst [letY, letX, letX, letYi, letXi], .swapSlots,
    .conjFirst [letYi, letX, letY, letY, letXi, letYi], .swapSlots, .swapSlots,
    .conjSecond [letX, letX, letYi, letXi, letXi, letXi]
  ], ([letX, letX, letYi, letXi, letY, letY, letXi, letXi, letY, letX, letYi, letYi, letXi, letY], [letYi, letX, letX, letX, letY, letXi, letXi])),
  ([
    .mulFirstBySecond, .swapSlots, .conjFirst [letY], .swapSlots,
    .conjFirst [letX, letY, letXi, letXi], .invFirst,
    .conjFirst [letY, letX, letYi, letYi, letX], .swapSlots, .swapSlots,
    .conjSecond [letX, letX, letYi, letXi, letXi, letXi], .mulFirstBySecond, .swapSlots,
    .conjFirst [letY], .swapSlots, .conjFirst [letY, letXi, letXi]
  ], ([letYi, letXi, letY, letY, letXi, letYi, letYi, letX, letX, letX], [letX, letX, letX, letY, letXi, letXi, letYi])),
  ([
    .conjFirst [letY, letY, letX, letYi, letYi, letX, letY], .swapSlots, .swapSlots,
    .conjFirst [letXi], .conjSecond [letX, letX, letYi, letXi, letXi, letXi],
    .mulFirstBySecond, .swapSlots, .conjFirst [letY], .swapSlots,
    .conjFirst [letX, letY, letXi, letXi],
    .conjFirst [letY, letXi, letY, letY, letX, letYi, letYi], .swapSlots, .swapSlots,
    .conjFirst [letYi, letYi, letXi, letXi], .invSecond
  ], ([letXi, letYi, letYi, letX, letYi, letX, letX, letY, letY], [letY, letX, letX, letYi, letXi, letXi, letXi])),
  ([
    .conjSecond [letXi, letYi], .mulFirstBySecond, .swapSlots, .invFirst,
    .conjFirst [letY, letX], .swapSlots, .conjFirst [letY, letX], .invFirst, .swapSlots,
    .swapSlots, .conjSecond [letX, letX, letYi, letXi, letXi, letXi], .mulFirstBySecond,
    .swapSlots, .conjFirst [letY], .swapSlots
  ], ([letX, letX, letX, letY, letXi, letYi, letYi, letXi, letXi, letY, letX, letX, letY, letXi, letXi], [letX, letX, letX, letY, letXi, letXi, letYi])),
  ([
    .conjFirst [letXi, letXi],
    .conjFirst [letYi, letX, letX, letY, letY, letX, letYi, letXi], .swapSlots, .swapSlots,
    .conjSecond [letX, letX, letYi, letXi, letXi, letXi], .mulFirstBySecond, .swapSlots,
    .conjFirst [letY], .swapSlots, .conjFirst [letXi, letXi],
    .conjFirst [letY, letY, letX, letYi, letXi, letYi], .swapSlots, .swapSlots,
    .conjFirst [letYi, letXi, letYi, letYi, letXi], .invSecond
  ], ([letXi, letYi, letYi, letX, letY, letY, letX, letY], [letY, letX, letX, letYi, letXi, letXi, letXi])),
  ([
    .conjSecond [letXi, letYi], .mulFirstBySecond, .swapSlots, .invFirst,
    .conjFirst [letY, letX], .swapSlots, .conjFirst [letY, letX], .invFirst, .swapSlots,
    .swapSlots, .conjSecond [letX, letX, letYi, letXi, letXi, letXi], .mulFirstBySecond,
    .swapSlots, .conjFirst [letY], .swapSlots
  ], ([letX, letX, letX, letY, letXi, letYi, letXi, letYi, letYi, letX, letX, letY, letXi, letXi], [letX, letX, letX, letY, letXi, letXi, letYi])),
  ([
    .conjFirst [letXi, letXi], .conjFirst [letY, letY, letX, letY, letX, letYi, letXi],
    .swapSlots, .swapSlots, .conjFirst [letY, letX, letYi, letXi, letYi, letXi, letXi],
    .invSecond, .conjSecond [letXi, letYi], .mulFirstBySecond, .conjFirst [letY, letX],
    .invFirst, .swapSlots, .invFirst, .conjFirst [letY, letX], .swapSlots,
    .conjSecond [letX, letX, letYi, letXi, letXi, letXi]
  ], ([letX, letX, letX, letY, letXi, letY, letX, letYi, letXi, letYi, letXi, letXi, letY], [letYi, letX, letX, letX, letY, letXi, letXi])),
  ([
    .mulFirstBySecond, .swapSlots, .conjFirst [letY], .swapSlots, .conjFirst [letXi, letXi],
    .conjFirst [letY, letX, letY, letXi, letYi, letX, letYi, letXi], .swapSlots, .swapSlots,
    .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots, .conjFirst [letXi],
    .invFirst
  ], ([letX, letX, letY, letXi, letY, letXi, letYi, letX, letYi, letXi, letYi], [letX, letX, letX, letY, letXi, letXi, letYi])),
  ([
    .swapSlots, .swapSlots, .invSecond, .mulFirstBySecond, .swapSlots, .invFirst, .swapSlots,
    .conjFirst [letXi, letXi], .invFirst, .swapSlots,
    .conjSecond [letX, letYi, letX, letYi, letXi], .mulFirstBySecond, .conjFirst [letXi],
    .swapSlots, .conjFirst [letY, letXi, letY, letXi, letYi]
  ], ([letX, letY, letXi, letY, letXi, letY, letX, letYi, letX, letYi], [letX, letX, letY, letXi, letYi, letX, letYi, letX, letY, letXi, letY])),
  ([
    .swapSlots, .swapSlots, .conjFirst [letYi, letXi],
    .conjSecond [letXi, letY, letXi, letY, letX, letYi, letXi, letXi], .mulFirstBySecond,
    .conjFirst [letY, letXi, letYi, letX, letYi, letX],
    .conjFirst [letYi, letX, letYi, letYi, letXi, letY, letXi], .swapSlots,
    .conjFirst [letYi, letX, letYi], .swapSlots, .swapSlots, .invSecond, .mulFirstBySecond,
    .swapSlots, .invFirst
  ], ([letX, letX, letX, letYi, letX, letY, letY, letXi, letY], [letX, letX, letY, letXi, letYi, letX, letYi, letX, letYi, letXi, letY, letXi, letXi, letXi])),
  ([
    .swapSlots, .conjFirst [letXi, letXi], .invFirst, .conjFirst [letY, letXi], .swapSlots,
    .invSecond, .conjSecond [letX, letYi, letX, letYi], .mulFirstBySecond,
    .conjFirst [letXi], .swapSlots, .invFirst, .conjFirst [letY, letXi, letY, letXi],
    .swapSlots, .swapSlots, .conjFirst [letYi, letXi]
  ], ([letXi, letY, letXi, letY, letX, letYi, letX, letYi, letX, letY], [letX, letX, letYi, letX, letY, letX, letYi, letXi, letY, letXi, letY])),
  ([
    .invSecond, .conjSecond [letXi, letY, letXi, letY], .mulFirstBySecond, .swapSlots,
    .invFirst, .conjFirst [letYi, letX, letYi, letX], .swapSlots,
    .conjFirst [letXi, letYi, letX, letYi, letX], .invFirst, .conjFirst [letY, letXi],
    .swapSlots, .conjFirst [letXi], .invSecond, .conjSecond [letX, letYi], .mulFirstBySecond
  ], ([letX, letYi, letX, letY, letX, letYi, letXi, letY, letXi, letY, letX, letYi, letX, letYi, letX, letY, letY, letXi, letYi, letXi, letY, letXi], [letYi, letX, letYi, letX, letY, letY, letXi, letYi, letXi, letY, letXi])),
  ([
    .swapSlots, .invFirst, .conjFirst [letY, letXi], .swapSlots,
    .conjFirst [letY, letXi, letYi, letXi, letY, letXi],
    .conjFirst [letY, letXi, letY, letXi, letYi, letX, letYi, letX], .swapSlots, .invSecond,
    .conjSecond [letX, letYi], .mulFirstBySecond, .conjFirst [letXi], .invFirst,
    .conjFirst [letY], .swapSlots, .invFirst
  ], ([letX, letYi, letX, letY, letXi, letY, letXi, letY, letX, letYi], [letX, letY, letY, letY, letXi, letYi, letYi])),
  ([
    .conjFirst [letY, letXi], .swapSlots, .swapSlots, .conjFirst [letXi], .invSecond,
    .conjSecond [letY, letXi, letYi, letYi], .mulFirstBySecond, .swapSlots, .invFirst,
    .conjFirst [letY, letY, letX, letYi], .swapSlots, .conjFirst [letX, letYi], .invFirst,
    .conjFirst [letY, letY], .swapSlots
  ], ([letX, letY, letY, letY, letXi, letYi, letYi], [letX, letY, letY, letXi, letY, letXi, letY, letXi, letYi, letX, letYi, letYi, letYi])),
  ([
    .swapSlots, .conjFirst [letXi], .invSecond,
    .conjSecond [letY, letY, letXi, letYi, letYi], .mulFirstBySecond, .swapSlots, .invFirst,
    .conjFirst [letY, letY, letX, letYi, letYi], .swapSlots, .conjFirst [letX, letYi, letYi],
    .invFirst, .conjFirst [letY, letY], .swapSlots, .swapSlots, .conjSecond [letXi]
  ], ([letX, letY, letXi, letY, letY, letY, letXi, letY, letX, letYi, letX, letYi, letYi, letYi], [letY, letY, letY, letXi, letYi, letYi, letX])),
  ([
    .mulFirstBySecond,
    .conjFirst [letY, letY, letY, letXi, letYi, letX, letYi, letYi, letYi, letX, letYi, letXi],
    .swapSlots, .conjFirst [letY, letY, letX, letYi, letYi, letYi], .swapSlots,
    .conjSecond [letXi], .mulFirstBySecond,
    .conjFirst [letY, letX, letYi, letYi, letYi, letX, letYi, letXi, letXi], .swapSlots,
    .conjFirst [letY, letY, letX, letYi, letYi, letYi], .swapSlots, .invSecond,
    .conjSecond [letYi], .mulFirstBySecond, .swapSlots
  ], ([letY, letX, letYi, letYi, letYi, letXi, letY], [letX, letX, letX, letY, letXi, letXi, letY])),
  ([
    .invFirst, .conjFirst [letY], .swapSlots, .swapSlots, .invFirst,
    .conjFirst [letY, letY, letY, letXi, letYi, letYi], .swapSlots, .invFirst,
    .conjFirst [letY, letXi, letXi, letY], .swapSlots
  ], ([letXi, letY, letY, letX, letYi, letYi, letYi], [letXi, letXi, letXi, letYi, letX, letX, letYi]))
]

lemma evalPair_trivialTwo :
    evalPair ([letX], [letY]) = trivialPresentation 2 := by
  apply evalPair_eq_of_slots <;> simp [evalWord, signedGen, genIdx, trivialPresentation]

lemma evalPair_akbulutKirby_zero :
    evalPair ([letX, letY, letX, letYi, letXi, letYi], [letYi]) =
      akbulutKirbyPresentation 0 := by
  apply evalPair_eq_of_slots <;>
    simp [akbulutKirbyPresentation, evalWord, signedGen, genIdx, genX, genY, mul_assoc]

lemma evalPair_akbulutKirby_one :
    evalPair ([letX, letY, letX, letYi, letXi, letYi], [letX, letYi, letYi]) =
      akbulutKirbyPresentation 1 := by
  apply evalPair_eq_of_slots <;>
    simp [akbulutKirbyPresentation, evalWord, signedGen, genIdx, genX, genY, pow_two,
      mul_inv_rev, mul_assoc]

lemma evalPair_akbulutKirby_two :
    evalPair ([letX, letY, letX, letYi, letXi, letYi],
        [letX, letX, letYi, letYi, letYi]) =
      akbulutKirbyPresentation 2 := by
  apply evalPair_eq_of_slots
  · simp [akbulutKirbyPresentation, evalWord, signedGen, genIdx, genX, genY, mul_assoc]
  · simp [akbulutKirbyPresentation, evalWord, signedGen, genIdx, genX, genY,
      pow_succ, pow_zero, mul_inv_rev, mul_assoc]

/-- **`AK(0)` is unconditionally `ACTrivial`** (pure-kernel certificate replay). -/
theorem akbulutKirby_zero_acTrivial : ACTrivial (akbulutKirbyPresentation 0) := by
  unfold ACTrivial
  rw [← evalPair_akbulutKirby_zero, ← evalPair_trivialTwo]
  exact acEquiv_of_checkSegments (segs := akbulutKirbyZeroSegs) rfl

/-- **`AK(1)` is unconditionally `ACTrivial`** (pure-kernel certificate replay). -/
theorem akbulutKirby_one_acTrivial : ACTrivial (akbulutKirbyPresentation 1) := by
  unfold ACTrivial
  rw [← evalPair_akbulutKirby_one, ← evalPair_trivialTwo]
  exact acEquiv_of_checkSegments (segs := akbulutKirbyOneSegs) rfl

/-- **`AK(2)` is unconditionally `ACTrivial`** (pure-kernel certificate replay, establishing
the sharp `n ≤ 2` settled boundary before the open landmark `AK(3)`). -/
theorem akbulutKirby_two_acTrivial : ACTrivial (akbulutKirbyPresentation 2) := by
  unfold ACTrivial
  rw [← evalPair_akbulutKirby_two, ← evalPair_trivialTwo]
  exact acEquiv_of_checkSegments (segs := akbulutKirbyTwoSegs) rfl

/-- Uniform `ACTrivial` theorem for `akbulutKirbyPresentation n` across all `n ≤ 2`. -/
theorem akbulutKirby_le_two_acTrivial {n : ℕ} (hn : n ≤ 2) :
    ACTrivial (akbulutKirbyPresentation n) := by
  rcases n with _ | _ | _ | n
  · exact akbulutKirby_zero_acTrivial
  · exact akbulutKirby_one_acTrivial
  · exact akbulutKirby_two_acTrivial
  · omega

/-! ### Section C: Direct `ACEquiv` Equivalences Across the Length-13/14 Frontier -/

lemma evalPair_akbulutKirby_three :
    evalPair ([letX, letY, letX, letYi, letXi, letYi],
        [letX, letX, letX, letYi, letYi, letYi, letYi]) =
      akbulutKirbyPresentation 3 := by
  apply evalPair_eq_of_slots
  · simp [akbulutKirbyPresentation, evalWord, signedGen, genIdx, genX, genY, mul_assoc]
  · simp [akbulutKirbyPresentation, evalWord, signedGen, genIdx, genX, genY,
      pow_succ, pow_zero, mul_inv_rev, mul_assoc]

lemma evalPair_millerSchuppThreeNeg :
    evalPair ([letXi, letY, letY, letY, letX, letYi, letYi, letYi, letYi],
        [letXi, letYi, letX, letX, letYi]) =
      millerSchuppThreeNeg := by
  apply evalPair_eq_of_slots
  · simp [millerSchuppThreeNeg, evalWord, signedGen, genIdx, genX, genY,
      pow_succ, pow_zero, mul_inv_rev, mul_assoc]
  · simp [millerSchuppThreeNeg, evalWord, signedGen, genIdx, genX, genY,
      pow_two, mul_assoc]

lemma evalPair_millerSchuppThreePos :
    evalPair ([letXi, letY, letY, letY, letX, letYi, letYi, letYi, letYi],
        [letXi, letY, letX, letX, letY]) =
      millerSchuppThreePos := by
  apply evalPair_eq_of_slots
  · simp [millerSchuppThreePos, evalWord, signedGen, genIdx, genX, genY,
      pow_succ, pow_zero, mul_inv_rev, mul_assoc]
  · simp [millerSchuppThreePos, evalWord, signedGen, genIdx, genX, genY,
      pow_two, mul_assoc]

lemma evalPair_higmanTwoTwo :
    evalPair ([letXi, letY, letY, letX, letYi, letYi, letYi],
        [letYi, letX, letX, letY, letXi, letXi, letXi]) =
      higmanTwoGenPresentation 2 2 := by
  apply evalPair_eq_of_slots <;>
    simp [higmanTwoGenPresentation, evalWord, signedGen, genIdx, genX, genY,
      pow_succ, pow_zero, mul_inv_rev, mul_assoc]

lemma evalPair_millerSchuppTwoAlt :
    evalPair ([letXi, letY, letY, letX, letYi, letYi, letYi],
        [letXi, letY, letX, letX, letYi, letXi, letXi]) =
      millerSchuppTwoAlt := by
  apply evalPair_eq_of_slots
  · simp [millerSchuppTwoAlt, evalWord, signedGen, genIdx, genX, genY,
      pow_succ, pow_zero, mul_inv_rev, mul_assoc]
  · simp [millerSchuppTwoAlt, evalWord, signedGen, genIdx, genX, genY,
      pow_two, mul_inv_rev, mul_assoc]

lemma evalPair_millerSchuppTwoPos :
    evalPair ([letXi, letY, letY, letX, letYi, letYi, letYi],
        [letXi, letY, letX, letX, letY, letXi, letXi]) =
      millerSchuppTwoPos := by
  apply evalPair_eq_of_slots
  · simp [millerSchuppTwoPos, evalWord, signedGen, genIdx, genX, genY,
      pow_succ, pow_zero, mul_inv_rev, mul_assoc]
  · simp [millerSchuppTwoPos, evalWord, signedGen, genIdx, genX, genY,
      pow_two, mul_inv_rev, mul_assoc]

lemma evalPair_millerSchuppTwoInv :
    evalPair ([letXi, letY, letY, letX, letYi, letYi, letYi],
        [letXi, letXi, letXi, letYi, letX, letX, letYi]) =
      millerSchuppTwoInv := by
  apply evalPair_eq_of_slots <;>
    simp [millerSchuppTwoInv, evalWord, signedGen, genIdx, genX, genY,
      pow_succ, pow_zero, mul_inv_rev, mul_assoc]

/-- **Direct Un-Automorphised `ACEquiv` Between `AK(3)` and `MS(3, y⁻¹ x² y⁻¹)`**
(strengthening Carreras 2026 `arXiv:2607.23611` Theorem 4 by eliminating outer `Aut(F_2)`
automorphisms). -/
theorem akbulutKirby_three_acEquiv_millerSchuppThreeNeg :
    ACEquiv (akbulutKirbyPresentation 3) millerSchuppThreeNeg := by
  rw [← evalPair_akbulutKirby_three, ← evalPair_millerSchuppThreeNeg]
  exact acEquiv_of_checkSegments (segs := akbulutKirbyThreeToMillerSchuppThreeNegSegs) rfl

/-- **Direct Un-Automorphised `ACEquiv` Between `AK(3)` and `MS(3, y x² y)`**
(strengthening Carreras 2026 `arXiv:2607.23611` Theorem 3 by eliminating outer `Aut(F_2)`
automorphisms). -/
theorem akbulutKirby_three_acEquiv_millerSchuppThreePos :
    ACEquiv (akbulutKirbyPresentation 3) millerSchuppThreePos := by
  rw [← evalPair_akbulutKirby_three, ← evalPair_millerSchuppThreePos]
  exact acEquiv_of_checkSegments (segs := akbulutKirbyThreeToMillerSchuppThreePosSegs) rfl

/-- **Direct `ACEquiv` Between `MS(3, y x² y)` and `MS(3, y⁻¹ x² y⁻¹)`**. -/
theorem millerSchuppThreePos_acEquiv_millerSchuppThreeNeg :
    ACEquiv millerSchuppThreePos millerSchuppThreeNeg :=
  akbulutKirby_three_acEquiv_millerSchuppThreePos.symm.trans
    akbulutKirby_three_acEquiv_millerSchuppThreeNeg

/-- **Direct Un-Automorphised `ACEquiv` Between `P₁ = Higman₂(2, 2)` and `MS(2, y x² y⁻¹ x⁻²)`**. -/
theorem higmanTwoTwo_acEquiv_millerSchuppTwoAlt :
    ACEquiv (higmanTwoGenPresentation 2 2) millerSchuppTwoAlt := by
  rw [← evalPair_higmanTwoTwo, ← evalPair_millerSchuppTwoAlt]
  exact acEquiv_of_checkSegments (segs := higmanTwoTwoToMillerSchuppTwoAltSegs) rfl

/-- **Direct Un-Automorphised `ACEquiv` Between `MS(2, y x² y x⁻²)` and `MS(2, x⁻² y⁻¹ x² y⁻¹)`**. -/
theorem millerSchuppTwoPos_acEquiv_millerSchuppTwoInv :
    ACEquiv millerSchuppTwoPos millerSchuppTwoInv := by
  rw [← evalPair_millerSchuppTwoPos, ← evalPair_millerSchuppTwoInv]
  exact acEquiv_of_checkSegments (segs := millerSchuppTwoPosToMillerSchuppTwoInvSegs) rfl

/-! ### Section D: Non-Weakening Frontier Equivalences and Group-Theoretic Triviality Across All Six Length-14 Miller-Schupp Benchmarks -/

/-- Exact non-weakening `ACTrivial` equivalences linking `AK(3)` to both length-14 `n = 3`
Miller-Schupp benchmark presentations. -/
theorem akbulutKirby_three_acTrivial_iff_millerSchuppThree :
    (ACTrivial (akbulutKirbyPresentation 3) ↔ ACTrivial millerSchuppThreePos) ∧
    (ACTrivial (akbulutKirbyPresentation 3) ↔ ACTrivial millerSchuppThreeNeg) := by
  refine ⟨⟨fun h => akbulutKirby_three_acEquiv_millerSchuppThreePos.symm.trans h,
      fun h => akbulutKirby_three_acEquiv_millerSchuppThreePos.trans h⟩,
    ⟨fun h => akbulutKirby_three_acEquiv_millerSchuppThreeNeg.symm.trans h,
      fun h => akbulutKirby_three_acEquiv_millerSchuppThreeNeg.trans h⟩⟩

/-- Exact non-weakening `ACTrivial` equivalences collapsing the six length-14 Miller-Schupp
frontier presentations to at most three direct `ACEquiv` classes. -/
theorem lengthFourteen_millerSchupp_threeClass_reduction :
    (ACTrivial millerSchuppThreePos ↔ ACTrivial (akbulutKirbyPresentation 3)) ∧
    (ACTrivial millerSchuppThreeNeg ↔ ACTrivial (akbulutKirbyPresentation 3)) ∧
    (ACTrivial millerSchuppTwoAlt ↔ ACTrivial (higmanTwoGenPresentation 2 2)) ∧
    (ACTrivial millerSchuppTwoInv ↔ ACTrivial millerSchuppTwoPos) := by
  refine ⟨akbulutKirby_three_acTrivial_iff_millerSchuppThree.1.symm,
    akbulutKirby_three_acTrivial_iff_millerSchuppThree.2.symm,
    ⟨fun h => higmanTwoTwo_acEquiv_millerSchuppTwoAlt.trans h,
      fun h => higmanTwoTwo_acEquiv_millerSchuppTwoAlt.symm.trans h⟩,
    ⟨fun h => millerSchuppTwoPos_acEquiv_millerSchuppTwoInv.trans h,
      fun h => millerSchuppTwoPos_acEquiv_millerSchuppTwoInv.symm.trans h⟩⟩

/-- Every one of the six length-14 Miller-Schupp frontier presentations unconditionally
presents the trivial group (and hence satisfies universal quotient and representation-variety
collapse for every target group `H`). -/
theorem all_six_lengthFourteen_millerSchupp_present_trivial_group :
    PresentsTrivialGroup millerSchuppThreePos ∧
    PresentsTrivialGroup millerSchuppThreeNeg ∧
    PresentsTrivialGroup (higmanTwoGenPresentation 2 2) ∧
    PresentsTrivialGroup millerSchuppTwoAlt ∧
    PresentsTrivialGroup millerSchuppTwoPos ∧
    PresentsTrivialGroup millerSchuppTwoInv := by
  have hAKThree : PresentsTrivialGroup (akbulutKirbyPresentation 3) :=
    akbulutKirby_presents_trivial_group 3
  have hHig : PresentsTrivialGroup (higmanTwoGenPresentation 2 2) :=
    higmanTwoGen_presents_trivial_group (by decide) (by decide)
  have hMSPos : PresentsTrivialGroup millerSchuppTwoPos :=
    millerSchuppTwoPos_presents_trivial_group
  exact ⟨(presentsTrivialGroup_iff_of_acEquiv
      akbulutKirby_three_acEquiv_millerSchuppThreePos).mp hAKThree,
    (presentsTrivialGroup_iff_of_acEquiv
      akbulutKirby_three_acEquiv_millerSchuppThreeNeg).mp hAKThree,
    hHig,
    (presentsTrivialGroup_iff_of_acEquiv
      higmanTwoTwo_acEquiv_millerSchuppTwoAlt).mp hHig,
    hMSPos,
    (presentsTrivialGroup_iff_of_acEquiv
      millerSchuppTwoPos_acEquiv_millerSchuppTwoInv).mp hMSPos⟩

end TruthMines.AndrewsCurtisConjecture
