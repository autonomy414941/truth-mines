module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.Linarith

/-!
# Statements for Exact Ear-Intersecting Triangulations (Kalai–Meagher)

Declares polygon triangulation vocabulary (`polyTriangCount`, `Chord`, `ChordsCross`, `allEars`,
`Triangulation`, `IsEarIntersecting`, `earStar`, and the cyclic arithmetic / chord constructors
referenced by their definitions) and the settled claim `Claim.kalaiMeagherEarIntersectingConjecture_proved`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.EarIntersectingTriangulations

open Finset

/-- Number of triangulations of a convex `sides`-gon: `T_sides = C_{sides - 2}`. -/
def polyTriangCount (sides : ℕ) : ℕ :=
  catalan (sides - 2)

/-- Cyclic translation by `shift` vertices on `Fin sides`. -/
def cyclicShift {sides : ℕ} (shift : ℕ) (vertex : Fin sides) : Fin sides :=
  ⟨(vertex.val + shift) % sides,
    Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) vertex.isLt)⟩

/-- Cyclic successor `(vertex + 1) mod sides` on `Fin sides`. -/
def cyclicSucc {sides : ℕ} (vertex : Fin sides) : Fin sides :=
  cyclicShift 1 vertex

/-- Cyclic predecessor `(vertex + sides - 1) mod sides` on `Fin sides`. -/
def cyclicPred {sides : ℕ} (vertex : Fin sides) : Fin sides :=
  cyclicShift (sides - 1) vertex

/-- Two vertices of a convex `sides`-gon are cyclically adjacent if one is the cyclic successor of
the other. -/
def cyclicAdj (sides : ℕ) (vertexA vertexB : Fin sides) : Prop :=
  vertexB = cyclicSucc vertexA ∨ vertexA = cyclicSucc vertexB

instance (sides : ℕ) : DecidableRel (cyclicAdj sides) := fun vertexA vertexB =>
  inferInstanceAs (Decidable (vertexB = cyclicSucc vertexA ∨ vertexA = cyclicSucc vertexB))

theorem cyclicShift_val {sides : ℕ} (shift : ℕ) (vertex : Fin sides) :
    (cyclicShift shift vertex).val = (vertex.val + shift) % sides := rfl




theorem cyclicShift_add {sides : ℕ} (shiftA shiftB : ℕ) (vertex : Fin sides) :
    cyclicShift shiftA (cyclicShift shiftB vertex) = cyclicShift (shiftB + shiftA) vertex := by
  apply Fin.ext
  simp only [cyclicShift_val]
  rw [Nat.mod_add_mod, Nat.add_assoc]


theorem cyclicShift_sides {sides : ℕ} (vertex : Fin sides) :
    cyclicShift sides vertex = vertex := by
  apply Fin.ext
  simp [cyclicShift_val, Nat.mod_eq_of_lt vertex.isLt]

theorem cyclicSucc_cyclicPred {sides : ℕ} (vertex : Fin sides) :
    cyclicSucc (cyclicPred vertex) = vertex := by
  have hPos : 0 < sides := Nat.lt_of_le_of_lt (Nat.zero_le _) vertex.isLt
  unfold cyclicSucc cyclicPred
  rw [cyclicShift_add, Nat.sub_add_cancel hPos, cyclicShift_sides]

@[simp]


theorem cyclicAdj_symm {sides : ℕ} {vertexA vertexB : Fin sides}
    (hAdj : cyclicAdj sides vertexA vertexB) : cyclicAdj sides vertexB vertexA :=
  hAdj.symm

theorem cyclicAdj_irrefl {sides : ℕ} (hSides : 2 ≤ sides) (vertex : Fin sides) :
    ¬ cyclicAdj sides vertex vertex := by
  rintro (hEq | hEq)
  all_goals
    have hVal := congrArg Fin.val hEq
    simp only [cyclicSucc, cyclicShift_val] at hVal
    by_cases hWrap : vertex.val + 1 < sides
    · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
    · have hTop : vertex.val + 1 = sides := by omega
      rw [hTop, Nat.mod_self] at hVal; omega


theorem cyclicAdj_iff_val {sides : ℕ} {vertexA vertexB : Fin sides} (hLt : vertexA.val < vertexB.val) :
    cyclicAdj sides vertexA vertexB ↔
      vertexB.val = vertexA.val + 1 ∨ (vertexA.val = 0 ∧ vertexB.val + 1 = sides) := by
  have hA := vertexA.isLt
  have hB := vertexB.isLt
  unfold cyclicAdj
  constructor
  · rintro (hEq | hEq)
    · have hVal := congrArg Fin.val hEq
      simp only [cyclicSucc, cyclicShift_val] at hVal
      have hNoWrap : vertexA.val + 1 < sides := by omega
      rw [Nat.mod_eq_of_lt hNoWrap] at hVal
      exact Or.inl hVal
    · have hVal := congrArg Fin.val hEq
      simp only [cyclicSucc, cyclicShift_val] at hVal
      by_cases hWrap : vertexB.val + 1 < sides
      · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
      · have hTop : vertexB.val + 1 = sides := by omega
        rw [hTop, Nat.mod_self] at hVal
        exact Or.inr ⟨hVal, hTop⟩
  · rintro (hInc | ⟨hOrigin, hTop⟩)
    · left
      apply Fin.ext
      simp only [cyclicSucc, cyclicShift_val]
      rw [Nat.mod_eq_of_lt (by omega)]
      exact hInc
    · right
      apply Fin.ext
      simp only [cyclicSucc, cyclicShift_val, hTop, Nat.mod_self]
      exact hOrigin


/-- An internal chord (diagonal) of a convex `sides`-gon, stored canonically with endpoints
`lo < hi` that are non-adjacent in the cyclic order. -/
@[ext]
structure Chord (sides : ℕ) where
  lo : Fin sides
  hi : Fin sides
  lo_add_pair_le : lo.val + 2 ≤ hi.val
  hi_add_succ_lt : hi.val + 1 < lo.val + sides
  deriving DecidableEq

/-- Equivalence between `Chord sides` and the corresponding subtype of `Fin sides × Fin sides`. -/
def chordEquivSubtype (sides : ℕ) :
    Chord sides ≃
      { pair : Fin sides × Fin sides //
        pair.1.val + 2 ≤ pair.2.val ∧ pair.2.val + 1 < pair.1.val + sides } where
  toFun chord := ⟨(chord.lo, chord.hi), chord.lo_add_pair_le, chord.hi_add_succ_lt⟩
  invFun pair := ⟨pair.1.1, pair.1.2, pair.2.1, pair.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (sides : ℕ) : Fintype (Chord sides) :=
  Fintype.ofEquiv _ (chordEquivSubtype sides).symm


/-- Smart constructor forming a canonical `Chord sides` from any pair of distinct, cyclically
non-adjacent vertices. -/
def mkChord {sides : ℕ} (vertexA vertexB : Fin sides) (hNe : vertexA ≠ vertexB)
    (hNonAdj : ¬ cyclicAdj sides vertexA vertexB) : Chord sides :=
  if hLt : vertexA.val < vertexB.val then
    { lo := vertexA
      hi := vertexB
      lo_add_pair_le := by
        have hNot := (cyclicAdj_iff_val hLt).not.mp hNonAdj
        omega
      hi_add_succ_lt := by
        have hNot := (cyclicAdj_iff_val hLt).not.mp hNonAdj
        have hB := vertexB.isLt
        omega }
  else
    { lo := vertexB
      hi := vertexA
      lo_add_pair_le := by
        have hGt : vertexB.val < vertexA.val := by
          have hNeVal : vertexA.val ≠ vertexB.val := fun h => hNe (Fin.ext h)
          omega
        have hNot := (cyclicAdj_iff_val hGt).not.mp (fun h => hNonAdj (cyclicAdj_symm h))
        omega
      hi_add_succ_lt := by
        have hGt : vertexB.val < vertexA.val := by
          have hNeVal : vertexA.val ≠ vertexB.val := fun h => hNe (Fin.ext h)
          omega
        have hNot := (cyclicAdj_iff_val hGt).not.mp (fun h => hNonAdj (cyclicAdj_symm h))
        have hA := vertexA.isLt
        omega }


/-- Two chords of a convex `sides`-gon cross if their endpoints strictly alternate in cyclic order. -/
def ChordsCross {sides : ℕ} (chordA chordB : Chord sides) : Prop :=
  (chordA.lo.val < chordB.lo.val ∧ chordB.lo.val < chordA.hi.val ∧ chordA.hi.val < chordB.hi.val) ∨
  (chordB.lo.val < chordA.lo.val ∧ chordA.lo.val < chordB.hi.val ∧ chordB.hi.val < chordA.hi.val)

instance (sides : ℕ) : DecidableRel (@ChordsCross sides) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))


theorem cyclicPred_ne_cyclicSucc {sides : ℕ} (hSides : 3 ≤ sides) (apex : Fin sides) :
    cyclicPred apex ≠ cyclicSucc apex := by
  intro hEq
  have hShift := congrArg cyclicSucc hEq
  rw [cyclicSucc_cyclicPred] at hShift
  have hVal := congrArg Fin.val hShift
  simp only [cyclicSucc, cyclicShift_val] at hVal
  have hAp := apex.isLt
  have hAdd : ((apex.val + 1) % sides + 1) % sides = (apex.val + 2) % sides := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  rw [hAdd] at hVal
  by_cases hWrap : apex.val + 2 < sides
  · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
  · have hSub : (apex.val + 2) % sides = apex.val + 2 - sides := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hSub] at hVal; omega

theorem cyclicPred_not_cyclicAdj_cyclicSucc {sides : ℕ} (hSides : 4 ≤ sides) (apex : Fin sides) :
    ¬ cyclicAdj sides (cyclicPred apex) (cyclicSucc apex) := by
  rintro (hEq | hEq)
  · have hEq' : cyclicSucc apex = apex := by rwa [cyclicSucc_cyclicPred] at hEq
    exact cyclicAdj_irrefl (by omega) apex (Or.inl hEq'.symm)
  · have hShift := congrArg cyclicSucc hEq
    rw [cyclicSucc_cyclicPred] at hShift
    have hVal := congrArg Fin.val hShift
    have hThree : (cyclicSucc (cyclicSucc (cyclicSucc apex))).val = (apex.val + 3) % sides := by
      unfold cyclicSucc
      rw [cyclicShift_add, cyclicShift_add, cyclicShift_val]
    rw [hThree] at hVal
    have hAp := apex.isLt
    by_cases hWrap : apex.val + 3 < sides
    · rw [Nat.mod_eq_of_lt hWrap] at hVal; omega
    · have hSub : (apex.val + 3) % sides = apex.val + 3 - sides := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hSub] at hVal; omega

/-- The ear chord cutting off `apex` in a convex `sides`-gon (`sides ≥ 4`), joining `cyclicPred apex`
and `cyclicSucc apex`. -/
def earChord (sides : ℕ) (hsides : 4 ≤ sides) (apex : Fin sides) : Chord sides :=
  mkChord (cyclicPred apex) (cyclicSucc apex)
    (cyclicPred_ne_cyclicSucc (by omega) apex)
    (cyclicPred_not_cyclicAdj_cyclicSucc hsides apex)


/-- The finset of all ear chords of a convex `sides`-gon (`sides ≥ 4`). -/
def allEars (sides : ℕ) (hsides : 4 ≤ sides) : Finset (Chord sides) :=
  Finset.univ.image (earChord sides hsides)


/-- A triangulation of a convex `sides`-gon: a set of `sides - 3` pairwise non-crossing chords. -/
def Triangulation (sides : ℕ) : Type :=
  { chords : Finset (Chord sides) //
    chords.card = sides - 3 ∧
      ∀ chordA ∈ chords, ∀ chordB ∈ chords, ¬ ChordsCross chordA chordB }

instance (sides : ℕ) : DecidableEq (Triangulation sides) :=
  inferInstanceAs (DecidableEq (Subtype _))

instance (sides : ℕ) : Fintype (Triangulation sides) :=
  inferInstanceAs (Fintype (Subtype _))

instance (sides : ℕ) : Membership (Chord sides) (Triangulation sides) :=
  ⟨fun tri chord => chord ∈ tri.val⟩

instance (sides : ℕ) (chord : Chord sides) (tri : Triangulation sides) :
    Decidable (chord ∈ tri) :=
  inferInstanceAs (Decidable (chord ∈ tri.val))


/-- A family of triangulations is ear-intersecting if every two triangulations in the family share
at least one ear chord. -/
def IsEarIntersecting {sides : ℕ} (hsides : 4 ≤ sides)
    (fam : Finset (Triangulation sides)) : Prop :=
  ∀ triA ∈ fam, ∀ triB ∈ fam, ∃ ear ∈ allEars sides hsides, ear ∈ triA ∧ ear ∈ triB

/-- The star of triangulations containing a given chord. -/
def earStar (sides : ℕ) (chord : Chord sides) : Finset (Triangulation sides) :=
  Finset.univ.filter (fun tri => chord ∈ tri)


/-- **Exact Ear-Intersecting Kalai–Meagher Conjecture** (resolving the main open problem of
Leader & Tan, `arXiv:2610.39116v1`): for every convex `sides`-gon (`sides ≥ 4`) and every
ear-intersecting family `fam` of triangulations, `fam.card ≤ polyTriangCount (sides - 1)`, with
equality if and only if `fam` is a full ear-star `earStar sides ear` for some ear chord
`ear ∈ allEars sides hsides`. -/
def KalaiMeagherEarIntersectingConjecture : Prop :=
  ∀ (sides : ℕ) (hsides : 4 ≤ sides) (fam : Finset (Triangulation sides)),
    IsEarIntersecting hsides fam →
      fam.card ≤ polyTriangCount (sides - 1) ∧
        (fam.card = polyTriangCount (sides - 1) ↔
          ∃ ear ∈ allEars sides hsides, fam = earStar sides ear)

/-- Claim asserting `KalaiMeagherEarIntersectingConjecture`. -/
def Claim.kalaiMeagherEarIntersectingConjecture_proved : Prop :=
  KalaiMeagherEarIntersectingConjecture

end TruthMines.Results.EarIntersectingTriangulations
