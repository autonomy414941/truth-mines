/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.CubeLinks
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Relative conjugator certificate in the optimized cube gauge

Changing the sixth representative conjugates it by the third base face.
All forty-eight corner words are verified in an arbitrary group. The
reduced relative words are certified by group cancellation, and their
two exact coefficient totals are computed using kernel reduction.
-/

@[expose] public section
open Finset
open scoped BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

def relativeBaseFace {G : Type*} [Group G] (P : Fin 5 → G) (f : Fin 6) : G :=
  ![P 0,P 1,P 2,P 3,P 4,(P 1)⁻¹*P 4*(P 3)⁻¹*P 0*P 2] f

theorem relativeBaseFace_bianchi {G : Type*} [Group G] (P : Fin 5 → G) :
    relativeBaseFace P 1 * relativeBaseFace P 5 * (relativeBaseFace P 2)⁻¹ =
      relativeBaseFace P 4 * (relativeBaseFace P 3)⁻¹ * relativeBaseFace P 0 := by
  simp [relativeBaseFace]
  group

def orientedRelativeFace {G : Type*} [Group G] (P : Fin 5 → G)
    (v : CubeVertex) (isFar : Bool) (i : Fin 3) : G :=
  if faceOrientation v i then relativeBaseFace P (baseFaceIndex v isFar i)
  else (relativeBaseFace P (baseFaceIndex v isFar i))⁻¹

def relativeWordTable : List CWord :=
[
 [], [], [], [], [], [(2,true)],
 [], [], [(2,true)], [(2,true)], [(0,false)], [],
 [], [], [], [(4,false)], [], [(0,true),(2,true)],
 [], [], [(0,true),(2,true)], [(3,true),(4,false)], [(0,true)], [],
 [], [], [], [], [(4,true)], [],
 [], [], [], [(2,false)], [(1,false),(4,true)], [],
 [], [(4,true)], [], [(4,true)], [], [(1,true)],
 [], [(4,true)], [(1,true)], [(4,true),(3,false)], [(1,true)], []
]

def relativeConjugator (v : CubeVertex) (isFar : Bool) (i : Fin 3) : CWord :=
  relativeWordTable.getD (6*vertexNumber v+(if isFar then 3 else 0)+i.val) []

theorem cube_relative_conjugation_table {G : Type*} [Group G] (P : Fin 5 → G)
    (v : CubeVertex) (isFar : Bool) (i : Fin 3) :
    vertexFace (normalizedCube P) v isFar i =
      cubeWordEval P (relativeConjugator v isFar i) * orientedRelativeFace P v isFar i *
        (cubeWordEval P (relativeConjugator v isFar i))⁻¹ := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> cases isFar <;> fin_cases i <;>
    simp [vertexFace,nearFace,farFace,cubePlaquette,cubeFarPlaquette,signedCubeLink,flipVertex,vertexBit,
      normalizedCube,cubeWordEval,relativeConjugator,relativeWordTable,vertexNumber,
      orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation] <;> group

def inverseLetter (l : Fin 5 × Bool) : Fin 5 × Bool := (l.1,!l.2)

def inverseWord (w : CWord) : CWord := w.reverse.map inverseLetter

theorem cubeWordEval_append {G : Type*} [Group G] (P : Fin 5 → G) (u v : CWord) :
    cubeWordEval P (u++v)=cubeWordEval P u*cubeWordEval P v := by
  induction u with
  | nil => simp [cubeWordEval]
  | cons l t ih =>
    rcases l with ⟨i,b⟩
    simp [cubeWordEval,ih,mul_assoc]

theorem cubeWordEval_inverseWord {G : Type*} [Group G] (P : Fin 5 → G) (w : CWord) :
    cubeWordEval P (inverseWord w)=(cubeWordEval P w)⁻¹ := by
  induction w with
  | nil => simp [inverseWord,cubeWordEval]
  | cons l t ih =>
    rcases l with ⟨i,b⟩
    cases b <;> simp [inverseWord,cubeWordEval,cubeWordEval_append,inverseLetter] at ih ⊢ <;>
      rw [ih]

/-- Append one letter to a reversed free-word stack, cancelling an
adjacent inverse pair if present. -/
def reduceRevStep (s : CWord) (l : Fin 5 × Bool) : CWord :=
  match s with
  | [] => [l]
  | h::t => if h=inverseLetter l then t else l::s

def reducedWord (w : CWord) : CWord := (w.foldl reduceRevStep []).reverse

private theorem cubeWordEval_reduced_step {G : Type*} [Group G] (P : Fin 5 → G)
    (s : CWord) (l : Fin 5 × Bool) :
    cubeWordEval P (reduceRevStep s l).reverse =
      cubeWordEval P s.reverse*cubeWordEval P [l] := by
  cases s with
  | nil =>
    simp [reduceRevStep,cubeWordEval]
  | cons h t =>
    by_cases h' : h=inverseLetter l
    · subst h
      rcases l with ⟨i,b⟩
      cases b <;> simp [reduceRevStep,inverseLetter,cubeWordEval,cubeWordEval_append]
    · simp [reduceRevStep,h',cubeWordEval_append]
      rw [show [h,l] = [h]++[l] by rfl,cubeWordEval_append,mul_assoc]

private theorem cubeWordEval_reduced_fold {G : Type*} [Group G] (P : Fin 5 → G)
    (w s : CWord) :
    cubeWordEval P (w.foldl reduceRevStep s).reverse =
      cubeWordEval P s.reverse*cubeWordEval P w := by
  induction w generalizing s with
  | nil => simp [cubeWordEval]
  | cons l t ih =>
    rcases l with ⟨i,b⟩
    simp only [List.foldl_cons,ih,cubeWordEval_reduced_step,cubeWordEval,mul_assoc,mul_one]

theorem cubeWordEval_reducedWord {G : Type*} [Group G] (P : Fin 5 → G) (w : CWord) :
    cubeWordEval P (reducedWord w)=cubeWordEval P w := by
  simp [reducedWord,cubeWordEval_reduced_fold,cubeWordEval]

def relativeWord (u v : CWord) : CWord := reducedWord (inverseWord u++v)

theorem cubeWordEval_relativeWord {G : Type*} [Group G] (P : Fin 5 → G) (u v : CWord) :
    cubeWordEval P (relativeWord u v)=(cubeWordEval P u)⁻¹*cubeWordEval P v := by
  rw [relativeWord,cubeWordEval_reducedWord,cubeWordEval_append,cubeWordEval_inverseWord]

def relativeLength (u v : CWord) : ℕ := (relativeWord u v).length

/-- The minimum relative conjugator length obtained by choosing one of
the three common reference frames. -/
def tripleReferenceLength (a b c : CWord) : ℕ :=
  min (relativeLength a b+relativeLength a c)
    (min (relativeLength b a+relativeLength b c) (relativeLength c a+relativeLength c b))

/-- The pair error may use the original reference or either of the two
individual conjugators as its common reference. -/
def pairReferenceLength (a b : CWord) : ℕ :=
  min (a.length+b.length)
    (min (a.length+relativeLength a b) (b.length+relativeLength a b))

def cubeRelativeCrossNumerator : ℕ :=
  ∑ v : CubeVertex, 3 * tripleReferenceLength
    (relativeConjugator v false 0) (relativeConjugator v false 1) (relativeConjugator v false 2)

def cubeRelativeDbNumerator : ℕ :=
  ∑ v : CubeVertex,
    let W := relativeConjugator v
    (pairReferenceLength (W false 2) (W false 0)+
    pairReferenceLength (W false 2) (W true 1)+
    pairReferenceLength (W true 1) (W false 0)+
    pairReferenceLength (W true 0) (W true 2)+
    pairReferenceLength (W true 0) (W false 1)+
    pairReferenceLength (W false 1) (W true 2))^2

/-- The reduced words give `C_cr=18/24=3/4` and
`C_db,rel(0)=286/48=143/24` exactly. These are coefficient totals,
rather than an assertion of the remaining analytic error bound. -/
theorem relative_cube_coefficient_totals :
    cubeRelativeCrossNumerator=18 ∧ cubeRelativeDbNumerator=286 := by decide

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
