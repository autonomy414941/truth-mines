import CasselsPlaceEmbeddingComparisonScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFixedPointOverCompletionEmbeddingScratch

open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.EllipticArithmetic.Selmer
open CasselsNormalEmbeddingComparisonScratch CasselsPlaceEmbeddingComparisonScratch
open CasselsWeierstrassCompletionTwistScratch
open WeierstrassCurve Affine
open scoped Classical

variable {K C : Type} [Field K] [Field C] [NumberField K] [NumberField C]
    [Algebra K C] [IsGalois K C]
variable {v : Place K} {w : Place C} (h : w.comap (algebraMap K C) = v)
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]

local notation "Fv" => v.Completion
local notation "T" => AlgebraicClosure Fv

/-- Geometric points fixed by the kernel of absolute restriction to
the embedded completion descend to the actual completion field. -/
theorem exists_completionPoint_of_fixed (P : Affine.Point (W.baseChange T))
    (hP : letI := Place.mapAlgebra (algebraMap K C) h
      letI := Place.mapAlgebra_isGalois h
      ∀ s : Field.absoluteGaloisGroup Fv, restrictAlong (upperCompletionEmbedding h) s = 1 →
        Point.map (absAutOver K Fv s).toAlgHom P = P) :
    letI := completionAlg (K := K) w
    ∃ Q : Affine.Point (W.baseChange w.Completion),
      Point.map (upperCompletionRestrictedEmbedding h) Q = P := by
  letI := completionAlg (K := K) w
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := Place.mapAlgebra_isGalois h
  let j := upperCompletionEmbedding h
  let ν := upperCompletionRestrictedEmbedding h
  cases P with
  | zero => exact ⟨0,rfl⟩
  | some x y hxy =>
    have hFix (s : Gal(T/Fv)) (hs : restrictAlong j s = 1) : s x = x ∧ s y = y := by
      have he := hP s hs
      simp only [Point.map_some,Point.some.injEq] at he
      exact he
    obtain ⟨a,ha⟩ := exists_preimage_of_restriction_fixed j x (fun s hs => (hFix s hs).1)
    obtain ⟨b,hb⟩ := exists_preimage_of_restriction_fixed j y (fun s hs => (hFix s hs).2)
    have ha' : ν a = x := ha
    have hb' : ν b = y := hb
    have hn : (W.baseChange w.Completion).Nonsingular a b := by
      apply (W.baseChange_nonsingular ν.injective a b).1
      simpa only [ha',hb'] using hxy
    refine ⟨Point.some a b hn,?_⟩
    change Point.map ν (Point.some a b hn) = Point.some x y hxy
    simp only [Point.map_some,ha',hb']

#print axioms exists_completionPoint_of_fixed

end CasselsFixedPointOverCompletionEmbeddingScratch
