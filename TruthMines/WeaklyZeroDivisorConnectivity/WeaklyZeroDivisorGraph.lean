import Mathlib.Algebra.Ring.Defs
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# The Weakly Zero-Divisor Graph of a Commutative Ring

For a commutative ring `R` with identity, the weakly zero-divisor graph `WΓ(R)` has vertex set
`Z(R)*` consisting of all nonzero zero-divisors of `R`, with distinct vertices `x` and `y`
adjacent whenever there exist nonzero elements `w ∈ ann(x)` and `z ∈ ann(y)` such that `w * z = 0`.

This module defines `weaklyZeroDivisorGraph R` and proves two structural facts that hold for
**every** commutative ring `R` with identity:

1. **Complete-multipartite structure** (`nonAdjRel_equivalence`): non-adjacency is an equivalence
   relation on `NonzeroZeroDivisor R`, so `weaklyZeroDivisorGraph R` is always a complete
   multipartite graph.
2. **Non-edgelessness** (`exists_adj_of_nontrivial`): whenever `NonzeroZeroDivisor R` has at least
   two elements, `weaklyZeroDivisorGraph R` has at least one edge (so the multipartite partition
   has at least two parts).
-/

set_option autoImplicit false

namespace WeaklyZeroDivisorConnectivity

/-- An element of a commutative ring `R` is a nonzero zero-divisor if it is nonzero and has a
nonzero annihilator in `R`. -/
def IsNonzeroZeroDivisor {R : Type*} [CommRing R] (elem : R) : Prop :=
  elem ≠ 0 ∧ ∃ ann : R, ann ≠ 0 ∧ elem * ann = 0

/-- The vertex type `Z(R)*` of nonzero zero-divisors of a commutative ring `R`. -/
abbrev NonzeroZeroDivisor (R : Type*) [CommRing R] :=
  { elem : R // IsNonzeroZeroDivisor elem }

/-- Every nonzero zero-divisor admits a nonzero left annihilator. -/
lemma exists_nonzero_annihilator {R : Type*} [CommRing R] (vertex : NonzeroZeroDivisor R) :
    ∃ ann : R, ann ≠ 0 ∧ ann * vertex.val = 0 := by
  rcases vertex.prop.2 with ⟨ann, hAnnNe, hMul⟩
  exact ⟨ann, hAnnNe, by rw [mul_comm]; exact hMul⟩

/-- The weakly zero-divisor graph `WΓ(R)` on the nonzero zero-divisors of a commutative ring `R`.
Distinct vertices `left` and `right` are adjacent iff there exist nonzero elements
`leftAnn ∈ ann(left)` and `rightAnn ∈ ann(right)` with `leftAnn * rightAnn = 0`. -/
def weaklyZeroDivisorGraph (R : Type*) [CommRing R] : SimpleGraph (NonzeroZeroDivisor R) where
  Adj left right :=
    left ≠ right ∧
    ∃ leftAnn rightAnn : R,
      leftAnn ≠ 0 ∧ leftAnn * left.val = 0 ∧
      rightAnn ≠ 0 ∧ rightAnn * right.val = 0 ∧
      leftAnn * rightAnn = 0
  symm := ⟨by
    rintro left right ⟨hNe, leftAnn, rightAnn, hLeftNe, hLeftMul, hRightNe, hRightMul, hProd⟩
    exact ⟨hNe.symm, rightAnn, leftAnn, hRightNe, hRightMul, hLeftNe, hLeftMul,
      by rw [mul_comm]; exact hProd⟩⟩
  loopless := ⟨fun _ hAdj => hAdj.1 rfl⟩

/-- Explicit adjacency characterization for `weaklyZeroDivisorGraph R`. -/
lemma weaklyZeroDivisorGraph_adj_iff {R : Type*} [CommRing R]
    (left right : NonzeroZeroDivisor R) :
    (weaklyZeroDivisorGraph R).Adj left right ↔
      left ≠ right ∧
      ∃ leftAnn rightAnn : R,
        leftAnn ≠ 0 ∧ leftAnn * left.val = 0 ∧
        rightAnn ≠ 0 ∧ rightAnn * right.val = 0 ∧
        leftAnn * rightAnn = 0 :=
  Iff.rfl

/-- Non-adjacency relation on the weakly zero-divisor graph `WΓ(R)`. -/
def nonAdjRel (R : Type*) [CommRing R] (left right : NonzeroZeroDivisor R) : Prop :=
  ¬ (weaklyZeroDivisorGraph R).Adj left right

/-- **Complete-multipartite structure theorem**: non-adjacency in `weaklyZeroDivisorGraph R` is an
equivalence relation for every commutative ring `R`. -/
theorem nonAdjRel_equivalence (R : Type*) [CommRing R] : Equivalence (nonAdjRel R) where
  refl vertex := (weaklyZeroDivisorGraph R).loopless.irrefl vertex
  symm hNonAdj hAdj := hNonAdj hAdj.symm
  trans := by
    intro left mid right hLeftMid hMidRight hLeftRight
    by_cases hEqLeftMid : left = mid
    · subst hEqLeftMid
      exact hMidRight hLeftRight
    · by_cases hEqMidRight : mid = right
      · subst hEqMidRight
        exact hLeftMid hLeftRight
      · rcases hLeftRight with
          ⟨_, leftAnn, rightAnn, hLeftAnnNe, hLeftAnnMul, hRightAnnNe, hRightAnnMul, hAnnProd⟩
        rcases exists_nonzero_annihilator mid with ⟨midAnn, hMidAnnNe, hMidAnnMul⟩
        have hLeftMidAnnNe : leftAnn * midAnn ≠ 0 := by
          intro hZero
          exact hLeftMid ⟨hEqLeftMid, leftAnn, midAnn,
            hLeftAnnNe, hLeftAnnMul, hMidAnnNe, hMidAnnMul, hZero⟩
        have hLeftMidAnnMul : (leftAnn * midAnn) * mid.val = 0 := by
          rw [mul_assoc, hMidAnnMul, mul_zero]
        have hCombinedProd : (leftAnn * midAnn) * rightAnn = 0 := by
          rw [mul_right_comm, hAnnProd, zero_mul]
        exact hMidRight ⟨hEqMidRight, leftAnn * midAnn, rightAnn,
          hLeftMidAnnNe, hLeftMidAnnMul, hRightAnnNe, hRightAnnMul, hCombinedProd⟩

/-- Setoid induced by non-adjacency in `weaklyZeroDivisorGraph R`. -/
def nonAdjSetoid (R : Type*) [CommRing R] : Setoid (NonzeroZeroDivisor R) where
  r := nonAdjRel R
  iseqv := nonAdjRel_equivalence R

/-- Two vertices are adjacent in `weaklyZeroDivisorGraph R` iff they lie in distinct equivalence
classes of `nonAdjSetoid R`. -/
lemma weaklyZeroDivisorGraph_adj_iff_not_nonAdjRel {R : Type*} [CommRing R]
    (left right : NonzeroZeroDivisor R) :
    (weaklyZeroDivisorGraph R).Adj left right ↔ ¬ nonAdjRel R left right := by
  simp [nonAdjRel]

/-- Whenever `NonzeroZeroDivisor R` has at least two elements, `weaklyZeroDivisorGraph R` has at
least one edge. -/
theorem exists_adj_of_nontrivial (R : Type*) [CommRing R] [Nontrivial (NonzeroZeroDivisor R)] :
    ∃ left right : NonzeroZeroDivisor R, (weaklyZeroDivisorGraph R).Adj left right := by
  obtain ⟨baseVertex⟩ := (inferInstance : Nonempty (NonzeroZeroDivisor R))
  rcases exists_nonzero_annihilator baseVertex with ⟨annElem, hAnnNe, hAnnMul⟩
  let annVertex : NonzeroZeroDivisor R :=
    ⟨annElem, hAnnNe, baseVertex.val, baseVertex.prop.1, hAnnMul⟩
  by_cases hEqAnn : baseVertex = annVertex
  · have hSqZero : baseVertex.val * baseVertex.val = 0 := by
      have hValEq : baseVertex.val = annElem := congrArg Subtype.val hEqAnn
      rw [hValEq]
      calc
        annElem * annElem = annElem * baseVertex.val := by rw [← hValEq]
        _ = 0 := hAnnMul
    obtain ⟨otherVertex, hOtherNe⟩ := exists_ne baseVertex
    rcases exists_nonzero_annihilator otherVertex with ⟨otherAnn, hOtherAnnNe, hOtherAnnMul⟩
    by_cases hCrossZero : baseVertex.val * otherAnn = 0
    · exact ⟨baseVertex, otherVertex, hOtherNe.symm, baseVertex.val, otherAnn,
        baseVertex.prop.1, hSqZero, hOtherAnnNe, hOtherAnnMul, hCrossZero⟩
    · let sharedAnn : R := baseVertex.val * otherAnn
      have hSharedMulBase : sharedAnn * baseVertex.val = 0 := by
        dsimp [sharedAnn]
        rw [mul_right_comm, hSqZero, zero_mul]
      have hSharedMulOther : sharedAnn * otherVertex.val = 0 := by
        dsimp [sharedAnn]
        rw [mul_assoc, hOtherAnnMul, mul_zero]
      have hSharedSq : sharedAnn * sharedAnn = 0 := by
        dsimp [sharedAnn]
        calc
          baseVertex.val * otherAnn * (baseVertex.val * otherAnn)
              = (baseVertex.val * baseVertex.val) * (otherAnn * otherAnn) := by
                  rw [mul_assoc, mul_left_comm otherAnn, ← mul_assoc]
          _ = 0 := by rw [hSqZero, zero_mul]
      exact ⟨baseVertex, otherVertex, hOtherNe.symm, sharedAnn, sharedAnn,
        hCrossZero, hSharedMulBase, hCrossZero, hSharedMulOther, hSharedSq⟩
  · have hBaseMulAnn : baseVertex.val * annVertex.val = 0 := by
      dsimp [annVertex]
      rw [mul_comm]
      exact hAnnMul
    exact ⟨baseVertex, annVertex, hEqAnn, annElem, baseVertex.val,
      hAnnNe, hAnnMul, baseVertex.prop.1, hBaseMulAnn, hAnnMul⟩

end WeaklyZeroDivisorConnectivity
