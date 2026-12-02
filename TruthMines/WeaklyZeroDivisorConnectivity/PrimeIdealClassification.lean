import Mathlib.Algebra.Field.IsField
import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import TruthMines.WeaklyZeroDivisorConnectivity.CompleteMultipartiteConnectivity
import TruthMines.WeaklyZeroDivisorConnectivity.WeaklyZeroDivisorGraph

/-!
# Prime-Ideal Field-Localization Classification of Weakly Zero-Divisor Graphs

This module establishes the exact algebraic classification of all non-singleton parts and all
minimal cut-sets of `weaklyZeroDivisorGraph R` for an arbitrary commutative ring `R` with identity:

1. For every non-universal vertex `x ∈ Z(R)*` (i.e. a vertex lying in a non-singleton
   non-adjacency class), the nonzero annihilators `annNonzero x` form a multiplicatively closed
   set, and the ideal `primeIdealOfNonUniversal x := { a : R | ∃ r ∈ annNonzero x, a * r = 0 }`
   is a minimal prime ideal of `R` whose localization `Localization.AtPrime P` is a field.
2. The non-adjacency class of `x` coincides with
   `primeZeroDivisorClass P := { w ∈ Z(R)* | ann(w) ∩ P = {0} }`.
3. Conversely, whenever `P` is a minimal prime ideal of `R` with `IsField (Localization.AtPrime P)`
   and `(primeZeroDivisorClass P).Nontrivial`, `primeZeroDivisorClass P` is a non-singleton
   non-adjacency class recovering `P` uniquely.
4. Consequently (`isMinimalCutSet_weaklyZeroDivisorGraph_iff`), the minimal cut-sets of
   `weaklyZeroDivisorGraph R` are precisely the complements `(primeZeroDivisorClass P)ᶜ` as `P`
   ranges over minimal primes of `R` with field localization and nontrivial
   `primeZeroDivisorClass P`.
5. Finally (`nonempty_nonzeroZeroDivisor_of_infinite_minimalPrimes`), any commutative ring with
   infinitely many minimal primes automatically has a nonzero zero-divisor.
-/

set_option autoImplicit false

namespace WeaklyZeroDivisorConnectivity

variable {R : Type*} [CommRing R]

/-- The set of nonzero annihilators of a nonzero zero-divisor `vertex`. -/
def annNonzero (vertex : NonzeroZeroDivisor R) : Set R :=
  { ann : R | ann ≠ 0 ∧ ann * vertex.val = 0 }

/-- The set of ring elements annihilated by at least one nonzero annihilator of `vertex`. -/
def annZeroCarrier (vertex : NonzeroZeroDivisor R) : Set R :=
  { elem : R | ∃ ann ∈ annNonzero vertex, elem * ann = 0 }

/-- Every nonzero zero-divisor has a nonempty set of nonzero annihilators. -/
lemma annNonzero_nonempty (vertex : NonzeroZeroDivisor R) : (annNonzero vertex).Nonempty :=
  exists_nonzero_annihilator vertex

/-- For any non-universal vertex in `weaklyZeroDivisorGraph R`, its set of nonzero annihilators
is closed under multiplication. -/
lemma annNonzero_mul_mem {vertex : NonzeroZeroDivisor R}
    (hNonUniv : ∃ other : NonzeroZeroDivisor R,
      other ≠ vertex ∧ ¬ (weaklyZeroDivisorGraph R).Adj vertex other)
    {leftAnn rightAnn : R}
    (hLeft : leftAnn ∈ annNonzero vertex) (hRight : rightAnn ∈ annNonzero vertex) :
    leftAnn * rightAnn ∈ annNonzero vertex := by
  refine ⟨?_, ?_⟩
  · intro hProdZero
    rcases hNonUniv with ⟨other, hOtherNe, hNotAdj⟩
    rcases exists_nonzero_annihilator other with ⟨otherAnn, hOtherAnnNe, hOtherAnnMul⟩
    have hLeftOtherNe : leftAnn * otherAnn ≠ 0 := by
      intro hZero
      exact hNotAdj ⟨hOtherNe.symm, leftAnn, otherAnn,
        hLeft.1, hLeft.2, hOtherAnnNe, hOtherAnnMul, hZero⟩
    have hLeftOtherMul : (leftAnn * otherAnn) * other.val = 0 := by
      rw [mul_assoc, hOtherAnnMul, mul_zero]
    have hRightCombined : rightAnn * (leftAnn * otherAnn) = 0 := by
      rw [← mul_assoc, mul_comm rightAnn leftAnn, hProdZero, zero_mul]
    exact hNotAdj ⟨hOtherNe.symm, rightAnn, leftAnn * otherAnn,
      hRight.1, hRight.2, hLeftOtherNe, hLeftOtherMul, hRightCombined⟩
  · rw [mul_assoc, hRight.2, mul_zero]

/-- The prime ideal attached to a non-universal vertex `vertex` of `weaklyZeroDivisorGraph R`,
with underlying set `{ a : R | ∃ r ∈ annNonzero vertex, a * r = 0 }`. -/
def primeIdealOfNonUniversal (vertex : NonzeroZeroDivisor R)
    (hNonUniv : ∃ other : NonzeroZeroDivisor R,
      other ≠ vertex ∧ ¬ (weaklyZeroDivisorGraph R).Adj vertex other) : Ideal R where
  carrier := annZeroCarrier vertex
  add_mem' := by
    rintro leftElem rightElem ⟨leftAnn, hLeftAnn, hLeftMul⟩ ⟨rightAnn, hRightAnn, hRightMul⟩
    refine ⟨leftAnn * rightAnn, annNonzero_mul_mem hNonUniv hLeftAnn hRightAnn, ?_⟩
    rw [add_mul, ← mul_assoc, hLeftMul, zero_mul, zero_add, mul_left_comm, hRightMul, mul_zero]
  zero_mem' := by
    rcases annNonzero_nonempty vertex with ⟨ann, hAnn⟩
    exact ⟨ann, hAnn, zero_mul ann⟩
  smul_mem' := by
    rintro scalar elem ⟨ann, hAnn, hMul⟩
    exact ⟨ann, hAnn, by change (scalar * elem) * ann = 0; rw [mul_assoc, hMul, mul_zero]⟩

/-- The ideal `primeIdealOfNonUniversal vertex hNonUniv` is prime. -/
theorem primeIdealOfNonUniversal_isPrime (vertex : NonzeroZeroDivisor R)
    (hNonUniv : ∃ other : NonzeroZeroDivisor R,
      other ≠ vertex ∧ ¬ (weaklyZeroDivisorGraph R).Adj vertex other) :
    (primeIdealOfNonUniversal vertex hNonUniv).IsPrime := by
  refine ⟨?_, ?_⟩
  · intro hTop
    have hOneMem : (1 : R) ∈ primeIdealOfNonUniversal vertex hNonUniv := by
      rw [hTop]
      exact Submodule.mem_top
    rcases hOneMem with ⟨ann, hAnn, hOneMul⟩
    rw [one_mul] at hOneMul
    exact hAnn.1 hOneMul
  · rintro leftElem rightElem ⟨ann, hAnn, hProdMul⟩
    by_cases hLeftZero : leftElem * ann = 0
    · exact Or.inl ⟨ann, hAnn, hLeftZero⟩
    · refine Or.inr ⟨leftElem * ann, ⟨hLeftZero, ?_⟩, ?_⟩
      · rw [mul_assoc, hAnn.2, mul_zero]
      · rw [← mul_assoc, mul_comm rightElem leftElem, hProdMul]

/-- No nonzero annihilator of `vertex` lies in `primeIdealOfNonUniversal vertex hNonUniv`. -/
lemma annNonzero_not_mem_primeIdealOfNonUniversal {vertex : NonzeroZeroDivisor R}
    (hNonUniv : ∃ other : NonzeroZeroDivisor R,
      other ≠ vertex ∧ ¬ (weaklyZeroDivisorGraph R).Adj vertex other)
    {ann : R} (hAnn : ann ∈ annNonzero vertex) :
    ann ∉ primeIdealOfNonUniversal vertex hNonUniv := by
  rintro ⟨otherAnn, hOtherAnn, hProdZero⟩
  exact (annNonzero_mul_mem hNonUniv hAnn hOtherAnn).1 hProdZero

/-- For any prime ideal `primeIdeal` of a commutative ring `R`, the localization
`Localization.AtPrime primeIdeal` is a field iff every element of `primeIdeal` is annihilated by
some element outside `primeIdeal`. -/
theorem isField_localization_atPrime_iff (primeIdeal : Ideal R) [primeIdeal.IsPrime] :
    IsField (Localization.AtPrime primeIdeal) ↔
      ∀ elem ∈ primeIdeal, ∃ denom : R, denom ∉ primeIdeal ∧ elem * denom = 0 := by
  constructor
  · intro hField elem hElemMem
    have hMapZero : algebraMap R (Localization.AtPrime primeIdeal) elem = 0 := by
      by_contra hMapNe
      rcases hField.mul_inv_cancel hMapNe with ⟨invElem, hInvMul⟩
      rcases IsLocalization.mk'_surjective primeIdeal.primeCompl invElem with
        ⟨⟨num, denom⟩, hInvEq⟩
      rw [← hInvEq] at hInvMul
      have hOneEq :
          IsLocalization.mk' (Localization.AtPrime primeIdeal) (elem * num) denom =
            IsLocalization.mk' (Localization.AtPrime primeIdeal) (1 : R)
              (1 : primeIdeal.primeCompl) := by
        calc
          IsLocalization.mk' (Localization.AtPrime primeIdeal) (elem * num) denom
              = algebraMap R (Localization.AtPrime primeIdeal) elem *
                  IsLocalization.mk' (Localization.AtPrime primeIdeal) num denom := by
                    rw [IsLocalization.mul_mk'_eq_mk'_of_mul]
          _ = 1 := hInvMul
          _ = IsLocalization.mk' (Localization.AtPrime primeIdeal) (1 : R)
                (1 : primeIdeal.primeCompl) := by
                rw [IsLocalization.mk'_one, map_one]
      rcases (IsLocalization.mk'_eq_iff_eq.mp hOneEq) |>
          (IsLocalization.eq_iff_exists primeIdeal.primeCompl _).mp with ⟨witness, hWitnessEq⟩
      have hProdMem : (witness : R) * (denom : R) ∈ primeIdeal := by
        have hEq : (witness : R) * (denom : R) = (witness : R) * (elem * num) := by
          simpa [mul_one, one_mul, mul_assoc] using hWitnessEq.symm
        rw [hEq]
        exact primeIdeal.mul_mem_left (witness : R) (primeIdeal.mul_mem_right num hElemMem)
      exact (primeIdeal.primeCompl.mul_mem witness.prop denom.prop) hProdMem
    rcases (IsLocalization.map_eq_zero_iff primeIdeal.primeCompl
      (Localization.AtPrime primeIdeal) elem).mp hMapZero with ⟨denom, hDenomMul⟩
    exact ⟨denom.val, denom.prop, by rw [mul_comm]; exact hDenomMul⟩
  · intro hKill
    have hNontriv : Nontrivial (Localization.AtPrime primeIdeal) :=
      IsLocalization.AtPrime.nontrivial (Localization.AtPrime primeIdeal) primeIdeal
    refine ⟨hNontriv.exists_pair_ne, mul_comm, ?_⟩
    intro locElem hLocNe
    rcases IsLocalization.mk'_surjective primeIdeal.primeCompl locElem with
      ⟨⟨num, denom⟩, hLocEq⟩
    have hNumNotMem : num ∉ primeIdeal := by
      intro hNumMem
      rcases hKill num hNumMem with ⟨ann, hAnnNotMem, hAnnMul⟩
      apply hLocNe
      rw [← hLocEq]
      exact (IsLocalization.mk'_eq_zero_iff (M := primeIdeal.primeCompl)
        (S := Localization.AtPrime primeIdeal) num denom).mpr
        ⟨⟨ann, hAnnNotMem⟩, by rw [mul_comm]; exact hAnnMul⟩
    refine ⟨IsLocalization.mk' (Localization.AtPrime primeIdeal) denom.val
      (⟨num, hNumNotMem⟩ : primeIdeal.primeCompl), ?_⟩
    rw [← hLocEq]
    exact IsLocalization.mk'_mul_mk'_eq_one (M := primeIdeal.primeCompl)
      (S := Localization.AtPrime primeIdeal) (⟨num, hNumNotMem⟩ : primeIdeal.primeCompl) denom

/-- Any prime ideal whose localization is a field is automatically a minimal prime ideal. -/
theorem mem_minimalPrimes_of_isField_localization (primeIdeal : Ideal R) [primeIdeal.IsPrime]
    (hField : IsField (Localization.AtPrime primeIdeal)) :
    primeIdeal ∈ minimalPrimes R := by
  rw [minimalPrimes_eq_minimals]
  refine ⟨inferInstance, ?_⟩
  intro subPrime hSubPrime hSubLe elem hElemMem
  rcases (isField_localization_atPrime_iff primeIdeal).mp hField elem hElemMem with
    ⟨denom, hDenomNotMem, hMulZero⟩
  have hDenomNotSub : denom ∉ subPrime := fun hInSub => hDenomNotMem (hSubLe hInSub)
  have hZeroMem : elem * denom ∈ subPrime := by
    rw [hMulZero]
    exact subPrime.zero_mem
  exact (hSubPrime.mem_or_mem hZeroMem).resolve_right hDenomNotSub

/-- The localization of `R` at `primeIdealOfNonUniversal vertex hNonUniv` is a field. -/
theorem isField_localization_primeIdealOfNonUniversal (vertex : NonzeroZeroDivisor R)
    (hNonUniv : ∃ other : NonzeroZeroDivisor R,
      other ≠ vertex ∧ ¬ (weaklyZeroDivisorGraph R).Adj vertex other) :
    have : (primeIdealOfNonUniversal vertex hNonUniv).IsPrime :=
      primeIdealOfNonUniversal_isPrime vertex hNonUniv
    IsField (Localization.AtPrime (primeIdealOfNonUniversal vertex hNonUniv)) := by
  have : (primeIdealOfNonUniversal vertex hNonUniv).IsPrime :=
    primeIdealOfNonUniversal_isPrime vertex hNonUniv
  rw [isField_localization_atPrime_iff]
  rintro elem ⟨ann, hAnn, hMulZero⟩
  exact ⟨ann, annNonzero_not_mem_primeIdealOfNonUniversal hNonUniv hAnn, hMulZero⟩

/-- The prime ideal attached to a non-universal vertex is a minimal prime of `R`. -/
theorem primeIdealOfNonUniversal_mem_minimalPrimes (vertex : NonzeroZeroDivisor R)
    (hNonUniv : ∃ other : NonzeroZeroDivisor R,
      other ≠ vertex ∧ ¬ (weaklyZeroDivisorGraph R).Adj vertex other) :
    primeIdealOfNonUniversal vertex hNonUniv ∈ minimalPrimes R := by
  have : (primeIdealOfNonUniversal vertex hNonUniv).IsPrime :=
    primeIdealOfNonUniversal_isPrime vertex hNonUniv
  exact mem_minimalPrimes_of_isField_localization (primeIdealOfNonUniversal vertex hNonUniv)
    (isField_localization_primeIdealOfNonUniversal vertex hNonUniv)

/-- For an ideal `primeIdeal` of `R`, the set of nonzero zero-divisors whose annihilator meets
`primeIdeal` trivially: `{ w ∈ Z(R)* | ann(w) ∩ primeIdeal = {0} }`. -/
def primeZeroDivisorClass (primeIdeal : Ideal R) : Set (NonzeroZeroDivisor R) :=
  { vertex : NonzeroZeroDivisor R |
      ∀ ann : R, ann * vertex.val = 0 → ann ∈ primeIdeal → ann = 0 }

/-- The non-adjacency class of a non-universal vertex `vertex` equals the prime zero-divisor class
of `primeIdealOfNonUniversal vertex hNonUniv`. -/
theorem nonAdjClass_eq_primeZeroDivisorClass (vertex : NonzeroZeroDivisor R)
    (hNonUniv : ∃ other : NonzeroZeroDivisor R,
      other ≠ vertex ∧ ¬ (weaklyZeroDivisorGraph R).Adj vertex other) :
    { other : NonzeroZeroDivisor R | ¬ (weaklyZeroDivisorGraph R).Adj vertex other } =
      primeZeroDivisorClass (primeIdealOfNonUniversal vertex hNonUniv) := by
  ext other
  constructor
  · intro hNotAdj ann hAnnMul hAnnMem
    by_contra hAnnNe
    rcases hAnnMem with ⟨baseAnn, hBaseAnn, hAnnProd⟩
    by_cases hEq : vertex = other
    · subst hEq
      have hAnnInBase : ann ∈ annNonzero vertex := ⟨hAnnNe, hAnnMul⟩
      exact (annNonzero_mul_mem hNonUniv hAnnInBase hBaseAnn).1 hAnnProd
    · exact hNotAdj ⟨hEq, baseAnn, ann,
        hBaseAnn.1, hBaseAnn.2, hAnnNe, hAnnMul, by rw [mul_comm]; exact hAnnProd⟩
  · intro hInClass hAdj
    rcases hAdj with ⟨_, leftAnn, rightAnn, hLeftNe, hLeftMul, hRightNe, hRightMul, hProd⟩
    have hRightMem : rightAnn ∈ primeIdealOfNonUniversal vertex hNonUniv :=
      ⟨leftAnn, ⟨hLeftNe, hLeftMul⟩, by rw [mul_comm]; exact hProd⟩
    exact hRightNe (hInClass rightAnn hRightMul hRightMem)

/-- Every `primeZeroDivisorClass primeIdeal` for a prime ideal `primeIdeal` is an independent set
in `weaklyZeroDivisorGraph R`. -/
lemma not_adj_of_mem_primeZeroDivisorClass {primeIdeal : Ideal R} [hPrime : primeIdeal.IsPrime]
    {left right : NonzeroZeroDivisor R}
    (hLeft : left ∈ primeZeroDivisorClass primeIdeal)
    (hRight : right ∈ primeZeroDivisorClass primeIdeal) :
    ¬ (weaklyZeroDivisorGraph R).Adj left right := by
  rintro ⟨_, leftAnn, rightAnn, hLeftNe, hLeftMul, hRightNe, hRightMul, hProd⟩
  have hZeroMem : leftAnn * rightAnn ∈ primeIdeal := by
    rw [hProd]
    exact primeIdeal.zero_mem
  rcases hPrime.mem_or_mem hZeroMem with hLeftMem | hRightMem
  · exact hLeftNe (hLeft leftAnn hLeftMul hLeftMem)
  · exact hRightNe (hRight rightAnn hRightMul hRightMem)

/-- Converse and uniqueness: if `primeIdeal` is a prime ideal with field localization and
`vertex ∈ primeZeroDivisorClass primeIdeal` is non-universal, then `primeIdealOfNonUniversal`
recovers `primeIdeal` identically. -/
theorem primeIdealOfNonUniversal_eq_of_isField_localization
    (primeIdeal : Ideal R) [primeIdeal.IsPrime]
    (hField : IsField (Localization.AtPrime primeIdeal))
    {vertex : NonzeroZeroDivisor R} (hVertexMem : vertex ∈ primeZeroDivisorClass primeIdeal)
    (hNonUniv : ∃ other : NonzeroZeroDivisor R,
      other ≠ vertex ∧ ¬ (weaklyZeroDivisorGraph R).Adj vertex other) :
    primeIdealOfNonUniversal vertex hNonUniv = primeIdeal := by
  have hLe : primeIdealOfNonUniversal vertex hNonUniv ≤ primeIdeal := by
    rintro elem ⟨ann, hAnn, hMulZero⟩
    have hAnnNotMem : ann ∉ primeIdeal := fun hMem => hAnn.1 (hVertexMem ann hAnn.2 hMem)
    have hZeroMem : elem * ann ∈ primeIdeal := by
      rw [hMulZero]
      exact primeIdeal.zero_mem
    exact (Ideal.IsPrime.mem_or_mem inferInstance hZeroMem).resolve_right hAnnNotMem
  have hMin : Minimal Ideal.IsPrime primeIdeal := by
    simpa [minimalPrimes_eq_minimals] using
      mem_minimalPrimes_of_isField_localization primeIdeal hField
  exact le_antisymm hLe (hMin.2 (primeIdealOfNonUniversal_isPrime vertex hNonUniv) hLe)

/-- Converse for non-adjacency classes: any nontrivial `primeZeroDivisorClass primeIdeal` of a
prime ideal with field localization equals the non-adjacency class of each of its elements. -/
theorem primeZeroDivisorClass_eq_nonAdjClass
    (primeIdeal : Ideal R) [primeIdeal.IsPrime]
    (hField : IsField (Localization.AtPrime primeIdeal))
    (hNontriv : (primeZeroDivisorClass primeIdeal).Nontrivial)
    {vertex : NonzeroZeroDivisor R} (hVertexMem : vertex ∈ primeZeroDivisorClass primeIdeal) :
    primeZeroDivisorClass primeIdeal =
      { other : NonzeroZeroDivisor R | ¬ (weaklyZeroDivisorGraph R).Adj vertex other } := by
  rcases hNontriv.exists_ne vertex with ⟨other, hOtherMem, hOtherNe⟩
  have hNonUniv :
      ∃ witness : NonzeroZeroDivisor R,
        witness ≠ vertex ∧ ¬ (weaklyZeroDivisorGraph R).Adj vertex witness :=
    ⟨other, hOtherNe, not_adj_of_mem_primeZeroDivisorClass hVertexMem hOtherMem⟩
  rw [nonAdjClass_eq_primeZeroDivisorClass vertex hNonUniv,
    primeIdealOfNonUniversal_eq_of_isField_localization primeIdeal hField hVertexMem hNonUniv]

/-- **Minimal cut-set classification theorem**: for every commutative ring `R`, a subset `cutSet`
of `NonzeroZeroDivisor R` is a minimal cut-set of `weaklyZeroDivisorGraph R` iff it is the
complement `(primeZeroDivisorClass primeIdeal)ᶜ` for a minimal prime ideal `primeIdeal` whose
localization `Localization.AtPrime primeIdeal` is a field and whose zero-divisor class is
nontrivial. -/
theorem isMinimalCutSet_weaklyZeroDivisorGraph_iff
    (cutSet : Set (NonzeroZeroDivisor R)) :
    IsMinimalCutSet (weaklyZeroDivisorGraph R) cutSet ↔
      ∃ (primeIdeal : Ideal R) (hPrime : primeIdeal.IsPrime),
        letI : primeIdeal.IsPrime := hPrime
        primeIdeal ∈ minimalPrimes R ∧
        IsField (Localization.AtPrime primeIdeal) ∧
        (primeZeroDivisorClass primeIdeal).Nontrivial ∧
        cutSet = (primeZeroDivisorClass primeIdeal)ᶜ := by
  rw [isMinimalCutSet_iff_of_completeMultipartite (nonAdjRel_equivalence R)]
  constructor
  · rintro ⟨baseVertex, hNonUniv, rfl⟩
    let primeIdeal := primeIdealOfNonUniversal baseVertex hNonUniv
    have hPrime : primeIdeal.IsPrime := primeIdealOfNonUniversal_isPrime baseVertex hNonUniv
    refine ⟨primeIdeal, hPrime, primeIdealOfNonUniversal_mem_minimalPrimes baseVertex hNonUniv,
      isField_localization_primeIdealOfNonUniversal baseVertex hNonUniv, ?_, ?_⟩
    · rcases hNonUniv with ⟨otherVertex, hOtherNe, hNotAdj⟩
      have hClassEq := nonAdjClass_eq_primeZeroDivisorClass baseVertex ⟨otherVertex, hOtherNe, hNotAdj⟩
      have hBaseIn : baseVertex ∈ primeZeroDivisorClass primeIdeal := by
        rw [← hClassEq]
        exact (weaklyZeroDivisorGraph R).loopless.irrefl baseVertex
      have hOtherIn : otherVertex ∈ primeZeroDivisorClass primeIdeal := by
        rw [← hClassEq]
        exact hNotAdj
      exact ⟨baseVertex, hBaseIn, otherVertex, hOtherIn, hOtherNe.symm⟩
    · ext other
      have hClassEq := nonAdjClass_eq_primeZeroDivisorClass baseVertex hNonUniv
      change (weaklyZeroDivisorGraph R).Adj baseVertex other ↔
        other ∉ primeZeroDivisorClass primeIdeal
      rw [← hClassEq]
      simp
  · rintro ⟨primeIdeal, hPrime, _, hField, hNontriv, rfl⟩
    rcases hNontriv with ⟨baseVertex, hBaseMem, otherVertex, hOtherMem, hNe⟩
    have hNotAdj : ¬ (weaklyZeroDivisorGraph R).Adj baseVertex otherVertex :=
      not_adj_of_mem_primeZeroDivisorClass hBaseMem hOtherMem
    refine ⟨baseVertex, ⟨otherVertex, hNe.symm, hNotAdj⟩, ?_⟩
    have hClassEq := primeZeroDivisorClass_eq_nonAdjClass primeIdeal hField
      ⟨baseVertex, hBaseMem, otherVertex, hOtherMem, hNe⟩ hBaseMem
    ext other
    change other ∉ primeZeroDivisorClass primeIdeal ↔
      (weaklyZeroDivisorGraph R).Adj baseVertex other
    rw [hClassEq]
    simp

/-- `weaklyZeroDivisorGraph R` is complete (`⊤`) iff no minimal prime with field localization has
a nontrivial `primeZeroDivisorClass`. -/
theorem weaklyZeroDivisorGraph_eq_top_iff :
    weaklyZeroDivisorGraph R = ⊤ ↔
      ∀ (primeIdeal : Ideal R) (hPrime : primeIdeal.IsPrime),
        letI : primeIdeal.IsPrime := hPrime
        primeIdeal ∈ minimalPrimes R →
        IsField (Localization.AtPrime primeIdeal) →
        ¬ (primeZeroDivisorClass primeIdeal).Nontrivial := by
  constructor
  · intro hTop primeIdeal hPrime _ _ hNontriv
    rcases hNontriv with ⟨leftVertex, hLeftMem, rightVertex, hRightMem, hNe⟩
    have hAdj : (weaklyZeroDivisorGraph R).Adj leftVertex rightVertex := by
      rw [hTop]
      exact hNe
    exact not_adj_of_mem_primeZeroDivisorClass hLeftMem hRightMem hAdj
  · intro hNoNontriv
    by_contra hNeTop
    have hHasCut : ∃ cutSet : Set (NonzeroZeroDivisor R),
        IsCutSet (weaklyZeroDivisorGraph R) cutSet :=
      (exists_isCutSet_iff_ne_top (weaklyZeroDivisorGraph R)).mpr hNeTop
    rcases hHasCut with ⟨cutSet, hCut⟩
    rcases neighborSet_subset_of_isCutSet (nonAdjRel_equivalence R) hCut with
      ⟨baseVertex, otherVertex, hOtherNe, hNotAdj, _⟩
    have hMinCut : IsMinimalCutSet (weaklyZeroDivisorGraph R)
        ((weaklyZeroDivisorGraph R).neighborSet baseVertex) :=
      (isMinimalCutSet_iff_of_completeMultipartite (nonAdjRel_equivalence R) _).mpr
        ⟨baseVertex, ⟨otherVertex, hOtherNe, hNotAdj⟩, rfl⟩
    rcases (isMinimalCutSet_weaklyZeroDivisorGraph_iff _).mp hMinCut with
      ⟨primeIdeal, hPrime, hMinPrime, hField, hNontriv, _⟩
    exact hNoNontriv primeIdeal hPrime hMinPrime hField hNontriv

/-- Any commutative ring with infinitely many minimal primes automatically has a nonzero
zero-divisor (neither the zero ring nor an integral domain can have infinitely many minimal
primes). -/
theorem nonempty_nonzeroZeroDivisor_of_infinite_minimalPrimes
    (hInf : (minimalPrimes R).Infinite) :
    Nonempty (NonzeroZeroDivisor R) := by
  have hBotNeTop : (⊥ : Ideal R) ≠ ⊤ := by
    intro hEqTop
    have hEmpty : minimalPrimes R = ∅ := by
      ext primeIdeal
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hMem
      have hPrime : primeIdeal.IsPrime := hMem.1.1
      apply hPrime.ne_top
      exact top_unique (hEqTop ▸ bot_le)
    exact hInf (hEmpty ▸ Set.finite_empty)
  have hBotNotPrime : ¬ (⊥ : Ideal R).IsPrime := by
    intro hBotPrime
    have hSub : minimalPrimes R ⊆ {⊥} := by
      intro primeIdeal hMem
      rw [Set.mem_singleton_iff]
      have hMin : Minimal Ideal.IsPrime primeIdeal := by
        simpa [minimalPrimes_eq_minimals] using hMem
      exact le_antisymm (hMin.2 hBotPrime bot_le) bot_le
    exact hInf ((Set.finite_singleton (⊥ : Ideal R)).subset hSub)
  rw [Ideal.isPrime_iff] at hBotNotPrime
  push Not at hBotNotPrime
  rcases hBotNotPrime hBotNeTop with ⟨leftElem, rightElem, hProdMem, hLeftNotMem, hRightNotMem⟩
  rw [Ideal.mem_bot] at hProdMem hLeftNotMem hRightNotMem
  exact ⟨⟨leftElem, hLeftNotMem, rightElem, hRightNotMem, hProdMem⟩⟩

end WeaklyZeroDivisorConnectivity
