import CasselsPAdicAbsoluteInvariantGlueScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsFiniteNativeGlueScratch
open CasselsPAdicAbsoluteInvariantGlueScratch CasselsRationalCircleTorsionScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicAbsoluteBrauerExistenceScratch

variable (p : ℕ) [Fact p.Prime] (F : QStage p) [FiniteDimensional ℚ_[p] F]

/-- The common p-adic algebraic closure is an actual algebraic closure
of the intermediate complete local field. -/
def pAdicClosureModelComparison : Qpbar p ≃ₐ[F] AlgebraicClosure F :=
  let : Algebra.IsAlgebraic F (Qpbar p) := Algebra.IsAlgebraic.tower_top (K := ℚ_[p]) _
  let : IsAlgClosure F (Qpbar p) := ⟨inferInstance,inferInstance⟩
  IsAlgClosure.equiv F (Qpbar p) (AlgebraicClosure F)

/-- Existence of the absolute local invariant isomorphism on any
finite p-adic intermediate field, with no extra input parameters. -/
theorem absoluteBrauer_equiv_rationalModIntegers_nonempty :
    Nonempty (continuousCohomology 2 (AbsoluteUnitTop F) ≃+ rationalModIntegers) := by
  let : CharZero F := TruthMines.Core.NumberTheory.Arith.Local.charZero p F
  let : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  let : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  obtain ⟨g,hg,hgeo⟩ := exists_geoFrob_mem_fixingSubgroup F
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (integers F)
  exact ⟨absoluteUnramifiedInvariantEquiv p F (pAdicClosureModelComparison p F)
    π hπ ⟨g,hg⟩ hgeo⟩

#print axioms absoluteBrauer_equiv_rationalModIntegers_nonempty

end CasselsPAdicAbsoluteBrauerExistenceScratch
