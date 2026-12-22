import CasselsPadicPGroupH2SizeScratch
import CasselsSylowH2SizeScratch

open CategoryTheory Rep groupCohomology IntermediateField
open CasselsRelativeLocalCharacterScratch CasselsH2NativeInflationKernelScratch
open CasselsH2FiniteFieldTowersScratch CasselsH2FiniteFixedUnitsScratch
open CasselsFieldTowerH2SizeScratch CasselsPadicPGroupH2SizeScratch CasselsSylowH2SizeScratch
open TruthMines.Core.NumberTheory.Arith.Local

set_option autoImplicit false
noncomputable section

namespace CasselsPadicRelativeH2SizeScratch

attribute [local instance] CasselsH2FiniteFieldTowersScratch.finiteUnitAction

private theorem res_units_eq {K L : Type} [Field K] [Field L] [Algebra K L]
    (N : Subgroup Gal(L/K)) :
    res N.subtype (Rep.ofAlgebraAutOnUnits K L) = subgroupRep (A := Additive Lˣ) N := by
  rw [← wholeRep_units_eq]
  change Rep.of ((wholeRep (G := Gal(L/K)) (A := Additive Lˣ)).ρ.comp N.subtype) =
    Rep.of (subgroupRep (A := Additive Lˣ) N).ρ
  apply congrArg (fun r : Representation ℤ N (Additive Lˣ) => Rep.of r)
  ext s x
  rfl

/-- The actual relative H² of any finite Galois extension of p-adic
fields is finite of order at most the degree. The Galois group need
not be cyclic or solvable. -/
theorem padic_relative_H2_size_le_degree (p : ℕ) [Fact p.Prime] (K L : Type)
    [NormedField K] [NormedField L] [NormedAlgebra ℚ_[p] K] [NormedAlgebra ℚ_[p] L]
    [NormedAlgebra K L] [IsScalarTower ℚ_[p] K L]
    [FiniteDimensional ℚ_[p] K] [FiniteDimensional K L] [IsGalois K L] :
    Finite (relativeH2 K L) ∧ Nat.card (relativeH2 K L) ≤ Module.finrank K L := by
  let A : Rep ℤ Gal(L/K) := Rep.ofAlgebraAutOnUnits K L
  let : FiniteDimensional ℚ_[p] L := FiniteDimensional.trans ℚ_[p] K L
  have hSyl
      (r : SylowPrime Gal(L/K)) : Finite (primeSylowH2 A r) ∧
        Nat.card (primeSylowH2 A r) ≤ Nat.card (primeSylow r : Subgroup Gal(L/K)) := by
    let N := (primeSylow r).toSubgroup
    let F := FixedField N
    let : Fact r.val.Prime := ⟨(Nat.mem_primeFactors.1 r.prop).1⟩
    let : FiniteDimensional ℚ_[p] F := FiniteDimensional.left ℚ_[p] F L
    have hP : IsPGroup r.val Gal(L/F) :=
      (primeSylow r).isPGroup'.of_equiv (IntermediateField.subgroupEquivAlgEquiv N)
    have hs := pGroup_padic_H2_size_bound_aux p r.val (Module.finrank F L) F L hP rfl
    let : Finite (relativeH2 F L) := hs.1
    let e := (subgroupFixedNativeH2Iso N).toLinearEquiv.toEquiv
    change Finite (H2 (res N.subtype A)) ∧ Nat.card (H2 (res N.subtype A)) ≤ Nat.card N
    rw [show res N.subtype A = subgroupRep (A := Additive Lˣ) N from res_units_eq N]
    refine ⟨Finite.of_equiv _ e.symm,?_⟩
    calc
      _ = Nat.card (relativeH2 F L) := Nat.card_congr e
      _ ≤ Module.finrank F L := hs.2
      _ = Nat.card N := IntermediateField.finrank_fixedField_eq_card N
  have h := finite_H2_size_of_sylow A hSyl
  exact ⟨h.1,h.2.trans_eq (IsGalois.card_aut_eq_finrank K L)⟩

#print axioms padic_relative_H2_size_le_degree

end CasselsPadicRelativeH2SizeScratch
