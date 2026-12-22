import CasselsPAdicRelativeInflationImagesScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsPAdicRelativeInflationImagesScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPAdicCanonicalComparisonStageScratch

variable (p : ℕ) [Fact p.Prime]

abbrev relativeDegree (F L : QStage p) (hFL : F ≤ L) : ℕ :=
  letI := inclusionAlgebra hFL
  Module.finrank F L

theorem relativeDegree_pos (F L : QStage p) [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L) :
    0 < relativeDegree p F L hFL := by
  letI := inclusionAlgebra hFL
  let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ_[p] F L
  exact Module.finrank_pos

abbrev comparisonResidueStage (F L : QStage p) [FiniteDimensional ℚ_[p] F]
    [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L) : RStage p :=
  letI : NeZero (relativeDegree p F L hFL) := ⟨(relativeDegree_pos p F L hFL).ne'⟩
  residueStageFor p F (relativeDegree p F L hFL)

instance comparisonResidueStage_finite (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L) :
    Finite (comparisonResidueStage p F L hFL) :=
  letI : NeZero (relativeDegree p F L hFL) := ⟨(relativeDegree_pos p F L hFL).ne'⟩
  inferInstanceAs (Finite (residueStageFor p F (relativeDegree p F L hFL)))

/-- Every finite local Galois stage and the canonical unramified stage
of the same degree have identical inflated Brauer images in the actual
compositum. Uniformizers and Frobenius lifts are not additional hypotheses. -/
theorem canonical_comparison_images_eq (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L)
    (hG : letI := inclusionAlgebra hFL; IsGalois F L) :
    (lowerUnramifiedInflation p F L hFL (comparisonResidueStage p F L hFL)).range =
      (givenStageInflation p F L hFL (comparisonResidueStage p F L hFL) hG).range := by
  let := inclusionAlgebra hFL
  let : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  let : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let : Finite (res L) := Module.finite_of_finite (res ℚ_[p])
  let : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let n := relativeDegree p F L hFL
  let R := comparisonResidueStage p F L hFL
  let : NeZero n := ⟨(relativeDegree_pos p F L hFL).ne'⟩
  have hR : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n :=
    residueStageFor_finrank p F n
  obtain ⟨gF,hF,hgF⟩ := exists_geoFrob_mem_fixingSubgroup F
  obtain ⟨gL,hL,hgL⟩ := exists_geoFrob_mem_fixingSubgroup L
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible (integers F)
  obtain ⟨τ,hτ⟩ := IsDiscreteValuationRing.exists_irreducible (integers L)
  exact stage_inflation_images_eq p F L hFL R n hR rfl hG ⟨gF,hF⟩ ⟨gL,hL⟩ hgF hgL π τ hπ hτ

#print axioms canonical_comparison_images_eq

end CasselsPAdicCanonicalComparisonStageScratch
