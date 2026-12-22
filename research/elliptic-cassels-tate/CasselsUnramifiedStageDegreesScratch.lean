import CasselsLocalRamifiedUnramifiedBaseChangeScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch

noncomputable section
set_option autoImplicit false

namespace CasselsUnramifiedStageDegreesScratch

variable (p : ℕ) [Fact p.Prime]

theorem lift_degree_from_residue_rank (F : QStage p) (R : RStage p)
    [FiniteDimensional ℚ_[p] F] [Finite R] [Finite (res F)] (n : ℕ)
    (hr : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n) :
    letI := inclusionAlgebra (show F ≤ F ⊔ residueLift p R from le_sup_left)
    Module.finrank F ↥(F ⊔ residueLift p R) = n := by
  let M := F ⊔ residueLift p R
  let := inclusionAlgebra (show F ≤ M from le_sup_left)
  let : IsScalarTower ℚ_[p] F M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Finite (residueImage F) := Finite.of_injective (residueImageEquiv F).symm
    (residueImageEquiv F).symm.injective
  let : FiniteDimensional ℚ_[p] (residueLift p R) := residueLift_finite p R
  let : FiniteDimensional ℚ_[p] M := IntermediateField.finiteDimensional_sup _ _
  let : Module.Free (res F) (res M) := Module.Free.of_basis (Module.Basis.ofVectorSpace _ _)
  have hFR : residueImage F ≤ R :=
    residueStage_le_of_finrank_dvd (residueImage F) R (by
      rw [finrank_residueImage,hr]
      exact dvd_mul_right _ _)
  have hrM : Module.finrank (res ℚ_[p]) (res M) = Module.finrank (res ℚ_[p]) R := by
    rw [← finrank_residueImage M]
    change Module.finrank (res ℚ_[p]) (residueImage (F ⊔ residueLift p R)) = _
    rw [residueImage_sup_residueLift,sup_eq_right.2 hFR]
  have hM := Module.finrank_mul_finrank (res ℚ_[p]) (res F) (res M)
  have he : Module.finrank (res F) (res M) = Module.finrank F M := finrank_res_sup_residueLift p F R
  change Module.finrank F M = n
  exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := res ℚ_[p]) (M := res F))
    (he ▸ hM.trans (hrM.trans hr))

theorem lift_baseChange_degree_from_residue_rank (F L : QStage p) (hFL : F ≤ L) (R : RStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L]
    [Finite R] [Finite (res F)] [Finite (res L)] (n e : ℕ)
    (hr : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res F) * n)
    (hef : letI := inclusionAlgebra hFL
      e * Module.finrank (res F) (res L) = n) :
    letI := inclusionAlgebra (show L ≤ L ⊔ residueLift p R from le_sup_left)
    Module.finrank L ↥(L ⊔ residueLift p R) = e := by
  let := inclusionAlgebra hFL
  let M := L ⊔ residueLift p R
  let := inclusionAlgebra (show L ≤ M from le_sup_left)
  let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℚ_[p] L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Finite (residueImage L) := Finite.of_injective (residueImageEquiv L).symm
    (residueImageEquiv L).symm.injective
  let : FiniteDimensional ℚ_[p] (residueLift p R) := residueLift_finite p R
  let : FiniteDimensional ℚ_[p] M := IntermediateField.finiteDimensional_sup _ _
  let : Module.Free (res F) (res L) := Module.Free.of_basis (Module.Basis.ofVectorSpace _ _)
  let : Module.Free (res L) (res M) := Module.Free.of_basis (Module.Basis.ofVectorSpace _ _)
  have hResTower := Module.finrank_mul_finrank (res ℚ_[p]) (res F) (res L)
  have hFact : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res L) * e := by
    calc
      _ = Module.finrank (res ℚ_[p]) (res F) * n := hr
      _ = Module.finrank (res ℚ_[p]) (res F) * (e * Module.finrank (res F) (res L)) := by rw [hef]
      _ = _ := by rw [Nat.mul_comm e,← Nat.mul_assoc,hResTower]
  have hLR : residueImage L ≤ R :=
    residueStage_le_of_finrank_dvd (residueImage L) R (by
      rw [finrank_residueImage,hFact]
      exact dvd_mul_right _ _)
  have hResM : Module.finrank (res ℚ_[p]) (res M) = Module.finrank (res ℚ_[p]) R := by
    rw [← finrank_residueImage M]
    change Module.finrank (res ℚ_[p]) (residueImage (L ⊔ residueLift p R)) = _
    rw [residueImage_sup_residueLift,sup_eq_right.2 hLR]
  have hUnram : Module.finrank (res L) (res M) = Module.finrank L M :=
    finrank_res_sup_residueLift p L R
  have hM := Module.finrank_mul_finrank (res ℚ_[p]) (res L) (res M)
  change Module.finrank L M = e
  exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := res ℚ_[p]) (M := res L))
    (hUnram ▸ hM.trans (hResM.trans hFact))

#print axioms lift_degree_from_residue_rank
#print axioms lift_baseChange_degree_from_residue_rank

end CasselsUnramifiedStageDegreesScratch
