import CasselsLocalRamificationDegreeScratch
import CasselsUnramifiedTowersScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsLocalRamificationDegreeScratch CasselsUnramifiedResidueLiftsScratch
open CasselsUnramifiedTowersScratch

noncomputable section
set_option autoImplicit false

namespace CasselsLocalRamifiedUnramifiedBaseChangeScratch

variable (p : ℕ) [Fact p.Prime]

abbrev liftBaseChange (F L : QStage p) [FiniteDimensional ℚ_[p] F]
    (n : ℕ) [NeZero n] : QStage p := L ⊔ residueLift p (residueStageFor p F n)

theorem le_liftBaseChange (F L : QStage p) [FiniteDimensional ℚ_[p] F]
    (n : ℕ) [NeZero n] : L ≤ liftBaseChange p F L n :=
  le_sup_left

/-- If F⊆L has residue degree f and n=e⋅f, compositing L with the
unramified n-stage over F has degree e over L. -/
theorem liftBaseChange_degree (F L : QStage p) [FiniteDimensional ℚ_[p] F]
    [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L) (n e : ℕ) [NeZero n]
    (hf : letI := inclusionAlgebra hFL
      e * Module.finrank (res F) (res L) = n) :
    letI := inclusionAlgebra (le_liftBaseChange p F L n)
    Module.finrank L (liftBaseChange p F L n) = e := by
  let R := residueStageFor p F n
  let M := liftBaseChange p F L n
  let := inclusionAlgebra hFL
  let := inclusionAlgebra (le_liftBaseChange p F L n)
  let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : IsScalarTower ℚ_[p] L M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let : Finite (residueImage L) := Finite.of_injective (residueImageEquiv L).symm
    (residueImageEquiv L).symm.injective
  let : Module.Free (res F) (res L) := Module.Free.of_basis (Module.Basis.ofVectorSpace _ _)
  let : Module.Free (res L) (res M) := Module.Free.of_basis (Module.Basis.ofVectorSpace _ _)
  have hResTower := Module.finrank_mul_finrank (res ℚ_[p]) (res F) (res L)
  have hFact : Module.finrank (res ℚ_[p]) R = Module.finrank (res ℚ_[p]) (res L) * e := by
    calc
      _ = Module.finrank (res ℚ_[p]) (res F) * n := residueStageFor_finrank p F n
      _ = Module.finrank (res ℚ_[p]) (res F) * (e * Module.finrank (res F) (res L)) := by rw [hf]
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

/-- For n=[L:F], the absolute norm of the base uniformizer in the upper
field is a power of an upper uniformizer with exponent precisely
the degree of the composited unramified n-stage. -/
theorem uniformizer_norm_pow_liftBaseChange_degree (F L : QStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] L] (hFL : F ≤ L)
    (π : integers F) (τ : integers L) (hπ : Irreducible π) (hτ : Irreducible τ) :
    letI := inclusionAlgebra hFL
    letI : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : FiniteDimensional F L := FiniteDimensional.right ℚ_[p] _ _
    letI : Module.Free F L := Module.Free.of_basis (Module.Basis.ofVectorSpace _ _)
    let n := Module.finrank F L
    letI : NeZero n := ⟨Module.finrank_pos.ne'⟩
    letI := inclusionAlgebra (le_liftBaseChange p F L n)
    ‖(π : F)‖ = ‖(τ : L)‖ ^ Module.finrank L (liftBaseChange p F L n) := by
  let := inclusionAlgebra hFL
  let : IsScalarTower ℚ_[p] F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F L := FiniteDimensional.right ℚ_[p] _ _
  let : Module.Free F L := Module.Free.of_basis (Module.Basis.ofVectorSpace _ _)
  let : CompleteSpace F := FiniteDimensional.complete ℚ_[p] F
  let : ProperSpace F := FiniteDimensional.proper ℚ_[p] F
  let : ProperSpace L := FiniteDimensional.proper ℚ_[p] L
  let : CharZero F := TruthMines.Core.NumberTheory.Arith.Local.charZero p F
  let n := Module.finrank F L
  let : NeZero n := ⟨Module.finrank_pos.ne'⟩
  let := inclusionAlgebra (le_liftBaseChange p F L n)
  obtain ⟨e,he,_,hef⟩ := uniformizer_exponent_mul_residue_degree π τ hπ hτ
  have hd := liftBaseChange_degree p F L hFL n e hef
  change ‖(π : F)‖ = ‖(τ : L)‖ ^ Module.finrank L (liftBaseChange p F L n)
  rw [hd]
  exact he

#print axioms liftBaseChange_degree
#print axioms uniformizer_norm_pow_liftBaseChange_degree

end CasselsLocalRamifiedUnramifiedBaseChangeScratch
