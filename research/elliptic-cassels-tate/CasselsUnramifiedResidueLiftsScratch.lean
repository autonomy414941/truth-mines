import TruthMines.Core.NumberTheory.Arith.Local.Unramified
import Mathlib.GroupTheory.Index

open IntermediateField
open TruthMines.Core.NumberTheory.Arith.Local
open scoped Topology

set_option autoImplicit false
noncomputable section

namespace CasselsUnramifiedResidueLiftsScratch

variable (p : ℕ) [Fact p.Prime]

abbrev QStage := IntermediateField ℚ_[p] (Qpbar p)
abbrev RStage := IntermediateField (res ℚ_[p]) (res (Qpbar p))

/-- Lift a residue subfield by taking the fixed field of the preimage
of its fixing subgroup under the actual Core residue action. -/
def residueLift (R : RStage p) : QStage p :=
  IntermediateField.fixedField (R.fixingSubgroup.comap (residueAction p))

theorem fixingSubgroup_residueLift (R : RStage p) :
    (residueLift p R).fixingSubgroup = R.fixingSubgroup.comap (residueAction p) := by
  exact InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, (InfiniteGalois.fixingSubgroup_isClosed R).preimage (continuous_residueAction p)⟩

theorem residueLift_le_unram (R : RStage p) : residueLift p R ≤ unram p := by
  apply IntermediateField.fixedField_le
  rw [← ker_residueAction]
  intro s hs
  change residueAction p s ∈ R.fixingSubgroup
  change residueAction p s = 1 at hs
  rw [hs]
  exact R.fixingSubgroup.one_mem

theorem residueLift_finite (R : RStage p) [FiniteDimensional (res ℚ_[p]) R] :
    FiniteDimensional ℚ_[p] (residueLift p R) := by
  have hopen : IsOpen ((residueLift p R).fixingSubgroup : Set (GQp p)) := by
    rw [fixingSubgroup_residueLift p R]
    exact (IntermediateField.fixingSubgroup_isOpen R).preimage (continuous_residueAction p)
  exact (InfiniteGalois.isOpen_iff_finite (residueLift p R)).1 hopen

theorem residueImage_residueLift (R : RStage p) :
    residueImage (residueLift p R) = R := by
  have e : (R.fixingSubgroup.comap (residueAction p)).map (residueAction p) = R.fixingSubgroup := by
    ext s
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact hx
    · intro hs
      obtain ⟨x,rfl⟩ := residueAction_surjective p s
      exact ⟨x,hs,rfl⟩
  rw [residueImage_eq_fixedField,fixingSubgroup_residueLift,e,
    InfiniteGalois.fixedField_fixingSubgroup R]

private theorem map_inf_comap {G H : Type} [Group G] [Group H]
    (f : G →* H) (S : Subgroup G) (T : Subgroup H) :
    (S ⊓ T.comap f).map f = S.map f ⊓ T := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,hx'⟩,rfl⟩
    exact ⟨⟨x,hx,rfl⟩,hx'⟩
  · rintro ⟨⟨x,hx,rfl⟩,hy⟩
    exact ⟨x,⟨hx,hy⟩,rfl⟩

/-- Adjoining a residue lift to any intermediate field produces exactly
the compositum of the corresponding residue subfields. -/
theorem residueImage_sup_residueLift (F : QStage p) (R : RStage p) :
    residueImage (F ⊔ residueLift p R) = residueImage F ⊔ R := by
  have e : (residueImage (F ⊔ residueLift p R)).fixingSubgroup =
      (residueImage F ⊔ R).fixingSubgroup := by
    rw [← map_fixingSubgroup_residueAction,fixingSubgroup_sup,fixingSubgroup_sup,
      fixingSubgroup_residueLift,map_inf_comap,map_fixingSubgroup_residueAction]
  rw [← InfiniteGalois.fixedField_fixingSubgroup (residueImage (F ⊔ residueLift p R)),
    ← InfiniteGalois.fixedField_fixingSubgroup (residueImage F ⊔ R),e]

/-- Relative to the inertia group, adjoining the residue lift makes no
change to the subgroup, hence no change to the ramification index. -/
theorem inertia_relIndex_sup_residueLift (F : QStage p) (R : RStage p) :
    (F ⊔ residueLift p R).fixingSubgroup.relIndex (inertia p) =
      F.fixingSubgroup.relIndex (inertia p) := by
  unfold Subgroup.relIndex
  congr 1
  rw [fixingSubgroup_sup,fixingSubgroup_residueLift,← ker_residueAction]
  ext x
  change (x.val ∈ F.fixingSubgroup ∧ residueAction p x.val ∈ R.fixingSubgroup) ↔
    x.val ∈ F.fixingSubgroup
  constructor
  · exact And.left
  · intro hx
    have he : residueAction p x.val = 1 := x.prop
    exact ⟨hx,he ▸ R.fixingSubgroup.one_mem⟩

/-- Over any finite local base inside the algebraic closure, adjoining
the actual lift of a finite residue field is unramified: the residue
degree is the full field degree. -/
theorem finrank_res_sup_residueLift (F : QStage p) (R : RStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional (res ℚ_[p]) R] :
    letI := inclusionAlgebra (show F ≤ F ⊔ residueLift p R from le_sup_left)
    Module.finrank (res F) (res ↥(F ⊔ residueLift p R)) =
      Module.finrank F ↥(F ⊔ residueLift p R) := by
  let M := F ⊔ residueLift p R
  let := inclusionAlgebra (show F ≤ M from le_sup_left)
  let : IsScalarTower ℚ_[p] F M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Module.Free F M := Module.Free.of_basis (Module.Basis.ofVectorSpace F M)
  let : FiniteDimensional ℚ_[p] (residueLift p R) := residueLift_finite p R
  let : FiniteDimensional ℚ_[p] M := IntermediateField.finiteDimensional_sup _ _
  let : FiniteDimensional F M := FiniteDimensional.right ℚ_[p] _ _
  have h1 := relIndex_inertia_mul_finrank F
  have h2 := relIndex_inertia_mul_finrank M
  rw [inertia_relIndex_sup_residueLift] at h2
  have hRes := Module.finrank_mul_finrank (res ℚ_[p]) (res F) (res M)
  have hDeg := Module.finrank_mul_finrank ℚ_[p] F M
  change Module.finrank (res F) (res M) = Module.finrank F M
  apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := ℚ_[p]) (M := F))
  rw [hDeg,← h1,Nat.mul_assoc,hRes,h2]

/-- In the genuine local valuation rings, the uniformizer ideal stays
the maximal ideal along this base change. -/
theorem map_maximalIdeal_sup_residueLift (F : QStage p) (R : RStage p)
    [FiniteDimensional ℚ_[p] F] [FiniteDimensional (res ℚ_[p]) R] :
    letI := inclusionAlgebra (show F ≤ F ⊔ residueLift p R from le_sup_left)
    (IsLocalRing.maximalIdeal (integers F)).map
      (algebraMap (integers F) (integers ↥(F ⊔ residueLift p R))) =
      IsLocalRing.maximalIdeal (integers ↥(F ⊔ residueLift p R)) := by
  let := inclusionAlgebra (show F ≤ F ⊔ residueLift p R from le_sup_left)
  let : FiniteDimensional ℚ_[p] (residueLift p R) := residueLift_finite p R
  let : FiniteDimensional F ↥(F ⊔ residueLift p R) := FiniteDimensional.right ℚ_[p] _ _
  exact map_maximalIdeal_of_finrank_res_eq _ _ (finrank_res_sup_residueLift p F R)

#print axioms finrank_res_sup_residueLift
#print axioms map_maximalIdeal_sup_residueLift

#print axioms residueLift_finite
#print axioms residueImage_sup_residueLift
#print axioms inertia_relIndex_sup_residueLift

end CasselsUnramifiedResidueLiftsScratch
