import CasselsUnramifiedResidueLiftsScratch

open IntermediateField
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch

set_option autoImplicit false
noncomputable section

namespace CasselsUnramifiedCyclicStagesScratch

private theorem cyclic_of_absolute_kernel {K Ω C : Type} [Field K] [Field Ω] [Algebra K Ω]
    [IsGalois K Ω] [Group C] [IsCyclic C] (E : IntermediateField K Ω) (r : Gal(Ω/K) →* C)
    (h : r.ker = E.fixingSubgroup) : IsGalois K E ∧ IsCyclic Gal(E/K) := by
  have hn : E.fixingSubgroup.Normal := h ▸ MonoidHom.normal_ker r
  let : IsGalois K E := (InfiniteGalois.normal_iff_isGalois E).1 hn
  let q : Gal(Ω/K) →* Gal(E/K) := AlgEquiv.restrictNormalHom E
  have hq : Function.Surjective q :=
    AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) (E := Ω)
  have hK : q.ker = r.ker := E.restrictNormalHom_ker.trans h.symm
  let e := QuotientGroup.quotientKerEquivOfSurjective q hq
  let e' := QuotientGroup.quotientMulEquivOfEq hK
  let lift := QuotientGroup.kerLift r
  exact ⟨inferInstance,isCyclic_of_injective (lift.comp (e'.toMonoidHom.comp e.symm.toMonoidHom))
    ((QuotientGroup.kerLift_injective r).comp (e'.injective.comp e.symm.injective))⟩

private abbrev intermediateRestriction {k L : Type} [Field k] [Field L] [Algebra k L]
    (R : IntermediateField k L) [Normal k R] : Gal(L/k) →* Gal(R/k) :=
  AlgEquiv.restrictNormalHom R

private theorem intermediateRestriction_ker {k L : Type} [Field k] [Field L] [Algebra k L]
    (R : IntermediateField k L) [Normal k R] : (intermediateRestriction R).ker = R.fixingSubgroup :=
  R.restrictNormalHom_ker

variable (p : ℕ) [Fact p.Prime]

local instance baseResidueFinite : Finite (res ℚ_[p]) :=
  Nat.finite_of_card_ne_zero ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)

/-- The lift of a finite residue subfield yields a genuine cyclic Galois
extension over any local base after compositum. The group embeds by
restriction of the actual Core residue action. -/
theorem cyclicGalois_sup_residueLift (F : QStage p) (R : RStage p) [Finite R] :
    letI := inclusionAlgebra (show F ≤ F ⊔ residueLift p R from le_sup_left)
    IsGalois F ↥(F ⊔ residueLift p R) ∧ IsCyclic Gal(↥(F ⊔ residueLift p R)/F) := by
  let M := F ⊔ residueLift p R
  let hFM : F ≤ M := le_sup_left
  let := inclusionAlgebra hFM
  let E := IntermediateField.extendScalars (F := F) (E := M) hFM
  let : IsGalois F (Qpbar p) := IsGalois.tower_top_of_isGalois ℚ_[p] F (Qpbar p)
  let : Algebra (res ℚ_[p]) R := IntermediateField.algebra' R
  let : IsGalois (res ℚ_[p]) R := inferInstance
  let r : ResidueGal p →* Gal(R/(res ℚ_[p])) := intermediateRestriction R
  let e : F.fixingSubgroup ≃* Gal(Qpbar p/F) := F.fixingSubgroupEquiv
  let W : Gal(Qpbar p/F) →* Gal(R/(res ℚ_[p])) :=
    (r.comp (residueAction p)).comp (F.fixingSubgroup.subtype.comp e.symm.toMonoidHom)
  have hWE : W.ker = E.fixingSubgroup := by
    ext σ
    let g : F.fixingSubgroup := e.symm σ
    change (W σ = 1) ↔ σ ∈ E.fixingSubgroup
    calc
      _ ↔ residueAction p g.val ∈ R.fixingSubgroup := by
        change r (residueAction p g.val) = 1 ↔ residueAction p g.val ∈ R.fixingSubgroup
        exact (show (residueAction p g.val) ∈ r.ker ↔ _ from
          SetLike.ext_iff.1 (intermediateRestriction_ker R) _)
      _ ↔ g.val ∈ M.fixingSubgroup := by
        rw [fixingSubgroup_sup,fixingSubgroup_residueLift]
        change residueAction p g.val ∈ R.fixingSubgroup ↔
          g.val ∈ F.fixingSubgroup ∧ residueAction p g.val ∈ R.fixingSubgroup
        exact ⟨fun h => ⟨g.prop,h⟩,And.right⟩
      _ ↔ _ := by
        rw [IntermediateField.mem_fixingSubgroup_iff,IntermediateField.mem_fixingSubgroup_iff]
        rfl
  exact cyclic_of_absolute_kernel E W hWE

#print axioms cyclicGalois_sup_residueLift

end CasselsUnramifiedCyclicStagesScratch
