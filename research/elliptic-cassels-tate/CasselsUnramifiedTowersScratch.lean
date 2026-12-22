import CasselsUnramifiedResidueLiftsScratch
import Mathlib.FieldTheory.Finite.Extension

open IntermediateField
open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch

set_option autoImplicit false
noncomputable section

namespace CasselsUnramifiedTowersScratch

variable (p : ℕ) [Fact p.Prime]

local instance baseResidueFinite : Finite (res ℚ_[p]) :=
  Nat.finite_of_card_ne_zero ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)

private def residueDegreeHom (n : ℕ) [NeZero n] :
    FiniteField.Extension (res ℚ_[p]) p n →ₐ[res ℚ_[p]] res (Qpbar p) :=
  IsAlgClosed.lift

def residueDegreeStage (n : ℕ) [NeZero n] : RStage p := (residueDegreeHom p n).fieldRange

instance residueDegreeStage_finite (n : ℕ) [NeZero n] : Finite (residueDegreeStage p n) :=
  Finite.of_injective (residueDegreeHom p n).equivFieldRange.symm
    (residueDegreeHom p n).equivFieldRange.symm.injective

theorem residueDegreeStage_finrank (n : ℕ) [NeZero n] :
    Module.finrank (res ℚ_[p]) (residueDegreeStage p n) = n :=
  (residueDegreeHom p n).equivFieldRange.toLinearEquiv.finrank_eq.symm.trans
    (FiniteField.finrank_extension (res ℚ_[p]) p n)

/-- For residue subfields in the same fixed closure, divisibility of
degrees gives actual inclusion, not just an abstract embedding. -/
theorem residueStage_le_of_finrank_dvd {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (S T : IntermediateField k Ω) [Finite S] [Finite T]
    (h : Module.finrank k S ∣ Module.finrank k T) : S ≤ T := by
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := k) (K := S) (L := T) h
  let g := T.val.comp f
  intro x hx
  have hxpow : x ^ Nat.card S = x :=
    (pow_card_eq_iff S.val.toRingHom x).2 ⟨⟨x,hx⟩,rfl⟩
  obtain ⟨y,hy⟩ := (pow_card_eq_iff g.toRingHom x).1 hxpow
  have hh : g y ∈ T := (f y).prop
  exact hy ▸ hh

/-- The canonical embedded residue field of degree n over the given
local base's residue field. -/
def residueStageFor (F : QStage p) [FiniteDimensional ℚ_[p] F] (n : ℕ) [NeZero n] : RStage p :=
  letI : NeZero (Module.finrank (res ℚ_[p]) (res F) * n) :=
    ⟨Nat.mul_ne_zero Module.finrank_pos.ne' (NeZero.ne n)⟩
  residueDegreeStage p (Module.finrank (res ℚ_[p]) (res F) * n)

theorem residueStageFor_finrank (F : QStage p) [FiniteDimensional ℚ_[p] F] (n : ℕ) [NeZero n] :
    Module.finrank (res ℚ_[p]) (residueStageFor p F n) =
      Module.finrank (res ℚ_[p]) (res F) * n := by
  let : NeZero (Module.finrank (res ℚ_[p]) (res F) * n) :=
    ⟨Nat.mul_ne_zero Module.finrank_pos.ne' (NeZero.ne n)⟩
  exact residueDegreeStage_finrank p _

instance residueStageFor_finite (F : QStage p) [FiniteDimensional ℚ_[p] F] (n : ℕ) [NeZero n] :
    Finite (residueStageFor p F n) := by
  unfold residueStageFor
  let : NeZero (Module.finrank (res ℚ_[p]) (res F) * n) :=
    ⟨Nat.mul_ne_zero Module.finrank_pos.ne' (NeZero.ne n)⟩
  exact residueDegreeStage_finite p _

theorem residueImage_le_residueStageFor (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (n : ℕ) [NeZero n] : residueImage F ≤ residueStageFor p F n := by
  let : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let : Finite (residueImage F) := Finite.of_injective (residueImageEquiv F).symm
    (residueImageEquiv F).symm.injective
  apply residueStage_le_of_finrank_dvd
  rw [finrank_residueImage,residueStageFor_finrank]
  exact dvd_mul_right _ _

/-- An actual finite unramified stage of each positive degree inside
the fixed local algebraic closure. -/
def unramifiedStageFor (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (n : ℕ) [NeZero n] : QStage p :=
  F ⊔ residueLift p (residueStageFor p F n)

theorem le_unramifiedStageFor (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (n : ℕ) [NeZero n] : F ≤ unramifiedStageFor p F n :=
  le_sup_left

theorem residueImage_unramifiedStageFor (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (n : ℕ) [NeZero n] :
    residueImage (unramifiedStageFor p F n) = residueStageFor p F n := by
  unfold unramifiedStageFor
  rw [residueImage_sup_residueLift,sup_eq_right.2 (residueImage_le_residueStageFor p F n)]

instance unramifiedStageFor_finite (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (n : ℕ) [NeZero n] : FiniteDimensional ℚ_[p] (unramifiedStageFor p F n) := by
  let : FiniteDimensional ℚ_[p] (residueLift p (residueStageFor p F n)) :=
    residueLift_finite p _
  exact IntermediateField.finiteDimensional_sup _ _

theorem unramifiedStageFor_finrank (F : QStage p) [FiniteDimensional ℚ_[p] F]
    (n : ℕ) [NeZero n] :
    letI := inclusionAlgebra (le_unramifiedStageFor p F n)
    Module.finrank F (unramifiedStageFor p F n) = n := by
  let M := unramifiedStageFor p F n
  let := inclusionAlgebra (le_unramifiedStageFor p F n)
  let : IsScalarTower ℚ_[p] F M := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : FiniteDimensional F M := FiniteDimensional.right ℚ_[p] _ _
  have hRes : Module.finrank (res F) (res M) = Module.finrank F M :=
    finrank_res_sup_residueLift p F (residueStageFor p F n)
  have hRM : Module.finrank (res ℚ_[p]) (res M) =
      Module.finrank (res ℚ_[p]) (res F) * n := by
    rw [← finrank_residueImage M,residueImage_unramifiedStageFor,residueStageFor_finrank]
  have h := Module.finrank_mul_finrank (res ℚ_[p]) (res F) (res M)
  change Module.finrank F M = n
  exact Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := res ℚ_[p]) (M := res F))
    (hRes ▸ h.trans hRM)

#print axioms unramifiedStageFor_finrank
#print axioms residueImage_unramifiedStageFor
#print axioms residueStage_le_of_finrank_dvd

end CasselsUnramifiedTowersScratch
