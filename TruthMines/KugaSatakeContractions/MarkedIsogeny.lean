module

public import TruthMines.KugaSatakeContractions.AnalyticActions

/-!
# A single isogeny on the marked tori

For one specified rational identification of the two even algebras,
test Hodge compatibility by descent of one fixed multiple. Its matrix
and the clearing integer depend only on the rational markings.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

open Tori

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

theorem commutes_inverse {U : even q ≃ₗ[ℚ] even r} (h : Commutes P T U.toLinearMap) :
    Commutes T P U.symm.toLinearMap := by
  intro φ c
  apply U.injective
  change U (U.symm (project r φ T.volume * c)) =
    U (project q φ P.volume * U.symm c)
  have e := h φ (U.symm c)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at e
  rw [U.apply_symm_apply, e]

theorem marked_isogeny (M : KSTorus P) (N : KSTorus T) (U : even q ≃ₗ[ℚ] even r) :
    Commutes P T U.toLinearMap ↔ ∃ F : M.Hom N, F.Isogeny ∧
      F.action = Model.multiplier M.basis N.basis U.toLinearMap • U.toLinearMap := by
  let m := Model.multiplier M.basis N.basis U.toLinearMap
  have hm : m ≠ 0 := Model.multiplier_ne _ _ _
  constructor
  · intro h
    obtain ⟨F, hf⟩ := M.realize_uniform N U.toLinearMap h.hodge.commutes_complex
    obtain ⟨n, hn, G, hg⟩ :=
      N.realize_multiple M U.symm.toLinearMap (commutes_inverse h).hodge.commutes_complex
    refine ⟨F, ?_, hf⟩
    apply F.isogeny_of_multiples G (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero hn))
    · intro c
      rw [hf, hg, LinearMap.smul_apply, LinearMap.smul_apply, map_nsmul,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, U.symm_apply_apply, mul_smul,
        smul_comm n m]
    · intro c
      rw [hf, hg, LinearMap.smul_apply, LinearMap.smul_apply, map_nsmul,
        LinearEquiv.coe_coe, LinearEquiv.coe_coe, U.apply_symm_apply, mul_smul]
  · rintro ⟨F, _, hf⟩
    have hc : Commutes P T F.action := hom_commutes (onWeightOne F)
    have he : F.action = (m : ℚ) • U.toLinearMap := by
      rw [hf, Nat.cast_smul_eq_nsmul]
    intro φ c
    have e := hc φ c
    rw [he, LinearMap.smul_apply, LinearMap.smul_apply, mul_smul_comm] at e
    exact smul_right_injective _ (Nat.cast_ne_zero.mpr hm : (m : ℚ) ≠ 0) e
end Descent

end KS

end TruthMines.KugaSatakeContractions
