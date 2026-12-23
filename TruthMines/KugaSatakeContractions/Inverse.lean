module

public import TruthMines.KugaSatakeContractions.Matching
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Inverses and rational combinations of weight-one maps

A rational Hodge map whose real extension is an isomorphism has a
rational Hodge inverse. We keep both maps explicit for passage to the
marked tori.
-/

@[expose] public section
noncomputable section

namespace TruthMines.KugaSatakeContractions

namespace KS

open CliffordAlgebra
open scoped TensorProduct

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

namespace Descent

variable {W : Type*} [AddCommGroup W] [Module ℚ W]
  {q : QuadraticForm ℚ V} {r : QuadraticForm ℚ W}
  {P : Frame (realForm q)} {T : Frame (realForm r)}

/-- Two rational weight-one maps that are inverse to one another. -/
def InversePair (F : HodgeHom P T) (L : HodgeHom T P) : Prop :=
  (∀ c, L.rational (F.rational c) = c) ∧ (∀ c, F.rational (L.rational c) = c)

def combination {ι : Type*} (s : Finset ι) (a : ι → ℚ) (u : ι → HodgeHom P T) :
    HodgeHom P T where
  rational := ∑ i ∈ s, a i • (u i).rational
  realMap := ∑ i ∈ s, (a i : ℝ) • (u i).realMap
  agrees c := by
    simp only [map_sum, LinearMap.sum_apply, LinearMap.smul_apply, HodgeHom.agrees,
      Rat.cast_smul_eq_qsmul, map_smul]
  intertwines c := by
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, HodgeHom.intertwines,
      map_sum, map_smul]

theorem descends_inverse [FiniteDimensional ℚ V] [FiniteDimensional ℚ W]
    (F : HodgeHom P T) (U : even (realForm q) ≃ₗ[ℝ] even (realForm r))
    (h : F.realMap = U.toLinearMap) :
    ∃ L : HodgeHom T P, InversePair F L ∧ L.realMap = U.symm.toLinearMap := by
  let : FiniteDimensional ℚ (even q) := even_finite q
  let : FiniteDimensional ℚ (even r) := even_finite r
  have hd : Module.finrank ℚ (even q) = Module.finrank ℚ (even r) := by
    let e := (scalarEquiv q).toLinearEquiv.trans (U.trans (scalarEquiv r).symm.toLinearEquiv)
    simpa only [Module.finrank_baseChange] using e.finrank_eq
  have hu (c : even q) : U (realize q c) = realize r (F.rational c) := by
    exact (DFunLike.congr_fun h _).symm.trans (F.agrees c)
  have hi : Function.Injective F.rational := by
    intro x y he
    apply inc_injective
    apply (scalarEquiv q).injective
    apply U.injective
    rw [scalar_inc, scalar_inc, hu, hu, he]
  let e := LinearEquiv.ofBijective F.rational
    ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  let L : HodgeHom T P := {
    rational := e.symm.toLinearMap
    realMap := U.symm.toLinearMap
    agrees := fun c => by
      apply U.injective
      change U (U.symm (realize r c)) = U (realize q (e.symm c))
      rw [U.apply_symm_apply, hu]
      exact congrArg (realize r) (e.apply_symm_apply c).symm
    intertwines := fun c => by
      apply U.injective
      have hh := F.intertwines (U.symm c)
      rw [h, LinearEquiv.coe_coe, U.apply_symm_apply] at hh
      change U (U.symm (T.J c)) = U (P.J (U.symm c))
      rw [U.apply_symm_apply, hh] }
  exact ⟨L, ⟨e.symm_apply_apply, e.apply_symm_apply⟩, rfl⟩

end Descent

end KS

end TruthMines.KugaSatakeContractions
