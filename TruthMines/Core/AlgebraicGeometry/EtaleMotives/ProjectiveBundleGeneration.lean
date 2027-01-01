/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChowLocalization

/-! # Generation by the intrinsic hyperplane powers on a polarized bundle -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable (n : ℕ) (k : Type u) [Field k]

private theorem finiteCover_surjective (m : ℕ) {T X : Scheme.{u}}
    [_root_.AlgebraicGeometry.IsNoetherian T] [_root_.AlgebraicGeometry.IsNoetherian X]
    (π : T ⟶ X) [IsProper π] [Flat π] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
    {M : T.Modules} (hM : IsRankOneSchemeModule M) (hr : FibersOfPureDimension π n)
    (U : Fin m → X.Opens) (cover : ∀ x : X, ∃ a, x ∈ U a)
    (h : ∀ a, HasPolarizedChart n k π s M (U a).ι) :
    Function.Surjective (Graded.expansion π s (π ≫ s) rfl hr hM) := by
  classical
  induction m generalizing T X with
  | zero =>
    intro z; refine ⟨0,?_⟩; rw [map_zero]
    funext p
    obtain ⟨c,hc⟩ := QuotientAddGroup.mk'_surjective _ (z p)
    rw [← hc]
    change 0 = QuotientAddGroup.mk' _ c
    rw [← map_zero (QuotientAddGroup.mk' _)]
    apply congrArg _; apply Subtype.ext; ext t
    obtain ⟨v,_⟩ := cover (π t)
    exact Fin.elim0 v
  | succ m ih =>
    let O := U 0
    let I := Scheme.IdealSheafData.vanishingIdeal O.compl
    let i := I.subschemeι
    have hc : Set.range i = (Set.range O.ι)ᶜ := by rw [Scheme.Opens.range_ι,I.range_subschemeι]; rfl
    have := noetherian_of_immersion i
    have := noetherian_of_immersion O.ι
    have := noetherian_of_immersion (pullback.fst π i)
    have := noetherian_of_immersion (pullback.fst π O.ι)
    have cZ (z : I.subscheme) : ∃ a : Fin m, z ∈ i ⁻¹ᵁ U a.succ := by
      obtain ⟨v,hv⟩ := cover (i z)
      refine Fin.cases ?_ (fun a hmem ↦ ⟨a,hmem⟩) v hv
      intro hz
      have hin : i z ∈ Set.range i := ⟨z,rfl⟩
      rw [hc,Scheme.Opens.range_ι] at hin
      exact (hin hz).elim
    let C := IsPullback.of_hasPullback π i
    let D := IsPullback.of_hasPullback π O.ι
    let hZ := ChowPush.pureDimension_of_cartesian C hr
    let hU := ChowPush.pureDimension_of_cartesian D hr
    apply Graded.expansion_closed_open C D s hr hM hc hZ hU
    · exact ih (pullback.snd π i) (i ≫ s) (isRankOneSchemeModule_pullback (pullback.fst π i) hM) hZ
        (fun a ↦ i ⁻¹ᵁ U a.succ) cZ (fun a ↦ (h a.succ).baseChange n k π s M _ i _ _ (morphismRestrict_ι i _))
    · exact (h 0).surjective n k π s M O.ι hM hU

variable {T X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian T]
  (π : T ⟶ X) [IsProper π] [Flat π] (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [IsSeparated s]
  {M : T.Modules} (hM : IsRankOneSchemeModule M) (hr : FibersOfPureDimension π n)
  (h : IsPolarizedBundle n k π s M)

include h in
/-- The complete polarized projective bundle formula on simultaneously
graded integral Chow groups. This is not the assertion that Chow is a
sheaf: the proof descends the complement by closed/open localization. -/
theorem familyProjectiveBundle_bijective :
    Function.Bijective (Graded.expansion π s (π ≫ s) rfl hr hM) := by
  classical
  constructor
  · apply Columns.independent n _ _ (Graded.push π s (π ≫ s) rfl)
    exact fun j hj a ↦ projective_moment_normalization n k π s hM hr h j hj a
  · choose U hy hc using h
    obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ (U x : Set X)) (fun x ↦ (U x).isOpen)
      (fun x _ ↦ Set.mem_iUnion.mpr ⟨x,hy x⟩)
    let E := Fintype.equivFin t
    apply finiteCover_surjective n k (Fintype.card t) π s hM hr (fun a ↦ U (E.symm a).val) _ (fun a ↦ hc _)
    intro x
    obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
    obtain ⟨hz',hx⟩ := Set.mem_iUnion.mp hz
    exact ⟨E ⟨z,hz'⟩,by simpa using hx⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
