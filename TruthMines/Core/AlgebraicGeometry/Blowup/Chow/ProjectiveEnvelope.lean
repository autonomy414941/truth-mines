/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveBundleCharts
public import TruthMines.Core.Geometry.EtaleMotives.ChowEnvelope

/-! # Split residue-field lifts in a projective-space bundle

A genuine polarized bundle of relative dimension n has local sections over
its base. In particular it is completely decomposed over *any* ground field;
no algebraic closedness is needed for integral Chow envelope descent. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.Geometry.EtaleMotives
open TruthMines.Core.Geometry.EtaleMotives.ChowPush
open TruthMines.Core.Geometry.EtaleMotives.ProjectiveSpace
namespace TruthMines.Core.AlgebraicGeometry.Blowup
universe u

private theorem standard_section (ι : Type u) [Fintype ι] [Nonempty ι] (K : Type u) [Field K] :
    ∃ o : Spec (.of K) ⟶ ProjectiveSpace.scheme ι K, o ≫ ProjectiveSpace.projection ι K = 𝟙 _ := by
  classical
  let i : ι := Classical.choice inferInstance
  let z : chartRing K i →+* K := MvPolynomial.eval (fun _ ↦ 0)
  refine ⟨Spec.map (CommRingCat.ofHom z) ≫ chartMap K i, ?_⟩
  rw [Category.assoc,chartMap_projection,← Spec.map_comp]
  have e : (CommRingCat.ofHom (MvPolynomial.C : K →+* chartRing K i)) ≫
      CommRingCat.ofHom z = 𝟙 _ := by ext x; simp [z]
  rw [e]
  simp

/-- A projective-space chart gives an actual section above that open set. -/
private theorem local_section {K : Type u} [Field K] {X T : Scheme.{u}}
    (π : T ⟶ X) (s : X ⟶ Spec (.of K)) (M : T.Modules) (n : ℕ) {U : X.Opens}
    (H : HasPolarizedChart n K π s M U.ι) :
    ∃ l : U.toScheme ⟶ T, l ≫ π = U.ι := by
  obtain ⟨V,l,q,v,hV,hP,_⟩ := H
  obtain ⟨o,ho⟩ := standard_section (StandardFlag.Index.{u} n) K
  let a := U.ι ≫ s ≫ o
  have ea : a ≫ ProjectiveSpace.projection (StandardFlag.Index n) K = (𝟙 U.toScheme) ≫ U.ι ≫ s := by
    simp [a,ho]
  let t := hP.lift a (𝟙 U.toScheme) ea
  refine ⟨t ≫ l, ?_⟩
  rw [Category.assoc,hV.w,← Category.assoc,hP.lift_snd]
  simp

/-- Complete decomposition, rather than mere topological surjectivity,
is what permits integral lifting of principal relations. -/
theorem completelyDecomposed_of_polarized {K : Type u} [Field K] {X T : Scheme.{u}}
    {π : T ⟶ X} {s : X ⟶ Spec (.of K)} {M : T.Modules} {n : ℕ}
    (H : IsPolarizedBundle n K π s M) : IsCompletelyDecomposed π := by
  intro x
  obtain ⟨U,hx,hU⟩ := H x
  obtain ⟨l,hl⟩ := local_section π s M n hU
  let u : U := ⟨x,hx⟩
  have hd : π.residueDegree (l u) * l.residueDegree u = 1 :=
    (scheme_residueDegree_comp l π u).symm.trans
      ((congrArg (fun m : U.toScheme ⟶ X ↦ m.residueDegree u) hl).trans
        (residueDegree_of_surjective_stalk U.ι u))
  exact ⟨l u,congrArg (fun m : U.toScheme ⟶ X ↦ m u) hl,
    (residueDegree_eq_one_iff π (l u)).mp (Nat.eq_one_of_mul_eq_one_right hd)⟩

end TruthMines.Core.AlgebraicGeometry.Blowup
end
