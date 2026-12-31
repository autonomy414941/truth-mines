module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.AtiyahAllOpenRepresentation

/-! # Linearity over all local base sections
For an affine ground scheme it suffices to test the action of its global
ring on each open of the source. This is not an extra hypothesis on the
target: on a distinguished base open one clears a unit denominator, and
the resulting equality descends along a neighborhood cover.
-/
@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] {E F : X.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem localizedBaseLinearity (D : OrdinaryFirstOperator f E F)
    (t : Γ(S,⊤)) (W : X.Opens) (hW : W ≤ f ⁻¹ᵁ (S.basicOpen t))
    (r : Γ(S,S.basicOpen t)) (m : E.val.obj (op W)) :
    additiveValue D.map W (f.appLE _ _ hW r • m) =
      f.appLE _ _ hW r • additiveValue D.map W m := by
  let A := Γ(S, ⊤)
  let B := Γ(S, S.basicOpen t)
  let φ := (f.appLE (S.basicOpen t) W hW).hom
  have hφ (c : A) : φ (algebraMap A B c) = groundOver f W c :=
    ConcreteCategory.congr_hom (f.map_appLE hW (homOfLE (le_top : S.basicOpen t ≤ ⊤)).op) c
  obtain ⟨⟨a,s⟩,hs⟩ := IsLocalization.surj (Submonoid.powers t) (S := B) r
  have hu : IsUnit (groundOver f W (s : A)) := hφ s ▸
    (IsLocalization.map_units B s).map φ
  have he : groundOver f W (s : A) * φ r = groundOver f W a := by
    rw [mul_comm, ← hφ, ← map_mul, hs, hφ]
  apply (IsUnit.smul_left_cancel hu).mp
  change groundOver f W (s : A) • additiveValue D.map W (φ r • m) =
    groundOver f W (s : A) • (φ r • additiveValue D.map W m)
  rw [← D.ground W, ← mul_smul, ← mul_smul, he, D.ground]

/-- An ordinary first operator commutes with every *local* section of the
base on every source open mapping into its domain. Consequently the
base-ring presentation imposes genuine relative linearity. -/
theorem ordinaryFirstOperator_baseLinear (D : OrdinaryFirstOperator f E F)
    (V : S.Opens) (U : X.Opens) (h : U ≤ f ⁻¹ᵁ V)
    (r : Γ(S,V)) (m : E.val.obj (op U)) :
    additiveValue D.map U (f.appLE V U h r • m) =
      f.appLE V U h r • additiveValue D.map U m := by
  apply TopCat.Presheaf.IsSheaf.section_ext (F := (moduleAdditiveSheaf F).obj)
    (U := op U) (moduleAdditiveSheaf F).property
  intro x hx
  obtain ⟨t,ht,hx'⟩ := (isAffineOpen_top S).exists_basicOpen_le (V := V) ⟨f x,h hx⟩ (by trivial)
  let W := U ⊓ f ⁻¹ᵁ S.basicOpen t
  have i : W ≤ U := inf_le_left
  have j : W ≤ f ⁻¹ᵁ S.basicOpen t := inf_le_right
  refine ⟨W, i, ⟨hx,hx'⟩, ?_⟩
  have hn (z : E.val.obj (op U)) :
      restrictSection F i (additiveValue D.map U z) =
        additiveValue D.map W (restrictSection E i z) :=
    (ConcreteCategory.congr_hom (D.map.hom.naturality (homOfLE i).op) z).symm
  change restrictSection F i _ = restrictSection F i _
  rw [hn, restrictSection_smul, restrictSection_smul, hn]
  have hr : restrictScalar i (f.appLE V U h r) =
      f.appLE _ W j (S.presheaf.map (homOfLE ht).op r) :=
    (ConcreteCategory.congr_hom (f.appLE_map h (homOfLE i).op) r).trans
      (ConcreteCategory.congr_hom (f.map_appLE j (homOfLE ht).op) r).symm
  rw [hr]
  exact localizedBaseLinearity f D t W j _ _

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
