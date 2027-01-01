module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.OrdinaryZariskiHKR
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Topology.Sheaves.Abelian

/-!
# A uniform exterior degree bound on a quasi-compact smooth scheme

Finite generation gives a bound on each of finitely many affine charts.
The true exterior Kähler sheaves vanish above the maximum; this is
checked at the actual ordinary Zariski stalks. The bound is used to
place the signed Hochschild complex in the bounded-below derived
category without replacing its chain sheaves.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR

open ZariskiHKR EtaleHKR

universe u

variable {X S : Scheme.{u}} (f : X ⟶ S) [IsAffine S] [Smooth f]

private theorem exists_finite_affineChartCover (X : Scheme.{u}) [CompactSpace X] :
    ∃ t : Finset X.AffineZariskiSite,
      ∀ x : X, ∃ U ∈ t, x ∈ U.toOpens := by
  classical
  let U : X.AffineZariskiSite → X.Opens := fun V => V.toOpens
  have hU : IsOpenCover U := by
    change (⨆ V : X.affineOpens, (V : X.Opens)) = ⊤
    exact iSup_affineOpens_eq_top X
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _
    (fun j => (U j).isOpen) hU.iSup_set_eq_univ.ge
  refine ⟨t, fun x => ?_⟩
  obtain ⟨V, hV, hx⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact ⟨V, hV, hx⟩

set_option backward.isDefEq.respectTransparency false in
private theorem affineForms_exists_bound (U : X.AffineZariskiSite) :
    ∃ d : ℕ, ∀ n : ℕ, d < n → IsZero (siteForms f n U) := by
  let := siteGroundAlgebra f U
  let := siteGroundSmooth f U
  let A := affineSectionRing U
  let R := baseGlobalSections S
  obtain ⟨d, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := Ω[A⁄R])
  refine ⟨d, fun n h => ModuleCat.isZero_iff_subsingleton.mpr ?_⟩
  exact exteriorPower.subsingleton_of_span_eq_top_of_card_lt (R := A) (M := Ω[A⁄R])
    g hg n (by simpa only [Nat.card_fin] using h)

set_option backward.isDefEq.respectTransparency false in
omit [IsAffine S] [Smooth f] in
private theorem affineForms_isZero_of_basicOpen {U V : X.AffineZariskiSite} (e : V ⟶ U)
    (n : ℕ) (hU : IsZero (siteForms f n U)) : IsZero (siteForms f n V) := by
  let := siteGroundAlgebra f U
  let := siteGroundAlgebra f V
  let := siteResAlgebra e
  let := siteResTower f e
  let := siteResEtale e
  let E := ModuleCat.extendScalars (siteRes e).hom
  let a := etaleFormsBaseChangeIso (baseGlobalSections S) (affineSectionRing U)
    (affineSectionRing V) n
  exact (E.map_isZero hU).of_iso a.symm

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryForms_isZero_of_affineChartCover (n : ℕ)
    (t : Finset X.AffineZariskiSite) (ht : ∀ x : X, ∃ U ∈ t, x ∈ U.toOpens)
    (h : ∀ U ∈ t, IsZero (siteForms f n U)) : IsZero (ordinaryForms f n) := by
  let M := ordinaryForms f n
  let F := SheafOfModules.toSheaf X.ringCatSheaf
  let P := (F.obj M).obj
  have hP : IsZero (F.obj M) := by
    apply (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr
    intro x
    let T : AddCommGrpCat.{u} := TopCat.Presheaf.stalk P x
    change IsZero T
    apply AddCommGrpCat.isZero_iff_subsingleton.mpr
    have hz : ∀ a : T, a = 0 := by
      intro a
      obtain ⟨W, hxW, y, hy⟩ := TopCat.Presheaf.exists_germ_eq P (x := x) a
      obtain ⟨U, hUt, hxU⟩ := ht x
      obtain ⟨g, hg, hxg⟩ := U.2.exists_basicOpen_le ⟨x, hxW⟩ hxU
      let V := U.basicOpen g
      let e : V ⟶ U := homOfLE (U.basicOpen_le g)
      let j : V.toOpens ⟶ W := homOfLE hg
      have hV := affineForms_isZero_of_basicOpen f e n (h U hUt)
      have hM : IsZero (M.val.obj (op V.toOpens)) :=
        hV.of_iso (ordinarySectionsIso X (formsZariskiSheaf f n) V)
      have hsub : Subsingleton (P.obj (op V.toOpens)) :=
        ModuleCat.isZero_iff_subsingleton.mp hM
      have hzero : P.map j.op y = 0 := hsub.elim _ _
      rw [← hy, ← TopCat.Presheaf.germ_res_apply P j x hxg y, hzero, map_zero]
    exact ⟨fun a b => (hz a).trans (hz b).symm⟩
  apply (IsZero.iff_id_eq_zero M).mpr
  apply F.map_injective
  rw [F.map_id, F.map_zero]
  exact hP.eq_of_src _ _

/-- For a quasi-compact smooth scheme over an affine base, the genuine
ordinary exterior Kähler sheaves are zero above a uniform finite degree. -/
theorem ordinaryForms_exists_bound [CompactSpace X] :
    ∃ d : ℕ, ∀ n : ℕ, d < n → IsZero (ordinaryForms f n) := by
  classical
  obtain ⟨t, ht⟩ := exists_finite_affineChartCover X
  choose b hb using affineForms_exists_bound f
  refine ⟨t.sup b, fun n hn => ordinaryForms_isZero_of_affineChartCover f n t ht ?_⟩
  intro U hU
  exact hb U n (lt_of_le_of_lt (Finset.le_sup hU) hn)

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.GlobalHKR
