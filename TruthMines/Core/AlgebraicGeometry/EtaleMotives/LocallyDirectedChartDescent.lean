/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
/-! # Module descent along a locally directed chart cover -/
open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace _root_.AlgebraicGeometry
universe u v
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
variable {X : TopCat.{u}} {J : Type v} [Preorder J] (F : TopCat.Sheaf Ab.{u} X)
variable (U : J → Opens X) (monoU : Monotone U)

/-- The overlap of two members of a locally directed cover need not be affine
or even a member of the cover. Agreement on smaller members still suffices. -/
private theorem compatibleOfRefinements
    (ref : ∀ i j (x : (U i ⊓ U j : Opens X)), ∃ k, k ≤ i ∧ k ≤ j ∧ x.val ∈ U k)
    (s : ∀ i, F.1.obj (op (U i))) (hs : ∀ {i j} (h : i ≤ j),
      F.1.map (homOfLE (monoU h)).op (s j) = s i) : TopCat.Presheaf.IsCompatible F.1 U s := by
  intro i j
  choose k hi hj hx using ref i j
  let V := U i ⊓ U j
  let L (x : V) : Opens X := U (k x)
  let p (x : V) : L x ⟶ V := homOfLE (le_inf (monoU (hi x)) (monoU (hj x)))
  apply F.eq_of_locally_eq' L V p (fun x h ↦ Opens.mem_iSup.mpr ⟨⟨x,h⟩,hx ⟨x,h⟩⟩)
  intro x
  change F.1.map (p x).op (F.1.map (Opens.infLELeft (U i) (U j)).op (s i)) =
    F.1.map (p x).op (F.1.map (Opens.infLERight (U i) (U j)).op (s j))
  rw [←ConcreteCategory.comp_apply,←F.1.map_comp,←ConcreteCategory.comp_apply,←F.1.map_comp]
  exact (hs (hi x)).trans (hs (hj x)).symm

/-- Glue actual sections indexed by a locally directed family of opens;
no separation or semilattice closure of that family is necessary. -/
theorem existsUnique_of_locallyDirected (ref : ∀ i j (x : (U i ⊓ U j : Opens X)),
    ∃ k, k ≤ i ∧ k ≤ j ∧ x.val ∈ U k)
    (W : Opens X) (hW : ∀ i, U i ≤ W) (hc : W ≤ iSup U)
    (s : ∀ i, F.1.obj (op (U i)))
    (hs : ∀ {i j} (h : i ≤ j), F.1.map (homOfLE (monoU h)).op (s j) = s i) :
    ∃! t : F.1.obj (op W), ∀ i, F.1.map (homOfLE (hW i)).op t = s i :=
  F.existsUnique_gluing' U W (fun i ↦ homOfLE (hW i)) hc s (compatibleOfRefinements F U monoU ref s hs)


section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {Y : Scheme.{u}} {K : Type u} [Preorder K]
private abbrev restrictTo (M : Y.Modules) {U V : Y.Opens} (h : U ≤ V) :=
  M.presheaf.map (homOfLE h).op

private theorem restrictTo_comm {M N : Y.Modules} (f : M ⟶ N) {U V : Y.Opens} (h : U ≤ V) (s : Γ(M,V)) :
    restrictTo N h (f.app V s) = f.app U (restrictTo M h s) :=
  (congr($(f.mapPresheaf.naturality (homOfLE h).op) s)).symm

private theorem restrictTo_comp (M : Y.Modules) {U V T : Y.Opens} (p : U ≤ V) (q : V ≤ T) (s : Γ(M,T)) :
    restrictTo M p (restrictTo M q s) = restrictTo M (p.trans q) s :=
  (congr($(M.presheaf.map_comp (homOfLE q).op (homOfLE p).op) s)).symm

private abbrev part (O : K → Y.Opens) (W : Y.Opens) (i : K) := W ⊓ O i

private theorem section_existsUnique
    (D : Kᵒᵖ ⥤ Y.Modules) (c : Cone D) (O : K → Y.Opens) (mo : Monotone O)
    (directed : ∀ i j (x : (O i ⊓ O j : Y.Opens)), ∃ l, l ≤ i ∧ l ≤ j ∧ x.val ∈ O l)
    (cover : ⊤ ≤ iSup O)
    (inside : ∀ i V, V ≤ O i → Function.Bijective ((c.π.app (op i)).app V))
    (supported : ∀ (i : K) (V : Y.Opens), Function.Injective
  (fun x : Γ(D.obj (op i), V) ↦ restrictTo (Y := Y) (D.obj (op i)) (show V ⊓ O i ≤ V from inf_le_left) x))
    (W : Y.Opens)
    (t : ∀ i : K, Γ(D.obj (op i),W))
    (ht : ∀ {i j : K} (a : i ≤ j), (D.map (homOfLE a).op).app W (t j) = t i) :
    ∃! z : Γ(c.pt,W), ∀ i : K, (c.π.app (op i)).app W z = t i := by
  let V := part O W
  have hV : Monotone V := fun _ _ h ↦ inf_le_inf_left W (mo h)
  have inW (i) : V i ≤ W := inf_le_left
  have inO (i) : V i ≤ O i := inf_le_right
  have hcov : W ≤ iSup V := by
    intro x hx
    obtain ⟨i,hi⟩ := Opens.mem_iSup.mp (cover (Set.mem_univ x))
    exact Opens.mem_iSup.mpr ⟨i,hx,hi⟩
  have href (i j : K) (x : (V i ⊓ V j : Y.Opens)) :
      ∃ l, l ≤ i ∧ l ≤ j ∧ x.val ∈ V l := by
    obtain ⟨l,hi,hj,hl⟩ := directed i j ⟨x.val,x.prop.1.2,x.prop.2.2⟩
    exact ⟨l,hi,hj,x.prop.1.1,hl⟩
  choose b hb using fun i ↦ (inside i (V i) (inO i)).surjective (restrictTo _ (inW i) (t i))
  have nat {i j : K} (h : i ≤ j) (A : Y.Opens) (s : Γ(c.pt,A)) :
      (D.map (homOfLE h).op).app A ((c.π.app (op j)).app A s) = (c.π.app (op i)).app A s :=
    congr($(congrArg (fun (f : c.pt ⟶ D.obj (op i)) ↦ f.app A) (c.w (homOfLE h).op)) s)
  have comp {i j : K} (h : i ≤ j) : restrictTo c.pt (hV h) (b j) = b i := by
    apply (inside i (V i) (inO i)).injective
    let m := D.map (homOfLE h).op
    calc
      _ = m.app (V i) ((c.π.app (op j)).app (V i) (restrictTo c.pt (hV h) (b j))) :=
        (nat h _ _).symm
      _ = m.app (V i) (restrictTo (D.obj (op j)) (hV h) ((c.π.app (op j)).app (V j) (b j))) :=
        congrArg (fun x ↦ m.app (V i) x) (restrictTo_comm (c.π.app (op j)) (hV h) (b j)).symm
      _ = m.app (V i) (restrictTo (D.obj (op j)) (inW i) (t j)) :=
        congrArg (fun x ↦ m.app (V i) x) ((congrArg (fun x ↦ restrictTo (D.obj (op j)) (hV h) x) (hb j)).trans
          (restrictTo_comp _ (hV h) (inW j) _))
      _ = restrictTo (D.obj (op i)) (inW i) (m.app W (t j)) := (restrictTo_comm m (inW i) _).symm
      _ = _ := (congrArg (fun x ↦ restrictTo (D.obj (op i)) (inW i) x) (ht h)).trans (hb i).symm
  obtain ⟨z,hz,uz⟩ := existsUnique_of_locallyDirected
    (⟨c.pt.presheaf,c.pt.isSheaf⟩ : TopCat.Sheaf Ab Y) V hV href W inW hcov b comp
  refine ⟨z,fun i ↦ ?_,fun y hy ↦ uz y (fun i ↦ ?_)⟩
  · apply supported i W
    exact (restrictTo_comm (c.π.app (op i)) (inW i) z).trans
      ((congrArg (fun v ↦ (c.π.app (op i)).app (V i) v) (hz i)).trans (hb i))
  · apply (inside i (V i) (inO i)).injective
    exact (restrictTo_comm (c.π.app (op i)) (inW i) y).symm.trans
      ((congrArg (fun x ↦ restrictTo (D.obj (op i)) (inW i) x) (hy i)).trans (hb i).symm)

/-- A compatible cone of sheaves of modules is a limit if it is the local
chart object on each open of a locally directed cover and each component is a
direct image supported (as a sheaf of sections) on its own chart. No affine
intersection or separation hypothesis is needed. -/
theorem isIso_locallyDirected_lift
    (D : Kᵒᵖ ⥤ Y.Modules) (c : Cone D) (O : K → Y.Opens) (mo : Monotone O)
    (directed : ∀ i j (x : (O i ⊓ O j : Y.Opens)), ∃ l, l ≤ i ∧ l ≤ j ∧ x.val ∈ O l)
    (cover : ⊤ ≤ iSup O)
    (inside : ∀ i V, V ≤ O i → Function.Bijective ((c.π.app (op i)).app V))
    (supported : ∀ (i : K) (V : Y.Opens), Function.Injective
  (fun x : Γ(D.obj (op i), V) ↦ (D.obj (op i)).presheaf.map (homOfLE (show V ⊓ O i ≤ V from inf_le_left)).op x)) :
    IsIso (limit.lift D c) := by
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  let ev := SheafOfModules.evaluation (R := Y.ringCatSheaf) (op V)
  let G := ev ⋙ forget _
  have hs : PreservesLimitsOfShape Kᵒᵖ ev := SheafOfModules.evaluationPreservesLimitsOfShape _ _ _
  have hv : PreservesLimit D ev := hs.preservesLimit
  have hc : PreservesLimit D G := comp_preservesLimit (K := D) ev _
  let lim := (hc.preserves (limit.isLimit D)).some
  have islim : Nonempty (IsLimit (G.mapCone c)) := by
    apply (Types.isLimit_iff _).mpr
    intro s h
    obtain ⟨z,hz,hu⟩ := section_existsUnique D c O mo directed cover inside supported V
      (fun i ↦ s (op i)) (fun a ↦ h (homOfLE a).op)
    exact ⟨z,fun i ↦ hz i.unop,fun y hy ↦ hu y (fun i ↦ hy (op i))⟩
  let d := islim.some
  have e : G.map (limit.lift D c) = (d.conePointUniqueUpToIso lim).hom := by
    apply lim.hom_ext
    intro j
    exact (G.map_comp (limit.lift D c) (limit.π D j)).symm.trans
      ((congrArg G.map (limit.lift_π c j)).trans (d.conePointUniqueUpToIso_hom_comp lim j).symm)
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  exact (ConcreteCategory.isIso_iff_bijective (G.map (limit.lift D c))).mp (e ▸ inferInstance)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChartDescent
