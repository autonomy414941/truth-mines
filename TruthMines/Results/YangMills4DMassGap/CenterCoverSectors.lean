/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverLattice
public import Mathlib.Data.Fintype.Card
public import Mathlib.GroupTheory.Index

/-!
# Finite central gauge sectors and their exact multiplicities

On a four-torus the first cohomology consists of four independent wrapping
coefficients and the second of six independent flux coordinates. The kernel of the signed
plaquette boundary has exactly |A|^(|sites|+3) configurations.
-/

@[expose] public section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner (PlaneAxes planeAxesSet card_planeAxesSet planeAxesSet_injective exists_planeAxesSet plaquette plaquetteEquiv card_planeAxes)
variable {A : Type*} [AddCommGroup A]

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- The four independent winding coordinates of a flat link connection. -/
def linkLabel (a : Fin 4 → A) (I : Finset (Fin 4)) : A :=
  ∑ i : Fin 4, if I={i} then a i else 0

private theorem linkLabel_singleton (a : Fin 4 → A) (i : Fin 4) :
    linkLabel a {i} = a i := by
  unfold linkLabel
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

/-- Seam representative for the four first-cohomology winding coordinates. -/
def linkSector (a : Fin 4 → A) : Link4D L → A :=
  fun p => if (p.1 p.2).val+1=L p.2 then a p.2 else 0

omit [∀ i, NeZero (L i)] in
theorem linkForm_linkSector (a : Fin 4 → A) :
    linkForm (linkSector a : Link4D L → A) = sectorForm (linkLabel a) := by
  apply homogeneous_link_eq (homogeneous_linkForm _)
  · intro I x h
    have hz : linkLabel a I = 0 := homogeneous_linkForm (fun p : Link4D L => a p.2) I x h
    simp [sectorForm,hz]
  · intro x i
    rw [linkForm_singleton]
    simp [linkSector,sectorForm,linkLabel_singleton]

omit [∀ i, NeZero (L i)] in
theorem boundary_linkSector (a : Fin 4 → A) :
    boundary (linkSector a : Link4D L → A)=0 := by
  apply faceForm_injective
  rw [← delta_linkForm,linkForm_linkSector,delta_sectorForm,faceForm_zero]

omit [∀ i, NeZero (L i)] in
theorem boundary_add (u v : Link4D L → A) :
    boundary (u+v)=boundary u + boundary v := by
  funext p
  simp only [boundary,Pi.add_apply]
  abel

omit [∀ i, NeZero (L i)] in
private theorem homogeneous_vertex_eq {f : Form L A} (hf : homogeneous 0 f) :
    vertexForm (L:=L) (f ∅) = f := by
  funext I x
  by_cases h : I=∅
  · subst h; simp [vertexForm]
  · have hn : I.card ≠ 0 := fun e => h (Finset.card_eq_zero.mp e)
    simp [vertexForm,h,hf _ _ hn]

omit [∀ i, NeZero (L i)] in
private theorem vertexDiff_add (v w : Site4D L → A) :
    vertexDiff (v+w) = vertexDiff v+vertexDiff w := by
  funext p
  simp only [vertexDiff,axisDiff,Pi.add_apply]
  abel

omit [∀ i, NeZero (L i)] in
private theorem vertexDiff_normalize (v : Site4D L → A) :
    vertexDiff (fun x => v x - v (fun _ => 0)) = vertexDiff v := by
  funext p
  simp only [vertexDiff,axisDiff]
  abel

/-- All vertex fields with their constant gauge ambiguity removed at zero. -/
abbrev AnchoredVertex (L : Fin 4 → ℕ) (A : Type*) [Zero A] := {v : Site4D L → A // v (fun _ => 0)=0}

/-- The kernel of the actual plaquette boundary. -/
abbrev FlatLink (L : Fin 4 → ℕ) (A : Type*) [AddCommGroup A] := {u : Link4D L → A // boundary u=0}

noncomputable instance [Finite A] : Fintype (FlatLink L A) := Fintype.ofFinite _

private theorem flatLink_surj (u : FlatLink L A) :
    ∃ a : Fin 4 → A, ∃ v : AnchoredVertex L A, u.1 = linkSector a + vertexDiff v.1 := by
  have hc : delta (linkForm u.1) = 0 := by rw [delta_linkForm,u.2,faceForm_zero]
  obtain ⟨a,g,ha,hg,he⟩ := closed_sector_split (linkForm u.1) (homogeneous_linkForm _) hc
  let v : Site4D L → A := g ∅
  refine ⟨fun i => a {i},⟨fun x => v x-v (fun _ => 0),sub_self _⟩,?_⟩
  rw [vertexDiff_normalize]
  funext p
  have e := congrFun (congrFun he {p.2}) p.1
  rw [← homogeneous_vertex_eq hg] at e
  simpa [linkForm_singleton,delta_vertexForm,sectorForm,linkSector,v] using e

private theorem flatLink_inj (a b : Fin 4 → A) (v w : AnchoredVertex L A)
    (he : linkSector a + vertexDiff v.1 = linkSector b + vertexDiff w.1) :
    a=b ∧ v=w := by
  have hab : a=b := by
    funext i
    have e := congrArg (fun u => planeEval {i} (linkForm u)) he
    simpa only [linkForm_add,linkForm_linkSector,← delta_vertexForm,planeEval_add,
      planeEval_delta,add_zero,planeEval_sectorForm,linkLabel_singleton] using e
  subst b
  have e : vertexDiff v.1 = vertexDiff w.1 := add_left_cancel he
  have hc : delta (vertexForm (v.1-w.1))=0 := by
    rw [delta_vertexForm]
    have hz : vertexDiff (v.1-w.1)=0 := by
      funext p
      have h : vertexDiff v.1 p = vertexDiff w.1 p := congrFun e p
      simp only [vertexDiff,axisDiff,Pi.sub_apply] at h ⊢
      rw [show (v.1 (shiftSite p.1 p.2)-w.1 (shiftSite p.1 p.2)) -
          (v.1 p.1-w.1 p.1) =
          (v.1 (shiftSite p.1 p.2)-v.1 p.1) -
          (w.1 (shiftSite p.1 p.2)-w.1 p.1) by abel,h,sub_self,Pi.zero_apply]
    rw [hz,linkForm_zero]
  refine ⟨rfl,Subtype.ext ?_⟩
  funext x
  have hh := closed_degreeZero_constant (vertexForm (v.1-w.1)) (homogeneous_vertexForm _) hc x
  have hx : v.1 x-w.1 x=0 := by simpa [vertexForm,v.2,w.2] using hh
  exact sub_eq_zero.mp hx

/-- Each flat link field is uniquely a four-coordinate winding sector plus an
anchored pure-gauge field. -/
noncomputable def flatLinkEquiv : ((Fin 4 → A) × AnchoredVertex L A) ≃ FlatLink L A :=
  Equiv.ofBijective (fun p => ⟨linkSector p.1 + vertexDiff p.2.1,by
    rw [boundary_add,boundary_linkSector,boundary_vertexDiff,add_zero]⟩) (by
    constructor
    · intro a b e
      exact Prod.ext (flatLink_inj _ _ _ _ (congrArg Subtype.val e)).1
        (flatLink_inj _ _ _ _ (congrArg Subtype.val e)).2
    · intro u
      obtain ⟨a,v,e⟩ := flatLink_surj u
      exact ⟨(a,v),Subtype.ext e.symm⟩)

private noncomputable def anchoredEquiv :
    AnchoredVertex L A ≃ ({x : Site4D L // x ≠ (fun _ => 0)} → A) := by
  classical
  exact {
    toFun := fun v x => v.1 x.1
    invFun := fun g => ⟨fun x => if h : x = (fun _ => 0) then 0 else g ⟨x,h⟩,by simp⟩
    left_inv := fun v => by
      apply Subtype.ext
      funext x
      by_cases h : x=(fun _ => 0)
      · subst x; simp [v.2]
      · simp [h]
    right_inv := fun g => by funext x; simp [x.2] }

/-- The exact number of link configurations with vanishing plaquette field:
four winding coefficients and one gauge coefficient per non-anchor vertex. -/
theorem card_flatLink [Fintype A] : Fintype.card (FlatLink L A) =
    Fintype.card A^(Fintype.card (Site4D L)+3) := by
  classical
  rw [← Fintype.card_congr (flatLinkEquiv (L:=L) (A:=A)),Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,
    Fintype.card_congr (anchoredEquiv (L:=L) (A:=A)),Fintype.card_fun]
  have hc : Fintype.card {x : Site4D L // x ≠ (fun _ => 0)} =
      Fintype.card (Site4D L)-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [hc,← pow_add]
  congr 1
  have : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨fun _=>0⟩
  omega

/-- The six independent flux coordinates on a four-torus. -/
abbrev FluxLabel (A : Type*) := PlaneAxes → A

/-- Extend six sector coefficients by zero in the other degrees. -/
def faceLabel (a : FluxLabel A) (I : Finset (Fin 4)) : A :=
  ∑ p : PlaneAxes, if I=planeAxesSet p then a p else 0

theorem faceLabel_plane (a : FluxLabel A) (p : PlaneAxes) : faceLabel a (planeAxesSet p) = a p :=
  by
    unfold faceLabel
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ h
      have hn : planeAxesSet p ≠ planeAxesSet q := fun e => h (planeAxesSet_injective e).symm
      simp [hn]
    · simp

/-- A magnetic twist on the physical plaquettes, concentrated at the
intersection of the two wrapping links in its plane. -/
def faceSector (a : FluxLabel A) : Plaquette4D L → A :=
  fun p => sectorForm (faceLabel a) (planeAxesSet (plaquetteEquiv p).2) p.1.1

omit [∀ i, NeZero (L i)] in
theorem faceForm_faceSector (a : FluxLabel A) :
    faceForm (faceSector a : Plaquette4D L → A) = sectorForm (faceLabel a) := by
  apply homogeneous_face_eq (homogeneous_faceForm _)
  · intro I x h
    have hz : faceLabel a I = 0 :=
      homogeneous_faceForm (fun p : Plaquette4D L => a (plaquetteEquiv p).2) I x h
    simp [sectorForm,hz]
  · intro x p
    rw [faceForm_plane]
    rfl

/-- Closed face fields on the same physical torus. -/
abbrev ClosedFace (L : Fin 4 → ℕ) (A : Type*) [AddCommGroup A] := {u : Plaquette4D L → A // delta (faceForm u)=0}

noncomputable instance [Finite A] : Fintype (ClosedFace L A) := Fintype.ofFinite _

/-- Every closed face field has a sector label recovered by an actual
coordinate-plane sum, and a physical link field realizing the remaining
exact part. -/
theorem closedFace_split (u : ClosedFace L A) :
    ∃ v : Link4D L → A, u.1 = faceSector (fun p => planeEval (planeAxesSet p) (faceForm u.1)) +
      boundary v := by
  obtain ⟨g,hg,he⟩ := closed_period_split (faceForm u.1) (homogeneous_faceForm _) u.2
  let v : Link4D L → A := fun p => g {p.2} p.1
  have hv : linkForm v = g := homogeneous_link_eq (homogeneous_linkForm _) hg (fun x i => linkForm_singleton _ x i)
  refine ⟨v,faceForm_injective ?_⟩
  rw [faceForm_add,faceForm_faceSector,← delta_linkForm,hv]
  apply homogeneous_face_eq (homogeneous_faceForm _)
  · intro I x h
    have ha : faceLabel (fun p => planeEval (planeAxesSet p) (faceForm u.1)) I=0 :=
      homogeneous_faceForm (fun p : Plaquette4D L => planeEval (planeAxesSet (plaquetteEquiv p).2) (faceForm u.1)) I x h
    simp [sectorForm,ha,homogeneous_delta hg I x h]
  · intro x p
    have e := congrFun (congrFun he (planeAxesSet p)) x
    simpa [sectorForm,faceLabel_plane] using e

omit [∀ i, NeZero (L i)] in
theorem faceSector_boundary_closed (a : FluxLabel A) (v : Link4D L → A) :
    delta (faceForm (faceSector a+boundary v))=0 := by
  rw [faceForm_add,delta_add,faceForm_faceSector,delta_sectorForm,←delta_linkForm,delta_delta,add_zero]

theorem faceSector_boundary_label (a : FluxLabel A) (v : Link4D L → A) (p : PlaneAxes) :
    planeEval (planeAxesSet p) (faceForm (faceSector a+boundary v))=a p := by
  rw [faceForm_add,faceForm_faceSector,←delta_linkForm,planeEval_add,planeEval_delta,
    add_zero,planeEval_sectorForm,faceLabel_plane]

end TruthMines.Results.YangMills4DMassGap.CenterCover
