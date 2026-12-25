module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.LatticeCochains
public import Mathlib.Data.Fintype.Card

/-!
# Gauge sectors and the exact multiplicity of the link-to-face map

On a four-torus the first cohomology consists of four independent wrapping
bits and the second of six independent flux bits. The kernel of the physical
plaquette boundary has exactly 2^(|sites|+3) configurations.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators
open CenterFlux

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- The four independent winding bits of a flat link connection. -/
def linkLabel (a : Fin 4 → Bool) (I : Finset (Fin 4)) : Bool :=
  ∑ i : Fin 4, if I={i} then a i else 0

private theorem linkLabel_singleton (a : Fin 4 → Bool) (i : Fin 4) :
    linkLabel a {i} = a i := by
  unfold linkLabel
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

/-- Seam representative for the four first-cohomology winding bits. -/
def linkSector (a : Fin 4 → Bool) : Link4D L → Bool :=
  fun p => if (p.1 p.2).val+1=L p.2 then a p.2 else 0

omit [∀ i, NeZero (L i)] in
theorem linkForm_linkSector (a : Fin 4 → Bool) :
    linkForm (linkSector a : Link4D L → Bool) = sectorForm (linkLabel a) := by
  apply homogeneous_link_eq (homogeneous_linkForm _)
  · intro I x h
    have hz : linkLabel a I = 0 := homogeneous_linkForm (fun p : Link4D L => a p.2) I x h
    simp [sectorForm,hz]
  · intro x i
    rw [linkForm_singleton]
    simp [linkSector,sectorForm,linkLabel_singleton]

omit [∀ i, NeZero (L i)] in
theorem boundary_linkSector (a : Fin 4 → Bool) :
    boundarySign (linkSector a : Link4D L → Bool)=0 := by
  apply faceForm_injective
  rw [← delta_linkForm,linkForm_linkSector,delta_sectorForm,faceForm_zero]

omit [∀ i, NeZero (L i)] in
theorem boundary_add (u v : Link4D L → Bool) :
    boundarySign (u+v)=boundarySign u + boundarySign v := by
  funext p
  exact boundary_xor u v p

omit [∀ i, NeZero (L i)] in
private theorem homogeneous_vertex_eq {f : Form L} (hf : homogeneous 0 f) :
    vertexForm (L:=L) (f ∅) = f := by
  funext I x
  by_cases h : I=∅
  · subst h; simp [vertexForm]
  · have hn : I.card ≠ 0 := fun e => h (Finset.card_eq_zero.mp e)
    simp [vertexForm,h,hf _ _ hn]

omit [∀ i, NeZero (L i)] in
private theorem vertexDiff_add (v w : Site4D L → Bool) :
    vertexDiff (v+w) = vertexDiff v+vertexDiff w := by
  funext p
  change (v (shiftSite p.1 p.2)+w (shiftSite p.1 p.2))+(v p.1+w p.1) =
    (v (shiftSite p.1 p.2)+v p.1)+(w (shiftSite p.1 p.2)+w p.1)
  ac_rfl

omit [∀ i, NeZero (L i)] in
private theorem vertexDiff_normalize (v : Site4D L → Bool) :
    vertexDiff (fun x => v x + v (fun _ => 0)) = vertexDiff v := by
  funext p
  change (v (shiftSite p.1 p.2)+v (fun _ => 0))+(v p.1+v (fun _ => 0)) =
    v (shiftSite p.1 p.2)+v p.1
  calc
    _ = (v (shiftSite p.1 p.2)+v p.1)+(v (fun _ => 0)+v (fun _ => 0)) := by ac_rfl
    _ = _ := by rw [BooleanRing.add_self,add_zero]

/-- All vertex fields with their constant gauge ambiguity removed at zero. -/
abbrev AnchoredVertex (L : Fin 4 → ℕ) := {v : Site4D L → Bool // v (fun _ => 0)=0}

/-- The kernel of the actual plaquette boundary. -/
abbrev FlatLink (L : Fin 4 → ℕ) := {u : Link4D L → Bool // boundarySign u=0}

noncomputable instance : Fintype (FlatLink L) := Fintype.ofFinite _

private theorem flatLink_surj (u : FlatLink L) :
    ∃ a : Fin 4 → Bool, ∃ v : AnchoredVertex L, u.1 = linkSector a + vertexDiff v.1 := by
  have hc : delta (linkForm u.1) = 0 := by rw [delta_linkForm,u.2,faceForm_zero]
  obtain ⟨a,g,ha,hg,he⟩ := closed_sector_split (linkForm u.1) (homogeneous_linkForm _) hc
  let v : Site4D L → Bool := g ∅
  refine ⟨fun i => a {i},⟨fun x => v x+v (fun _ => 0),BooleanRing.add_self _⟩,?_⟩
  rw [vertexDiff_normalize]
  funext p
  have e := congrFun (congrFun he {p.2}) p.1
  rw [← homogeneous_vertex_eq hg] at e
  simpa [linkForm_singleton,delta_vertexForm,sectorForm,linkSector,v] using e

private theorem flatLink_inj (a b : Fin 4 → Bool) (v w : AnchoredVertex L)
    (he : linkSector a + vertexDiff v.1 = linkSector b + vertexDiff w.1) :
    a=b ∧ v=w := by
  have hab : a=b := by
    funext i
    have e := congrArg (fun u => planeEval {i} (linkForm u)) he
    simpa only [linkForm_add,linkForm_linkSector,← delta_vertexForm,planeEval_add,
      planeEval_delta,add_zero,planeEval_sectorForm,linkLabel_singleton] using e
  subst b
  have e : vertexDiff v.1 = vertexDiff w.1 := add_left_cancel he
  have hc : delta (vertexForm (v.1+w.1))=0 := by
    rw [delta_vertexForm,vertexDiff_add,e]
    have hz : vertexDiff w.1+vertexDiff w.1=0 := by
      funext p
      exact BooleanRing.add_self _
    rw [hz,linkForm_zero]
  refine ⟨rfl,Subtype.ext ?_⟩
  funext x
  have hh := closed_degreeZero_constant (vertexForm (v.1+w.1)) (homogeneous_vertexForm _) hc x
  have hx : v.1 x+w.1 x=0 := by simpa [vertexForm_empty,v.2,w.2] using hh
  calc
    v.1 x = v.1 x + (w.1 x+w.1 x) := by rw [BooleanRing.add_self,add_zero]
    _ = (v.1 x+w.1 x)+w.1 x := by rw [add_assoc]
    _ = w.1 x := by rw [hx,zero_add]

/-- Each flat link field is uniquely a four-bit winding sector plus an
anchored pure-gauge field. -/
noncomputable def flatLinkEquiv : ((Fin 4 → Bool) × AnchoredVertex L) ≃ FlatLink L :=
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
    AnchoredVertex L ≃ ({x : Site4D L // x ≠ (fun _ => 0)} → Bool) := by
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
four winding bits and one gauge bit per non-anchor vertex. -/
theorem card_flatLink : Fintype.card (FlatLink L) =
    2^(Fintype.card (Site4D L)+3) := by
  classical
  rw [← Fintype.card_congr (flatLinkEquiv (L:=L)),Fintype.card_prod,
    Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    Fintype.card_congr (anchoredEquiv (L:=L)),Fintype.card_fun,Fintype.card_bool]
  have hc : Fintype.card {x : Site4D L // x ≠ (fun _ => 0)} =
      Fintype.card (Site4D L)-1 := by
    rw [Fintype.card_subtype_compl]
    simp
  rw [hc,← pow_add]
  congr 1
  have : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨fun _=>0⟩
  omega

/-- The 64 independent magnetic sectors on a four-torus. -/
abbrev FluxLabel := PlaneAxes → Bool

/-- Extend six sector coefficients by zero in the other degrees. -/
def faceLabel (a : FluxLabel) (I : Finset (Fin 4)) : Bool :=
  ∑ p : PlaneAxes, if I=planeAxesSet p then a p else 0

theorem faceLabel_plane (a : FluxLabel) (p : PlaneAxes) : faceLabel a (planeAxesSet p) = a p :=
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
def faceSector (a : FluxLabel) : Plaquette4D L → Bool :=
  fun p => sectorForm (faceLabel a) (planeAxesSet (plaquetteEquiv p).2) p.1.1

omit [∀ i, NeZero (L i)] in
theorem faceForm_faceSector (a : FluxLabel) :
    faceForm (faceSector a : Plaquette4D L → Bool) = sectorForm (faceLabel a) := by
  apply homogeneous_face_eq (homogeneous_faceForm _)
  · intro I x h
    have hz : faceLabel a I = 0 :=
      homogeneous_faceForm (fun p : Plaquette4D L => a (plaquetteEquiv p).2) I x h
    simp [sectorForm,hz]
  · intro x p
    rw [faceForm_plane]
    rfl

/-- Closed face fields on the same physical torus. -/
abbrev ClosedFace (L : Fin 4 → ℕ) := {u : Plaquette4D L → Bool // delta (faceForm u)=0}

noncomputable instance : Fintype (ClosedFace L) := Fintype.ofFinite _

/-- Every closed face field has a sector label recovered by an actual
coordinate-plane sum, and a physical link field realizing the remaining
exact part. -/
theorem closedFace_split (u : ClosedFace L) :
    ∃ v : Link4D L → Bool, u.1 = faceSector (fun p => planeEval (planeAxesSet p) (faceForm u.1)) +
      boundarySign v := by
  obtain ⟨g,hg,he⟩ := closed_period_split (faceForm u.1) (homogeneous_faceForm _) u.2
  let v : Link4D L → Bool := fun p => g {p.2} p.1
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
theorem faceSector_boundary_closed (a : FluxLabel) (v : Link4D L → Bool) :
    delta (faceForm (faceSector a+boundarySign v))=0 := by
  rw [faceForm_add,delta_add,faceForm_faceSector,delta_sectorForm,←delta_linkForm,delta_delta,add_zero]

theorem faceSector_boundary_label (a : FluxLabel) (v : Link4D L → Bool) (p : PlaneAxes) :
    planeEval (planeAxesSet p) (faceForm (faceSector a+boundarySign v))=a p := by
  rw [faceForm_add,faceForm_faceSector,←delta_linkForm,planeEval_add,planeEval_delta,
    add_zero,planeEval_sectorForm,faceLabel_plane]

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
