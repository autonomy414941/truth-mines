module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.PlanePeriods
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.Twist

/-!
# Cellular cochains on the existing link and plaquette types

The Boolean differential in degrees zero and one is exactly the lattice
gradient and the existing Wilson plaquette boundary incidence.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators
open CenterFlux
variable {L : Fin 4 → ℕ}

/-- The six positively oriented coordinate planes. -/
abbrev PlaneAxes := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- The unordered axes of a positively oriented coordinate plane. -/
def planeAxesSet (p : PlaneAxes) : Finset (Fin 4) := {p.1.1,p.1.2}

theorem card_planeAxesSet (p : PlaneAxes) : (planeAxesSet p).card = 2 := by
  simp [planeAxesSet,ne_of_lt p.2]

theorem planeAxesSet_injective : Function.Injective planeAxesSet := by
  intro p q h
  have h1 : p.1.1 = q.1.1 ∨ p.1.1 = q.1.2 := by
    have hm : p.1.1 ∈ planeAxesSet q := by rw [← h]; simp [planeAxesSet]
    simpa [planeAxesSet] using hm
  have h2 : p.1.2 = q.1.1 ∨ p.1.2 = q.1.2 := by
    have hm : p.1.2 ∈ planeAxesSet q := by rw [← h]; simp [planeAxesSet]
    simpa [planeAxesSet] using hm
  apply Subtype.ext
  apply Prod.ext
  · rcases h1 with h1|h1
    · exact h1
    · rcases h2 with h2|h2
      · omega
      · omega
  · rcases h2 with h2|h2
    · rcases h1 with h1|h1 <;> omega
    · exact h2

theorem exists_planeAxesSet {I : Finset (Fin 4)} (hI : I.card=2) :
    ∃ p : PlaneAxes, planeAxesSet p=I := by
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hI
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨⟨(i,j),h⟩,rfl⟩
  · exact ⟨⟨(j,i),h⟩,by ext k; simp [planeAxesSet,or_comm]⟩

/-- A plaquette on the actual lattice specified by its base site and axes. -/
def plaquette (x : Site4D L) (p : PlaneAxes) : Plaquette4D L :=
  ⟨(x,p.1.1,p.1.2),p.2⟩

/-- Separate the site coordinate from the axis pair of an actual plaquette. -/
def plaquetteEquiv : Plaquette4D L ≃ Site4D L × PlaneAxes where
  toFun p := (p.1.1,⟨p.1.2,p.2⟩)
  invFun q := plaquette q.1 q.2
  left_inv p := rfl
  right_inv q := rfl

theorem card_planeAxes : Fintype.card PlaneAxes = 6 := by decide

/-- Extend a vertex function to a degree-zero cubical cochain. -/
def vertexForm (v : Site4D L → Bool) : Form L :=
  fun I x => if I=∅ then v x else 0

theorem vertexForm_empty (v : Site4D L → Bool) (x : Site4D L) :
    vertexForm v ∅ x = v x := by simp [vertexForm]

theorem homogeneous_vertexForm (v : Site4D L → Bool) : homogeneous 0 (vertexForm v) := by
  intro I x h
  have hn : I ≠ ∅ := by intro e; subst e; exact h rfl
  simp [vertexForm,hn]

/-- Extend an actual link field to a degree-one cubical cochain. -/
def linkForm (u : Link4D L → Bool) : Form L :=
  fun I x => ∑ i : Fin 4, if I={i} then u (x,i) else 0

theorem linkForm_singleton (u : Link4D L → Bool) (x : Site4D L) (i : Fin 4) :
    linkForm u {i} x = u (x,i) := by
  unfold linkForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem homogeneous_linkForm (u : Link4D L → Bool) : homogeneous 1 (linkForm u) := by
  intro I x h
  apply Finset.sum_eq_zero
  intro i _
  have hn : I ≠ {i} := by intro e; subst e; simp at h
  simp [hn]

theorem linkForm_add (u v : Link4D L → Bool) : linkForm (u+v) = linkForm u + linkForm v := by
  funext I x
  by_cases h : I.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    change linkForm (u+v) {i} x = linkForm u {i} x + linkForm v {i} x
    simp only [linkForm_singleton,Pi.add_apply]
  · change linkForm (u+v) I x = linkForm u I x + linkForm v I x
    rw [homogeneous_linkForm _ _ _ h,homogeneous_linkForm _ _ _ h,homogeneous_linkForm _ _ _ h,add_zero]

theorem linkForm_zero : linkForm (0 : Link4D L → Bool) = 0 := by
  funext I x
  simp [linkForm]

theorem homogeneous_link_eq {f g : Form L} (hf : homogeneous 1 f) (hg : homogeneous 1 g)
    (he : ∀ x i, f {i} x = g {i} x) : f=g := by
  funext I x
  by_cases h : I.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    exact he x i
  · rw [hf _ _ h,hg _ _ h]

/-- Extend an actual plaquette field to a degree-two cubical cochain. -/
def faceForm (u : Plaquette4D L → Bool) : Form L :=
  fun I x => ∑ p : PlaneAxes, if I=planeAxesSet p then u (plaquette x p) else 0

theorem faceForm_plane (u : Plaquette4D L → Bool) (x : Site4D L) (p : PlaneAxes) :
    faceForm u (planeAxesSet p) x = u (plaquette x p) := by
  unfold faceForm
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ h
    have hn : planeAxesSet p ≠ planeAxesSet q := fun e => h (planeAxesSet_injective e).symm
    simp [hn]
  · simp

theorem homogeneous_faceForm (u : Plaquette4D L → Bool) : homogeneous 2 (faceForm u) := by
  intro I x h
  apply Finset.sum_eq_zero
  intro p _
  have hn : I ≠ planeAxesSet p := by intro e; rw [e,card_planeAxesSet] at h; exact h rfl
  simp [hn]

theorem homogeneous_face_eq {f g : Form L} (hf : homogeneous 2 f) (hg : homogeneous 2 g)
    (he : ∀ x p, f (planeAxesSet p) x = g (planeAxesSet p) x) : f=g := by
  funext I x
  by_cases h : I.card=2
  · obtain ⟨p,rfl⟩ := exists_planeAxesSet h
    exact he x p
  · rw [hf _ _ h,hg _ _ h]

theorem faceForm_zero : faceForm (0 : Plaquette4D L → Bool) = 0 := by
  funext I x
  simp [faceForm]

theorem faceForm_add (u v : Plaquette4D L → Bool) : faceForm (u+v) = faceForm u+faceForm v := by
  apply homogeneous_face_eq (homogeneous_faceForm _)
  · intro I x h
    change _ = _
    rw [Pi.add_apply,Pi.add_apply,homogeneous_faceForm _ _ _ h,homogeneous_faceForm _ _ _ h,add_zero]
  · intro x p
    simp only [faceForm_plane,Pi.add_apply]

/-- Pure-gauge link field in the oriented positive links. -/
def vertexDiff (v : Site4D L → Bool) : Link4D L → Bool :=
  fun p => axisDiff p.2 v p.1

theorem delta_vertexForm (v : Site4D L → Bool) :
    delta (vertexForm v)=linkForm (vertexDiff v) := by
  apply homogeneous_link_eq (homogeneous_delta (homogeneous_vertexForm _)) (homogeneous_linkForm _)
  intro x i
  simp [delta,vertexDiff,linkForm_singleton,vertexForm,axisDiff]

/-- Exactly the adopted Wilson plaquette boundary, with all occurrences
counted mod two, including on thin tori. -/
theorem delta_linkForm (u : Link4D L → Bool) :
    delta (linkForm u) = faceForm (boundarySign u) := by
  apply homogeneous_face_eq (homogeneous_delta (homogeneous_linkForm _)) (homogeneous_faceForm _)
  intro x p
  rw [faceForm_plane]
  obtain ⟨⟨i,j⟩,hij⟩ := p
  have hn : i ≠ j := ne_of_lt hij
  simp only [planeAxesSet,delta,Finset.sum_insert (by simpa using hn : i ∉ ({j} : Finset (Fin 4))),
    Finset.sum_singleton,Finset.erase_insert (by simpa using hn : i ∉ ({j} : Finset (Fin 4)))]
  have hE : ({i,j} : Finset (Fin 4)).erase j = {i} := by ext k; simp; aesop
  rw [hE]
  change linkForm u {j} (shiftSite x i) + linkForm u {j} x +
    (linkForm u {i} (shiftSite x j) + linkForm u {i} x) = _
  simp only [linkForm_singleton]
  change _ = u (x,i) + u (shiftSite x i,j) + u (shiftSite x j,i) + u (x,j)
  ac_rfl

theorem faceForm_injective : Function.Injective (faceForm (L:=L)) := by
  intro u v h
  funext p
  have e := congrFun (congrFun h (planeAxesSet (plaquetteEquiv p).2)) (plaquetteEquiv p).1
  simpa only [faceForm_plane,show plaquette (plaquetteEquiv p).1 (plaquetteEquiv p).2 = p from rfl] using e

theorem boundary_vertexDiff (v : Site4D L → Bool) : boundarySign (vertexDiff v) = 0 := by
  apply faceForm_injective
  rw [← delta_linkForm,← delta_vertexForm,delta_delta,faceForm_zero]

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
