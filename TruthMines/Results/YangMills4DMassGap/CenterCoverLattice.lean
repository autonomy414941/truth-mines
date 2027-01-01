/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverPeriods
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.LatticeCochains

/-!
# Cellular cochains on the existing link and plaquette types

The signed differential in degrees zero and one is exactly the lattice
gradient and the existing Wilson plaquette boundary incidence.
-/

@[expose] public section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner (PlaneAxes planeAxesSet card_planeAxesSet planeAxesSet_injective exists_planeAxesSet plaquette plaquetteEquiv card_planeAxes)
variable {A : Type*} [AddCommGroup A]
variable {L : Fin 4 → ℕ}

/-- Extend a vertex function to a degree-zero cubical cochain. -/
def vertexForm (v : Site4D L → A) : Form L A :=
  fun I x => if I=∅ then v x else 0

theorem vertexForm_empty (v : Site4D L → A) (x : Site4D L) :
    vertexForm v ∅ x = v x := by simp [vertexForm]

theorem homogeneous_vertexForm (v : Site4D L → A) : homogeneous 0 (vertexForm v) := by
  intro I x h
  have hn : I ≠ ∅ := by intro e; subst e; exact h rfl
  simp [vertexForm,hn]

/-- Extend an actual link field to a degree-one cubical cochain. -/
def linkForm (u : Link4D L → A) : Form L A :=
  fun I x => ∑ i : Fin 4, if I={i} then u (x,i) else 0

theorem linkForm_singleton (u : Link4D L → A) (x : Site4D L) (i : Fin 4) :
    linkForm u {i} x = u (x,i) := by
  unfold linkForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

theorem homogeneous_linkForm (u : Link4D L → A) : homogeneous 1 (linkForm u) := by
  intro I x h
  apply Finset.sum_eq_zero
  intro i _
  have hn : I ≠ {i} := by intro e; subst e; simp at h
  simp [hn]

theorem linkForm_add (u v : Link4D L → A) : linkForm (u+v) = linkForm u + linkForm v := by
  funext I x
  by_cases h : I.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    change linkForm (u+v) {i} x = linkForm u {i} x + linkForm v {i} x
    simp only [linkForm_singleton,Pi.add_apply]
  · change linkForm (u+v) I x = linkForm u I x + linkForm v I x
    rw [homogeneous_linkForm _ _ _ h,homogeneous_linkForm _ _ _ h,homogeneous_linkForm _ _ _ h,add_zero]

theorem linkForm_zero : linkForm (0 : Link4D L → A) = 0 := by
  funext I x
  simp [linkForm]

theorem homogeneous_link_eq {f g : Form L A} (hf : homogeneous 1 f) (hg : homogeneous 1 g)
    (he : ∀ x i, f {i} x = g {i} x) : f=g := by
  funext I x
  by_cases h : I.card=1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    exact he x i
  · rw [hf _ _ h,hg _ _ h]

/-- Extend an actual plaquette field to a degree-two cubical cochain. -/
def faceForm (u : Plaquette4D L → A) : Form L A :=
  fun I x => ∑ p : PlaneAxes, if I=planeAxesSet p then u (plaquette x p) else 0

theorem faceForm_plane (u : Plaquette4D L → A) (x : Site4D L) (p : PlaneAxes) :
    faceForm u (planeAxesSet p) x = u (plaquette x p) := by
  unfold faceForm
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ h
    have hn : planeAxesSet p ≠ planeAxesSet q := fun e => h (planeAxesSet_injective e).symm
    simp [hn]
  · simp

theorem homogeneous_faceForm (u : Plaquette4D L → A) : homogeneous 2 (faceForm u) := by
  intro I x h
  apply Finset.sum_eq_zero
  intro p _
  have hn : I ≠ planeAxesSet p := by intro e; rw [e,card_planeAxesSet] at h; exact h rfl
  simp [hn]

theorem homogeneous_face_eq {f g : Form L A} (hf : homogeneous 2 f) (hg : homogeneous 2 g)
    (he : ∀ x p, f (planeAxesSet p) x = g (planeAxesSet p) x) : f=g := by
  funext I x
  by_cases h : I.card=2
  · obtain ⟨p,rfl⟩ := exists_planeAxesSet h
    exact he x p
  · rw [hf _ _ h,hg _ _ h]

theorem faceForm_zero : faceForm (0 : Plaquette4D L → A) = 0 := by
  funext I x
  simp [faceForm]

theorem faceForm_add (u v : Plaquette4D L → A) : faceForm (u+v) = faceForm u+faceForm v := by
  apply homogeneous_face_eq (homogeneous_faceForm _)
  · intro I x h
    rw [Pi.add_apply,Pi.add_apply,homogeneous_faceForm _ _ _ h,homogeneous_faceForm _ _ _ h,add_zero]
  · intro x p
    simp only [faceForm_plane,Pi.add_apply]

/-- Pure-gauge link field in the oriented positive links. -/
def vertexDiff (v : Site4D L → A) : Link4D L → A :=
  fun p => axisDiff p.2 v p.1

private theorem incidence_singleton : ∀ i : Fin 4, incidence i {i} = 1 := by decide

theorem delta_vertexForm (v : Site4D L → A) :
    delta (vertexForm v)=linkForm (vertexDiff v) := by
  apply homogeneous_link_eq (homogeneous_delta (homogeneous_vertexForm _)) (homogeneous_linkForm _)
  intro x i
  simp [delta,incidence_singleton,vertexDiff,linkForm_singleton,vertexForm,axisDiff]

/-- Signed plaquette incidence of an actual link configuration. -/
def boundary (u : Link4D L → A) : Plaquette4D L → A :=
  fun p => u (p.1.1,p.1.2.1) + u (shiftSite p.1.1 p.1.2.1,p.1.2.2) -
    u (shiftSite p.1.1 p.1.2.2,p.1.2.1) - u (p.1.1,p.1.2.2)

private theorem incidence_plane : ∀ i j : Fin 4, i < j →
    incidence i {i,j} = 1 ∧ incidence j {i,j} = -1 := by decide

/-- The cellular differential is the oriented Wilson plaquette boundary. -/
theorem delta_linkForm (u : Link4D L → A) :
    delta (linkForm u) = faceForm (boundary u) := by
  apply homogeneous_face_eq (homogeneous_delta (homogeneous_linkForm _)) (homogeneous_faceForm _)
  intro x p
  rw [faceForm_plane]
  obtain ⟨⟨i,j⟩,hij⟩ := p
  have hn : i ≠ j := ne_of_lt hij
  simp only [planeAxesSet,delta,Finset.sum_insert (by simpa using hn : i ∉ ({j} : Finset (Fin 4))),
    Finset.sum_singleton,Finset.erase_insert (by simpa using hn : i ∉ ({j} : Finset (Fin 4)))]
  have hE : ({i,j} : Finset (Fin 4)).erase j = {i} := by ext k; simp; aesop
  rw [hE,(incidence_plane i j hij).1,(incidence_plane i j hij).2]
  simp [axisDiff,linkForm_singleton,boundary,plaquette]
  abel

theorem faceForm_injective : Function.Injective (faceForm (L:=L) (A:=A)) := by
  intro u v h
  funext p
  have e := congrFun (congrFun h (planeAxesSet (plaquetteEquiv p).2)) (plaquetteEquiv p).1
  simpa only [faceForm_plane,show plaquette (plaquetteEquiv p).1 (plaquetteEquiv p).2 = p from rfl] using e

theorem boundary_vertexDiff (v : Site4D L → A) : boundary (vertexDiff v) = 0 := by
  apply faceForm_injective
  rw [← delta_linkForm,← delta_vertexForm,delta_delta,faceForm_zero]

end TruthMines.Results.YangMills4DMassGap.CenterCover
