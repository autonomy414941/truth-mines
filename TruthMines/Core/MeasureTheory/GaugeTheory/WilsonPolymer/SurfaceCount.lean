module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer.TorusGeometry
public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.Duality

/-! # Surface-to-volume control on every anisotropic four-torus

Only faces wrapping in one of their own two axes are discarded. The
explicit surface estimate includes every orientation and is uniform
as all four periods independently tend to infinity.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set
open scoped BigOperators
open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer

variable {K L : Fin 4→ℕ} [∀ i,NeZero (K i)] [∀ i,NeZero (L i)]

private def boundarySites (i : Fin 4) : Finset (Site4D L) :=
  Finset.univ.filter (fun x=>(x i).val+1=L i)

private theorem mem_boundarySites (i : Fin 4) (x : Site4D L) :
    x∈boundarySites i ↔ (x i).val+1=L i := by simp [boundarySites]

private def lastCoordinate (i : Fin 4) : ZMod (L i) := ((L i-1:ℕ):ZMod (L i))

private theorem val_lastCoordinate (i : Fin 4) :
    (lastCoordinate (L:=L) i).val+1=L i := by
  have hl : 0<L i := Nat.pos_of_ne_zero (NeZero.ne (L i))
  rw [lastCoordinate,ZMod.val_natCast_of_lt (by omega)]
  omega

private def boundarySiteEquiv (i : Fin 4) :
    ZMod (L i) × (boundarySites (L:=L) i) ≃ Site4D L where
  toFun a := Function.update a.2.val i a.1
  invFun x := (x i,⟨Function.update x i (lastCoordinate i),
    (mem_boundarySites i _).mpr (by simpa using val_lastCoordinate (L:=L) i)⟩)
  left_inv := by
    intro a
    apply Prod.ext
    · simp
    · apply Subtype.ext
      funext j
      by_cases hj : j=i
      · subst j
        have h := (mem_boundarySites i a.2.val).mp a.2.property
        have hlast := val_lastCoordinate (L:=L) i
        have he : lastCoordinate (L:=L) i=a.2.val i := ZMod.val_injective _ (by omega)
        simp [he]
      · simp [Function.update_of_ne hj]
  right_inv := by
    intro x
    funext j
    by_cases hj : j=i <;> simp [hj,Function.update_of_ne]

private theorem card_boundarySites (i : Fin 4) :
    L i*(boundarySites (L:=L) i).card=siteVolume L := by
  have h := Fintype.card_congr (boundarySiteEquiv (L:=L) i)
  simpa [Fintype.card_prod,ZMod.card,siteVolume] using h

private def boundaryFacesAt (i : Fin 4) : Finset (Plaquette4D L) :=
  Finset.univ.filter (fun p=>(p.val.1 i).val+1=L i)

private theorem mem_boundaryFacesAt (i : Fin 4) (p : Plaquette4D L) :
    p∈boundaryFacesAt i ↔ p.val.1∈boundarySites i := by
  simp [boundaryFacesAt,boundarySites]

private def boundaryFaceEquiv (i : Fin 4) :
    (boundaryFacesAt (L:=L) i) ≃ (boundarySites (L:=L) i) × PlaneAxes where
  toFun p := (⟨p.val.val.1,(mem_boundaryFacesAt i p.val).mp p.property⟩,
    ⟨p.val.val.2,p.val.property⟩)
  invFun a := ⟨⟨(a.1.val,a.2.val),a.2.property⟩,(mem_boundaryFacesAt i _).mpr a.1.property⟩
  left_inv := by intro p; rfl
  right_inv := by intro p; rfl

private theorem card_boundaryFacesAt (i : Fin 4) :
    (boundaryFacesAt (L:=L) i).card=6*(boundarySites (L:=L) i).card := by
  have h := Fintype.card_congr (boundaryFaceEquiv (L:=L) i)
  simpa [Fintype.card_prod,card_planeAxes,mul_comm] using h

/-- Exact fraction of faces removed to use an open block. The
normalization is per native site, not per plaquette. -/
def boundaryFraction (L : Fin 4→ℕ) [∀ i,NeZero (L i)] : ℝ :=
  (((Finset.univ : Finset (Plaquette4D L))\openFaces L).card:ℝ)/siteVolume L

theorem boundaryFraction_nonneg (L : Fin 4→ℕ) [∀ i,NeZero (L i)] :
    0≤boundaryFraction L := by unfold boundaryFraction; positivity

/-- Every missing face is on one of its two wrapping axes; a union
bound over the four axis slices yields the uniform explicit estimate. -/
theorem boundaryFraction_le (L : Fin 4→ℕ) [∀ i,NeZero (L i)] :
    boundaryFraction L ≤ 6*∑ i : Fin 4,(1:ℝ)/(L i:ℝ) := by
  classical
  have hsub : ((Finset.univ : Finset (Plaquette4D L))\openFaces L) ⊆
      Finset.univ.biUnion (boundaryFacesAt (L:=L)) := by
    intro p hp
    have hnot := (Finset.mem_sdiff.mp hp).2
    rw [mem_openFaces,not_and_or] at hnot
    rcases hnot with h|h
    · refine Finset.mem_biUnion.mpr ⟨p.val.2.1,Finset.mem_univ _,?_⟩
      have hl := ZMod.val_lt (p.val.1 p.val.2.1)
      simp [boundaryFacesAt,show (p.val.1 p.val.2.1).val+1=L p.val.2.1 by omega]
    · refine Finset.mem_biUnion.mpr ⟨p.val.2.2,Finset.mem_univ _,?_⟩
      have hl := ZMod.val_lt (p.val.1 p.val.2.2)
      simp [boundaryFacesAt,show (p.val.1 p.val.2.2).val+1=L p.val.2.2 by omega]
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_biUnion_le)
  have hV : (0:ℝ)<siteVolume L := Nat.cast_pos.mpr (siteVolume_pos L)
  have hs (i : Fin 4) : ((boundarySites (L:=L) i).card:ℝ)/(siteVolume L:ℝ)=1/(L i:ℝ) := by
    have h := congrArg (fun n : ℕ=>(n:ℝ)) (card_boundarySites (L:=L) i)
    push_cast at h
    have hL : (0:ℝ)<L i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
    apply (div_eq_div_iff hV.ne' hL.ne').mpr
    linarith
  unfold boundaryFraction
  calc
    _≤(∑ i : Fin 4,((boundaryFacesAt (L:=L) i).card:ℝ))/siteVolume L := by
      apply div_le_div_of_nonneg_right _ hV.le
      exact_mod_cast hcard
    _=6*∑ i : Fin 4,(1:ℝ)/(L i:ℝ) := by
      rw [Finset.sum_div,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [card_boundaryFacesAt,Nat.cast_mul]
      push_cast
      rw [mul_div_assoc,hs]

/-- Exactly the same deleted face density for the commensurate tiling
as for a single native block. -/
theorem retained_deleted_fraction :
    (((Finset.univ : Finset (Plaquette4D (blockPeriods K L)))\retainedFaces K L).card:ℝ)/
        siteVolume (blockPeriods K L)=boundaryFraction L := by
  classical
  have hV : (0:ℝ)<siteVolume K := Nat.cast_pos.mpr (siteVolume_pos K)
  have hL : (0:ℝ)<siteVolume L := Nat.cast_pos.mpr (siteVolume_pos L)
  have hcard : ((Finset.univ : Finset (Plaquette4D (blockPeriods K L)))\retainedFaces K L).card =
      siteVolume K*((Finset.univ : Finset (Plaquette4D L))\openFaces L).card := by
    simp only [Finset.card_sdiff,Finset.inter_univ,Finset.card_univ]
    rw [card_plaquette4D,card_plaquette4D,
      card_retainedFaces,←show siteVolume (blockPeriods K L)=Fintype.card (Site4D (blockPeriods K L)) from rfl,
      ←show siteVolume L=Fintype.card (Site4D L) from rfl,siteVolume_mul]
    rw [←Nat.mul_assoc,Nat.mul_comm 6 (siteVolume K),Nat.mul_assoc,Nat.mul_sub_left_distrib]
  rw [hcard,siteVolume_mul,boundaryFraction]
  push_cast
  field_simp

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPolymer
