/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DMassGap.CenterCoverSectors

/-! # Exact multiplicities of coboundaries and monopole fibers

The finite central group need not be cyclic or a vector space. We use the
actual link-to-plaquette homomorphism and the signed degree-two differential.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.YangMills4DMassGap.CenterCover

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Core.MeasureTheory.GaugeTheory.Wegner (PlaneAxes planeAxesSet plaquetteEquiv card_planeAxes)
open scoped BigOperators

variable {A : Type*} [AddCommGroup A] {L : Fin 4 → ℕ}

/-- The coboundary homomorphism on the physical plaquettes. -/
def boundaryHom : (Link4D L → A) →+ (Plaquette4D L → A) where
  toFun := boundary
  map_zero' := by funext p; simp [boundary]
  map_add' := boundary_add

abbrev B2 (L : Fin 4 → ℕ) (A : Type*) [AddCommGroup A] :=
  (boundaryHom (L:=L) (A:=A)).range

/-- The monopole differential on the physical plaquette configurations. -/
def monopoleHom : (Plaquette4D L → A) →+ Form L A where
  toFun σ := delta (faceForm σ)
  map_zero' := by rw [faceForm_zero,delta_zero]
  map_add' σ τ := by rw [faceForm_add,delta_add]

abbrev B3 (L : Fin 4 → ℕ) (A : Type*) [AddCommGroup A] :=
  (monopoleHom (L:=L) (A:=A)).range

theorem monopole_boundary (u : Link4D L → A) :
    monopoleHom (boundary u) = 0 := by
  change delta (faceForm (boundary u)) = 0
  rw [← delta_linkForm,delta_delta]

/-- The exact finite multiplicity |B²|, including tori with short sides. -/
theorem card_B2 [Fintype A] [∀ i, NeZero (L i)] :
    Nat.card (B2 L A) = Fintype.card A ^ (3 * Fintype.card (Site4D L) - 3) := by
  classical
  have he := AddSubgroup.card_ker_mul_card_range (boundaryHom (L:=L) (A:=A))
  change Nat.card (FlatLink L A) * Nat.card (B2 L A) = Nat.card (Link4D L → A) at he
  rw [Nat.card_eq_fintype_card (α:=FlatLink L A),card_flatLink,
    Nat.card_eq_fintype_card (α:=Link4D L → A), Fintype.card_fun,Fintype.card_prod,
    Fintype.card_fin] at he
  have hv : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  have ha : 0 < Fintype.card A := Fintype.card_pos_iff.mpr ⟨0⟩
  have hf : Fintype.card (Site4D L) * 4 =
      (Fintype.card (Site4D L) + 3) + (3 * Fintype.card (Site4D L) - 3) := by omega
  rw [hf,pow_add (Fintype.card A) (Fintype.card (Site4D L)+3) (3*Fintype.card (Site4D L)-3)] at he
  exact Nat.eq_of_mul_eq_mul_left (pow_pos ha _) he

/-- Each closed face field is uniquely a wrapping-flux representative
plus a true coboundary. The coboundary is a field, not a chosen link primitive. -/
def closedFaceEquiv [∀ i, NeZero (L i)] :
    (FluxLabel A × B2 L A) ≃ ClosedFace L A :=
  Equiv.ofBijective (fun z => ⟨faceSector z.1 + z.2.1,by
    obtain ⟨u,hu⟩ := z.2.2
    change boundary u = z.2.1 at hu
    rw [← hu]
    exact faceSector_boundary_closed z.1 u⟩) (by
    constructor
    · intro a b h
      have he := congrArg Subtype.val h
      have ha : a.1 = b.1 := by
        funext p
        obtain ⟨u,hu⟩ := a.2.2
        obtain ⟨v,hv⟩ := b.2.2
        change boundary u = a.2.1 at hu
        change boundary v = b.2.1 at hv
        change faceSector a.1 + a.2.1 = faceSector b.1 + b.2.1 at he
        rw [← hu,← hv] at he
        have ee := congrArg (fun σ => planeEval (planeAxesSet p) (faceForm σ)) he
        rw [faceSector_boundary_label,faceSector_boundary_label] at ee
        exact ee
      refine Prod.ext ha (Subtype.ext ?_)
      change faceSector a.1 + a.2.1 = faceSector b.1 + b.2.1 at he
      rw [ha] at he
      exact add_left_cancel he
    · intro u
      obtain ⟨v,hv⟩ := closedFace_split u
      exact ⟨(fun p => planeEval (planeAxesSet p) (faceForm u.1),
        ⟨boundary v,⟨v,rfl⟩⟩),Subtype.ext hv.symm⟩)

theorem closedFaceEquiv_apply [∀ i, NeZero (L i)] (a : FluxLabel A) (b : B2 L A) :
    (closedFaceEquiv (L:=L) (A:=A) (a,b)).1 = faceSector a + b.1 := rfl

/-- |Z²| = |A|^(3|V|+3), with all six independent periods. -/
theorem card_closedFace [Fintype A] [∀ i, NeZero (L i)] :
    Nat.card (ClosedFace L A) = Fintype.card A ^ (3 * Fintype.card (Site4D L) + 3) := by
  classical
  rw [← Nat.card_congr (closedFaceEquiv (L:=L) (A:=A)),Nat.card_prod,
    Nat.card_eq_fintype_card (α:=FluxLabel A),Fintype.card_fun,card_planeAxes,
    card_B2,← pow_add]
  congr 1
  have hv : 0 < Fintype.card (Site4D L) := Fintype.card_pos_iff.mpr ⟨fun _ => 0⟩
  omega

/-- The quotient H² is classified by actual plane periods: two closed
plaquette fields differ by a coboundary iff their six periods agree. -/
theorem closed_period_eq_iff [∀ i, NeZero (L i)] (u v : ClosedFace L A) :
    (∀ p : PlaneAxes, planeEval (planeAxesSet p) (faceForm u.1) =
      planeEval (planeAxesSet p) (faceForm v.1)) ↔
      ∃ τ : Link4D L → A, u.1 = v.1 + boundary τ := by
  constructor
  · intro h
    obtain ⟨τ,hτ⟩ := closedFace_split u
    obtain ⟨ζ,hζ⟩ := closedFace_split v
    have he : (fun p => planeEval (planeAxesSet p) (faceForm u.1)) =
        (fun p => planeEval (planeAxesSet p) (faceForm v.1)) := funext h
    refine ⟨τ-ζ,?_⟩
    rw [hτ,hζ,he,show boundary (τ-ζ) = boundary τ - boundary ζ from
      (boundaryHom (L:=L) (A:=A)).map_sub τ ζ]
    abel
  · rintro ⟨τ,hτ⟩ p
    rw [hτ,faceForm_add,← delta_linkForm,planeEval_add,planeEval_delta,add_zero]

/-- Translation by a genuine solution of δσ=M identifies the monopole
fiber with the closed cochains. -/
def monopoleFiberEquiv [∀ i, NeZero (L i)] (σ₀ : Plaquette4D L → A) :
    (FluxLabel A × B2 L A) ≃
      {σ : Plaquette4D L → A // monopoleHom σ = monopoleHom σ₀} :=
  (closedFaceEquiv (L:=L) (A:=A)).trans {
    toFun := fun u => ⟨σ₀ + u.1,by
      rw [map_add,show monopoleHom u.1 = 0 from u.2,add_zero]⟩
    invFun := fun σ => ⟨σ.1 - σ₀,by
      change monopoleHom (σ.1-σ₀)=0
      rw [map_sub,σ.2,sub_self]⟩
    left_inv := fun u => Subtype.ext (by simp)
    right_inv := fun σ => Subtype.ext (by change σ₀ + (σ.1 - σ₀) = σ.1; abel)
  }

theorem monopoleFiberEquiv_apply [∀ i, NeZero (L i)] (σ₀ : Plaquette4D L → A)
    (ω : FluxLabel A) (b : B2 L A) :
    (monopoleFiberEquiv σ₀ (ω,b)).1 = σ₀ + (faceSector ω + b.1) := rfl

end TruthMines.Results.YangMills4DMassGap.CenterCover
