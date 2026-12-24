module

public import TruthMines.Core.MeasureTheory.GaugeTheory.Wegner.CellDuality

/-!
# The complementary flux pairing and exact counting of every sector

The six-bit sector pairing is the intersection form of the four-torus:
each plane pairs with its complementary plane. Every dual closed plaquette
field has the same multiplicity under the link-field parametrization.
-/

@[expose] public section
namespace TruthMines.Core.MeasureTheory.GaugeTheory.Wegner

open scoped BigOperators
open CenterFlux

variable {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]

/-- Complementary coordinate plane in four dimensions. -/
noncomputable def complementPlane (p : PlaneAxes) : PlaneAxes :=
  Classical.choose (exists_planeAxesSet (I:=(planeAxesSet p)ᶜ) (by
    rw [Finset.card_compl,Fintype.card_fin,card_planeAxesSet]))

theorem complementPlane_set (p : PlaneAxes) :
    planeAxesSet (complementPlane p) = (planeAxesSet p)ᶜ :=
  by
    unfold complementPlane
    exact Classical.choose_spec (exists_planeAxesSet (I:=(planeAxesSet p)ᶜ) (by
      rw [Finset.card_compl,Fintype.card_fin,card_planeAxesSet]))

theorem complementPlane_involutive : Function.Involutive complementPlane := by
  intro p
  apply planeAxesSet_injective
  rw [complementPlane_set,complementPlane_set,compl_compl]

/-- The permutation of the physical plaquettes to the complementary dual
plaquettes, with the orientation-dependent origin translation. -/
noncomputable def dualPlaquette : Plaquette4D L ≃ Plaquette4D L where
  toFun p := plaquette (translateAxes (planeAxesSet (plaquetteEquiv p).2) p.1.1)
    (complementPlane (plaquetteEquiv p).2)
  invFun p := plaquette ((translateAxes (planeAxesSet (complementPlane (plaquetteEquiv p).2))).symm p.1.1)
    (complementPlane (plaquetteEquiv p).2)
  left_inv p := by
    obtain ⟨⟨x,i,j⟩,h⟩ := p
    change plaquette ((translateAxes (planeAxesSet (complementPlane (complementPlane ⟨(i,j),h⟩)))).symm
      (translateAxes (planeAxesSet ⟨(i,j),h⟩) x)) (complementPlane (complementPlane ⟨(i,j),h⟩)) = _
    rw [complementPlane_involutive,Equiv.symm_apply_apply]
    rfl
  right_inv p := by
    obtain ⟨⟨x,i,j⟩,h⟩ := p
    change plaquette (translateAxes (planeAxesSet (complementPlane ⟨(i,j),h⟩))
      ((translateAxes (planeAxesSet (complementPlane ⟨(i,j),h⟩))).symm x))
      (complementPlane (complementPlane ⟨(i,j),h⟩)) = _
    rw [Equiv.apply_symm_apply,complementPlane_involutive]
    rfl

omit [∀ i, NeZero (L i)] in
theorem dualFace_apply (u : Plaquette4D L → Bool) (p : Plaquette4D L) :
    dualFaceEquiv u p = u ((dualPlaquette (L:=L)).symm p) := by
  have h := congrFun (congrFun (faceForm_dualFace u) (planeAxesSet (plaquetteEquiv p).2)) p.1.1
  rw [faceForm_plane] at h
  change dualFaceEquiv u p =
    faceForm u ((planeAxesSet (plaquetteEquiv p).2)ᶜ)
      ((translateAxes ((planeAxesSet (plaquetteEquiv p).2)ᶜ)).symm p.1.1) at h
  rw [← complementPlane_set,faceForm_plane] at h
  exact h

/-- Every product of identical local weights is invariant under the
complementary plaquette permutation. -/
theorem dualFace_prod {R : Type*} [CommMonoid R] (F : Bool → R) (u : Plaquette4D L → Bool) :
    (∏ p : Plaquette4D L, F (dualFaceEquiv u p)) = ∏ p : Plaquette4D L, F (u p) := by
  simp_rw [dualFace_apply]
  exact (dualPlaquette (L:=L)).symm.prod_comp (fun p => F (u p))

/-- The mod-two intersection pairing of the six flux coordinates. -/
noncomputable def fluxPair (a b : FluxLabel) : Bool :=
  ∑ p : PlaneAxes, a p * b (complementPlane p)

omit [∀ i, NeZero (L i)] in
private theorem faceSector_eval (a : FluxLabel) (x : Site4D L) (p : PlaneAxes) :
    faceSector a (plaquette x p) =
      if ∀ i ∈ planeAxesSet p, (x i).val+1=L i then a p else 0 := by
  change sectorForm (faceLabel a) (planeAxesSet p) x = _
  unfold sectorForm
  rw [faceLabel_plane]

/-- The intersection pairing is exactly the complementary-plane pairing;
each complementary seam intersection contains exactly one site, not a
factor depending on the parities of the lengths. -/
theorem cellPair_sector (a b : FluxLabel) :
    cellPair (sectorForm (faceLabel a) : Form L) (sectorForm (faceLabel b)) = fluxPair a b := by
  rw [← faceForm_faceSector (L:=L) a,cellPair_face]
  rw [← (plaquetteEquiv (L:=L)).symm.sum_comp
    (fun p => faceSector a p * dualCells (sectorForm (faceLabel b))
      (planeAxesSet (plaquetteEquiv p).2) p.1.1),Fintype.sum_prod_type,Finset.sum_comm]
  unfold fluxPair
  apply Finset.sum_congr rfl
  intro p _
  have e (x : Site4D L) :
      faceSector a (plaquette x p) * dualCells (sectorForm (faceLabel b)) (planeAxesSet p) x =
      if ∀ i : Fin 4, (x i).val+1=L i then a p*b (complementPlane p) else 0 := by
    rw [faceSector_eval]
    have h : dualCells (sectorForm (faceLabel b)) (planeAxesSet p) x =
        if ∀ i ∈ (planeAxesSet p)ᶜ, (x i).val+1=L i then b (complementPlane p) else 0 := by
      unfold dualCells
      rw [← complementPlane_set]
      unfold sectorForm
      rw [faceLabel_plane]
      have he : (∀ i ∈ planeAxesSet (complementPlane p),
          ((translateAxes (planeAxesSet p) x) i).val+1=L i) ↔
          (∀ i ∈ (planeAxesSet p)ᶜ, (x i).val+1=L i) := by
        rw [complementPlane_set]
        apply forall_congr'
        intro i
        apply forall_congr'
        intro hi
        simp [translateAxes,Finset.mem_compl.mp hi]
      by_cases hq : ∀ i ∈ (planeAxesSet p)ᶜ, (x i).val+1=L i
      · rw [ite_eq_left (he.mpr hq),ite_eq_left (by rwa [complementPlane_set])]
      · rw [ite_eq_right (fun h' => hq (he.mp h')),ite_eq_right (by rwa [complementPlane_set])]
    rw [h]
    by_cases h1 : ∀ i ∈ planeAxesSet p, (x i).val+1=L i
    · by_cases h2 : ∀ i ∈ (planeAxesSet p)ᶜ, (x i).val+1=L i
      · have ht (i : Fin 4) : (x i).val+1=L i := by
          by_cases hi : i ∈ planeAxesSet p
          · exact h1 i hi
          · exact h2 i (Finset.mem_compl.mpr hi)
        rw [ite_eq_left h1,ite_eq_left h2,ite_eq_left ht]
      · rw [ite_eq_left h1,ite_eq_right h2,mul_zero,ite_eq_right (fun h' => h2 (fun i _ => h' i))]
    · rw [ite_eq_right h1,zero_mul,ite_eq_right (fun h' => h1 (fun i _ => h' i))]
  change (∑ x : Site4D L, faceSector a (plaquette x p) *
    dualCells (sectorForm (faceLabel b)) (planeAxesSet p) x) = _
  simp_rw [e]
  rw [Finset.sum_eq_single (corner (L:=L) Finset.univ)]
  · rw [ite_eq_left (fun i => corner_seam (L:=L) Finset.univ (Finset.mem_univ i))]
  · intro x _ hx
    have hn : ¬ ∀ i, (x i).val+1=L i := by
      intro h
      apply hx
      funext i
      apply ZMod.val_injective
      have := corner_seam (L:=L) Finset.univ (Finset.mem_univ i)
      have := h i
      omega
    rw [ite_eq_right hn]
  · simp

/-- The unique six-bit sector of a closed dual plaquette field. -/
noncomputable def fluxOf (u : ClosedFace L) : FluxLabel :=
  fun p => planeEval (planeAxesSet p) (faceForm u.1)

/-- The six-bit pairing of a twist with a closed dual field is independent
of its exact part. -/
theorem cellPair_twist_closed (a : FluxLabel) (u : ClosedFace L) :
    cellPair (faceForm (faceSector a)) (faceForm u.1) = fluxPair a (fluxOf u) := by
  obtain ⟨v,hv⟩ := closedFace_split u
  change u.1 = faceSector (fluxOf u)+boundarySign v at hv
  nth_rw 1 [hv]
  rw [faceForm_add,cellPair_add_right,faceForm_faceSector,faceForm_faceSector,←delta_linkForm,
    ←cellPair_delta,delta_sectorForm]
  have hz : cellPair (0 : Form L) (linkForm v) = 0 := by simp [cellPair]
  rw [hz,add_zero,cellPair_sector]

/-- Map all six flux bits and physical dual link configurations to closed
dual plaquette configurations. -/
def fluxMap (a : FluxLabel) (v : Link4D L → Bool) : ClosedFace L :=
  ⟨faceSector a + boundarySign v,faceSector_boundary_closed a v⟩

theorem fluxOf_fluxMap (a : FluxLabel) (v : Link4D L → Bool) :
    fluxOf (fluxMap a v)=a := by
  funext p
  exact faceSector_boundary_label a v p

/-- Choose one preimage of the exact part of a closed face field. -/
noncomputable def sectorBase (u : ClosedFace L) : Link4D L → Bool :=
  Classical.choose (closedFace_split u)

theorem fluxMap_sectorBase (u : ClosedFace L) : fluxMap (fluxOf u) (sectorBase u)=u :=
  Subtype.ext (Classical.choose_spec (closedFace_split u)).symm

private theorem fluxMap_boundary_eq (a : FluxLabel) (v : Link4D L → Bool) :
    boundarySign v=boundarySign (sectorBase (fluxMap a v)) := by
  have h := congrArg Subtype.val (fluxMap_sectorBase (fluxMap a v))
  rw [fluxOf_fluxMap] at h
  change faceSector a+boundarySign (sectorBase (fluxMap a v)) = faceSector a+boundarySign v at h
  exact (add_left_cancel h).symm

private theorem boolfun_self {A : Type*} (f : A → Bool) : f+f=0 := by
  funext x
  exact BooleanRing.add_self _

/-- The entire sector parametrization is a product with the flat-link
kernel. This identifies every fiber, not just its mean size. -/
noncomputable def fluxMapEquiv : (FluxLabel × (Link4D L → Bool)) ≃ (ClosedFace L × FlatLink L) where
  toFun q := (fluxMap q.1 q.2,⟨q.2+sectorBase (fluxMap q.1 q.2),by
    rw [boundary_add,←fluxMap_boundary_eq,boolfun_self]⟩)
  invFun q := (fluxOf q.1,sectorBase q.1+q.2.1)
  left_inv q := by
    apply Prod.ext
    · exact fluxOf_fluxMap _ _
    · change sectorBase (fluxMap q.1 q.2)+(q.2+sectorBase (fluxMap q.1 q.2))=q.2
      rw [add_left_comm,boolfun_self,add_zero]
  right_inv q := by
    have h : fluxMap (fluxOf q.1) (sectorBase q.1+q.2.1)=q.1 := by
      calc
        _ = fluxMap (fluxOf q.1) (sectorBase q.1) := by
          apply Subtype.ext
          change faceSector (fluxOf q.1)+boundarySign (sectorBase q.1+q.2.1) =
            faceSector (fluxOf q.1)+boundarySign (sectorBase q.1)
          rw [boundary_add,q.2.2,add_zero]
        _ = _ := fluxMap_sectorBase q.1
    apply Prod.ext
    · exact h
    · apply Subtype.ext
      change (sectorBase q.1+q.2.1)+sectorBase (fluxMap (fluxOf q.1) (sectorBase q.1+q.2.1))=q.2.1
      rw [h,add_comm (sectorBase q.1),add_assoc,boolfun_self,add_zero]

/-- Every sector sum on link configurations has exactly the same flat-link
multiplicity. -/
theorem sum_fluxMap (F : ClosedFace L → ℝ) :
    (∑ a : FluxLabel, ∑ v : Link4D L → Bool, F (fluxMap a v)) =
      (2 : ℝ)^(Fintype.card (Site4D L)+3) * ∑ u : ClosedFace L, F u := by
  calc
    _ = ∑ p : FluxLabel × (Link4D L → Bool), F (fluxMap p.1 p.2) := by
      symm
      exact Fintype.sum_prod_type (fun p : FluxLabel × (Link4D L → Bool) => F (fluxMap p.1 p.2))
    _ = _ := ?_
  have e := (fluxMapEquiv (L:=L)).sum_comp (fun q => F q.1)
  change (∑ p : FluxLabel × (Link4D L → Bool), F (fluxMap p.1 p.2)) =
    ∑ q : ClosedFace L × FlatLink L, F q.1 at e
  rw [e,Fintype.sum_prod_type]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_flatLink,Nat.cast_pow,Nat.cast_ofNat,Finset.mul_sum]

end TruthMines.Core.MeasureTheory.GaugeTheory.Wegner
