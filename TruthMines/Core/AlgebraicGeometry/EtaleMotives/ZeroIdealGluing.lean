/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Noetherian

/-! # Effective descent of the local zero ideals
A finite family of compatible ideal sheaves on open subschemes glues to an
actual ideal sheaf on the ambient scheme. The construction intersects their
scheme-theoretic closures, retaining nilpotent structure. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y T Z : Scheme.{u}}

theorem ker_comap_open_square (f : X ⟶ Y) (g : T ⟶ Z) (a : T ⟶ X) (b : Z ⟶ Y)
    [IsOpenImmersion b] [QuasiCompact f] (s : IsPullback g a b f) :
    f.ker.comap b = g.ker := by
  ext U : 2
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  exact (Scheme.ker_ideal_of_isPullback_of_isOpenImmersion f g a b s U).symm

theorem idealMap_open_basechange (a : T ⟶ X) (b : T ⟶ Z) (h : X ⟶ Y) (j : Z ⟶ Y)
    [IsOpenImmersion j] [QuasiCompact h] (s : IsPullback a b h j) (I : X.IdealSheafData) :
    (I.map h).comap j = (I.comap a).map b := by
  let t := pullback.fst a I.subschemeι
  let z := pullback.snd a I.subschemeι
  have sq : IsPullback (t ≫ b) z j (I.subschemeι ≫ h) :=
    (((IsPullback.of_hasPullback a I.subschemeι).flip).paste_vert s).flip
  have ht : (I.comapIso a).hom ≫ (t ≫ b) = (I.comap a).subschemeι ≫ b := by
    simp [t]
  change (I.subschemeι ≫ h).ker.comap j = ((I.comap a).subschemeι ≫ b).ker
  rw [ker_comap_open_square _ _ _ _ sq, ← ht, Scheme.Hom.ker_comp_of_isIso (I.comapIso a).hom (t ≫ b)]

theorem ideal_comap_open_iInf {ι : Type*} [Finite ι] (j : Z ⟶ Y) [IsOpenImmersion j]
    (I : ι → Y.IdealSheafData) : (⨅ i, I i).comap j = ⨅ i, (I i).comap j := by
  ext U : 2
  simp only [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,Scheme.IdealSheafData.ideal_iInf,
    iInf_apply,Ideal.comap_iInf]

/-- The ideal defining the closed scheme obtained by gluing the local closed
subschemes. Every map on the right is the scheme-theoretic image of the local
closed immersion, not the reduced topological closure. -/
def gluedZeroIdeal {ι : Type*} (U : ι → X.Opens) (I : ∀ i, (U i).toScheme.IdealSheafData) :
    X.IdealSheafData := ⨅ i, (I i).map (U i).ι

theorem gluedZeroIdeal_restrict {ι : Type*} [Finite ι] (U : ι → X.Opens)
    [∀ i, QuasiCompact (U i).ι] (I : ∀ i, (U i).toScheme.IdealSheafData)
    (h : ∀ i j, (I i).comap (X.homOfLE (inf_le_left (a := U i) (b := U j))) =
      (I j).comap (X.homOfLE (inf_le_right (a := U i) (b := U j)))) (j : ι) :
    (gluedZeroIdeal U I).comap (U j).ι = I j := by
  refine le_antisymm ?_ ?_
  · exact ((Scheme.IdealSheafData.comap_mono (U j).ι) (iInf_le _ j)).trans
      (Scheme.IdealSheafData.comap_map_le _ _)
  · rw [gluedZeroIdeal, ideal_comap_open_iInf]
    apply le_iInf
    intro i
    let a := X.homOfLE (inf_le_left (a := U i) (b := U j))
    let b := X.homOfLE (inf_le_right (a := U i) (b := U j))
    rw [idealMap_open_basechange a b _ _ (isPullback_opens_inf (U i) (U j)) (I i),h i j]
    exact Scheme.IdealSheafData.le_map_comap _ _

/-- Actual ideal sheaves agreeing on an open cover agree globally. The
charts need not be affine; we refine each chart by all its affine opens. -/
theorem idealSheaf_eq_of_comap_cover {ι : Type*} (U : ι → X.Opens)
    (hc : ∀ x : X, ∃ i, x ∈ U i) (I J : X.IdealSheafData)
    (he : ∀ i, I.comap (U i).ι = J.comap (U i).ι) : I = J := by
  let W (v : Σ i, (U i).toScheme.affineOpens) : X.affineOpens :=
    ⟨(U v.1).ι ''ᵁ v.2.val,v.2.prop.image_of_isOpenImmersion _⟩
  apply Scheme.IdealSheafData.ext_of_iSup_eq_top W
  · apply top_unique
    intro x _
    obtain ⟨i,hi⟩ := hc x
    let z : U i := ⟨x,hi⟩
    obtain ⟨_,⟨V,hV,rfl⟩,hxV,_⟩ :=
      (U i).toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,V,hV⟩,z,hxV,rfl⟩
  · rintro ⟨i,V⟩
    have h := congrArg (fun K : (U i).toScheme.IdealSheafData ↦ K.ideal V) (he i)
    rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,
      Scheme.Opens.ι_appIso] at h
    ext a
    exact SetLike.ext_iff.mp h a

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
