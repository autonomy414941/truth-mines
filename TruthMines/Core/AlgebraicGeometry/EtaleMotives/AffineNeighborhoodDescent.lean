/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveCartierMoving
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Finite affine neighborhoods under quasi-finite separated morphisms

Finite point sets inside an arbitrary open of an affine scheme are contained
in a single principal open therein, by prime avoidance, even over a finite
field. Thus (AF) passes through immersions and through the quasi-finite
separated morphisms of finite type (Zariski's main theorem).
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u

private theorem common_principal_open {R : CommRingCat.{u}} (V : (Spec R).Opens) (S : Finset (PrimeSpectrum R))
    (hS : ∀ x ∈ S, x ∈ V) :
    ∃ r : R, PrimeSpectrum.basicOpen r ≤ V ∧ ∀ x ∈ S, x ∈ PrimeSpectrum.basicOpen r := by
  classical
  by_cases he : S.Nonempty
  · obtain ⟨x₀,hx₀⟩ := he
    obtain ⟨I,hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal (V.carrierᶜ)).mp V.isOpen.isClosed_compl
    have hn : ¬ (I : Set R) ⊆ ⋃ i ∈ (S : Set (PrimeSpectrum R)), (i.asIdeal : Set R) := by
      intro hs
      obtain ⟨x,hx,h⟩ := (Ideal.subset_union_prime (f := fun i : PrimeSpectrum R ↦ i.asIdeal)
        x₀ x₀ (fun i _ _ _ ↦ i.isPrime)).mp hs
      have ho : x ∈ (V.carrierᶜ) := hI ▸ h
      exact ho (hS x hx)
    obtain ⟨r,hr,hh⟩ := Set.not_subset.mp hn
    refine ⟨r,?_,?_⟩
    · intro x hx
      by_contra hv
      have h : x ∈ PrimeSpectrum.zeroLocus (I : Set R) := hI ▸ hv
      exact hx (h hr)
    · intro x hx h
      exact hh (Set.mem_iUnion.mpr ⟨x,Set.mem_iUnion.mpr ⟨hx,h⟩⟩)
  · refine ⟨0,by rw [PrimeSpectrum.basicOpen_zero]; exact bot_le,fun x hx ↦ (he ⟨x,hx⟩).elim⟩

theorem exists_affine_finset_within {T : Scheme.{u}} (hT : HasFiniteAffineNeighborhoods T)
    (V : T.Opens) (S : Finset T) (hS : ∀ x ∈ S, x ∈ V) :
    ∃ U : T.Opens, IsAffineOpen U ∧ U ≤ V ∧ ∀ x ∈ S, x ∈ U := by
  classical
  obtain ⟨W,hW,hSW⟩ := hT S
  let R := Γ(T,W)
  let j : Spec R ⟶ T := hW.fromSpec
  let x : S → Spec R := fun v ↦ hW.isoSpec.hom ⟨v.val,hSW _ v.prop⟩
  have hx (v : S) : j (x v) = v.val := by
    change (hW.isoSpec.hom ≫ hW.fromSpec) _ = _
    rw [IsAffineOpen.isoSpec_hom_fromSpec]
    rfl
  let P := Finset.univ.image x
  obtain ⟨r,hr,hP⟩ := common_principal_open (j ⁻¹ᵁ V) P (by
    intro t ht
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ht
    change j (x v) ∈ V; rw [hx]; exact hS _ v.prop)
  refine ⟨j ''ᵁ PrimeSpectrum.basicOpen r,(IsAffineOpen.Spec_basicOpen r).image_of_isOpenImmersion j,?_,?_⟩
  · rintro y ⟨z,hz,rfl⟩; exact hr hz
  · intro y hy
    let v : S := ⟨y,hy⟩
    exact ⟨x v,hP _ (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,rfl⟩),hx v⟩

theorem finiteAffineNeighborhoods_of_immersion {T B : Scheme.{u}} (f : T ⟶ B) [IsImmersion f]
    (hB : HasFiniteAffineNeighborhoods B) : HasFiniteAffineNeighborhoods T := by
  classical
  intro S
  let V := f.coborderRange
  obtain ⟨U,hU,hUV,hS⟩ := exists_affine_finset_within hB V (S.image f) (by
    intro x hx; obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx; exact subset_coborder (Set.mem_range_self y))
  have hR : U ≤ V.ι.opensRange := by rwa [Scheme.Opens.opensRange_ι]
  have h := (hU.preimage_of_isOpenImmersion V.ι hR).preimage f.liftCoborder
  exact ⟨f ⁻¹ᵁ U,by rwa [← f.liftCoborder_ι],fun x hx ↦ hS _ (Finset.mem_image_of_mem f hx)⟩

/-- The open-to-integral relative-normalization factorization suffices;
no finiteness of the whole normalization is assumed. -/
theorem finiteAffineNeighborhoods_of_quasiFinite {T B : Scheme.{u}} (f : T ⟶ B)
    [LocallyQuasiFinite f] [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f]
    (hB : HasFiniteAffineNeighborhoods B) : HasFiniteAffineNeighborhoods T :=
  finiteAffineNeighborhoods_of_immersion f.toNormalization
    (finiteAffineNeighborhoods_of_affineMap f.fromNormalization hB)

/-- Products over an affine base preserve (AF): intersect the inverse images
of two affine neighborhoods, which forms an actual affine fiber product. -/
theorem finiteAffineNeighborhoods_pullback {X Y B : Scheme.{u}} [IsAffine B]
    (f : X ⟶ B) (g : Y ⟶ B) (hX : HasFiniteAffineNeighborhoods X)
    (hY : HasFiniteAffineNeighborhoods Y) : HasFiniteAffineNeighborhoods (pullback f g) := by
  classical
  intro S
  obtain ⟨U,hU,hSU⟩ := hX (S.image (pullback.fst f g))
  obtain ⟨V,hV,hSV⟩ := hY (S.image (pullback.snd f g))
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  let p := pullback.map (U.ι ≫ f) (V.ι ≫ g) f g U.ι V.ι (𝟙 B) (by simp) (by simp)
  refine ⟨p.opensRange,isAffineOpen_opensRange p,?_⟩
  intro x hx
  change x ∈ Set.range p
  rw [show Set.range p = _ from Scheme.Pullback.range_map ..]
  exact ⟨⟨⟨_,hSU _ (Finset.mem_image_of_mem _ hx)⟩,rfl⟩,
    ⟨⟨_,hSV _ (Finset.mem_image_of_mem _ hx)⟩,rfl⟩⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
