/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.FlagDoubleFaces
public import TruthMines.Core.Geometry.EtaleMotives.PuncturedDoubleCut

/-! # Specialization from the twice-punctured flag deformation
The common fibre retains its scheme structure. We do not identify it with
the result of a nonflat change of ambient scheme. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
open SingularTame ChangeAmbient
@[expose] public noncomputable section
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {k : Type u} [Field k] {Z X : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Z]
variable (s : Z ⟶ Spec (.of k)) (I : Z.IdealSheafData) (i : X ⟶ I.subscheme) [IsClosedImmersion i]
local notation "K" => flagSecondIdeal s I i
local notation "q" => globalToOriginal I ≫ s
local notation "j" => productInclusion I s
local notation "h" => productInclusion (K) (q)
local notation "g" => globalToOriginal (K)
local notation "l" => productMap (j) (q) (K)
local notation "W" => flagDoubleFamily s I i
local notation "a" => (g).appTop (timeSection I)
local notation "b" => timeSection (K)

/-- The actual open product (Z × Gₘ) × Gₘ, with both parameters retained. -/
def flagBiPuncture : pullback ((j) ≫ (q)) (torusBase k) ⟶ W := (l) ≫ (h)

instance : IsOpenImmersion (flagBiPuncture s I i) := by
  let sq := productMap_projectionCartesian (j) (q) (K)
  have : IsOpenImmersion (l) := by
    rw [←sq.isoPullback_hom_fst]; infer_instance
  unfold flagBiPuncture
  infer_instance

private theorem range_productTime {Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y]
    (v : Y ⟶ Spec (.of k)) (A : Y.IdealSheafData) :
    Set.range (productInclusion A v) = ((globalDeformation A).basicOpen (timeSection A) : Set (globalDeformation A)) := by
  have hrange := zero_range_product v A
  rw [scalarZero_range] at hrange
  exact compl_injective hrange.symm

theorem flagBiPuncture_range :
    Set.range (flagBiPuncture s I i) = ((W).basicOpen (a) : Set W) ∩ ((W).basicOpen (b) : Set W) := by
  have hr := range_of_pullback_square (productMap_projectionCartesian (j) (q) (K))
  rw [range_productTime s I] at hr
  have hp := productInclusion_toOriginal (q) (K)
  have test (z) : (g) ((h) z) = (pullback.fst (q) (torusBase k)) z :=
    congrArg (fun m : pullback (q) (torusBase k) ⟶ globalDeformation I ↦ m z) hp
  ext y
  rw [←range_productTime (q) (K),←Scheme.preimage_basicOpen_top]
  constructor
  · rintro ⟨x,rfl⟩
    refine ⟨?_,⟨(l) x,rfl⟩⟩
    change (g) ((h) ((l) x)) ∈ (globalDeformation I).basicOpen (timeSection I)
    rw [test]
    exact (Set.ext_iff.mp hr ((l) x)).mp ⟨x,rfl⟩
  · rintro ⟨ha,⟨z,rfl⟩⟩
    have hz : z ∈ Set.range (l) := by
      rw [hr]
      change (pullback.fst (q) (torusBase k)) z ∈ (globalDeformation I).basicOpen (timeSection I)
      change (g) ((h) z) ∈ (globalDeformation I).basicOpen (timeSection I) at ha
      rwa [test] at ha
    obtain ⟨x,rfl⟩ := hz
    exact ⟨x,rfl⟩

variable [LocallyOfFiniteType s]
local instance : AlgebraicGeometry.IsNoetherian (jointZeroIdeal (a) (b)).subscheme :=
  noetherian_of_immersion (jointZeroIdeal (a) (b)).subschemeι

/-- Integral Chow specialization into the flag's scheme-theoretic origin fibre,
defined on the actual twice-punctured product. -/
def flagDoubleSpecialization (δ : CycleDimensionFunction W) (n : ℤ) :
    ChowGroup (δ.onOpen (flagBiPuncture s I i)) (n+1+1) →+ ChowGroup (δ.onClosed (jointZeroIdeal (a) (b)).subschemeι) n :=
  doubleChowSpecialization ((g) ≫ (q)) (flagBiPuncture s I i) (a) (b) δ n (flagBiPuncture_range s I i)

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation