/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysinCenter
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSubbundleBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSubbundlePush
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.BundleQuotientKernelRank
/-! # The excess normal sequence and its Cartesian tests
The quotient on conormals remains a short exact sequence of vector bundles
after any test. Its canonical inclusion realizes the cone morphisms of the
two distinct deformation spaces on the common test. -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
open Projectivization VectorTotalSpace VectorTotalSpace.Universal
@[expose] public noncomputable section
universe u
variable {X Y Z : Scheme.{u}} (g : Z ⟶ Y) (f : Y ⟶ X) (I : X.IdealSheafData)
variable (n k : ℕ) (hI : LocallyRegularSequence I (n+k)) (hJ : LocallyRegularSequence (I.comap f) n)
local notation "J" => I.comap f
local notation "P" => Scheme.IdealSheafData.comap (I.comap f) g
local notation "uZ" => centerMap f I
local notation "vZ" => centerMap g (I.comap f)
local notation "q" => pullConormal f I
local notation "frE" => pulledFrames f I (n+k) hI
local notation "frF" => locallyFree_conormal (I.comap f) n hJ
local notation "frE'" => HasLocalFrames.pullback (centerMap g (I.comap f)) (pulledFrames f I (n+k) hI)
local notation "frF'" => pulledFrames g (I.comap f) n hJ
local notation "bT" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=centerMap g (I.comap f)) (pulledFrames f I (n+k) hI)
local notation "bA" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=centerMap f I) (he I (n+k) hI)
local notation "bF" => VectorTotalSpace.ChangeBase.baseChangeMap (f:=centerMap g (I.comap f)) (he (I.comap f) n hJ)

abbrev excessSequence := ShortComplex.mk (kernel.ι (pullConormal f I)) (pullConormal f I) (kernel.condition _)
theorem excessSequence_shortExact : (excessSequence f I).ShortExact := { exact := ShortComplex.exact_kernel _ }
include hI hJ in
theorem excessFrames :
    HasLocalFrames (kernel (pullConormal f I) : (I.comap f).subscheme.Modules) k :=
  Quotient.kernel_hasLocalFrames (q) (frE) (frF)

abbrev testExcessSequence := (excessSequence f I).map (Scheme.Modules.pullback (vZ))
include hI hJ in
theorem testExcessSequence_shortExact : (testExcessSequence g f I).ShortExact :=
  ((locallySplit_of_shortExact (excessSequence_shortExact f I) (frE) (frF)).pullback (vZ)).shortExact

abbrev testExcessInclusion := affineQuotient (frE') (frF')
  ((Scheme.Modules.pullback (centerMap g (I.comap f))).map (pullConormal f I))
abbrev testExcessProjection := VectorTotalSpace.projection ((testExcessSequence g f I).X₂) (n+k) (frE')
abbrev testExcessComparison := (bT) ≫ bA

theorem testExcess_cartesian :
    IsPullback (testExcessComparison g f I n k hI) (testExcessProjection g f I n k hI)
      (bundleProjection I (n+k) hI)
      (centerOn (g ≫ f) I (P) (I.comap_comp g f).symm) := by
  rw [←iterated_centerOn (g:=g) (f:=f) (I:=I)]
  exact (VectorTotalSpace.ChangeBase.isPullback (f:=vZ) (frE)).paste_horiz
    (VectorTotalSpace.ChangeBase.isPullback (f:=uZ) (he I (n+k) hI))

local notation "emb" => refinedConeEmbedding g (I.comap f) n hJ
local notation "inc" => testExcessInclusion g f I n k hI hJ
@[reassoc] theorem testExcess_over :
    (emb ≫ inc) ≫ testExcessProjection g f I n k hI = normalConeToCenter (P) := by
  rw [Category.assoc,show (inc) ≫ testExcessProjection g f I n k hI = pulledNormalProjection g (J) n hJ from
    affineQuotient_over (frE') (frF') ((Scheme.Modules.pullback (vZ)).map (q))]
  exact refinedConeEmbedding_over g (J) n hJ

set_option maxHeartbeats 1200000 in
theorem testExcess_original :
    (emb ≫ inc) ≫ testExcessComparison g f I n k hI =
      coneOn (g ≫ f) I (P) (I.comap_comp g f).symm ≫ regularConeMap I (n+k) hI := by
  let i₀ := excessInclusion f I (n+k) hI n hJ
  have c₁ : (inc) ≫ bT = bF ≫ i₀ := affineQuotient_baseChange (vZ) (frE) (frF) (q)
  have c₂ := refinedConeEmbedding_eq_subbundle f I (n+k) hI n hJ
  have c₃ := refinedConeEmbedding_original g (J) n hJ
  have c₄ := refinedConeEmbedding_original f I (n+k) hI
  change (_ ≫ _) ≫ (bT ≫ bA) = _
  calc
    _ = ((emb ≫ bF) ≫ i₀) ≫ bA := by simp only [Category.assoc,reassoc_of% c₁]
    _ = ((coneMap g (J) ≫ regularConeMap (J) n hJ) ≫ i₀) ≫ bA := by rw [c₃]
    _ = (coneMap g (J) ≫ refinedConeEmbedding f I (n+k) hI) ≫ bA := by rw [Category.assoc _ (regularConeMap ..) i₀,←c₂]
    _ = (coneMap g (J) ≫ coneMap f I) ≫ regularConeMap I (n+k) hI := by rw [Category.assoc,c₄,Category.assoc]
    _ = _ := congrArg (· ≫ regularConeMap I (n+k) hI) (iterated_coneOn (g:=g) (f:=f) (I:=I))
end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation.ChangeAmbient
