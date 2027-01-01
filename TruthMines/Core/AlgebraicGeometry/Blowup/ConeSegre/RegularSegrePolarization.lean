/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.PolarizedCompletionCharts
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.MarkedLineCover
public import TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre.LocalMarkedComparisons
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.UnimodularSymmetricSection
/-! # Global polarized identification of a regular completed normal cone
The equality of the section in both local models is essential: merely
identifying the underlying schemes cannot rule out a twist from the base. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TruthMines.Core.AlgebraicGeometry.EtaleMotives NormalDeformation Projectivization
open TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
namespace TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData) (c : ℕ) (h : LocallyRegularSequence I c)
variable [IsAffineHom (pullback.diagonal (terminal.from I.subscheme))]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
local notation "E" => conormalModule I
local notation "A" => VectorTotalSpace.augmented E
local notation "H" => VectorTotalSpace.augmented_hasLocalFrames E c (he I c h)
local notation "e" => (regularCompletedBundleIso I c h).hom
local notation "T" => exceptional (I.map (infinitySection X))
attribute [local instance] completionRing

def compareThrough {Y Z : Scheme.{u}} (j : Z ⟶ Y) [IsOpenImmersion j]
    {M N : Y.Modules} {P : Z.Modules} (s : Γ(M,⊤)) (t : Γ(N,⊤)) (u : Γ(P,⊤))
    (a : MarkIso (pullModuleSection j M ⊤ s) u) (b : MarkIso (pullModuleSection j N ⊤ t) u) :
    MarkedOpenComparison s t j.opensRange :=
  markedComparisonOnChart j s t (a.trans b.symm).iso (a.trans b.symm).marked

theorem regularThrough {Y Z : Scheme.{u}} (j : Z ⟶ Y) [IsOpenImmersion j]
    {M : Y.Modules} {P : Z.Modules} (s : Γ(M,⊤)) (u : Γ(P,⊤))
    (a : MarkIso (pullModuleSection j M ⊤ s) u)
    (reg : ∀ (W : Z.Opens) (b : Γ(Z,W)), b • VectorSection.sectionValue u W = 0 → b=0)
    (V : Y.Opens) (hv : V ≤ j.opensRange) (r : Γ(Y,V))
    (hz : r • VectorSection.sectionValue s V = 0) : r = 0 :=
  regularOnChart j s u a.iso a.marked reg V hv r hz

theorem completedTime_regular {R : Type u} [CommRing R] (J : Ideal R)
    (G : (completedConeProj J).Opens) (b : Γ(completedConeProj J,G))
    (hb : b • VectorSection.sectionValue (completedTimeSection J) G = 0) : b = 0 :=
  ProjTwist.polynomialSection_smul_eq_zero (completionComponent J) 1
    (a := ⟨Polynomial.X,completionVariable_mem_one J⟩)
    (Polynomial.X_mem_nonZeroDivisors (R := normalRing J)) G b hb

def regularSegrePolarization :
    (Scheme.Modules.pullback e).obj (Relative.twist A (c+1) H 1) ≅ completionHyperplane I := by
  let m := exceptionalMarkedTime I
  let t := pullModuleSection e _ ⊤ (tautologicalTime E c (he I c h))
  let U (i : FramedAmbient I c) := completedConeChart I i.val
  let C := regularCompletionCover I c h
  let W (i : FramedAmbient I c) := (U i).opensRange
  have cov (x : T) : ∃ i, x ∈ W i := by
    obtain ⟨i,y,eq⟩ := C.exists_eq x
    exact ⟨i,y,eq⟩
  let src (i : FramedAmbient I c) := exceptionalMark_onChart I i.val
  let tgt (i : FramedAmbient I c) := tautologicalMark_onChart I c h i
  let compare (i : FramedAmbient I c) : MarkedOpenComparison m t (W i) :=
    compareThrough (U i) m t (completedTimeSection (I.ideal i.val)) (src i) (tgt i)
  apply Iso.symm
  apply isoOfMarkedLineCover W cov (completionHyperplane_isLine I) m t compare
  intro i V hv r hz
  let J := I.ideal i.val
  exact regularThrough (U i) m (completedTimeSection J) (src i) (completedTime_regular J) V hv r hz
end TruthMines.Core.AlgebraicGeometry.Blowup.ConeSegre
end
