/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackFrames
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-! # Locally split sequences of scheme modules and change of base

A local splitting is a splitting of the native short complex on actual
open subschemes. It is preserved even by nonflat base change. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
  preservesBinaryBiproducts_of_preservesBinaryCoproducts
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The two maps split as a single short exact sequence locally on X. -/
def LocallySplit {X : Scheme.{u}} (S : ShortComplex X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (S.map (Scheme.Modules.pullback U.ι)).Splitting

/-- No flatness of the change of base is required. -/
theorem LocallySplit.pullback {X Y : Scheme.{u}} (f : X ⟶ Y) {S : ShortComplex Y.Modules}
    (h : LocallySplit S) : LocallySplit (S.map (Scheme.Modules.pullback f)) := by
  intro x
  obtain ⟨U,hu,⟨b⟩⟩ := h (f x)
  let V := f ⁻¹ᵁ U
  let a := (Scheme.Modules.pullbackComp (f ∣_ U) U.ι) ≪≫
    Scheme.Modules.pullbackCongr (morphismRestrict_ι f U) ≪≫
    (Scheme.Modules.pullbackComp V.ι f).symm
  exact ⟨V,hu,⟨(b.map (Scheme.Modules.pullback (f ∣_ U))).ofIso (S.mapNatIso a)⟩⟩

/-- Local splitting is unaltered by an isomorphism of short complexes. -/
theorem LocallySplit.ofIso {X : Scheme.{u}} {S T : ShortComplex X.Modules}
    (h : LocallySplit S) (i : S ≅ T) : LocallySplit T := by
  intro x
  obtain ⟨U,hu,⟨b⟩⟩ := h x
  exact ⟨U,hu,⟨b.ofIso ((Scheme.Modules.pullback U.ι).mapShortComplex.mapIso i)⟩⟩
/-- Splittings are reflected by a fully faithful additive functor. -/
private def splittingPreimage {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] {S : ShortComplex C} (F : C ⥤ D)
    [F.Full] [F.Faithful] [F.Additive] (b : (S.map F).Splitting) : S.Splitting where
  r := F.preimage b.r
  s := F.preimage b.s
  f_r := by apply F.map_injective; simpa using b.f_r
  s_g := by apply F.map_injective; simpa using b.s_g
  id := by apply F.map_injective; simpa using b.id

/-- Restriction to the slice over an open is additive on actual module sheaves. -/
theorem schemeOverAdditive (X : Scheme.{u}) (U : X.Opens) :
    (SheafOfModules.overFunctor X.ringCatSheaf U).Additive :=
  ⟨fun {_ _ _ _} ↦ rfl⟩



/-- The slice-site formulation is equivalent to the actual open subscheme formulation. -/
theorem locallySplit_iff_over {X : Scheme.{u}} (S : ShortComplex X.Modules) :
    LocallySplit S ↔ ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      (letI := schemeOverAdditive X U; Nonempty (S.map (SheafOfModules.overFunctor X.ringCatSheaf U)).Splitting) := by
  constructor
  · intro h x
    obtain ⟨U,hu,⟨b⟩⟩ := h x
    let := schemeOverAdditive X U
    let E := (Scheme.Modules.overEquiv U).functor
    have : E.Additive := Functor.additive_of_preservesBinaryBiproducts _
    let I := Scheme.Modules.overFunctorEquiv U ≪≫ Scheme.Modules.restrictFunctorIsoPullback U.ι
    exact ⟨U,hu,⟨splittingPreimage E (b.ofIso (S.mapNatIso I).symm)⟩⟩
  · intro h x
    obtain ⟨U,hu,⟨b⟩⟩ := h x
    let := schemeOverAdditive X U
    let E := (Scheme.Modules.overEquiv U).functor
    have : E.Additive := Functor.additive_of_preservesBinaryBiproducts _
    let I := Scheme.Modules.overFunctorEquiv U ≪≫ Scheme.Modules.restrictFunctorIsoPullback U.ι
    exact ⟨U,hu,⟨(b.map E).ofIso (S.mapNatIso I)⟩⟩
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
