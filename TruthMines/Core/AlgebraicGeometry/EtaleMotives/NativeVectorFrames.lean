/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorFrameCover
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! # Constant-rank frames in Mathlib's sheaf APIs

A bundle frame is the ordinary finite free module sheaf on the slice site.
Its local generators give native local freeness; in rank one this is precisely
the existing line-bundle predicate used for Chow operations. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
universe u
variable {X : Scheme.{u}} (E : X.Modules) (U : X.Opens) (d : ℕ)
attribute [local instance] HasFiniteBiproducts.of_hasFiniteProducts
set_option backward.isDefEq.respectTransparency false

def nativeFrameIso :
    SheafOfModules.free (R := X.ringCatSheaf.over U) (ULift.{u} (Fin d)) ≅
      ⨁ (fun _ : Fin d ↦ SheafOfModules.unit (X.ringCatSheaf.over U)) := by
  let f := fun _ : Fin d ↦ SheafOfModules.unit (X.ringCatSheaf.over U)
  exact (Sigma.reindex (Equiv.ulift : ULift.{u} (Fin d) ≃ Fin d) f) ≪≫ (biproduct.isoCoproduct f).symm

/-- The same native free sheaf as Mathlib's locally free generators use. -/
def toNativeFreeFrame (e : OpenVectorFrame E U d) :
    SheafOfModules.free (R := X.ringCatSheaf.over U) (ULift.{u} (Fin d)) ≅ E.over U :=
  nativeFrameIso U d ≪≫ e

/-- Pointwise frames can equivalently be supplied using native free sheaves. -/
theorem hasLocalFrames_iff_native : HasLocalFrames E d ↔
    ∀ x : X, ∃ V : X.Opens, x ∈ V ∧ Nonempty
      (SheafOfModules.free (R := X.ringCatSheaf.over V) (ULift.{u} (Fin d)) ≅ E.over V) := by
  constructor
  · intro h x
    obtain ⟨V,hx,⟨b⟩⟩ := h x
    exact ⟨V,hx,⟨toNativeFreeFrame E V d b⟩⟩
  · intro h x
    obtain ⟨V,hx,⟨b⟩⟩ := h x
    exact ⟨V,hx,⟨(nativeFrameIso V d).symm ≪≫ b⟩⟩

theorem hasLocalFrames_one : HasLocalFrames E 1 ↔ IsRankOneSchemeModule E := by
  let g (V : X.Opens) := biproductUniqueIso (fun _ : Fin 1 ↦ SheafOfModules.unit (X.ringCatSheaf.over V))
  constructor
  · intro h x; obtain ⟨V,hx,⟨e⟩⟩ := h x
    exact ⟨V,hx,⟨(g V).symm ≪≫ e⟩⟩
  · intro h x; obtain ⟨V,hx,⟨e⟩⟩ := h x
    exact ⟨V,hx,⟨g V ≪≫ e⟩⟩

private theorem freeGeneratorIso {V : X.Opens} {P : SheafOfModules (X.ringCatSheaf.over V)}
    (e : SheafOfModules.free (R := X.ringCatSheaf.over V) (ULift.{u} (Fin d)) ≅ P) :
    IsIso (((SheafOfModules.free.generatingSections (R := X.ringCatSheaf.over V))
      (ULift.{u} (Fin d))).ofEpi e.hom).π := by
  rw [SheafOfModules.GeneratingSections.ofEpi_π,SheafOfModules.free.generatingSections_π]
  infer_instance

private def generatorsFromCover (V : X → X.Opens) (hV : ∀ x : X, x ∈ V x)
    (p : ∀ x : X, SheafOfModules.free (R := X.ringCatSheaf.over (V x)) (ULift.{u} (Fin d)) ≅ E.over (V x)) :
    E.LocalGeneratorsData := {
    I := X
    X := V
    coversTop := by rw [Opens.coversTop_iff, IsOpenCover]; exact top_unique (fun x _ ↦ Opens.mem_iSup.mpr ⟨x,hV x⟩)
    generators := fun x ↦ (SheafOfModules.free.generatingSections (R := X.ringCatSheaf.over (V x))
      (ULift.{u} (Fin d))).ofEpi (p x).hom }

private theorem freeDataFromCover (V : X → X.Opens) (hV : ∀ x : X, x ∈ V x)
    (p : ∀ x : X, SheafOfModules.free (R := X.ringCatSheaf.over (V x)) (ULift.{u} (Fin d)) ≅ E.over (V x)) :
    (generatorsFromCover E d V hV p).IsLocallyFreeData := by
  constructor
  intro x
  dsimp only [generatorsFromCover]
  exact freeGeneratorIso (X := X) d (V := V x) (P := E.over (V x)) (p x)

theorem isLocallyFree_of_frames (he : HasLocalFrames E d) :
    SheafOfModules.IsLocallyFree (R := X.ringCatSheaf) E := by
  let V (x : X) := (he x).choose
  let hV (x : X) : x ∈ V x := (he x).choose_spec.1
  let p (x : X) := toNativeFreeFrame E (V x) d ((he x).choose_spec.2.some)
  let q := generatorsFromCover E d V hV p
  have hq : q.IsLocallyFreeData := freeDataFromCover E d V hV p
  exact SheafOfModules.IsLocallyFree.mk (R := X.ringCatSheaf) (M := E) ⟨q,hq⟩

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
