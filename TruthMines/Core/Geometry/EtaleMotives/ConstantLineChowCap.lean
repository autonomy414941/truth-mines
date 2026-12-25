/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveChowProjection
public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveLineHyperplaneClass

/-! The hyperplane class pulled back along a constant section has zero Chern operator in every degree. -/

open AlgebraicGeometry CategoryTheory TopologicalSpace
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}}

/-- A trivialization on the top open is a genuine global isomorphism of sheaves. -/
def globalFrameOfTop {M : X.Modules} (e : OpenModuleFrame M ⊤) :
    SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules X.ringCatSheaf) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso <|
    PresheafOfModules.isoMk (fun V ↦ (openFrameEquiv e (V := V.unop) le_top).toModuleIso) (by
      intro V W f
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro a
      exact (openFrameEquiv_restrict e le_top (leOfHom f.unop) a).symm)

/-- An actual line on the spectrum of a field admits a global frame. -/
theorem fieldSpectrum_hasGlobalFrame (K : Type u) [Field K] {M : (Spec (.of K)).Modules}
    (hM : IsRankOneSchemeModule M) :
    Nonempty (SheafOfModules.unit (Spec (.of K)).ringCatSheaf ≅ (M : SheafOfModules _)) := by
  let x : (Spec (.of K)).carrier := IsLocalRing.closedPoint K
  obtain ⟨U,hx,⟨e⟩⟩ := hM x
  have hU : U = ⊤ := top_unique (fun y _ ↦ by rwa [Subsingleton.elim y x])
  subst U
  exact ⟨globalFrameOfTop e⟩

/-- Pullback on an arbitrary scheme morphism preserves an actual global frame. -/
def pullGlobalLineFrame (f : X ⟶ Y) {M : Y.Modules}
    (e : SheafOfModules.unit Y.ringCatSheaf ≅ (M : SheafOfModules _)) :
    SheafOfModules.unit X.ringCatSheaf ≅ ((Scheme.Modules.pullback f).obj M : SheafOfModules _) :=
  (schemeUnitPullback f).symm ≪≫ (Scheme.Modules.pullback f).mapIso e

variable [AlgebraicGeometry.IsNoetherian X]

/-- A globally trivial invertible sheaf acts by zero on all cycles, including
on the closures of non-closed points. -/
theorem lineBundleCapCycles_of_globalFrame (δ : CycleDimensionFunction X) (k : ℤ) {M : X.Modules}
    (e : SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules _)) :
    lineBundleCapCycles δ k (isRankOneSchemeModule_of_globalFrame e) = 0 := by
  apply degreeHom_ext_on_points
  intro x hx
  rw [lineBundleCapCycles_point δ k x hx]
  let W := pointClosure X x
  have he := lineBundleChowClass_of_globalFrame (δ.onClosed W.inclusion) (pullGlobalLineFrame W.inclusion e)
  have hd : (δ.onClosed W.inclusion).dim (genericPoint W.carrier)-1 = k := by
    change δ.dim ((pointClosure X x).inclusion (genericPoint _)) - 1 = k
    rw [pointClosure_generic]
    omega
  have hz {m n : ℤ} (h : m = n) :
      (h ▸ (0 : ChowGroup (δ.onClosed W.inclusion) m)) = (0 : ChowGroup (δ.onClosed W.inclusion) n) := by
    cases h
    rfl
  change closedChowPush W.inclusion δ k (hd ▸ lineBundleChowClass (δ.onClosed W.inclusion) _) = 0
  rw [he,hz,map_zero]

theorem affineNeighborhoodChowCap_of_globalFrame {K : Type u} [Field K]
    (hX : HasFiniteAffineNeighborhoods X) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (k : ℤ) {M : X.Modules} (e : SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules _)) :
    affineNeighborhoodChowCap hX s k (isRankOneSchemeModule_of_globalFrame e) = 0 := by
  apply ChowGroup.hom_ext
  intro a
  exact DFunLike.congr_fun (lineBundleCapCycles_of_globalFrame (.ofField s) k e) a

/-- A line pulled back from a rational point has zero Chern operator over
any field, in every integral Chow degree. -/
theorem affineNeighborhoodChowCap_of_constant {K : Type u} [Field K]
    (hX : HasFiniteAffineNeighborhoods X) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s]
    (k : ℤ) {M : (Spec (.of K)).Modules} (hM : IsRankOneSchemeModule M) :
    affineNeighborhoodChowCap hX s k (isRankOneSchemeModule_pullback s hM) = 0 := by
  obtain ⟨e⟩ := fieldSpectrum_hasGlobalFrame K hM
  exact affineNeighborhoodChowCap_of_globalFrame hX s k (pullGlobalLineFrame s e)

end TruthMines.Core.Geometry.EtaleMotives

