module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Actual local frames of rank-one sheaves of scheme modules

A frame is an isomorphism from the unit sheaf of modules on an open
to the actual restriction of the given scheme module. Evaluating it on
smaller opens gives genuine module equivalences. Comparing two frames
gives units of the structure sheaf, with all restriction and triple
cocycle identities.
-/

@[expose] public section

open CategoryTheory Limits Opposite _root_.AlgebraicGeometry

universe u
noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{u}} (M : X.Modules)

/-- A frame of a scheme module on an open is an actual isomorphism
with the unit sheaf of modules, on the native open slice site. -/
abbrev OpenModuleFrame (U : X.Opens) :=
  SheafOfModules.unit (X.ringCatSheaf.over U) ≅
    (M : SheafOfModules X.ringCatSheaf).over U

/-- Rank-one local freeness on the actual Zariski site. -/
def IsRankOneSchemeModule : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (OpenModuleFrame M U)

variable {M} {U V W : X.Opens}

/-- Evaluating an actual frame on a smaller open gives an equivalence
of genuine modules over that open's structure ring. -/
def openFrameEquiv (e : OpenModuleFrame M U) (h : V ≤ U) :
    Γ(X,V) ≃ₗ[Γ(X,V)] Γ(M,V) :=
  ((SheafOfModules.evaluation (R := X.ringCatSheaf.over U)
    (op (Over.mk (homOfLE h)))).mapIso e).toLinearEquiv

/-- Restriction of the frame's linear equivalences is natural in the
actual Zariski presheaves. -/
theorem openFrameEquiv_restrict (e : OpenModuleFrame M U) (h : V ≤ U) (hh : W ≤ V)
    (a : Γ(X,V)) :
    M.presheaf.map (homOfLE hh).op (openFrameEquiv e h a) =
      openFrameEquiv e (hh.trans h) (X.presheaf.map (homOfLE hh).op a) := by
  let g : Over.mk (homOfLE (hh.trans h)) ⟶ Over.mk (homOfLE h) :=
    Over.homMk (homOfLE hh) (by subsingleton)
  exact (PresheafOfModules.naturality_apply e.hom.val g.op a).symm

/-- The same restriction law for the inverse frame. -/
theorem openFrameEquiv_inv_restrict (e : OpenModuleFrame M U) (h : V ≤ U) (hh : W ≤ V)
    (a : Γ(M,V)) :
    X.presheaf.map (homOfLE hh).op ((openFrameEquiv e h).symm a) =
      (openFrameEquiv e (hh.trans h)).symm (M.presheaf.map (homOfLE hh).op a) := by
  let g : Over.mk (homOfLE (hh.trans h)) ⟶ Over.mk (homOfLE h) :=
    Over.homMk (homOfLE hh) (by subsingleton)
  exact (PresheafOfModules.naturality_apply e.inv.val g.op a).symm

section Ratios

variable {R : Type u} [CommRing R] {N : Type u} [AddCommGroup N] [Module R N]
variable (e e' : R ≃ₗ[R] N)

/-- The transition unit of two actual rank-one bases. -/
def basisTransitionUnit : Rˣ where
  val := e.symm (e' 1)
  inv := e'.symm (e 1)
  val_inv := by
    apply e.injective
    calc
      e (e.symm (e' 1) * e'.symm (e 1)) =
          e'.symm (e 1) • e (e.symm (e' 1)) := by rw [mul_comm]; exact e.map_smul _ _
      _ = e'.symm (e 1) • e' 1 := by rw [e.apply_symm_apply]
      _ = e' (e'.symm (e 1)) := by rw [← e'.map_smul, smul_eq_mul, mul_one]
      _ = e 1 := e'.apply_symm_apply _
  inv_val := by
    rw [mul_comm]
    apply e.injective
    calc
      e (e.symm (e' 1) * e'.symm (e 1)) =
          e'.symm (e 1) • e (e.symm (e' 1)) := by rw [mul_comm]; exact e.map_smul _ _
      _ = e'.symm (e 1) • e' 1 := by rw [e.apply_symm_apply]
      _ = e' (e'.symm (e 1)) := by rw [← e'.map_smul, smul_eq_mul, mul_one]
      _ = e 1 := e'.apply_symm_apply _

@[simp]
theorem basisTransitionUnit_spec : e (basisTransitionUnit e e' : R) = e' 1 :=
  e.apply_symm_apply _

theorem basisTransitionUnit_mul (e'' : R ≃ₗ[R] N) :
    basisTransitionUnit e e' * basisTransitionUnit e' e'' =
      basisTransitionUnit e e'' := by
  apply Units.ext
  apply e.injective
  change e ((basisTransitionUnit e e' : R) * (basisTransitionUnit e' e'' : R)) =
    e (basisTransitionUnit e e'' : R)
  calc
    _ = (basisTransitionUnit e' e'' : R) • e (basisTransitionUnit e e' : R) := by
      rw [mul_comm]; exact e.map_smul _ _
    _ = (basisTransitionUnit e' e'' : R) • e' 1 := by rw [basisTransitionUnit_spec]
    _ = e' (basisTransitionUnit e' e'' : R) := by rw [← e'.map_smul, smul_eq_mul, mul_one]
    _ = _ := by rw [basisTransitionUnit_spec, basisTransitionUnit_spec]

@[simp]
theorem basisTransitionUnit_self : basisTransitionUnit e e = 1 := by
  apply Units.ext
  exact e.symm_apply_apply _

end Ratios

variable {U₁ U₂ U₃ : X.Opens}

/-- The genuine unit comparing frame sections on a common smaller open. -/
def openFrameTransition (e₁ : OpenModuleFrame M U₁) (e₂ : OpenModuleFrame M U₂)
    (h₁ : V ≤ U₁) (h₂ : V ≤ U₂) : Γ(X,V)ˣ :=
  basisTransitionUnit (openFrameEquiv e₁ h₁) (openFrameEquiv e₂ h₂)

theorem openFrameTransition_restrict (e₁ : OpenModuleFrame M U₁) (e₂ : OpenModuleFrame M U₂)
    (h₁ : V ≤ U₁) (h₂ : V ≤ U₂) (h : W ≤ V) :
    Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom (openFrameTransition e₁ e₂ h₁ h₂) =
      openFrameTransition e₁ e₂ (h.trans h₁) (h.trans h₂) := by
  apply Units.ext
  change X.presheaf.map (homOfLE h).op
      ((openFrameEquiv e₁ h₁).symm (openFrameEquiv e₂ h₂ 1)) =
    (openFrameEquiv e₁ (h.trans h₁)).symm (openFrameEquiv e₂ (h.trans h₂) 1)
  rw [openFrameEquiv_inv_restrict, openFrameEquiv_restrict, map_one]

/-- All genuine frame ratios satisfy the multiplicative triple
cocycle equation on every common open. -/
theorem openFrameTransition_mul (e₁ : OpenModuleFrame M U₁) (e₂ : OpenModuleFrame M U₂)
    (e₃ : OpenModuleFrame M U₃) (h₁ : V ≤ U₁) (h₂ : V ≤ U₂) (h₃ : V ≤ U₃) :
    openFrameTransition e₁ e₂ h₁ h₂ * openFrameTransition e₂ e₃ h₂ h₃ =
      openFrameTransition e₁ e₃ h₁ h₃ :=
  basisTransitionUnit_mul _ _ _

section IsoInvariance

variable {N : X.Modules}

/-- An actual isomorphism of scheme modules transports any local frame. -/
def openFramePostcompose (e : M ≅ N) (b : OpenModuleFrame M U) : OpenModuleFrame N U :=
  b ≪≫ (SheafOfModules.overFunctor X.ringCatSheaf U).mapIso
    (show (M : SheafOfModules X.ringCatSheaf) ≅ (N : SheafOfModules X.ringCatSheaf) from e)

/-- Actual evaluation of an isomorphism of scheme modules. -/
def schemeModuleIsoEquiv (e : M ≅ N) (V : X.Opens) :
    Γ(M,V) ≃ₗ[Γ(X,V)] Γ(N,V) :=
  ((SheafOfModules.evaluation (R := X.ringCatSheaf) (op V)).mapIso
    (show (M : SheafOfModules X.ringCatSheaf) ≅ (N : SheafOfModules X.ringCatSheaf) from e)).toLinearEquiv

theorem openFrameEquiv_postcompose (e : M ≅ N) (b : OpenModuleFrame M U) (h : V ≤ U) :
    openFrameEquiv (openFramePostcompose e b) h =
      (openFrameEquiv b h).trans (schemeModuleIsoEquiv e V) := by
  ext a
  rfl

theorem openFrameTransition_postcompose (e : M ≅ N) (b₁ : OpenModuleFrame M U₁)
    (b₂ : OpenModuleFrame M U₂) (h₁ : V ≤ U₁) (h₂ : V ≤ U₂) :
    openFrameTransition (openFramePostcompose e b₁) (openFramePostcompose e b₂) h₁ h₂ =
      openFrameTransition b₁ b₂ h₁ h₂ := by
  unfold openFrameTransition
  rw [openFrameEquiv_postcompose, openFrameEquiv_postcompose]
  apply Units.ext
  change (openFrameEquiv b₁ h₁).symm ((schemeModuleIsoEquiv e V).symm
      ((schemeModuleIsoEquiv e V) (openFrameEquiv b₂ h₂ 1))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem isRankOneSchemeModule_iso (e : M ≅ N) (hM : IsRankOneSchemeModule M) :
    IsRankOneSchemeModule N := by
  intro x
  obtain ⟨V,hV,⟨b⟩⟩ := hM x
  exact ⟨V,hV,⟨openFramePostcompose e b⟩⟩

/-- An actual global trivialization restricts to a frame on every open. -/
def restrictGlobalModuleFrame (e : SheafOfModules.unit X.ringCatSheaf ≅
    (M : SheafOfModules X.ringCatSheaf)) (U : X.Opens) : OpenModuleFrame M U :=
  (SheafOfModules.overFunctor X.ringCatSheaf U).mapIso e

theorem isRankOneSchemeModule_of_globalFrame
    (e : SheafOfModules.unit X.ringCatSheaf ≅ (M : SheafOfModules X.ringCatSheaf)) :
    IsRankOneSchemeModule M :=
  fun _ => ⟨⊤, trivial, ⟨restrictGlobalModuleFrame e ⊤⟩⟩

end IsoInvariance

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
