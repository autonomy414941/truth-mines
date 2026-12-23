module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicOrbitCompactCover

/-!
# Compact induction from the column-character stabilizer

The space is the compactly supported subspace of the existing locally
constant coinduction from the actual mirabolic column stabilizer.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open NumberField Representation Set
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "Fv" => Place.Completion (Place.fin v)
local notation "P" => mirabolicSubgroup (n + 2) Fv
local notation "H" => mirabolicColumnOrbitStabilizer n Fv

/-- Genuine compact induction from the character stabilizer to the mirabolic. -/
def mirabolicOrbitCompactInduction (τ : Representation ℂ H V) :
    Subrepresentation (coind (H).subtype τ) where
  toSubmodule :=
    { carrier := {f | f ∈ locallyConstantCoindV H τ ∧ HasCompactSupportModulo (H).subtype f.val}
      zero_mem' := ⟨(locallyConstantCoindV H τ).zero_mem, HasCompactSupportModulo.zero (H).subtype⟩
      add_mem' hf hg := ⟨(locallyConstantCoindV H τ).add_mem hf.1 hg.1, hf.2.add hg.2⟩
      smul_mem' a _ hf := ⟨(locallyConstantCoindV H τ).smul_mem a hf.1, hf.2.smul a⟩ }
  apply_mem_toSubmodule p _ hf :=
    ⟨hf.1.comp_continuous (continuous_id.mul_const p), hf.2.rightTranslate p⟩

theorem mirabolicOrbitCompactInduction_apply_apply (τ : Representation ℂ H V)
    (p : P) (f : (mirabolicOrbitCompactInduction v τ).toSubmodule) (g : P) :
    ((mirabolicOrbitCompactInduction v τ).toRepresentation p f).val.val g =
      f.val.val (g * p) := rfl

theorem mirabolicOrbitCompactInduction_covariant (τ : Representation ℂ H V)
    (f : (mirabolicOrbitCompactInduction v τ).toSubmodule) (h : H) (p : P) :
    f.val.val (h.val * p) = τ h (f.val.val p) :=
  f.val.prop h p

theorem mirabolicOrbitCompactInduction_isSmooth (τ : Representation ℂ H V) :
    IsSmooth (G := P) (V := (mirabolicOrbitCompactInduction v τ).toSubmodule)
      (mirabolicOrbitCompactInduction v τ).toRepresentation := by
  intro f
  have hloc : IsLocallyConstant f.val.val := f.prop.1
  have hsupp : HasCompactSupportModulo (H).subtype f.val.val := f.prop.2
  obtain ⟨C, hC, hcover⟩ := hsupp
  obtain ⟨U, hU, hU1, hright⟩ :=
    exists_covariant_compact_right_neighborhood (H).subtype (fun h y => τ h y) f.val.val hloc
      (mirabolicOrbitCompactInduction_covariant v τ f) hC hcover
  change IsOpen ((mirabolicOrbitCompactInduction v τ).toRepresentation.stabilizer f : Set P)
  apply Subgroup.isOpen_of_mem_nhds (g := 1)
  refine Filter.mem_of_superset (hU.mem_nhds hU1) fun k hk => ?_
  change (mirabolicOrbitCompactInduction v τ).toRepresentation k f = f
  apply Subtype.ext
  apply Subtype.ext
  funext p
  exact hright p k hk

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
