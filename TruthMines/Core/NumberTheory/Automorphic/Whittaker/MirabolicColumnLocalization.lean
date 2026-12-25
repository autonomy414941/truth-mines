module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnFiniteAverages

/-!
# Transport of the column localizations along the actual mirabolic orbit

The nonzero row orbit is handled by matrix transport to the standard
theta quotient. The zero row is the actual ordinary column quotient.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open Matrix NumberField Representation
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "Fv" => Place.Completion (Place.fin v)
local notation "P" => mirabolicSubgroup (n + 2) Fv

/-- The twist of a column action by the character of an arbitrary row. -/
def mirabolicRowCoinvariantTwist
    (ρ : Representation ℂ P V) (r : Fin (n + 1) → Fv) :
    Representation ℂ (Multiplicative (Fin (n + 1) → Fv)) V :=
  SmoothAveraging.inverseCharacterTwist (mirabolicRowColumnCharacter v r)
    (ρ.comp (mirabolicColumn (n + 1) Fv))

theorem mirabolicRowCoinvariantTwist_zero (ρ : Representation ℂ P V) :
    mirabolicRowCoinvariantTwist v ρ 0 = ρ.comp (mirabolicColumn (n + 1) Fv) := by
  have hzero : mirabolicRowColumnCharacter v (0 : Fin (n + 1) → Fv) = 1 := by
    apply MonoidHom.ext
    intro b
    apply Units.ext
    change (Place.fin v).psi (dotProduct 0 b.toAdd) = 1
    simp
  apply MonoidHom.ext
  intro b
  apply LinearMap.ext
  intro x
  change ((mirabolicRowColumnCharacter v (0 : Fin (n + 1) → Fv) b)⁻¹ : ℂˣ).val •
      ρ (mirabolicColumn (n + 1) Fv b) x = ρ (mirabolicColumn (n + 1) Fv b) x
  rw [hzero]
  simp

theorem mirabolicRowColumnCharacter_eq_theta
    (p : P) (b : Multiplicative (Fin (n + 1) → Fv)) :
    mirabolicRowColumnCharacter v (mirabolicColumnOrbitRow p) b =
      mirabolicColumnTheta v n (Multiplicative.ofAdd
        ((mirabolicLeviProjection (n + 1) Fv p).val *ᵥ b.toAdd)) := by
  apply Units.ext
  simp only [mirabolicRowColumnCharacter_apply, mirabolicColumnTheta_apply, toAdd_ofAdd]
  rfl

/-- Transport the standard theta-quotient back to the quotient at the row
of the given mirabolic element. -/
def mirabolicRowLocalizationBackMap (ρ : Representation ℂ P V) (p : P) :
    Coinvariants (mirabolicColumnThetaTwist v ρ) →ₗ[ℂ]
      Coinvariants (mirabolicRowCoinvariantTwist v ρ (mirabolicColumnOrbitRow p)) := by
  let τ := mirabolicRowCoinvariantTwist v ρ (mirabolicColumnOrbitRow p)
  let q := Coinvariants.mk τ
  refine Coinvariants.lift (mirabolicColumnThetaTwist v ρ) (q ∘ₗ ρ p⁻¹) ?_
  intro b
  apply LinearMap.ext
  intro x
  let A := mirabolicLeviProjection (n + 1) Fv p
  let B := mirabolicLeviProjection (n + 1) Fv p⁻¹
  let b' := Multiplicative.ofAdd (B.val *ᵥ b.toAdd)
  have hAB : A * B = 1 := by
    dsimp only [A, B]
    rw [← map_mul, mul_inv_cancel, map_one]
  have hVec : A.val *ᵥ b'.toAdd = b.toAdd := by
    change A.val *ᵥ (B.val *ᵥ b.toAdd) = b.toAdd
    rw [mulVec_mulVec, ← Units.val_mul, hAB, Units.val_one, Matrix.one_mulVec]
  have hχ : mirabolicRowColumnCharacter v (mirabolicColumnOrbitRow p) b' =
      mirabolicColumnTheta v n b := by
    rw [mirabolicRowColumnCharacter_eq_theta]
    change mirabolicColumnTheta v n (Multiplicative.ofAdd (A.val *ᵥ b'.toAdd)) =
      mirabolicColumnTheta v n b
    rw [hVec, ofAdd_toAdd]
  have hAct : ρ p⁻¹ (mirabolicColumnThetaTwist v ρ b x) = τ b' (ρ p⁻¹ x) := by
    change ρ p⁻¹ (((mirabolicColumnTheta v n b)⁻¹ : ℂˣ).val •
      ρ (mirabolicColumn (n + 1) Fv b) x) =
      ((mirabolicRowColumnCharacter v (mirabolicColumnOrbitRow p) b')⁻¹ : ℂˣ).val •
        ρ (mirabolicColumn (n + 1) Fv b') (ρ p⁻¹ x)
    rw [map_smul, hχ]
    exact congrArg (((mirabolicColumnTheta v n b)⁻¹ : ℂˣ).val • ·)
      (mirabolicColumn_action_semiconj ρ p⁻¹ b x)
  change q (ρ p⁻¹ (mirabolicColumnThetaTwist v ρ b x)) = q (ρ p⁻¹ x)
  rw [hAct, Coinvariants.mk_self_apply]

@[simp] theorem mirabolicRowLocalizationBackMap_mk
    (ρ : Representation ℂ P V) (p : P) (x : V) :
    mirabolicRowLocalizationBackMap v ρ p (Coinvariants.mk (mirabolicColumnThetaTwist v ρ) x) =
      Coinvariants.mk (mirabolicRowCoinvariantTwist v ρ (mirabolicColumnOrbitRow p)) (ρ p⁻¹ x) := by
  simp only [mirabolicRowLocalizationBackMap, Coinvariants.lift_mk, LinearMap.comp_apply]

theorem mirabolicRowLocalization_eq_zero_of_theta (ρ : Representation ℂ P V) (p : P) (x : V)
    (hx : Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ p x) = 0) :
    Coinvariants.mk (mirabolicRowCoinvariantTwist v ρ (mirabolicColumnOrbitRow p)) x = 0 := by
  have h := congrArg (mirabolicRowLocalizationBackMap v ρ p) hx
  have hp : ρ p⁻¹ (ρ p x) = x := by
    change (ρ p⁻¹ * ρ p) x = _
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  simpa only [mirabolicRowLocalizationBackMap_mk, map_zero, hp] using h

theorem mirabolicRowLocalization_vanishes_of_ordinary_theta
    (ρ : Representation ℂ P V) (x : V)
    (h0 : Coinvariants.mk (ρ.comp (mirabolicColumn (n + 1) Fv)) x = 0)
    (hθ : ∀ p : P, Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ p x) = 0)
    (r : Fin (n + 1) → Fv) :
    Coinvariants.mk (mirabolicRowCoinvariantTwist v ρ r) x = 0 := by
  by_cases hz : r = 0
  · rwa [hz, mirabolicRowCoinvariantTwist_zero]
  · have he : ∃ i, r i ≠ 0 := by
      by_contra! hn
      exact hz (funext hn)
    obtain ⟨i, hi⟩ := he
    let p : P := mirabolicColumnOrbitSection i ⟨r, hi⟩
    have hrow : mirabolicColumnOrbitRow p = r := mirabolicColumnOrbitRow_section i ⟨r, hi⟩
    have hr := mirabolicRowLocalization_eq_zero_of_theta v ρ p x (hθ p)
    exact Eq.mp (congrArg (fun y : Fin (n + 1) → Fv =>
      Coinvariants.mk (mirabolicRowCoinvariantTwist v ρ y) x = 0) hrow) hr

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
