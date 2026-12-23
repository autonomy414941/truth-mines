/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.WhittakerFunctional

/-!
# A finite-place Whittaker test preserved under all other translations

Apply the genuine compact-test theorem to the simultaneous linear evaluation
on the adelic elements with identity in the selected place. The realizing
vector stays in the span of the local translates of the original vector.
In particular no choice of a Whittaker functional after another place has
acted, and no restricted tensor factorization, is required for this step.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Matrix NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem commute_placeGLEmbed_of_adelicGLEval_eq_one (v : Place K)
    (g : PlaceGL n v) (p : AdelicGL n K) (hp : adelicGLEval n v p = 1) :
    Commute (placeGLEmbed n v g) p := by
  classical
  change placeGLEmbed n v g * p = p * placeGLEmbed n v g
  apply (adelicGLRestrictedProductEquiv n K).injective
  apply Subtype.ext
  funext w
  change adelicGLEval n w (placeGLEmbed n v g * p) =
    adelicGLEval n w (p * placeGLEmbed n v g)
  by_cases he : w = v
  · subst w
    simp only [map_mul, hp, mul_one, one_mul]
  · simp only [map_mul, adelicGLEval_placeGLEmbed_ne n he, one_mul, mul_one]

local notation "F[" v "]" => Place.Completion (Place.fin v)

/-- Extend the Levi test by the last-column character on the actual mirabolic. -/
def finiteWhittakerTestMultiplier (v : FinPlace K) (f : Gn n F[v] → ℂ)
    (p : mirabolicSubgroup (n + 1) F[v]) : ℂ :=
  (Whittaker.upperUnipotentWhittakerCharacter v (n + 1)
    (Whittaker.mirabolicColumnUnipotent n F[v]
      (Multiplicative.ofAdd (Whittaker.mirabolic_eq_column_mul_levi p).choose))).val *
    f (Whittaker.mirabolicTopLeft p)

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The chosen finite-place factor works simultaneously after translation by
every adelic element with identity in that place. The construction preserves
all other-place conditions which are linear and stable under local translation. -/
theorem exists_finiteWhittakerMultiplier_in_orbitSpan
    (v : FinPlace K) (ρ : Representation ℂ (AdelicGL (n + 1) K) V)
    (i : V →ₗ[ℂ] cuspidalFunctionSubmodule (n + 1) K)
    (hi : ∀ g w, i (ρ g w) = cuspidalRightAction (n + 1) K g (i w))
    (hρ : IsSmooth (ρ.comp (placeGLEmbed (n + 1) (Place.fin v))))
    (x : V) (f : Gn n F[v] → ℂ) (hf : Whittaker.IsMirabolicCompactTest v f) :
    ∃ w ∈ Submodule.span ℂ (Set.range fun g : FinitePlaceGL (n + 1) v =>
        ρ (placeGLEmbed (n + 1) (Place.fin v) g) x),
      ∀ (q : mirabolicSubgroup (n + 1) F[v]) (p : AdelicGL (n + 1) K),
        adelicGLEval (n + 1) (Place.fin v) p = 1 →
        globalWhittakerCoeff (i w).val (placeGLEmbed (n + 1) (Place.fin v) q.val * p) =
          finiteWhittakerTestMultiplier v f q * globalWhittakerCoeff (i x).val p := by
  let j := placeGLEmbed (n + 1) (Place.fin v)
  let τ : Representation ℂ (FinitePlaceGL (n + 1) v) V := ρ.comp j
  let S := Submodule.span ℂ (Set.range fun g : FinitePlaceGL (n + 1) v => τ g x)
  have hstable (g : FinitePlaceGL (n + 1) v) : S ≤ S.comap (τ g) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨h, rfl⟩
    change τ g (τ h x) ∈ S
    apply Submodule.subset_span
    refine ⟨g * h, ?_⟩
    change τ (g * h) x = τ g (τ h x)
    rw [map_mul]
    rfl
  let τS := τ.subrepresentation S hstable
  have hτS : IsSmooth (G := FinitePlaceGL (n + 1) v) (V := ↥S) τS := by
    intro w
    have he : {g : FinitePlaceGL (n + 1) v | τS g w = w} = {g | τ g w.val = w.val} := by
      ext g
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [he]
    exact hρ w.val
  let xS : ↥S := ⟨x, Submodule.subset_span ⟨1, by
    change τ 1 x = x
    simp only [map_one, Module.End.one_apply]⟩⟩
  let T := {p : AdelicGL (n + 1) K // adelicGLEval (n + 1) (Place.fin v) p = 1}
  let l := (globalWhittakerLinear (n + 1) K).comp i
  let L : ↥S →ₗ[ℂ] (T → ℂ) :=
    LinearMap.pi fun p : T => l ∘ₗ ρ p.val ∘ₗ S.subtype
  have hcomm (g : FinitePlaceGL (n + 1) v) (p : T) : Commute (j g) p.val :=
    commute_placeGLEmbed_of_adelicGLEval_eq_one (Place.fin v) g p.val p.prop
  have hL (u : Gn.N (n + 1) F[v]) (w : ↥S) :
      L (τS u.val w) =
        (Whittaker.upperUnipotentWhittakerCharacter v (n + 1) u).val • L w := by
    funext p
    change l (ρ p.val (ρ (j u.val) w.val)) = _ * l (ρ p.val w.val)
    rw [← Module.End.mul_apply, ← map_mul, (hcomm u.val p).symm.eq, map_mul,
      Module.End.mul_apply]
    exact globalWhittakerLinear_finite_covariant v ρ i hi u (ρ p.val w.val)
  obtain ⟨w, hw⟩ := Whittaker.exists_compact_whittaker_test_smul v τS hτS L hL xS f hf
  refine ⟨w.val, w.prop, fun q p hp => ?_⟩
  let b := (Whittaker.mirabolic_eq_column_mul_levi q).choose
  let c := Whittaker.mirabolicColumnUnipotent n F[v] (Multiplicative.ofAdd b)
  let A := Whittaker.mirabolicTopLeft q
  have hq : q.val = c.val * (Whittaker.mirabolicLevi n F[v] A).val :=
    congrArg Subtype.val (Whittaker.mirabolic_eq_column_mul_levi q).choose_spec
  have he : L (τS q.val w) = finiteWhittakerTestMultiplier v f q • L xS := by
    rw [hq, map_mul, Module.End.mul_apply, hL, hw, smul_smul]
    rfl
  have h := congrFun he (⟨p, hp⟩ : T)
  change l (ρ p (ρ (j q.val) w.val)) =
    finiteWhittakerTestMultiplier v f q * l (ρ p x) at h
  rw [← Module.End.mul_apply, ← map_mul, (hcomm q.val (⟨p, hp⟩ : T)).symm.eq] at h
  change globalWhittakerLinear (n + 1) K (i (ρ (j q.val * p) w.val)) =
    finiteWhittakerTestMultiplier v f q * globalWhittakerLinear (n + 1) K (i (ρ p x)) at h
  rwa [hi, hi, globalWhittakerLinear_translate, globalWhittakerLinear_translate] at h

end TruthMines.Core.NumberTheory.Automorphic.Global
