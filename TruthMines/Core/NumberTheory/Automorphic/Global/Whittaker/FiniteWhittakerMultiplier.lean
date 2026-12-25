/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.IntrinsicHeckeBasic
public import TruthMines.Core.NumberTheory.Automorphic.Global.SmoothContragredient
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicStandardTest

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

open Matrix NumberField Topology Filter
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Spherical

namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

private def whittakerFunctional (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    cuspidalFunctionSubmodule n K →ₗ[ℂ] ℂ :=
  (LinearMap.proj 1).comp ((globalWhittakerFunctionSubmodule n K).subtype.comp
    (cuspidalWhittakerTransform n K))

private theorem whittakerFunctional_translate (φ : cuspidalFunctionSubmodule n K) (g : AdelicGL n K) :
    whittakerFunctional n K (cuspidalRightAction n K g φ) = globalWhittakerCoeff φ.val g := by
  change globalWhittakerCoeff (fun x=>φ.val (x*g)) 1=_
  rw [globalWhittakerCoeff_mulRight,one_mul]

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
    (x : V) (hx : x∈smoothVectorSpace (ρ.comp (placeGLEmbed (n+1) (.fin v)))) (f : Gn n F[v] → ℂ) (hf : Whittaker.IsMirabolicCompactTest v f) :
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
  have hsmooth : S≤smoothVectorSpace τ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨g,rfl⟩
    exact smoothVector_translate τ g hx
  let τS := τ.subrepresentation S hstable
  have hτS : IsSmooth (G := FinitePlaceGL (n + 1) v) (V := ↥S) τS := by
    intro w
    have he : {g : FinitePlaceGL (n + 1) v | τS g w = w} = {g | τ g w.val = w.val} := by
      ext g
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    rw [he]
    exact (isOpen_iff_mem_nhds.mpr fun g hg=>by
      have hnear : ∀ᶠ h in 𝓝 (1 : FinitePlaceGL (n+1) v), τ h w.val=w.val := hsmooth w.property
      have hc : Tendsto (fun h : FinitePlaceGL (n+1) v=>g⁻¹*h) (𝓝 g) (𝓝 1) := by
        have h := (continuous_const.mul continuous_id :
          Continuous fun h : FinitePlaceGL (n+1) v=>g⁻¹*h).continuousAt (x:=g)
        change Tendsto (fun h : FinitePlaceGL (n+1) v=>g⁻¹*h) (𝓝 g) (𝓝 (g⁻¹*g)) at h
        simpa only [inv_mul_cancel] using h
      filter_upwards [hc.eventually hnear] with h hh
      change τ h w.val=w.val
      calc
        _ = τ g (τ (g⁻¹*h) w.val) := by rw [←Module.End.mul_apply,←map_mul,mul_inv_cancel_left]
        _ = _ := by rw [hh]; exact hg)
  let xS : ↥S := ⟨x, Submodule.subset_span ⟨1, by
    change τ 1 x = x
    simp only [map_one, Module.End.one_apply]⟩⟩
  let T := {p : AdelicGL (n + 1) K // adelicGLEval (n + 1) (Place.fin v) p = 1}
  let l := (whittakerFunctional (n + 1) K).comp i
  let L : ↥S →ₗ[ℂ] (T → ℂ) :=
    LinearMap.pi fun p : T => l ∘ₗ ρ p.val ∘ₗ S.subtype
  have hcomm (g : FinitePlaceGL (n + 1) v) (p : T) : Commute (j g) p.val :=
    placeGLEmbed_commutes_of_eval_one (Place.fin v) p.val p.prop g
  have hL (u : Gn.N (n + 1) F[v]) (w : ↥S) :
      L (τS u.val w) =
        (Whittaker.upperUnipotentWhittakerCharacter v (n + 1) u).val • L w := by
    funext p
    change l (ρ p.val (ρ (j u.val) w.val)) = _ * l (ρ p.val w.val)
    rw [← Module.End.mul_apply, ← map_mul, (hcomm u.val p).symm.eq, map_mul,
      Module.End.mul_apply]
    change whittakerFunctional (n+1) K (i (ρ (j u.val) (ρ p.val w.val))) =
      (Whittaker.upperUnipotentWhittakerCharacter v (n+1) u).val *
        whittakerFunctional (n+1) K (i (ρ p.val w.val))
    rw [hi,whittakerFunctional_translate]
    let F := i (ρ p.val w.val)
    let U := placeUnipotentEmbed (n+1) (.fin v) u
    have h := globalWhittakerCoeff_unipotent_mul
      (fun z g=>F.property.left_invariant z.val g) U 1
    have hc := DFunLike.congr_fun (globalGenericChar_comp_placeUnipotentEmbed (n+1) v) u
    change globalGenericChar (n+1) K U=Whittaker.upperUnipotentWhittakerCharacter v (n+1) u at hc
    rw [hc,mul_one] at h
    exact h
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
  change whittakerFunctional (n + 1) K (i (ρ (j q.val * p) w.val)) =
    finiteWhittakerTestMultiplier v f q * whittakerFunctional (n + 1) K (i (ρ p x)) at h
  rwa [hi, hi, whittakerFunctional_translate, whittakerFunctional_translate] at h

end TruthMines.Core.NumberTheory.Automorphic.Global
