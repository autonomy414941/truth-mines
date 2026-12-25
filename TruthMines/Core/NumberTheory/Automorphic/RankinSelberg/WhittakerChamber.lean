/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.ParabolicPattern
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.PositiveJacquetShift
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.SimpleRootCoordinates

/-!
# A simple-root chamber coordinate for local Whittaker functions

On the unipotent radical of a maximal parabolic, only its crossing simple
root contributes to the adopted standard Whittaker character.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix NumberField Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith

/-- All other simple-root entries vanish in the maximal-parabolic radical. -/
theorem globalSimpleRootSum_on_maximalParabolicRadical {n : ℕ} {R : Type*} [CommRing R]
    (i : Fin n) (u : (maximalParabolicPattern (n + 1) (i.val + 1)).grp R) :
    globalSimpleRootSum (maximalParabolicRadicalInclusion R u) =
      u.val i.castSucc i.succ := by
  rw [globalSimpleRootSum_succ]
  rw [Finset.sum_eq_single i]
  · rfl
  · intro j _ hji
    have hout : ¬(maximalParabolicPattern (n + 1) (i.val + 1)).lt j.castSucc j.succ := by
      rw [maximalParabolicPattern_lt]
      intro h
      apply hji
      apply Fin.ext
      change j.val < i.val + 1 ∧ i.val + 1 ≤ j.val + 1 at h
      omega
    change u.val j.castSucc j.succ = _
    rw [u.property hout]
    apply Matrix.one_apply_ne
    intro e
    have he : j.val = j.val + 1 := congrArg Fin.val e
    omega
  · simp

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- Diagonal conjugation on the same actual maximal-parabolic radical. -/
noncomputable def conjugatedRadical {n : ℕ} (i : Fin n)
    (a : Fin (n + 1) → Fvˣ)
    (u : (maximalParabolicPattern (n + 1) (i.val + 1)).grp Fv) :
    (maximalParabolicPattern (n + 1) (i.val + 1)).grp Fv :=
  ⟨Gn.diag a * u.val * (Gn.diag a)⁻¹, diag_conj_mem_maximalParabolicRadical a u⟩

/-- The actual finite-place character on a diagonally conjugated radical
is the additive character at the coordinate scaled by the simple ratio. -/
theorem finitePlace_character_diag_conj_radical {n : ℕ} (i : Fin n)
    (a : Fin (n + 1) → Fvˣ)
    (u : (maximalParabolicPattern (n + 1) (i.val + 1)).grp Fv) :
    (Whittaker.upperUnipotentWhittakerCharacter v (n + 1)
      (maximalParabolicRadicalInclusion Fv (conjugatedRadical v i a u))).val =
      (Place.fin v).psi ((a i.castSucc / a i.succ).val * u.val i.castSucc i.succ) := by
  rw [Whittaker.upperUnipotentWhittakerCharacter_apply,
    globalSimpleRootSum_on_maximalParabolicRadical]
  simp only [conjugatedRadical, Gn.diag_conj]

/-- Every fixed radical element is invisible to the contracted finite-place
Whittaker character in a sufficiently deep chamber, uniformly in all
other diagonal ratios. -/
theorem finitePlace_character_diag_conj_radical_eq_one {n : ℕ} (i : Fin n)
    (u : (maximalParabolicPattern (n + 1) (i.val + 1)).grp Fv) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ a : Fin (n + 1) → Fvˣ, ‖(a i.castSucc / a i.succ).val‖ ≤ ε →
      (Whittaker.upperUnipotentWhittakerCharacter v (n + 1)
        (maximalParabolicRadicalInclusion Fv (conjugatedRadical v i a u))).val = 1 := by
  let B := ‖u.val i.castSucc i.succ‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B⁻¹, inv_pos.mpr hB, fun a ha => ?_⟩
  rw [finitePlace_character_diag_conj_radical]
  apply Place.psi_fin_eq_one
  rw [norm_mul]
  calc
    _ ≤ B⁻¹ * ‖u.val i.castSucc i.succ‖ := mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    _ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (inv_nonneg.mpr hB.le)
    _ = 1 := inv_mul_cancel₀ hB.ne'


/-- These actual Whittaker evaluations eventually kill the ordinary
coinvariant relations when the selected simple-root ratio tends to zero.
This applies to the standard character and its inverse. -/
theorem eventually_eval_eq_of_radical {A : Type*} (L : Filter A) {n : ℕ} (i : Fin n)
    (a : A → Fin (n + 1) → Fvˣ)
    (ha : Filter.Tendsto (fun x => ‖(a x i.castSucc / a x i.succ).val‖) L (𝓝 (0 : ℝ)))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL (n + 1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (χ : Gn.N (n + 1) Fv →* ℂˣ)
    (hχ : ∀ u, Whittaker.upperUnipotentWhittakerCharacter v (n + 1) u = 1 → χ u = 1)
    (hcov : ∀ u : Gn.N (n + 1) Fv, ∀ w : V,
      ell (ρ u.val w) = (χ u).val * ell w)
    (u : (maximalParabolicPattern (n + 1) (i.val + 1)).grp Fv) (w : V) :
    ∀ᶠ x in L, ell (ρ (Gn.diag (a x)) (ρ u.val w)) = ell (ρ (Gn.diag (a x)) w) := by
  obtain ⟨ε, hε, hu⟩ := finitePlace_character_diag_conj_radical_eq_one v i u
  have hsmall : ∀ᶠ x in L, ‖(a x i.castSucc / a x i.succ).val‖ < ε :=
    ha.eventually_lt_const hε
  filter_upwards [hsmall] with x hx
  let c := maximalParabolicRadicalInclusion Fv (conjugatedRadical v i (a x) u)
  have hmul : Gn.diag (a x) * u.val = c.val * Gn.diag (a x) := by
    change _ = (Gn.diag (a x) * u.val * (Gn.diag (a x))⁻¹) * Gn.diag (a x)
    simp [mul_assoc]
  have hc : χ c = 1 := hχ c (Units.ext (hu (a x) hx.le))
  rw [← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply,
    hcov, hc, Units.val_one, one_mul]

/-- A Jacquet annihilator gives a genuine standard (or inverse-standard)
Whittaker recurrence in the selected simple-root direction. -/
theorem eventually_aeval_whittaker_eq_zero {A : Type*} (L : Filter A) {n : ℕ} (i : Fin n)
    (a : A → Fin (n + 1) → Fvˣ)
    (ha : Filter.Tendsto (fun x => ‖(a x i.castSucc / a x i.succ).val‖) L (𝓝 (0 : ℝ)))
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL (n + 1) v) V) (ell : V →ₗ[ℂ] ℂ)
    (χ : Gn.N (n + 1) Fv →* ℂˣ)
    (hχ : ∀ u, Whittaker.upperUnipotentWhittakerCharacter v (n + 1) u = 1 → χ u = 1)
    (hcov : ∀ u : Gn.N (n + 1) Fv, ∀ w : V,
      ell (ρ u.val w) = (χ u).val * ell w)
    (t : FinitePlaceGL (n + 1) v)
    (ht : ∀ u : (maximalParabolicPattern (n + 1) (i.val + 1)).grp Fv,
      t * u.val * t⁻¹ ∈ (maximalParabolicPattern (n + 1) (i.val + 1)).grp Fv)
    (p : Polynomial ℂ)
    (hp : Polynomial.aeval
      (jacquetShift ρ ((maximalParabolicPattern (n + 1) (i.val + 1)).grp Fv) t ht) p = 0)
    (w : V) :
    ∀ᶠ x in L, ell (ρ (Gn.diag (a x)) (Polynomial.aeval (ρ t) p w)) = 0 :=
  eventually_aeval_zero_of_jacquetShift_aeval_zero L ρ _ (fun x => ell ∘ₗ ρ (Gn.diag (a x)))
    (eventually_eval_eq_of_radical v L i a ha ρ ell χ hχ hcov) t ht p hp w

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
