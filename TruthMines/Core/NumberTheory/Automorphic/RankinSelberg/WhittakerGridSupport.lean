/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.WhittakerGrid
public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicGeometry

/-! # The actual Whittaker and row-test support in chamber coordinates -/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Matrix Filter NumberField Topology Representation
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open Finset

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K)

local notation "Fv" => Place.Completion (Place.fin v)

/-- A simple-root transvection lies in the true crossing block. -/
private noncomputable def crossingRoot {n : ℕ} (i : Fin n) (x : Fv) :
    (maximalParabolicPattern (n+1) (i.val+1)).grp Fv := by
  have hi : i.castSucc ≠ i.succ := by
    intro he
    have h := congrArg Fin.val he
    simp at h
  refine ⟨GeneralLinearGroup.transvection i.castSucc i.succ hi x, ?_⟩
  intro a b hab
  change Matrix.transvection i.castSucc i.succ x a b = _
  have hn : ¬(i.castSucc = a ∧ i.succ = b) := by
    rintro ⟨rfl, rfl⟩
    exact hab ((maximalParabolicPattern_lt _ _).2 (by simp))
  simp [Matrix.transvection, hn]

/-- A genuine Whittaker coefficient vanishes when a simple-root ratio
is sufficiently large, with all other torus coordinates unrestricted.
The cutoff depends on the vector, not on the torus point. -/
theorem exists_whittaker_simpleRatio_bound {n : ℕ} (i : Fin n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (hρ : IsSmooth ρ)
    (ell : V →ₗ[ℂ] ℂ)
    (χ : Gn.N (n+1) Fv →* ℂˣ)
    (hχ : ∀ u, Whittaker.upperUnipotentWhittakerCharacter v (n+1) u ≠ 1 → χ u ≠ 1)
    (hcov : ∀ u w, ell (ρ u.val w) = (χ u).val * ell w) (w : V) :
    ∃ B : ℝ, 0 < B ∧ ∀ d : Fin (n+1) → Fvˣ,
      B < ‖(d i.castSucc / d i.succ).val‖ →
      ell (ρ (Gn.diag d) w) = 0 := by
  let t : Fv → FinitePlaceGL (n+1) v := fun x => (crossingRoot v i x).val
  have hi : i.castSucc ≠ i.succ := fun h => by simpa using congrArg Fin.val h
  have ht : Continuous t := Intertwining.transvection_continuous hi
  have ht0 : t 0 = 1 := by
    apply Units.ext
    exact Matrix.transvection_zero _ _
  have h0 : (0 : Fv) ∈ t ⁻¹' (ρ.stabilizer w : Set (FinitePlaceGL (n+1) v)) := by
    rw [Set.mem_preimage, ht0]
    exact Subgroup.one_mem _
  obtain ⟨δ, hδ, hsmall⟩ := Metric.mem_nhds_iff.1
    (((hρ w).preimage ht).mem_nhds h0)
  obtain ⟨x, hx⟩ := Whittaker.StandardCharacter.finitePlace_psi_nontrivial v
  refine ⟨(‖x‖+1)/δ, by positivity, fun d hd => ?_⟩
  let c : Fv := (d i.castSucc / d i.succ).val
  have hc : c ≠ 0 := Units.ne_zero _
  let u := crossingRoot v i (x / c)
  have hu : ρ u.val w = w := by
    apply hsmall
    rw [Metric.mem_ball, dist_zero_right, norm_div]
    exact (div_lt_iff₀ (norm_pos_iff.mpr hc)).2
      (lt_trans (lt_add_of_pos_right _ zero_lt_one) (by simpa [c, mul_comm] using (div_lt_iff₀ hδ).1 hd))
  let U := maximalParabolicRadicalInclusion Fv (conjugatedRadical v i d u)
  have hU : Whittaker.upperUnipotentWhittakerCharacter v (n+1) U ≠ 1 := by
    intro he
    have hev := congrArg Units.val he
    change (Whittaker.upperUnipotentWhittakerCharacter v (n+1)
      (maximalParabolicRadicalInclusion Fv (conjugatedRadical v i d u))).val = 1 at hev
    rw [finitePlace_character_diag_conj_radical] at hev
    have huval : u.val i.castSucc i.succ = x / c := by
      change Matrix.transvection i.castSucc i.succ (x / c) i.castSucc i.succ = _
      simp [Matrix.transvection, hi]
    have hh : c * (x / c) = x := by field_simp
    rw [huval, show (d i.castSucc / d i.succ).val = c from rfl, hh] at hev
    exact hx hev
  have hχU : (χ U).val ≠ 1 := fun he => hχ U hU (Units.ext he)
  have hmul : Gn.diag d * u.val = U.val * Gn.diag d := by
    change _ = (Gn.diag d * u.val * (Gn.diag d)⁻¹) * Gn.diag d
    simp [mul_assoc]
  have he : ell (ρ (Gn.diag d) w) = (χ U).val * ell (ρ (Gn.diag d) w) := by
    conv_lhs => rw [← hu, ← Module.End.mul_apply, ← map_mul, hmul, map_mul,
      Module.End.mul_apply, hcov]
  by_contra hn
  have hh := mul_right_cancel₀ hn (show (χ U).val * ell (ρ (Gn.diag d) w) =
    1 * ell (ρ (Gn.diag d) w) by simpa using he.symm)
  exact hχU hh

/-- The simple-root support can be written as a lower bound on the
integer chamber coordinate, by the true uniformizer topology. -/
theorem exists_whittaker_chamber_lowerBound {n : ℕ} (i : Fin n)
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (FinitePlaceGL (n+1) v) V) (hρ : IsSmooth ρ)
    (ell : V →ₗ[ℂ] ℂ)
    (χ : Gn.N (n+1) Fv →* ℂˣ)
    (hχ : ∀ u, Whittaker.upperUnipotentWhittakerCharacter v (n+1) u ≠ 1 → χ u ≠ 1)
    (hcov : ∀ u w, ell (ρ u.val w) = (χ u).val * ell w) (w : V) :
    ∃ L : ℤ, ∀ b : Fin (n+1) → ℤ, b i.castSucc < L →
      ell (ρ (Gn.diag (chamberCoordinates v b)) w) = 0 := by
  obtain ⟨B, hB, hbound⟩ := exists_whittaker_simpleRatio_bound v i ρ hρ ell χ hχ hcov w
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B v.one_lt_step
  refine ⟨-(N : ℤ), fun b hb => ?_⟩
  apply hbound
  rw [chamberCoordinates_simpleRatio, Units.val_zpow_eq_zpow_val, norm_zpow]
  have hπ : ‖(v.uniformizer : Fv)‖ = v.step⁻¹ := by
    simpa only [v.ord_uniformizer, _root_.zpow_neg_one] using v.norm_eq v.uniformizer
  rw [hπ, _root_.inv_zpow, ← _root_.zpow_neg]
  apply hN.trans_le
  rw [← zpow_natCast]
  exact (zpow_right_mono₀ v.one_lt_step.le) (show (N : ℤ) ≤ -b i.castSucc by omega)

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
