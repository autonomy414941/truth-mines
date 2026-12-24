/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Arith.Thesis.LocalUnitHaar
public import TruthMines.Core.NumberTheory.Arith.Thesis.Global
public import TruthMines.Core.NumberTheory.Arith.Adele.Ray
public import TruthMines.Core.NumberTheory.Arith.Place.Approx
import TruthMines.Core.NumberTheory.Arith.Place.RelativeLemmas
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.Topology.Algebra.Group.Units

/-! # Compact sublevels of the additive adelic height -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Arith

section
open NumberField IsDedekindDomain Set Filter Function
open scoped Classical Topology RestrictedProduct
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis

variable {K : Type*} [Field K] [NumberField K]

private theorem moduleCharacter_le_height (v : Place K) (x : Adele K) :
    v.moduleCharacter (x v) ≤ x.height :=
  calc
    _ ≤ max 1 (v.moduleCharacter (x v)) := le_max_right _ _
    _ = ∏ w ∈ ({v} : Finset (Place K)), max 1 (w.moduleCharacter (x w)) := by simp
    _ ≤ ∏ w ∈ insert v x.finite_height.toFinset, max 1 (w.moduleCharacter (x w)) :=
      Finset.prod_le_prod_of_subset_of_one_le₀ (by simp) (fun _ _ => by positivity)
        (fun _ _ _ => le_max_left _ _)
    _ = x.height :=
      (finprod_eq_prod_of_mulSupport_toFinset_subset _ x.finite_height
        (Finset.subset_insert _ _)).symm

private theorem norm_le_height (v : Place K) (x : Adele K) :
    ‖x v‖ ≤ x.height := by
  by_cases h : 1 ≤ ‖x v‖
  · exact (le_self_pow₀ h v.deg_pos.ne').trans (moduleCharacter_le_height v x)
  · exact (le_of_not_ge h).trans x.one_le_height

private theorem finitePlace_nonintegral_absNorm_le (v : FinPlace K) (x : Adele K)
    (hx : x (Place.fin v) ∉ (Place.fin v).subring) :
    (v.asIdeal.absNorm : ℝ) ≤ x.height := by
  have hn : 1 < ‖x (Place.fin v)‖ := lt_of_not_ge (fun h => hx ((Place.mem_subring_fin _ _).2 h))
  have hnz : x (Place.fin v) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hn
    norm_num at hn
  let a : (Place.fin v).Completionˣ := Units.mk0 (x (Place.fin v)) hnz
  have ho : v.ord a < 0 :=
    lt_of_not_ge fun h => (not_le_of_gt hn) ((v.ord_nonneg_iff a).1 h)
  have hq : 1 ≤ (v.asIdeal.absNorm : ℝ) := by
    rw [v.absNorm_eq, Nat.cast_pow]
    exact one_le_pow₀ (by exact_mod_cast v.resPrime.prop.one_lt.le)
  calc
    (v.asIdeal.absNorm : ℝ) = (v.asIdeal.absNorm : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ (v.asIdeal.absNorm : ℝ) ^ (-v.ord a) := zpow_le_zpow_right₀ hq (by omega)
    _ = (Place.fin v).moduleCharacter (x (Place.fin v)) :=
      (finitePlace_moduleCharacter_eq_zpow v a).symm
    _ ≤ x.height := moduleCharacter_le_height _ _

/-- The genuine product height on the additive adele ring has compact sublevel sets.
Only finite primes whose residue cardinalities do not exceed the height bound can
support a denominator. Use the actual restricted-product compact box. -/
theorem Adele.isCompact_height_le (B : ℝ) :
    IsCompact {x : Adele K | x.height ≤ B} := by
  let Sfin : Set (FinPlace K) := {v | v.asIdeal.absNorm ≤ ⌊B⌋₊}
  have hSfin : Sfin.Finite :=
    (Ideal.finite_setOfPred_absNorm_le ⌊B⌋₊).preimage
      HeightOneSpectrum.asIdeal_injective.injOn
  let S : Set (Place K) := range (Place.inf (K := K)) ∪ Place.fin '' Sfin
  have hS : S.Finite := (Set.finite_range _).union (hSfin.image _)
  let U (v : Place K) : Set v.Completion :=
    if v ∈ S then Metric.closedBall 0 B else v.subring
  have hU : ∀ v, IsCompact (U v) := by
    intro v
    dsimp [U]
    split_ifs with hv
    · exact isCompact_closedBall _ _
    · apply v.isCompact_subring
      intro hi
      cases v with
      | inf w => exact hv (Or.inl ⟨w, rfl⟩)
      | fin w => exact (Place.not_isInf_fin w) hi
  have hUb : ∀ᶠ v in cofinite, U v ⊆ (v.subring : Set _) := by
    have hc : Sᶜ ∈ (cofinite : Filter (Place K)) := Filter.mem_cofinite.2 (by simpa using hS)
    filter_upwards [hc] with v hv
    simp [U, show v ∉ S from hv]
  refine (Adele.isCompact_pi hU hUb).of_isClosed_subset
    (isClosed_le Adele.continuous_height continuous_const) ?_
  intro x hx
  apply (Adele.mem_pi x).2
  intro v
  dsimp [U]
  split_ifs with hv
  · exact Metric.mem_closedBall.2 (by simpa [dist_zero_right] using (norm_le_height v x).trans hx)
  · by_contra hn
    cases v with
    | inf w => exact hv (Or.inl ⟨w, rfl⟩)
    | fin w =>
      have h : (w.asIdeal.absNorm : ℝ) ≤ B :=
        (finitePlace_nonintegral_absNorm_le w x hn).trans hx
      have hB : 0 ≤ B := (norm_nonneg (x (Place.fin w))).trans ((norm_le_height _ x).trans hx)
      exact hv (Or.inr ⟨w, (Nat.le_floor_iff hB).2 h, rfl⟩)

private theorem max_inv_eq_mul_inv (a : ℝ) (ha : 0 < a) :
    max 1 a⁻¹ = max 1 a * a⁻¹ := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, max_eq_left (inv_le_one_of_one_le₀ h), mul_inv_cancel₀ ha.ne']
  · rw [max_eq_left h, max_eq_right ((one_le_inv₀ ha).2 h), one_mul]

/-- Inversion changes the genuine idelic height by precisely the inverse global modulus. -/
theorem Idele.toAdele_inv_height (t : Idele K) :
    (Idele.toAdele t⁻¹).height =
      (Idele.toAdele t).height * (Idele.moduleCharacter t)⁻¹ := by
  unfold Adele.height
  simp only [Idele.toAdele_apply]
  have he (v : Place K) : t⁻¹ v = (t v)⁻¹ := map_inv (Idele.eval v) t
  simp_rw [he, Units.val_inv_eq_inv_val, map_inv₀]
  calc
    (∏ᶠ v : Place K, max 1 (v.moduleCharacter (t v))⁻¹) =
        ∏ᶠ v : Place K, max 1 (v.moduleCharacter (t v)) * (v.moduleCharacter (t v))⁻¹ := by
      congr 1
      funext v
      exact max_inv_eq_mul_inv _ (v.moduleCharacter_pos (t v))
    _ = (∏ᶠ v : Place K, max 1 (v.moduleCharacter (t v))) *
        (∏ᶠ v : Place K, (v.moduleCharacter (t v))⁻¹) :=
      finprod_mul_distrib (Idele.toAdele t).finite_height t.finite_moduleCharacter.fun_inv
    _ = _ := by rw [finprod_inv_distrib, Idele.moduleCharacter_def]
end

end TruthMines.Core.NumberTheory.Arith
