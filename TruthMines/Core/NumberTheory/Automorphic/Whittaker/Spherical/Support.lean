module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical.Conductor

/-!
# Support of the genuine spherical Whittaker function

Left Whittaker covariance and right hyperspecial invariance force
vanishing on non-dominant diagonal powers.
-/

@[expose] public section

open Matrix Set Topology Filter Representation
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Genericity

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (v : FinPlace K)
variable (α : Fin n → ℂˣ)
local notation "Fv" => Place.Completion (Place.fin v)
local notation "π" => (v.uniformizer : Fv)
local notation "Gv" => FinitePlaceGL n v
local notation "Kv" => finitePlaceIntegralSubgroup n v
local notation "Nv" => inversionUnipotent Fv (Fin.revPerm (n := n))

def sphericalWhittaker (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) (g : Gv) : ℂ :=
  whittakerFunctional v α ψ hψ
    (unramifiedPrincipalSeries v α g (normalizedSphericalVector v α).val)

theorem sphericalWhittaker_left (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) (u : Nv) (g : Gv) :
    sphericalWhittaker v α ψ hψ (u.val * g) =
      (ψ u : ℂ) * sphericalWhittaker v α ψ hψ g := by
  unfold sphericalWhittaker
  rw [map_mul]
  exact whittakerFunctional_covariant v α ψ hψ u _

theorem sphericalWhittaker_right (ψ : Nv →* ℂˣ) (hψ : SmoothGeneric ψ) (u : Kv) (g : Gv) :
    sphericalWhittaker v α ψ hψ (g * u.val) = sphericalWhittaker v α ψ hψ g := by
  unfold sphericalWhittaker
  rw [map_mul]
  change whittakerFunctional v α ψ hψ
    (unramifiedPrincipalSeries v α g
      (unramifiedPrincipalSeries v α u.val (normalizedSphericalVector v α).val)) = _
  have hu := (normalizedSphericalVector v α).prop u
  change unramifiedPrincipalSeries v α u.val (normalizedSphericalVector v α).val =
    (normalizedSphericalVector v α).val at hu
  rw [hu]

def torusDiagonal (m : Fin n → ℤ) : Gv :=
  Gn.diag (fun i => v.uniformizer ^ m i)

private theorem diagonal_conjugate_transvection {F : Type*} [Field F]
    (a : Fin n → Fˣ) {i j : Fin n} (h : i ≠ j) (x : F) :
    Gn.diag a * GeneralLinearGroup.transvection i j h x * (Gn.diag a)⁻¹ =
      GeneralLinearGroup.transvection i j h ((a i / a j).val*x) := by
  apply Units.ext
  ext r s
  rw [Gn.diag_conj]
  change (a r / a s).val * Matrix.transvection i j x r s =
    Matrix.transvection i j ((a i / a j).val*x) r s
  by_cases hrs : r = s
  · subst s
    have hne : ¬(i = r ∧ j = r) := fun he => h (he.1.trans he.2.symm)
    simp [Matrix.transvection,hne]
  · by_cases he : i = r ∧ j = s
    · obtain ⟨rfl,rfl⟩ := he
      simp [Matrix.transvection,hrs]
    · simp [Matrix.transvection,Matrix.one_apply_ne hrs,he]

theorem torusDiagonal_conj_upperRoot (m : Fin n → ℤ) {i j : Fin n} (h : i < j) (x : Fv) :
    (torusDiagonal v m)⁻¹ * (upperUnipotentRoot h x).val * torusDiagonal v m =
      (upperUnipotentRoot h (π ^ (m j - m i) * x)).val := by
  let a : Fin n → Fvˣ := fun k => v.uniformizer ^ m k
  change (Gn.diag a)⁻¹ * GeneralLinearGroup.transvection i j h.ne x * Gn.diag a =
    GeneralLinearGroup.transvection i j h.ne (π ^ (m j-m i) * x)
  have he : ((a⁻¹ i / a⁻¹ j : Fvˣ)).val = π ^ (m j-m i) := by
    change ((a i)⁻¹ / (a j)⁻¹ : Fvˣ).val = _
    rw [inv_div_inv]
    change (v.uniformizer ^ m j / v.uniformizer ^ m i).val = _
    rw [div_eq_mul_inv,← _root_.zpow_sub,Units.val_zpow_eq_zpow_val]
  rw [← map_inv]
  have hr : Gn.diag a = (Gn.diag a⁻¹)⁻¹ := by rw [← map_inv,inv_inv]
  rw [hr,diagonal_conjugate_transvection a⁻¹ h.ne x,he]

/-- Adjacent dominance obstruction on the actual spherical Whittaker function. -/
theorem sphericalWhittaker_torus_eq_zero_of_adjacent_ascent (ψ : Nv →* ℂˣ)
    (hψ : IsConductorZero v ψ) (m : Fin n → ℤ)
    {i j : Fin n} (hij : IsSimpleRoot i j) (hm : m i < m j) :
    sphericalWhittaker v α ψ hψ.smoothGeneric (torusDiagonal v m) = 0 := by
  obtain ⟨x,hx,hne⟩ := hψ.simple_witness i j hij
  let d := torusDiagonal v m
  let u := upperUnipotentRoot hij.lt x
  have hn : ‖π ^ (m j-m i) * x‖ ≤ 1 := by
    have hπ : ‖π‖ = v.step⁻¹ := by
      simpa only [v.ord_uniformizer,_root_.zpow_neg_one] using v.norm_eq v.uniformizer
    have hstep : 0 < v.step := lt_trans zero_lt_one v.one_lt_step
    rw [norm_mul,norm_zpow,hπ]
    have hp := zpow_le_zpow_right_of_le_one₀ (a := v.step⁻¹) (inv_pos.mpr hstep)
      (inv_le_one_of_one_le₀ v.one_lt_step.le) (show (1 : ℤ) ≤ m j - m i from by omega)
    rw [zpow_one] at hp
    exact (mul_le_mul hp hx (norm_nonneg _) (inv_nonneg.mpr hstep.le)).trans_eq
      (inv_mul_cancel₀ hstep.ne')
  have hk : d⁻¹ * u.val * d ∈ Kv := by
    rw [torusDiagonal_conj_upperRoot v m hij.lt x]
    exact transvection_mem_integralSubgroup (Place.subring (Place.fin v)) hij.lt.ne
      (Local.mem_integers.mpr hn)
  let k : Kv := ⟨_,hk⟩
  have he : u.val * d = d*k.val := by
    change u.val*d = d*(d⁻¹*u.val*d)
    group
  have hp := sphericalWhittaker_left v α ψ hψ.smoothGeneric u d
  rw [he,sphericalWhittaker_right] at hp
  by_contra hz
  have hp' : (ψ u : ℂ) = 1 := mul_right_cancel₀ hz (hp.symm.trans (one_mul _).symm)
  exact hne (Units.ext hp')

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
