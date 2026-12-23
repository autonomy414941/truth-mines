module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries
public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.IwasawaOrbitGeometry

/-! Conductor-zero characters and spherical Whittaker support. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

section

open Matrix Set Topology Filter


open LinearAlgebra.GeneralLinear Arith Arith.Thesis Intertwining Whittaker.Exhaustion
open Whittaker.Genericity Whittaker.StandardCharacter

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "π" => (v.uniformizer : Fv)
local notation "L" => Fin.revPerm (n := n)
local notation "Nv" => inversionUnipotent Fv L

private theorem conductorScaleData (a : Fvˣ)
    (h : Place.dualBall (Place.fin v) = Metric.closedBall 0 ‖(a : Fv)‖) :
    (∀ y : Fv, ‖y‖ ≤ 1 → (Place.fin v).psi ((a : Fv)*y) = 1) ∧
      ∃ x : Fv, ‖x‖ ≤ v.step ∧ (Place.fin v).psi ((a : Fv)*x) ≠ 1 := by
  have ha : (a : Fv) ∈ Place.dualBall (Place.fin v) := by rw [h]; simp
  have hnot : (a : Fv)*π⁻¹ ∉ Place.dualBall (Place.fin v) := by
    rw [h,Metric.mem_closedBall,dist_zero_right,norm_mul,norm_inv,uniformizer_norm,inv_inv]
    exact (lt_mul_of_one_lt_right (norm_pos_iff.mpr a.ne_zero) v.one_lt_step).not_ge
  obtain ⟨y,hy,hne⟩ : ∃ y : Fv, ‖y‖ ≤ 1 ∧ (Place.fin v).psi (((a : Fv)*π⁻¹)*y) ≠ 1 := by
    by_contra! H
    exact hnot H
  refine ⟨ha,π⁻¹*y,?_,by simpa only [mul_assoc] using hne⟩
  rw [norm_mul,norm_inv,uniformizer_norm,inv_inv]
  exact mul_le_of_le_one_right v.step_pos.le hy

/-- Rescale the arithmetic character on the abelianized coordinate. -/
def conductorScaledCharacter (a : Fvˣ) : Nv →* ℂˣ :=
  genericCharacterOfAddChar v ((Place.fin v).psi.mulShift (a : Fv))
    (fun x => (Place.fin v).psi_ne_zero ((a : Fv)*x))

/-- Conductor zero: the generic character is trivial on the integral
unipotent and is nontrivial at the next level on each simple-root group. -/
structure IsConductorZero (ψ : Nv →* ℂˣ) : Prop where
  smoothGeneric : SmoothGeneric ψ
  trivial_integral : ∀ u ∈ inversionUnipotentIntegers v L, ψ u = 1
  simple_witness : ∀ i j : Fin n, ∀ h : IsSimpleRoot i j,
    ∃ x : Fv, ‖x‖ ≤ v.step ∧ ψ (upperUnipotentRoot h.lt x) ≠ 1

theorem simpleRootSum_integral (u : Nv) (hu : u ∈ inversionUnipotentIntegers v L) :
    ‖simpleRootSum u‖ ≤ 1 := by
  have hentries := ((integral_longest_iff v u).mp hu).1
  apply Local.mem_integers.mp
  unfold simpleRootSum
  exact (Place.fin v).subring.sum_mem (fun a _ => hentries a.1 a.2)

theorem conductorScaledCharacter_isConductorZero (a : Fvˣ)
    (ha : Place.dualBall (Place.fin v) = Metric.closedBall 0 ‖(a : Fv)‖) :
    IsConductorZero v (conductorScaledCharacter (n := n) v a) := by
  obtain ⟨hk,x,hx,hux⟩ := conductorScaleData v a ha
  let ψ := conductorScaledCharacter (n := n) v a
  have hsim (i j : Fin n) (h : IsSimpleRoot i j) :
      ψ (upperUnipotentRoot h.lt x) ≠ 1 := by
    intro he
    have hval := congrArg Units.val he
    change (Place.fin v).psi ((a : Fv)*simpleRootSum (upperUnipotentRoot h.lt x)) = 1 at hval
    rw [simpleRootSum_root h x] at hval
    exact hux hval
  refine ⟨⟨?_,fun i j h => ⟨x,hsim i j h⟩⟩,?_,fun i j h => ⟨x,hx,hsim i j h⟩⟩
  · apply genericCharacterOfAddChar_openKernel
    exact ((Place.locallyConstant_psi_fin v).isClopen_fiber 1).2.preimage
      (continuous_const.mul continuous_id)
  · intro u hu
    exact Units.ext (hk _ (simpleRootSum_integral v u hu))

theorem exists_conductorZero_character : ∃ ψ : Nv →* ℂˣ, IsConductorZero v ψ := by
  obtain ⟨a,ha⟩ := Place.exists_dual_radius v
  exact ⟨_,conductorScaledCharacter_isConductorZero v a ha⟩

/-- The arithmetic Whittaker character has conductor zero cofinitely. -/
theorem eventually_standardGenericCharacter_conductorZero :
    ∀ᶠ w : FinPlace K in Filter.cofinite,
      IsConductorZero w (standardGenericCharacter (n := n) w) := by
  filter_upwards [Place.eventually_dualBall (K := K)] with w hw
  have he : conductorScaledCharacter (n := n) w 1 = standardGenericCharacter w :=
    MonoidHom.ext (fun u => Units.ext (by simp [conductorScaledCharacter, standardGenericCharacter, genericCharacterOfAddChar]))
  rw [← he]
  exact conductorScaledCharacter_isConductorZero w 1 (by simpa using hw)

end

section

open Matrix Set Topology Filter Representation


open RankinSelberg

open LinearAlgebra.GeneralLinear Arith Intertwining Whittaker.Genericity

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
    (iwasawaDiagonal v m)⁻¹ * (upperUnipotentRoot h x).val * iwasawaDiagonal v m =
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
    sphericalWhittaker v α ψ hψ.smoothGeneric (iwasawaDiagonal v m) = 0 := by
  obtain ⟨x,hx,hne⟩ := hψ.simple_witness i j hij
  let d := iwasawaDiagonal v m
  let u := upperUnipotentRoot hij.lt x
  have hn : ‖π ^ (m j-m i) * x‖ ≤ 1 := by
    have hstep : 0 < v.step := lt_trans zero_lt_one v.one_lt_step
    rw [norm_mul,norm_zpow,Whittaker.Exhaustion.uniformizer_norm v]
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

end

end Spherical
