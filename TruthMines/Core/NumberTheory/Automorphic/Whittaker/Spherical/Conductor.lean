module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries

/-! # Conductor -/

@[expose] public section

open Matrix Set Topology Filter

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

open LinearAlgebra.GeneralLinear Arith Arith.Thesis Intertwining Whittaker.Exhaustion
open Whittaker.Genericity Whittaker.StandardCharacter

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "π" => (v.uniformizer : Fv)
local notation "L" => Fin.revPerm (n := n)
local notation "Nv" => inversionUnipotent Fv L

private theorem uniformizer_norm : ‖π‖ = v.step⁻¹ := by
  simpa only [v.ord_uniformizer,_root_.zpow_neg_one] using v.norm_eq v.uniformizer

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
def conductorScaledCharacter (a : Fvˣ) : Nv →* ℂˣ where
  toFun u := Units.mk0 ((Place.fin v).psi ((a : Fv) * simpleRootSum u))
    ((Place.fin v).psi_ne_zero _)
  map_one' := by
    apply Units.ext
    simp [simpleRootSum_one]
  map_mul' u t := by
    apply Units.ext
    simp [simpleRootSum_mul,mul_add,AddChar.map_add_eq_mul]

structure IsConductorZero (ψ : Nv →* ℂˣ) : Prop where
  smoothGeneric : SmoothGeneric ψ
  trivial_integral : ∀ u ∈ inversionUnipotentIntegers v L, ψ u = 1
  simple_witness : ∀ i j : Fin n, ∀ h : IsSimpleRoot i j,
    ∃ x : Fv, ‖x‖ ≤ v.step ∧ ψ (upperUnipotentRoot h.lt x) ≠ 1

theorem simpleRootSum_integral (u : Nv) (hu : u ∈ inversionUnipotentIntegers v L) :
    ‖simpleRootSum u‖ ≤ 1 := by
  change u.val ∈ integralSubgroup n (Place.subring (Place.fin v)) at hu
  rw [integralSubgroup_eq_matrix_units,Submonoid.mem_units_iff] at hu
  change (∀ i j, u.val.val i j ∈ Place.subring (Place.fin v)) ∧ _ at hu
  apply Local.mem_integers.mp
  unfold simpleRootSum
  exact (Place.fin v).subring.sum_mem (fun a _ => hu.1 a.1 a.2)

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
  · have he : (ψ.ker : Set Nv) =
        (fun u : Nv => (a : Fv)*simpleRootSum u) ⁻¹' {y | (Place.fin v).psi y = 1} := by
      ext u
      exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
    rw [he]
    exact ((Place.locallyConstant_psi_fin v).isClopen_fiber 1).2.preimage
      (continuous_const.mul continuous_simpleRootSum)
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
    MonoidHom.ext (fun u => Units.ext (by simp [conductorScaledCharacter,standardGenericCharacter]))
  rw [← he]
  exact conductorScaledCharacter_isConductorZero w 1 (by simpa using hw)

end Spherical
