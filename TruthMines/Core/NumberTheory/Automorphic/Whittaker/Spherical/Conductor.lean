module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.PrincipalSeries

/-!
# Conductor zero for the actual longest unipotent

An appropriate scale of the existing local additive character is trivial
on the integers and nontrivial at depth one on each simple root.
-/

@[expose] public section

open Matrix Set Topology Filter
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Thesis
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Intertwining
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Exhaustion
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Genericity
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.StandardCharacter

set_option autoImplicit false
noncomputable section

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
local notation "Fv" => Place.Completion (Place.fin v)
local notation "π" => (v.uniformizer : Fv)
local notation "L" => Fin.revPerm (n := n)
local notation "Nv" => inversionUnipotent Fv L

private theorem uniformizer_norm : ‖π‖ = v.step⁻¹ := by
  simpa only [v.ord_uniformizer,_root_.zpow_neg_one] using v.norm_eq v.uniformizer

/-- By boundedness of the dual ball, a uniformizer rescaling makes the
existing local additive character trivial on integers and nontrivial on
the once-enlarged ball. -/
theorem exists_conductor_zero_scale :
    ∃ k : ℕ, (∀ y : Fv, ‖y‖ ≤ 1 → (Place.fin v).psi (π⁻¹^k * y) = 1) ∧
      ∃ x : Fv, ‖x‖ ≤ v.step ∧ (Place.fin v).psi (π⁻¹^k * x) ≠ 1 := by
  let A (k : ℕ) : Prop := π⁻¹^k ∈ Place.dualBall (Place.fin v)
  have h0 : A 0 := by
    change π⁻¹ ^ (0 : ℕ) ∈ Place.dualBall (Place.fin v)
    apply Place.closedBall_subset_dualBall v
    simp [Metric.mem_closedBall]
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt (ArchPart.denomBound v) v.one_lt_step
  have hnot : ¬ A M := by
    intro hc
    have hnorm : ‖π⁻¹^M‖ = v.step^M := by rw [norm_pow,norm_inv,uniformizer_norm v,inv_inv]
    exact hM.not_ge (hnorm ▸ Place.norm_le_of_mem_dualBall v _ hc)
  have hstep : ∃ k : ℕ, A k ∧ ¬ A (k+1) := by
    by_contra! h
    exact hnot (Nat.rec h0 h M)
  obtain ⟨k,hk,hnk⟩ := hstep
  have hnon : ∃ y : Fv, ‖y‖ ≤ 1 ∧ (Place.fin v).psi (π⁻¹^(k+1)*y) ≠ 1 := by
    by_contra! hc
    exact hnk hc
  obtain ⟨y,hy,hne⟩ := hnon
  let x : Fv := π⁻¹*y
  have hx : ‖x‖ ≤ v.step := by
    rw [show x = π⁻¹ * y from rfl,norm_mul,norm_inv,uniformizer_norm v,inv_inv]
    exact mul_le_of_le_one_right (le_of_lt (lt_trans zero_lt_one v.one_lt_step)) hy
  exact ⟨k,hk,x,hx,by simpa only [x,pow_succ,mul_assoc] using hne⟩

/-- Rescale the arithmetic character on the abelianized coordinate. -/
def conductorScaledCharacter (k : ℕ) : Nv →* ℂˣ where
  toFun u := Units.mk0 ((Place.fin v).psi (π⁻¹^k * simpleRootSum u))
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

theorem exists_conductorZero_character : ∃ ψ : Nv →* ℂˣ, IsConductorZero v ψ := by
  obtain ⟨k,hk,x,hx,hux⟩ := exists_conductor_zero_scale v
  let ψ := conductorScaledCharacter (n := n) v k
  have hsim (i j : Fin n) (h : IsSimpleRoot i j) :
      ψ (upperUnipotentRoot h.lt x) ≠ 1 := by
    intro he
    have hval := congrArg Units.val he
    change (Place.fin v).psi (π⁻¹ ^ k * simpleRootSum (upperUnipotentRoot h.lt x)) = 1 at hval
    rw [simpleRootSum_root h x] at hval
    exact hux hval
  refine ⟨ψ,⟨⟨?_,fun i j h => ⟨x,hsim i j h⟩⟩,?_,fun i j h => ⟨x,hx,hsim i j h⟩⟩⟩
  · have he : (ψ.ker : Set Nv) =
        (fun u : Nv => π⁻¹^k * simpleRootSum u) ⁻¹' {y | (Place.fin v).psi y = 1} := by
      ext u
      change ψ u = 1 ↔ (Place.fin v).psi (π⁻¹^k * simpleRootSum u) = 1
      exact ⟨fun h => congrArg Units.val h,fun h => Units.ext h⟩
    rw [he]
    exact ((Place.locallyConstant_psi_fin v).isClopen_fiber 1).2.preimage
      (continuous_const.mul continuous_simpleRootSum)
  · intro u hu
    apply Units.ext
    exact hk _ (simpleRootSum_integral v u hu)

end TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
