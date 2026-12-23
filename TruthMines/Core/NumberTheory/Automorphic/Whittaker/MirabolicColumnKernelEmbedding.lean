module

public import TruthMines.Core.NumberTheory.Automorphic.Whittaker.MirabolicColumnKernelEvaluation

/-!
# The embedding of the ordinary kernel into compact induction

Evaluation on the character orbit gives the actual intertwiner. Restricting
the standard theta quotient to the ordinary kernel remains surjective.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

open NumberField Representation Set Topology
open TruthMines.Core.NumberTheory.Arith

variable {K : Type*} [Field K] [NumberField K] (v : FinPlace K) {n : ℕ}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

local notation "Fv" => Place.Completion (Place.fin v)
local notation "P" => mirabolicSubgroup (n + 2) Fv
local notation "U" => Multiplicative (Fin (n + 1) → Fv)

variable (ρ : Representation ℂ (mirabolicSubgroup (n + 2) (Place.fin v).Completion) V)

/-- The ordinary kernel as a module, using the actual subrepresentation. -/
abbrev MirabolicOrdinaryKernelSpace (v' : FinPlace K)
    (ρ' : Representation ℂ (mirabolicSubgroup (n + 2) (Place.fin v').Completion) V) : Type _ :=
  ↥(mirabolicOrdinaryColumnKernel v' ρ').toSubmodule

/-- The standard theta-quotient of the actual column group. -/
abbrev MirabolicThetaQuotientSpace (v' : FinPlace K)
    (ρ' : Representation ℂ (mirabolicSubgroup (n + 2) (Place.fin v').Completion) V) : Type _ :=
  Coinvariants (mirabolicColumnThetaTwist v' ρ')

/-- Compact induction of the actual theta-quotient representation. -/
abbrev MirabolicCompactThetaInductionSpace (v' : FinPlace K)
    (ρ' : Representation ℂ (mirabolicSubgroup (n + 2) (Place.fin v').Completion) V) : Type _ :=
  ↥(mirabolicOrbitCompactInduction v' (mirabolicTwistedColumnQuotient v' ρ')).toSubmodule

/-- The linear map from the genuine ordinary kernel to compact induction of
the native twisted column quotient. -/
def mirabolicKernelCompactLinear (hρ : IsSmooth ρ) :
    (MirabolicOrdinaryKernelSpace v ρ) →ₗ[ℂ] (MirabolicCompactThetaInductionSpace v ρ) := by
  let M := mirabolicOrdinaryColumnKernel v ρ
  let τ := mirabolicTwistedColumnQuotient v ρ
  let H := mirabolicColumnOrbitStabilizer n Fv
  let T := mirabolicOrbitCompactInduction v τ
  let e : V →ₗ[ℂ] coindV H.subtype τ :=
    LinearMap.codRestrict (coindV H.subtype τ) (mirabolicThetaEvaluation v ρ)
      (mirabolicThetaEvaluation_covariant v ρ)
  refine LinearMap.codRestrict T.toSubmodule (e.comp M.toSubmodule.subtype) ?_
  intro x
  change IsLocallyConstant (mirabolicThetaEvaluation v ρ x.val) ∧
    HasCompactSupportModulo H.subtype (mirabolicThetaEvaluation v ρ x.val)
  exact ⟨isLocallyConstant_mirabolicThetaEvaluation v ρ hρ x.val,
    mirabolicKernelThetaEvaluation_hasCompactSupport v ρ hρ x⟩

/-- The actual intertwiner given by evaluating along the mirabolic orbit. -/
def mirabolicKernelCompactEvaluation (hρ : IsSmooth ρ) :
    Representation.IntertwiningMap (mirabolicOrdinaryColumnKernel v ρ).toRepresentation
      (mirabolicOrbitCompactInduction v (mirabolicTwistedColumnQuotient v ρ)).toRepresentation := by
  refine ⟨mirabolicKernelCompactLinear v ρ hρ, fun p => ?_⟩
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext g
  change Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ g (ρ p x.val)) =
    Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ (g * p) x.val)
  rw [map_mul]
  rfl

@[simp] theorem mirabolicKernelCompactEvaluation_apply (hρ : IsSmooth ρ) (x : (MirabolicOrdinaryKernelSpace v ρ)) (p : P) :
    (mirabolicKernelCompactEvaluation v ρ hρ x).val.val p =
      Coinvariants.mk (mirabolicColumnThetaTwist v ρ) (ρ p x.val) := rfl

theorem mirabolicKernelCompactEvaluation_injective (hρ : IsSmooth ρ) :
    Function.Injective (mirabolicKernelCompactEvaluation v ρ hρ) := by
  change Function.Injective (mirabolicKernelCompactEvaluation v ρ hρ).toLinearMap
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply Subtype.ext
  apply mirabolicJointColumnLocalizations_detect v ρ hρ x.val x.prop
  intro p
  exact congrArg (fun f : (MirabolicCompactThetaInductionSpace v ρ) => f.val.val p) hx

private theorem mirabolicColumnTheta_kernel_open :
    IsOpen ((mirabolicColumnTheta v n).ker : Set U) := by
  have he : ((mirabolicColumnTheta v n).ker : Set U) =
      (fun u : U => u.toAdd (Fin.last n)) ⁻¹' {z | (Place.fin v).psi z = 1} := by
    ext b
    change mirabolicColumnTheta v n b = 1 ↔ (Place.fin v).psi (b.toAdd (Fin.last n)) = 1
    rw [← mirabolicColumnTheta_apply]
    exact ⟨fun h => congrArg Units.val h, fun h => Units.ext h⟩
  rw [he]
  have hc : Continuous (fun u : U => u.toAdd (Fin.last n)) := continuous_apply (Fin.last n)
  exact ((Place.locallyConstant_psi_fin v).isClopen_fiber 1).2.preimage hc

private theorem exists_mirabolicColumnTheta_ne_one :
    ∃ b : U, mirabolicColumnTheta v n b ≠ 1 := by
  obtain ⟨d, hd⟩ := Place.exists_dual_radius v
  obtain ⟨c, _, hc⟩ := exists_mirabolicColumnScale_norm_gt v ‖d.val‖
  have hc' : c ∉ (Place.fin v).dualBall := by
    rw [hd, Metric.mem_closedBall, dist_zero_right]
    exact not_le.mpr hc
  have hψ : ∃ y : Fv, (Place.fin v).psi y ≠ 1 := by
    by_contra! hh
    exact hc' fun z _ => hh (c * z)
  obtain ⟨y, hy⟩ := hψ
  refine ⟨Multiplicative.ofAdd (Pi.single (Fin.last n) y), ?_⟩
  intro h
  apply hy
  simpa only [mirabolicColumnTheta_apply, toAdd_ofAdd, Pi.single_eq_same, Units.val_one] using
    congrArg Units.val h

/-- The standard theta projection restricted to the ordinary kernel. -/
def mirabolicKernelThetaProjection :
    MirabolicOrdinaryKernelSpace v ρ →ₗ[ℂ] MirabolicThetaQuotientSpace v ρ :=
  (Coinvariants.mk (mirabolicColumnThetaTwist v ρ)).comp
    (mirabolicOrdinaryColumnKernel v ρ).toSubmodule.subtype

/-- Compact averaging lifts any standard theta class into the ordinary
kernel, because a nontrivial theta eigenvalue kills its ordinary image. -/
theorem mirabolicKernelThetaProjection_surjective (hρ : IsSmooth ρ) :
    Function.Surjective (mirabolicKernelThetaProjection v ρ) := by
  classical
  intro y
  obtain ⟨x, rfl⟩ := Coinvariants.mk_surjective (mirabolicColumnThetaTwist v ρ) y
  obtain ⟨b, hb⟩ := exists_mirabolicColumnTheta_ne_one (v := v) (n := n)
  obtain ⟨c, _, hL⟩ :=
    exists_mirabolicScaledColumnLattice_contains_finset v ({b} : Finset U)
  let L := mirabolicScaledColumnLattice v (n + 1) c
  have hbL : b ∈ L := hL b (Finset.mem_singleton_self b)
  let θ := mirabolicColumnTheta v n
  let col := mirabolicColumn (n + 1) Fv
  let σ : Representation ℂ U V := ρ.comp col
  let τ := mirabolicColumnThetaTwist v ρ
  have hσ : IsSmooth σ := fun z => (hρ z).preimage continuous_mirabolicColumn
  have hτ : IsSmooth τ :=
    SmoothAveraging.isSmooth_inverseCharacterTwist θ σ (mirabolicColumnTheta_kernel_open v) hσ
  obtain ⟨z, _, hq, hfix⟩ :=
    SmoothAveraging.exists_compact_average τ hτ L (isCompact_mirabolicScaledColumnLattice v c) x
  let q0 := Coinvariants.mk σ
  have he : ((θ b)⁻¹ : ℂˣ).val • σ b z = z := hfix ⟨b, hbL⟩
  have he0 := congrArg q0 he
  rw [map_smul, Coinvariants.mk_self_apply] at he0
  have hz : (((θ b)⁻¹ : ℂˣ).val - 1) • q0 z = 0 := by
    rw [sub_smul, one_smul, he0, sub_self]
  have hne : ((θ b)⁻¹ : ℂˣ).val - 1 ≠ 0 := by
    intro h
    exact hb (inv_eq_one.mp (Units.ext (sub_eq_zero.mp h)))
  exact ⟨⟨z, (smul_eq_zero.mp hz).resolve_left hne⟩, hq⟩

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
