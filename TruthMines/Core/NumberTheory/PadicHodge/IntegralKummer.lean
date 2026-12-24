module

public import TruthMines.Core.NumberTheory.PadicHodge.KummerTransition
public import TruthMines.Core.NumberTheory.PadicHodge.ContinuousH1LimitNative

/-!
# The integral ℓ-adic Kummer isomorphism

The Tate module of the multiplicative group is the compatible sequence
of actual ℓ-power roots, with the inverse-limit topology and coordinate
Galois action. The Kummer isomorphisms at every finite level assemble
into the canonical isomorphism between its native continuous H¹ and the
ℓ-power completion of the units.

References: Sharifi, *Group and Galois Cohomology*, §2.5; Brinon–Conrad,
*Notes on p-adic Hodge Theory*, §1.1.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

section Tate

variable (K L : Type) [Field K] [Field L] [Algebra K L]
variable (ℓ : ℕ)

/-- The sequence of actual ℓ-power roots of unity, including the trivial level at zero. -/
abbrev tateStages (n : ℕ) := rootsRep K L (ℓ^n)

/-- Transition given by raising a root to the ℓ-th power. -/
def tateTransition (n : ℕ) : tateStages K L ℓ (n+1) ⟶ tateStages K L ℓ n :=
  rootsPowerRepHom (ℓ^n) ℓ

@[simp]
theorem tateTransition_apply (n : ℕ) (a : tateStages K L ℓ (n+1)) :
    (show rootsOfUnity (ℓ^n) L from (tateTransition K L ℓ n).hom a).val =
      (show rootsOfUnity (ℓ^(n+1)) L from a).val^ℓ :=
  rootsPowerRepHom_apply (K := K) (ℓ^n) ℓ a

/-- The actual integral Tate module of Gm, with the product-subspace topology
of the compatible roots of unity and the coordinate Galois action. -/
abbrev integralTateModule : TopRep ℤ (Gal(L/K)) :=
  limitTopRep (tateStages K L ℓ) (tateTransition K L ℓ)

/-- The quotient transition for the ℓ-power completion of the base-field units. -/
def unitCompletionTransition (n : ℕ) :
    (Additive Kˣ ⧸ unitPowerSubmodule K (ℓ^(n+1))) →ₗ[ℤ]
      (Additive Kˣ ⧸ unitPowerSubmodule K (ℓ^n)) :=
  unitPowerReduction K (ℓ^n) ℓ

/-- The full ℓ-power completion of K×, as compatible power classes. -/
abbrev unitPowerCompletion :=
  compatibleSequences (fun n => Additive Kˣ ⧸ unitPowerSubmodule K (ℓ^n))
    (unitCompletionTransition K ℓ)

variable [IsGalois K L] [IsSepClosed L] (hℓ : (ℓ : L) ≠ 0)

omit [IsGalois K L] in
include hℓ in
theorem tateTransition_surjective (n : ℕ) :
    Function.Surjective (tateTransition K L ℓ n).hom :=
  rootsPowerRepHom_surjective (K := K) (L := L) (ℓ^n) ℓ hℓ

omit [IsSepClosed L] in
theorem tateStage_orbit_locallyConstant (n : ℕ) (a : tateStages K L ℓ n) :
    IsLocallyConstant (fun g : Gal(L/K) => (tateStages K L ℓ n).ρ g a) :=
  roots_rep_orbit_locallyConstant (ℓ^n) a

omit [IsSepClosed L] in
include hℓ in
theorem tateStage_exponent_ne_zero (n : ℕ) : ((ℓ^n : ℕ) : L) ≠ 0 := by
  rw [Nat.cast_pow]
  exact pow_ne_zero _ hℓ

variable [Fact ℓ.Prime]

local instance (priority := high) : Module ℤ (nativeStageLimit (tateStages K L ℓ) (tateTransition K L ℓ)) :=
  (nativeStageLimit (tateStages K L ℓ) (tateTransition K L ℓ)).module

instance tateStage_finite (n : ℕ) : Finite (tateStages K L ℓ n) := by
  change Finite (rootsOfUnity (ℓ^n) L)
  let : NeZero (ℓ^n) := ⟨pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero⟩
  infer_instance

/-- Stagewise Kummer isomorphisms assemble compatibly. -/
def kummerCompletionToStages :
    unitPowerCompletion K ℓ ≃ₗ[ℤ] nativeStageLimit (tateStages K L ℓ) (tateTransition K L ℓ) :=
  compatibleSequenceEquiv (fun n => kummerEquiv (ℓ^n) (tateStage_exponent_ne_zero L ℓ hℓ n))
    (fun n a => by
      exact (kummerEquiv_power (ℓ^n) ℓ (tateStage_exponent_ne_zero L ℓ hℓ n)
          (by rw [Nat.cast_mul]; exact mul_ne_zero (tateStage_exponent_ne_zero L ℓ hℓ n) hℓ) a).symm)

/-- The canonical integral Kummer equivalence for all primes different from
the field characteristic. It identifies the power completion of units
with the actual continuous H¹ of Z_ℓ(1). -/
def integralKummerEquiv :
    unitPowerCompletion K ℓ ≃ₗ[ℤ] continuousCohomology 1 (integralTateModule K L ℓ) :=
  (kummerCompletionToStages K L ℓ hℓ).trans
    (nativeH1LimitEquiv (tateStages K L ℓ) (tateTransition K L ℓ)
      (tateStage_orbit_locallyConstant K L ℓ)
      (tateTransition_surjective K L ℓ hℓ)).symm

/-- At every torsion level the integral Kummer isomorphism reduces to
the canonical finite-level Kummer isomorphism. -/
theorem integralKummerEquiv_projection (x : unitPowerCompletion K ℓ) (n : ℕ) :
    _root_.ContinuousCohomology.map (ContinuousMonoidHom.id (Gal(L/K)))
      (limitTopProjection (tateStages K L ℓ) (tateTransition K L ℓ) n) 1
      (integralKummerEquiv K L ℓ hℓ x) =
      kummerEquiv (ℓ^n) (tateStage_exponent_ne_zero L ℓ hℓ n) (x.val n) := by
  rw [← nativeH1LimitEquiv_apply (tateStages K L ℓ) (tateTransition K L ℓ)
    (tateStage_orbit_locallyConstant K L ℓ) (tateTransition_surjective K L ℓ hℓ)]
  simp [integralKummerEquiv, kummerCompletionToStages]

end Tate

section Absolute

variable (K : Type) [Field K]

/-- The canonical finite-level Kummer equivalence for the absolute Galois group. -/
def absoluteKummerEquiv (n : ℕ) (hn : (n : K) ≠ 0) :
    (Additive Kˣ ⧸ unitPowerSubmodule K n) ≃ₗ[ℤ]
      nativeH1 (rootsRep K (SeparableClosure K) n) :=
  kummerEquiv n (by
    intro e
    apply hn
    apply (algebraMap K (SeparableClosure K)).injective
    simpa using e)

/-- Absolute Galois Hilbert 90 on the units of the canonical separable closure. -/
theorem absoluteHilbert90 (x : nativeH1 (Rep.ofAlgebraAutOnUnits K (SeparableClosure K))) :
    x = 0 := nativeH1_units_eq_zero x

/-- The integral Kummer isomorphism for the absolute Galois group of any field. -/
def absoluteIntegralKummerEquiv (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : K) ≠ 0) :
    unitPowerCompletion K ℓ ≃ₗ[ℤ] continuousCohomology 1
      (integralTateModule K (SeparableClosure K) ℓ) :=
  integralKummerEquiv K (SeparableClosure K) ℓ (by
    intro e
    apply hℓ
    apply (algebraMap K (SeparableClosure K)).injective
    simpa using e)

end Absolute

end TruthMines.Core.NumberTheory.PadicHodge
