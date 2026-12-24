module

public import TruthMines.Core.NumberTheory.PadicHodge.AdicKummerComparison

/-!
# The linear integral Kummer isomorphism

The ℓ-power completion of the unit group is canonically a module over
the actual ℓ-adic integers. The established Kummer isomorphism is
linear over these scalars: reduction to every finite coordinate on
continuous cocycles reduces scalar multiplication to multiplication
by the corresponding residue.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.NumberTheory.PadicHodge

open scoped Padic
open CategoryTheory
open TruthMines.Core.NumberTheory.EllipticArithmetic.ContinuousCohomology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable (K : Type) [Field K] (ℓ : ℕ) [Fact ℓ.Prime]

omit [Fact ℓ.Prime] in
/-- The finite-level unit power quotient is annihilated by its exponent. -/
theorem unitPowerStage_annihilated (n : ℕ)
    (x : Additive Kˣ ⧸ unitPowerSubmodule K (ℓ^n)) :
    ℓ^n • x = 0 := by
  obtain ⟨u,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  change ℓ^n • (unitPowerSubmodule K (ℓ^n)).mkQ u = 0
  rw [← map_nsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨u, Nat.cast_smul_eq_nsmul ℤ (ℓ^n) u⟩

/-- The linear structure on the actual compatible unit power classes. -/
instance unitPowerCompletion_adicModule : Module ℤ_[ℓ] (unitPowerCompletion K ℓ) := by
  let M := fun n => Additive Kˣ ⧸ unitPowerSubmodule K (ℓ^n)
  let : Fact (∀ n (x : M n), ℓ^n • x = 0) := ⟨unitPowerStage_annihilated K ℓ⟩
  exact adicLimitModule ℓ M (unitCompletionTransition K ℓ)

theorem unitPowerCompletion_smul_apply (a : ℤ_[ℓ]) (x : unitPowerCompletion K ℓ) (n : ℕ) :
    (a • x).val n = (PadicInt.toZModPow n a).val • x.val n := by
  let M := fun n => Additive Kˣ ⧸ unitPowerSubmodule K (ℓ^n)
  let : Fact (∀ n (x : M n), ℓ^n • x = 0) := ⟨unitPowerStage_annihilated K ℓ⟩
  exact adicStage_smul_nsmul ℓ M n a (x.val n)

variable (L : Type) [Field L] [Algebra K L] [IsGalois K L] [IsSepClosed L]
variable (hℓ : (ℓ : L) ≠ 0)

local notation "T" => integralTateModule K L ℓ
local notation "TA" => integralTateAdicRep K L ℓ
local notation "S" => tateStages K L ℓ
local notation "q" => tateTransition K L ℓ
local notation "G" => Gal(L/K)

local instance (priority := high) : Module ℤ (nativeStageLimit S q) :=
  (nativeStageLimit S q).module

/-- The additive equivalence on continuous classes used by the
existing integral change of scalars. -/
def integralTateClassEquiv : topologicalClasses T ≃+ topologicalClasses TA :=
  additiveClassEquiv (X := T) (Y := TA) (AddEquiv.refl _) continuous_id
    (fun _ _ => rfl) continuous_id

/-- Finite native projections of the integral adic cohomology, with
all coefficients regarded as integer-linear at their finite levels. -/
def adicNativeProjections : continuousCohomology 1 TA ≃+ nativeStageLimit S q :=
  (integralTateChangeScalars K L ℓ).symm.trans
    (nativeH1LimitEquiv S q (tateStage_orbit_locallyConstant K L ℓ)
      (tateTransition_surjective K L ℓ hℓ)).toAddEquiv

theorem adicNativeProjections_kummer (x : unitPowerCompletion K ℓ) (n : ℕ) :
    (adicNativeProjections K ℓ L hℓ (adicKummerEquiv K L ℓ hℓ x)).val n =
      kummerEquiv (ℓ^n) (tateStage_exponent_ne_zero L ℓ hℓ n) (x.val n) := by
  change (nativeH1LimitEquiv S q (tateStage_orbit_locallyConstant K L ℓ)
    (tateTransition_surjective K L ℓ hℓ)
    ((integralTateChangeScalars K L ℓ).symm
      (integralTateChangeScalars K L ℓ (integralKummerEquiv K L ℓ hℓ x)))).val n = _
  rw [AddEquiv.symm_apply_apply, nativeH1LimitEquiv_apply, integralKummerEquiv_projection]

local notation "cmp" => topologicalH1Comparison TA
  (integralTateAdicRep_action_continuous K L ℓ)

private theorem adicNativeProjection_compare (x : continuousCohomology 1 TA) (n : ℕ) :
    topologicalH1Comparison (discreteStage S n)
      (discreteTopRep_action_continuous _ (tateStage_orbit_locallyConstant K L ℓ n))
      ((adicNativeProjections K ℓ L hℓ x).val n) =
    mapTopological (ContinuousMonoidHom.id G) (limitTopProjection S q n)
      ((integralTateClassEquiv K ℓ L).symm (cmp x)) := by
  change topologicalH1Comparison (discreteStage S n) _
    ((nativeH1LimitEquiv S q (tateStage_orbit_locallyConstant K L ℓ)
      (tateTransition_surjective K L ℓ hℓ)
      ((integralTateChangeScalars K L ℓ).symm x)).val n) = _
  rw [nativeH1LimitEquiv_apply, topologicalH1Comparison_natural
    (ContinuousMonoidHom.id G) (limitTopProjection S q n)
    (limitTopRep_action_continuous S q (tateStage_orbit_locallyConstant K L ℓ))]
  congr 1
  simp [integralTateChangeScalars, nativeAdditiveH1Equiv, integralTateClassEquiv]

/-- Scalar multiplication in the adic continuous cohomology becomes
multiplication by the corresponding residue in each finite projection. -/
theorem adicNativeProjection_smul (a : ℤ_[ℓ]) (x : continuousCohomology 1 TA) (n : ℕ) :
    (adicNativeProjections K ℓ L hℓ (a • x)).val n =
      (PadicInt.toZModPow n a).val • (adicNativeProjections K ℓ L hℓ x).val n := by
  apply (topologicalH1Comparison (discreteStage S n)
      (discreteTopRep_action_continuous _ (tateStage_orbit_locallyConstant K L ℓ n))).injective
  rw [map_nsmul, adicNativeProjection_compare, adicNativeProjection_compare, map_smul]
  obtain ⟨z,hz⟩ := topologicalClassMk_surjective TA (cmp x)
  rw [← hz, ← map_smul]
  change mapTopological _ _
    (additiveClassTransport (X := TA) (Y := T) _ _ _ (topologicalClassMk TA (a • z))) =
      _ • mapTopological _ _
      (additiveClassTransport (X := TA) (Y := T) _ _ _ (topologicalClassMk TA z))
  rw [additiveClassTransport_classMk, additiveClassTransport_classMk,
    mapTopological_classMk, mapTopological_classMk, ← map_nsmul]
  apply congrArg (topologicalClassMk (discreteStage S n))
  apply Subtype.ext
  apply Subtype.ext
  funext g
  let M := fun j => (discreteTopRep (tateStages K L ℓ j) : Type)
  let : Fact (∀ n (x : M n), ℓ^n • x = 0) := ⟨tateStage_annihilated K L ℓ⟩
  exact adicStage_smul_nsmul ℓ M n a ((z.val g).val n)

/-- The canonical integral Kummer equivalence is linear over the
actual ℓ-adic scalar ring, not just an additive equivalence. -/
def adicKummerLinearEquiv : unitPowerCompletion K ℓ ≃ₗ[ℤ_[ℓ]] continuousCohomology 1 TA :=
  { adicKummerEquiv K L ℓ hℓ with
    map_smul' := fun a x => by
      apply (adicNativeProjections K ℓ L hℓ).injective
      apply Subtype.ext
      funext n
      change (adicNativeProjections K ℓ L hℓ (adicKummerEquiv K L ℓ hℓ (a • x))).val n =
        (adicNativeProjections K ℓ L hℓ (a • adicKummerEquiv K L ℓ hℓ x)).val n
      rw [adicNativeProjection_smul, adicNativeProjections_kummer,
        adicNativeProjections_kummer, unitPowerCompletion_smul_apply, map_nsmul] }

end TruthMines.Core.NumberTheory.PadicHodge
