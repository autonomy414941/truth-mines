/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalPetersson
public import TruthMines.Core.NumberTheory.Automorphic.Global.IntrinsicSatakeTwist
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Analysis.Complex.Circle

/-! # Right translation on the closed cusp space with prescribed split-central character -/
@[expose] public noncomputable section
set_option autoImplicit false
open NumberField MeasureTheory Matrix Topology
open scoped InnerProductSpace ComplexConjugate
namespace TruthMines.Core.NumberTheory.Automorphic.Global

section ClosedRestriction
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [NormedSpace ℂ E]
variable (ρ : G →* (E →L[ℂ] E)) (S : ClosedSubmodule ℂ E)
variable (hS : ∀ g x, x ∈ S → ρ g x ∈ S)

/-- Restrict the actual bounded operators to a closed invariant subspace. -/
def closedAction : G →* (S →L[ℂ] S) where
  toFun g := (ρ g).restrict (p := S.toSubmodule) (q := S.toSubmodule) (hS g)
  map_one' := by
    ext x
    change ρ 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' g h := by
    ext x
    change ρ (g*h) x.val = ρ g (ρ h x.val)
    rw [map_mul]; rfl

theorem closedAction_continuous [TopologicalSpace G]
    (hρ : ∀ x : E, Continuous fun g => ρ g x) (x : S) :
    Continuous fun g => closedAction ρ S hS g x :=
  (hρ x.val).subtype_mk _

end ClosedRestriction

section ClosedUnitaryRestriction
variable {G E : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable (ρ : G →* (E →L[ℂ] E)) (S : ClosedSubmodule ℂ E)
variable (hS : ∀ g x, x ∈ S → ρ g x ∈ S)

theorem closedAction_unitary [CompleteSpace E]
    (hu : ∀ g, (ρ g).adjoint = ρ g⁻¹) (g : G) :
    (closedAction ρ S hS g).adjoint = closedAction ρ S hS g⁻¹ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  change ⟪ρ g⁻¹ x.val, y.val⟫_ℂ = ⟪x.val, ρ g y.val⟫_ℂ
  rw [← hu g, ContinuousLinearMap.adjoint_inner_left]
end ClosedUnitaryRestriction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]

/-- The actual closed span in the Petersson space, hence a Hilbert space. -/
def cuspHilbert : ClosedSubmodule ℂ (normOneL2 n μ) :=
  ⟨cuspidalHilbertSubmodule μ, Submodule.isClosed_topologicalClosure _⟩

/-- Multiplicative logarithmic determinant-module character, normalized so
the chosen central splitting has coordinate exactly its real argument. -/
def logDeterminantModule (n : ℕ) (K : Type*) [Field K] [NumberField K] :
    AdelicGL n K →* Multiplicative ℝ where
  toFun g := Multiplicative.ofAdd (Real.log (determinantModulus n K g))
  map_one' := by simp [map_one]
  map_mul' g h := by
    change Real.log (determinantModulus n K (g*h)) = Real.log (determinantModulus n K g) + Real.log (determinantModulus n K h)
    rw [map_mul, Real.log_mul (determinantModulus_pos g).ne' (determinantModulus_pos h).ne']

variable (hn : 0 < n) (χ : Multiplicative ℝ →* Circle)

def cuspCentralCharacter : AdelicGL n K →* Circle := χ.comp (logDeterminantModule n K)

def ambientCuspAction : AdelicGL n K →* (normOneL2 n μ →L[ℂ] normOneL2 n μ) :=
  Spherical.twistHilbertAction (centrallyTrivialRegular hn μ) (Circle.toUnits.comp (cuspCentralCharacter χ))

theorem ambientCusp_stable (g : AdelicGL n K) (x : normOneL2 n μ) (hx : x ∈ cuspHilbert μ) :
    ambientCuspAction μ hn χ g x ∈ cuspHilbert μ :=
  (cuspHilbert μ).smul_mem _ (cuspidalHilbert_stable μ (normOneProjection (K := K) hn g) hx)

/-- Genuine full adelic right regular action on the closed cusp Hilbert
space, twisted by the chosen unitary character of the central splitting. -/
def cuspHilbertAction : AdelicGL n K →* (cuspHilbert μ →L[ℂ] cuspHilbert μ) :=
  closedAction (ambientCuspAction μ hn χ) (cuspHilbert μ) (ambientCusp_stable μ hn χ)

theorem cuspHilbertAction_apply (g : AdelicGL n K) (x : cuspHilbert μ) :
    (cuspHilbertAction μ hn χ g x).val =
      (χ (Multiplicative.ofAdd (Real.log (determinantModulus n K g))) : ℂ) •
        normOneRightRegular μ (normOneProjection (K := K) hn g) x.val := rfl

theorem cuspHilbertAction_strongContinuous
    (hχ : Continuous fun t : ℝ => χ (Multiplicative.ofAdd t)) (x : cuspHilbert μ) :
    Continuous fun g => cuspHilbertAction μ hn χ g x := by
  apply closedAction_continuous
  intro y
  change Continuous fun g : AdelicGL n K =>
    (χ (Multiplicative.ofAdd (Real.log (determinantModulus n K g))) : ℂ) • centrallyTrivialRegular hn μ g y
  exact (continuous_subtype_val.comp (hχ.comp ((continuous_determinantModulus n).log
    (fun g => (determinantModulus_pos g).ne')))).smul (centrallyTrivialRegular_strongContinuous hn μ y)

theorem cuspHilbertAction_unitary (g : AdelicGL n K) :
    (cuspHilbertAction μ hn χ g).adjoint = cuspHilbertAction μ hn χ g⁻¹ := by
  apply closedAction_unitary
  intro a
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro x y
  let ξ := cuspCentralCharacter (n := n) (K := K) χ
  change ⟪(ξ a⁻¹ : ℂ) • centrallyTrivialRegular hn μ a⁻¹ x, y⟫_ℂ =
    ⟪x, (ξ a : ℂ) • centrallyTrivialRegular hn μ a y⟫_ℂ
  rw [inner_smul_left, inner_smul_right, map_inv, Circle.coe_inv_eq_conj,
    ← centrallyTrivialRegular_unitary hn μ a, ContinuousLinearMap.adjoint_inner_left]
  simp

@[simp] theorem cuspHilbertAction_split (t : ℝ) (x : cuspHilbert μ) :
    cuspHilbertAction μ hn χ (splitCenter (K := K) n t) x = (χ (Multiplicative.ofAdd t) : ℂ) • x := by
  apply Subtype.ext
  let c := splitCenter (K := K) n t
  have hh : Real.log (determinantModulus n K c) = t :=
    (congrArg Real.log (determinantModulus_splitCenter (K := K) hn t)).trans (Real.log_exp t)
  have hp := normOneProjection_splitCenter (K := K) hn t
  have hr : normOneRightRegular μ (normOneProjection hn c) x.val = x.val := by
    calc
      _ = normOneRightRegular μ 1 x.val := congrArg (fun g => normOneRightRegular μ g x.val) hp
      _ = _ := congrArg (fun T : normOneL2 n μ →L[ℂ] normOneL2 n μ => T x.val) (map_one (normOneRightRegular μ))
  exact (cuspHilbertAction_apply μ hn χ c x).trans
    (congrArg₂ (fun t y => (χ (Multiplicative.ofAdd t) : ℂ) • y) hh hr)

end TruthMines.Core.NumberTheory.Automorphic.Global
