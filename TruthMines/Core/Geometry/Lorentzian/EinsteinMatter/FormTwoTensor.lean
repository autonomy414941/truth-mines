module

public import TruthMines.Core.Geometry.Lorentzian.EinsteinMatter.CovectorStress
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The genuine alternating two-form as a covariant tensor

The native real two-form and its induced connection derivative are reused
for the Maxwell and Proca field equations and stress-energy tensors.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Filter FiberBundle Set
open scoped ContDiff Manifold Topology BigOperators
namespace TruthMines.Core.Geometry.Lorentzian

open TruthMines.Core.AlgebraicGeometry.Hodge SpacelikeMarking
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

/-- A native two-form considered as its genuine bilinear alternating tensor. -/
def formTwo (A : CoefficientSmoothForm E M ℝ 2) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  (LinearMap.mk₂ ℝ (fun u v => A.field p ![u,v])
    (fun u u' v => by
      have f (z : TangentSpace I₀ p) : (A.field p).toContinuousLinearMap ![u,v] 0 z =
          A.field p ![z,v] := by
        change A.field p (Function.update (![u,v] : Fin 2 → TangentSpace I₀ p) 0 z) = _
        congr 1; funext i; fin_cases i <;> simp
      simp_rw [←f]; rw [map_add])
    (fun r u v => by
      have f (z : TangentSpace I₀ p) : (A.field p).toContinuousLinearMap ![u,v] 0 z =
          A.field p ![z,v] := by
        change A.field p (Function.update (![u,v] : Fin 2 → TangentSpace I₀ p) 0 z) = _
        congr 1; funext i; fin_cases i <;> simp
      simp_rw [←f]; rw [map_smul])
    (fun u v v' => by
      have f (z : TangentSpace I₀ p) : (A.field p).toContinuousLinearMap ![u,v] 1 z =
          A.field p ![u,z] := by
        change A.field p (Function.update (![u,v] : Fin 2 → TangentSpace I₀ p) 1 z) = _
        congr 1; funext i; fin_cases i <;> simp
      simp_rw [←f]; rw [map_add])
    (fun r u v => by
      have f (z : TangentSpace I₀ p) : (A.field p).toContinuousLinearMap ![u,v] 1 z =
          A.field p ![u,z] := by
        change A.field p (Function.update (![u,v] : Fin 2 → TangentSpace I₀ p) 1 z) = _
        congr 1; funext i; fin_cases i <;> simp
      simp_rw [←f]; rw [map_smul])).toContinuousBilinearMap

@[simp] theorem formTwo_apply (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (u v : TangentSpace I₀ p) : formTwo A p u v = A.field p ![u,v] := rfl

theorem formTwo_skew (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (u v : TangentSpace I₀ p) : formTwo A p u v = -formTwo A p v u :=
  formTwo_swap (V:=E) (A.field p) u v

theorem formTwo_differentiable (D : Conn) (A : CoefficientSmoothForm E M ℝ 2) (p : M) :
    BilinearDifferentiableAt (formTwo A) p := by
  intro Y Z hY hZ
  let V : Fin 2 → Fld := ![Y,Z]
  have hV (i : Fin 2) : MDiffAt (T% (V i)) p := by
    fin_cases i
    · exact hY
    · exact hZ
  have h := (covariantFormRate_eqAt D A p (0 : TangentSpace I₀ p) V hV).1
  have eq : (fun q => A.field q (fun i => V i q)) = fun q => formTwo A q (Y q) (Z q) := by
    funext q
    rw [formTwo_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  rwa [eq] at h

/-- The full covariant derivative of the native two-form; the first two
arguments are the alternating slots and the last is the derivative direction. -/
def covariantTwoForm (D : Conn) (A : CoefficientSmoothForm E M ℝ 2) (p : M) :
    TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] TangentSpace I₀ p →L[ℝ] ℝ :=
  bilinearCovariantDerivative D (formTwo A) p (formTwo_differentiable D A p)

theorem covariantTwoForm_eq_rate (D : Conn) (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (t u v : TangentSpace I₀ p) :
    covariantTwoForm D A p u v t = covariantFormRate D A p t ![u,v] := by
  let Y := extend E u
  let Z := extend E v
  let V : Fin 2 → Fld := ![Y,Z]
  have hY : MDiffAt (T% Y) p := mdifferentiableAt_extend I₀ E u
  have hZ : MDiffAt (T% Z) p := mdifferentiableAt_extend I₀ E v
  have hV (i : Fin 2) : MDiffAt (T% (V i)) p := by fin_cases i <;> assumption
  have e : (fun i => V i p) = ![u,v] := by funext i; fin_cases i <;> simp [V,Y,Z]
  have h := (covariantFormRate_eqAt D A p t V hV).2
  rw [e,Fin.sum_univ_two] at h
  have eq : (fun q => A.field q (fun i => V i q)) = fun q => formTwo A q (Y q) (Z q) := by
    funext q; rw [formTwo_apply]; congr 1; funext i; fin_cases i <;> rfl
  have e₁ : Function.update (![u,v] : Fin 2 → TangentSpace I₀ p) 0 (D (V 0) p t) =
      ![D Y p t,v] := by funext i; fin_cases i <;> simp [V]
  have e₂ : Function.update (![u,v] : Fin 2 → TangentSpace I₀ p) 1 (D (V 1) p t) =
      ![u,D Z p t] := by funext i; fin_cases i <;> simp [V]
  rw [eq,e₁,e₂,←formTwo_apply,←formTwo_apply] at h
  have hr := bilinearCovariantDerivative_apply D (formTwo A) p
    (formTwo_differentiable D A p) Y Z hY hZ t
  change covariantTwoForm D A p (Y p) (Z p) t = _ at hr
  simp only [Y,Z,extend_apply_self] at hr
  rw [hr,h]
  ring

theorem covariantTwoForm_skew (D : Conn) (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (t u v : TangentSpace I₀ p) :
    covariantTwoForm D A p u v t = -covariantTwoForm D A p v u t := by
  rw [covariantTwoForm_eq_rate,covariantTwoForm_eq_rate,covariantFormRate_two_swap]

/-- The genuine exterior Maxwell closure equation is the cyclic covariant
Bianchi identity, not a separate component-level constraint. -/
theorem closedTwoForm_cyclic (D : Conn) (ht : D.torsion = 0)
    (A : CoefficientSmoothForm E M ℝ 2) (hA : A.exteriorDerivative.field = 0)
    (p : M) (u v w : TangentSpace I₀ p) :
    covariantTwoForm D A p v w u + covariantTwoForm D A p w u v +
      covariantTwoForm D A p u v w = 0 := by
  have h := exteriorDerivative_two_eq D ht A p u v w
  rw [hA] at h
  change (0:ℝ) = covariantFormRate D A p u ![v,w] - covariantFormRate D A p v ![u,w] +
      covariantFormRate D A p w ![u,v] at h
  rw [←covariantTwoForm_eq_rate,←covariantTwoForm_eq_rate,←covariantTwoForm_eq_rate] at h
  rw [covariantTwoForm_skew D A p v u w] at h
  linarith only [h]

end TruthMines.Core.Geometry.Lorentzian
