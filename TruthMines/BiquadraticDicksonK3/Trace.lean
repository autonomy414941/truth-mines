module

public import TruthMines.BiquadraticDicksonK3.Projection
public import TruthMines.BiquadraticDicksonK3.TargetLine
public import Mathlib.RingTheory.Trace.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# Field trace on top forms

Write a rational two-form on the product uniquely as a coefficient
times the pullback of the plane form. Apply field trace to the
coefficient and use the plane form on the target. Normalization by
the degree then fixes every pulled back form.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

variable {K L : Type*} [Field K] [Field L]

def fieldTrace (i : K →+* L) : L →+ K :=
  let _ := i.toAlgebra
  (Algebra.trace K L).toAddMonoidHom

theorem fieldTrace_apply (i : K →+* L) (a : K) :
    fieldTrace i (i a) = (fieldDegree i : K) * a := by
  let _ := i.toAlgebra
  change Algebra.trace K L (algebraMap K L a) = _
  rw [Algebra.trace_algebraMap, nsmul_eq_mul]
  rfl

namespace Parameters

variable [CharZero K] (p : Parameters K)

theorem plane_w_ne : Plane.w p.b p.c ≠ 0 := by
  intro he
  apply p.regular.w_ne
  rw [← p.projection.root, he, map_zero]

theorem omega_ne : Plane.omega p.b p.c ≠ 0 := Plane.omega_ne _ _ p.plane_w_ne

/-- Coefficient relative to the pullback of `dr ∧ dX / w`. -/
def scalar (u : TwoForm p.const) : p.Product := (p.pulled_basis u).choose

theorem scalar_spec (u : TwoForm p.const) : p.scalar u • p.pulled = u :=
  (p.pulled_basis u).choose_spec.1

theorem scalar_smul (z : p.Product) : p.scalar (z • p.pulled) = z :=
  smul_left_injective p.Product p.pulled_ne (p.scalar_spec _)

theorem scalar_add (u v : TwoForm p.const) : p.scalar (u + v) = p.scalar u + p.scalar v := by
  apply smul_left_injective p.Product p.pulled_ne
  simp only [add_smul, scalar_spec]

/-- Trace from the product to the plane on rational two-forms. -/
def push : TwoForm p.const →+ TwoForm (Plane.ground p.b p.c) where
  toFun u := fieldTrace p.projection.hom (p.scalar u) • Plane.omega p.b p.c
  map_zero' := by
    have e : p.scalar 0 = 0 :=
      smul_left_injective p.Product p.pulled_ne ((p.scalar_spec _).trans (zero_smul _ _).symm)
    rw [e, map_zero, zero_smul]
  map_add' x y := by rw [scalar_add, map_add, add_smul]

theorem push_eq (z : p.Product) :
    p.push (z • p.pulled) = fieldTrace p.projection.hom z • Plane.omega p.b p.c := by
  change fieldTrace p.projection.hom (p.scalar (z • p.pulled)) • Plane.omega p.b p.c = _
  rw [scalar_smul]

/-- Normalized trace. -/
def average (u : TwoForm p.const) : TwoForm (Plane.ground p.b p.c) :=
  (1280 : Plane p.b p.c)⁻¹ • p.push u

theorem average_add (u v : TwoForm p.const) : p.average (u + v) = p.average u + p.average v := by
  rw [average, map_add, smul_add, average, average]

variable [IsAlgClosed K]

theorem average_pull (c : Plane p.b p.c) :
    p.average (p.projection.hom c • p.pulled) = c • Plane.omega p.b p.c := by
  rw [average, push_eq, fieldTrace_apply, p.projection_degree, smul_smul]
  norm_num
  congr 1
  field_simp

theorem average_const (c : K) :
    p.average (p.const c • p.pulled) = Plane.ground p.b p.c c • Plane.omega p.b p.c := by
  rw [← p.projection.constants c, average_pull]

theorem average_pulled : p.average p.pulled = Plane.omega p.b p.c := by
  simpa using p.average_pull 1

end Parameters


end TruthMines.BiquadraticDicksonK3
