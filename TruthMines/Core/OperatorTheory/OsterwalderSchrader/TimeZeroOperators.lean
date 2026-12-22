module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroNorm

/-! # A single star representation on the existing completed physical Hilbert space -/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation

open MeasureTheory
variable {X H : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {μ : Measure X} [IsFiniteMeasure μ] {θ : C(X,X)}
  {A : StarSubalgebra ℂ C(X,ℂ)} {V : Submodule ℂ C(X,ℂ)} {q : V →ₗ[ℂ] H}

namespace IsSliceDatum

variable (D : IsSliceDatum μ θ A V q)

/-- Extend along the actual (possibly noninjective) physical quotient map using
Mathlib's norm-controlled extension, not an additional completion. -/
def operator (f : A) : H →L[ℂ] H := (q.comp (D.raw f)).extendOfNorm q

@[simp] theorem operator_q (f : A) (v : V) : D.operator f (q v) = q (D.raw f v) := by
  apply LinearMap.extendOfNorm_eq D.dense
  exact ⟨‖f.val‖,raw_norm_le D f ‖f.val‖ (norm_nonneg _) (Filter.Eventually.of_forall f.val.norm_coe_le_norm)⟩

theorem operator_norm_le (f : A) (C : ℝ) (hC : 0 ≤ C) (hf : ∀ᵐ x ∂μ, ‖f.val x‖ ≤ C) :
    ‖D.operator f‖ ≤ C :=
  LinearMap.opNorm_extendOfNorm_le D.dense hC (raw_norm_le D f C hC hf)

include D in
omit [CompactSpace X] [BorelSpace X] [CompleteSpace H] [IsFiniteMeasure μ] in
theorem ext_on_tests {L M : H →L[ℂ] H} (h : ∀ v : V, L (q v) = M (q v)) : L = M := by
  ext x
  refine D.dense.induction (P:=fun x => L x = M x) ?_ (isClosed_eq L.continuous M.continuous) x
  rintro _ ⟨v,rfl⟩
  exact h v

theorem operator_star (f : A) : D.operator (star f) = (D.operator f).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  have denseLeft (v : V) (y : H) :
      inner ℂ (D.operator (star f) (q v)) y = inner ℂ (q v) (D.operator f y) := by
    refine D.dense.induction (P:=fun y => inner ℂ (D.operator (star f) (q v)) y =
      inner ℂ (q v) (D.operator f y)) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) y
    rintro _ ⟨w,rfl⟩
    rw [operator_q,operator_q,D.gram,D.gram]
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    change star (star (f.val (θ x))*v.val (θ x))*w.val x = star (v.val (θ x))*(f.val x*w.val x)
    rw [D.fixes f x,star_mul,star_star]
    ring
  intro x y
  refine D.dense.induction (P:=fun x => inner ℂ (D.operator (star f) x) y =
    inner ℂ x (D.operator f y)) ?_ (isClosed_eq (by fun_prop) (by fun_prop)) x
  rintro _ ⟨v,rfl⟩
  exact denseLeft v y

/-- The unique physical boundary operators form a unital star algebra
representation, rather than separately defined fields on unrelated cyclic spaces. -/
def representation : A →⋆ₐ[ℂ] (H →L[ℂ] H) where
  toFun := D.operator
  map_one' := by
    apply D.ext_on_tests
    intro v
    rw [operator_q]
    change q (D.raw 1 v) = q v
    exact congrArg q (Subtype.ext (one_mul v.val))
  map_mul' f g := by
    apply D.ext_on_tests
    intro v
    change D.operator (f*g) (q v) = D.operator f (D.operator g (q v))
    rw [operator_q,operator_q,operator_q]
    exact congrArg q (Subtype.ext (mul_assoc f.val g.val v.val))
  map_zero' := by
    apply D.ext_on_tests
    intro v
    rw [operator_q]
    change q (D.raw 0 v) = 0
    rw [show D.raw 0 v = 0 from Subtype.ext (zero_mul v.val),map_zero]
  map_add' f g := by
    apply D.ext_on_tests
    intro v
    change D.operator (f+g) (q v) = D.operator f (q v) + D.operator g (q v)
    rw [operator_q,operator_q,operator_q,← map_add]
    exact congrArg q (Subtype.ext (add_mul f.val g.val v.val))
  commutes' r := by
    apply D.ext_on_tests
    intro v
    rw [operator_q]
    change q (D.raw (algebraMap ℂ A r) v) = r • q v
    rw [←map_smul]
    exact congrArg q (Subtype.ext (by ext x; rfl))
  map_star' := operator_star D

end IsSliceDatum

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.TimeZeroRepresentation
