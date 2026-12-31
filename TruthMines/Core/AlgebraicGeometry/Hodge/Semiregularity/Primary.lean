module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.SmallExtension
public import Mathlib.RingTheory.AdjoinRoot
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# A genuine second-order lifting test

Over K[t]/(t³) the obstruction to extending a closed first-order
cochain a is the class of a² multiplied by t². We state the
nonvanishing test in the full quotient, allowing all corrections.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open Polynomial TensorProduct

namespace SecondOrder

variable (K : Type*) [Field K]

abbrev Base := AdjoinRoot ((X : K[X])^3)

def t : Base K := AdjoinRoot.root _

def m : Ideal (Base K) := Ideal.span {t K}

def J : Ideal (Base K) := m K ^ 2

theorem square_ne : t K * t K ≠ 0 := by
  rw [← pow_two, t, ← AdjoinRoot.mk_X, ← map_pow]
  apply AdjoinRoot.mk_ne_zero_of_natDegree_lt
  · exact monic_X.pow _
  · exact pow_ne_zero _ X_ne_zero
  · simp

theorem small : Small (m K) (J K) where
  le := by rw [J,pow_two]; exact Ideal.mul_le_left
  annihilated := by
    have e : t K ^ 3 = 0 := by
      rw [t, ← AdjoinRoot.mk_X, ← map_pow]
      exact AdjoinRoot.mk_self
    rw [J, ← pow_succ', m, Ideal.span_singleton_pow, e, Ideal.span_singleton_eq_bot.mpr rfl]

end SecondOrder

namespace Pair

open SecondOrder

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] (P : Pair K R) {a : R}

theorem firstOrder_defect (h : P.D a = 0) :
    P.defect (t K ⊗ₜ[K] a) = (t K * t K) ⊗ₜ[K] (a*a) := by
  rw [defect, LinearMap.lTensor_tmul,h, tmul_zero, zero_add, Algebra.TensorProduct.tmul_mul_tmul]

theorem firstOrder (ha : a ∈ P.degree 1) (h : P.D a = 0) :
    P.Lift (m K) (J K) (t K ⊗ₜ[K] a) := by
  have ht : t K ∈ m K := Ideal.subset_span (Set.mem_singleton _)
  refine ⟨small K,coefficients.tmul ht ha,?_⟩
  rw [P.firstOrder_defect h]
  exact Submodule.mem_sup_right (coefficients.tmul (show t K*t K ∈ J K by
    rw [J,pow_two]; exact Ideal.mul_mem_mul ht ht) Submodule.mem_top)

/-- If a² is nonzero in the obstruction space, no second-order
correction can solve the Maurer–Cartan problem. -/
theorem primary_nonzero (ha : a ∈ P.degree 1) (h : P.D a = 0)
    (hne : ∀ u ∈ P.degree 1, a*a - P.D u ∉ P.I) :
    (P.firstOrder ha h).obstructionTensor ≠ 0 := by
  intro he
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one K (square_ne K)
  have hc := ((P.firstOrder ha h).tensor_eq_zero.mp he) l
  obtain ⟨u,hu,hz⟩ := (P.lieQuotient.toH_eq_zero _ _).mp hc
  apply hne u hu
  change extract _ l (P.defect (t K ⊗ₜ[K] a)) - P.D u ∈ P.I at hz
  rwa [P.firstOrder_defect h,extract_tmul,hl,one_smul] at hz

end Pair
end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
