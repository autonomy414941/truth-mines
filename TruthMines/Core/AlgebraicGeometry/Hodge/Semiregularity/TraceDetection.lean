module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Cohomology
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.Ring

/-!
# Detection of a generalized semiregularity class by scalar traces

The separating traces are produced here, without a finite-dimensional
or duality assumption on any component of the algebra. Applying a
functional to the even-degree class is legitimate because projection
to that degree preserves the subspaces divided out in cohomology.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair

open DirectSum

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] (P : Pair K R)

/-- A closed even scalar trace which kills the indicated products. -/
structure Test (k : ℕ) (τ : R →ₗ[K] K) : Prop where
  trace : IsTrace P.s.toRingHom P.D.toAddMonoidHom τ.toAddMonoidHom
  kills : ∀ z ∈ P.I^(k+1) * ⊤, τ z = 0

private theorem project_sign (i : ℤ) (x : R) :
    GradedAlgebra.proj P.degree i (P.s x) = P.s (GradedAlgebra.proj P.degree i x) := by
  induction x using DirectSum.Decomposition.inductionOn P.degree with
  | zero => simp
  | @homogeneous j y =>
    by_cases h : j = i
    · subst j
      rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply,
        decompose_of_mem_same _ y.property, decompose_of_mem_same]
      rw [P.parity i _ y.property]
      split
      · exact y.property
      · exact Submodule.neg_mem _ y.property
    · rw [GradedAlgebra.proj_apply, GradedAlgebra.proj_apply, decompose_of_mem_ne _ y.property h,
        map_zero]
      apply decompose_of_mem_ne _ _ h
      rw [P.parity j _ y.property]
      split
      · exact y.property
      · exact Submodule.neg_mem _ y.property
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem trace_of_even (τ : R →ₗ[K] K) (hs : ∀ z, τ (P.s z) = τ z)
    (ht : ∀ z ∈ P.commutators, τ z = 0) (hc : ∀ z, τ (P.D z) = 0) :
    IsTrace P.s.toRingHom P.D.toAddMonoidHom τ.toAddMonoidHom := by
  refine ⟨?_,hc⟩
  intro x y
  change τ (x*y) = τ (y * P.s x)
  induction x using DirectSum.Decomposition.inductionOn P.degree with
  | zero => simp
  | @homogeneous n a =>
    have h := ht _ (P.bracket_mem a.property y)
    unfold bracket at h
    rw [map_sub,sub_eq_zero] at h
    rw [h]
    by_cases hn : Even n
    · simp only [P.parity _ _ a.property, hn, ite_true]
    · simp only [hn, ite_false]
      change τ (P.s y * a.val) = _
      rw [← hs (y * _), map_mul P.s, show P.s (P.s a.val) = a.val from P.curved.involutive _]
  | add x y hx hy => rw [add_mul, map_add, hx, hy, map_add, mul_add, map_add]

theorem test_of_functional (k : ℕ) (i : ℤ) (hi : Even i)
    (l : R →ₗ[K] K) (hl : ∀ z ∈ P.truncation k ⊔ LinearMap.range P.D, l z = 0) :
    P.Test k (l.comp (GradedAlgebra.proj P.degree i)) := by
  have h (z : R) (hz : z ∈ P.truncation k) :
      l (GradedAlgebra.proj P.degree i z) = 0 :=
    hl _ (Submodule.mem_sup_left ((P.cyclicQuotient k).graded i _ hz))
  refine ⟨P.trace_of_even _ ?_ (fun _ hz => h _ (Submodule.mem_sup_left hz)) ?_,
    fun _ hz => h _ (Submodule.mem_sup_right hz)⟩
  · intro z
    rw [LinearMap.comp_apply, LinearMap.comp_apply, P.project_sign, GradedAlgebra.proj_apply,
      P.parity i _ (decompose P.degree z i).property]
    simp only [hi,ite_true]
  · intro z
    apply hl
    apply Submodule.mem_sup_right
    exact ⟨GradedAlgebra.proj P.degree (i-1) z,
      by rw [P.diff_proj, sub_add_cancel]⟩

/-- Vanishing of the scalar expressions suffices to kill the class in
the full cohomology of the truncated cyclic quotient. -/
theorem sigma_eq_zero [CharZero K] (k : ℕ) (z : P.lieQuotient.cycles 2)
    (h : ∀ τ : R →ₗ[K] K, P.Test k τ → τ (P.F ^ k * z.val) = 0) :
    P.sigma k (P.lieQuotient.toH 2 z) = 0 := by
  let N := P.truncation k ⊔ LinearMap.range P.D
  have hm : (P.powerOnCycles k z).val ∈ N := by
    rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
    intro φ
    let l := φ.comp N.mkQ
    have hl (x) (hx : x ∈ N) : l x = 0 := by
      rw [show l x = φ (N.mkQ x) from rfl, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero _).mpr hx, map_zero]
    have hi : Even (2*(k:ℤ)+2) := ⟨k+1,by ring⟩
    have e := h _ (P.test_of_functional k _ hi l hl)
    change l (GradedAlgebra.proj P.degree _ (P.powerOnCycles k z).val) = 0 at e
    rw [GradedAlgebra.proj_apply, decompose_of_mem_same _ (P.powerOnCycles k z).property.1] at e
    exact e
  rw [P.sigma_apply]
  have e := (P.cyclicQuotient k).class_zero_of_mem
    (n := 2*(k:ℤ)+1) (z := P.powerOnCycles k z) hm
  exact (congrArg ((k.factorial : K)⁻¹ • ·) e).trans (smul_zero _)

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Pair
