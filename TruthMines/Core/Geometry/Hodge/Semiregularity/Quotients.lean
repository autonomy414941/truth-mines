module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.Pair
import Mathlib.Tactic.Abel

/-!
# The two quotient complexes of a curved DG-pair

Both the Lie quotient and the truncated cyclic quotient are graded.
Their differentials square to zero although the original derivation
need not. This also lets us take homogeneous primitives.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Pair

open DirectSum

variable {K R : Type*} [Field K] [Ring R] [Algebra K R] (P : Pair K R)

/-- Subspaces giving honest graded quotient complexes. -/
structure QuotientData {V : Type*} [AddCommGroup V] [Module K V]
    (G : ℤ → Submodule K V) [Decomposition G] (d : V →ₗ[K] V) where
  N : Submodule K V
  graded : ∀ n, ∀ z ∈ N, (decompose G z n : V) ∈ N
  stable : ∀ z ∈ N, d z ∈ N
  square : ∀ z, d (d z) ∈ N

private theorem proj_mem {z : R} {i : ℤ} (hz : z ∈ P.degree i) {U : Submodule K R}
    (hu : z ∈ U) (j : ℤ) : GradedAlgebra.proj P.degree j z ∈ U := by
  rw [GradedAlgebra.proj_apply]
  by_cases h : i = j
  · subst j; rwa [decompose_of_mem_same _ hz]
  · rw [decompose_of_mem_ne _ hz h]; exact U.zero_mem

theorem sign_mem {z : R} (hz : z ∈ P.I) : P.s z ∈ P.I := by
  classical
  rw [← sum_support_decompose P.degree z, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have h : (decompose P.degree z i : R) ∈ P.I := P.homogeneous i z hz
  rw [P.parity i _ (decompose P.degree z i).property]
  split
  · exact h
  · exact P.I.neg_mem h

/-- D descends to a differential on A/I. -/
def lieQuotient : QuotientData P.degree P.D where
  N := P.I
  graded := P.homogeneous
  stable := P.stable
  square z := by
    rw [P.diff_square]
    induction z using DirectSum.Decomposition.inductionOn P.degree with
    | zero => simp
    | @homogeneous i z =>
      have h := P.lie i _ z.property P.F P.contains
      have hs : P.s.toRingHom P.F = P.F := P.curved.even
      simp only [bracket, hs, ite_self] at h
      simpa only [neg_sub] using P.I.neg_mem h
    | add z w hz hw =>
      rw [mul_add, add_mul, add_sub_add_comm]
      exact P.I.add_mem hz hw

theorem bracket_mem {x : R} {n : ℤ} (hx : x ∈ P.degree n) (y : R) :
    bracket P.s.toRingHom n x y ∈ P.commutators :=
  Submodule.subset_span ⟨n,x,hx,y,rfl⟩

private theorem project_commutator {x : R} {i : ℤ} (hx : x ∈ P.degree i)
    (y : R) (n : ℤ) : GradedAlgebra.proj P.degree n (bracket P.s.toRingHom i x y) ∈
      P.commutators := by
  induction y using DirectSum.Decomposition.inductionOn P.degree with
  | zero => simp [bracket]
  | @homogeneous j y =>
    apply P.proj_mem (i := i + j) _ (P.bracket_mem hx y.val)
    apply Submodule.sub_mem _ (SetLike.mul_mem_graded hx y.property)
    rw [add_comm]
    apply SetLike.mul_mem_graded _ hx
    split
    · exact y.property
    · change P.s y.val ∈ _
      rw [P.parity j _ y.property]
      split
      · exact y.property
      · exact Submodule.neg_mem _ y.property
  | add y z hy hz =>
    have h : bracket P.s.toRingHom i x (y+z) =
        bracket P.s.toRingHom i x y + bracket P.s.toRingHom i x z := by
      unfold bracket
      split <;> simp only [map_add,mul_add,add_mul,add_sub_add_comm]
    rw [h,map_add]
    exact Submodule.add_mem _ hy hz

private theorem commutator_graded (n : ℤ) (z : R) (hz : z ∈ P.commutators) :
    GradedAlgebra.proj P.degree n z ∈ P.commutators := by
  have h : P.commutators ≤ P.commutators.comap (GradedAlgebra.proj P.degree n) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,x,hx,y,rfl⟩
    exact P.project_commutator hx y n
  exact h hz

private theorem diff_bracket {x : R} {i : ℤ} (hx : x ∈ P.degree i) (y : R) :
    P.D (bracket P.s.toRingHom i x y) ∈ P.commutators := by
  have h := P.bracket_mem (P.raises _ _ hx) y
  have h' := P.bracket_mem hx (P.D y)
  have hs : P.D (P.s y) = -P.s (P.D y) := P.curved.odd y
  have hs' : P.s (P.s y) = y := P.curved.involutive y
  have e : Even (i+1) ↔ ¬ Even i := by simp
  by_cases hi : Even i
  · convert Submodule.add_mem _ h h' using 1
    simp only [bracket, e, hi, not_true_eq_false, ite_false, ite_true, map_sub,
      P.diff_mul, P.parity i _ hx, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    abel
  · convert Submodule.sub_mem _ h h' using 1
    simp only [bracket, e, hi, not_false_eq_true, ite_false, ite_true, map_sub,
      P.diff_mul, P.parity i _ hx, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hs, hs',
      neg_mul]
    abel

private theorem commutator_stable (z : R) (hz : z ∈ P.commutators) :
    P.D z ∈ P.commutators := by
  have h : P.commutators ≤ P.commutators.comap P.D := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,x,hx,y,rfl⟩
    exact P.diff_bracket hx y
  exact h hz

theorem ideal_graded (k : ℕ) (n : ℤ) (z : R) (hz : z ∈ P.I^k * ⊤) :
    GradedAlgebra.proj P.degree n z ∈ P.I^k * ⊤ := by
  classical
  induction k generalizing n z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hz ⊢
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rw [← sum_support_decompose P.degree a, ← sum_support_decompose P.degree b,
        Finset.sum_mul, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Finset.mul_sum, map_sum]
      exact Submodule.sum_mem _ fun j _ =>
        P.proj_mem (SetLike.mul_mem_graded (decompose P.degree a i).property
          (decompose P.degree b j).property)
          (Submodule.mul_mem_mul (P.homogeneous i a ha) (ih j b hb)) n
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

theorem ideal_stable (k : ℕ) (z : R) (hz : z ∈ P.I^k * ⊤) :
    P.D z ∈ P.I^k * ⊤ := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc] at hz ⊢
    refine Submodule.mul_induction_on hz ?_ ?_
    · intro a ha b hb
      rw [P.diff_mul]
      exact Submodule.add_mem _ (Submodule.mul_mem_mul (P.stable a ha) hb)
        (Submodule.mul_mem_mul (P.sign_mem ha) (ih b hb))
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

/-- The cyclic quotient modulo products of k+1 elements of I followed
by an arbitrary element. -/
def cyclicQuotient (k : ℕ) : QuotientData P.degree P.D where
  N := P.truncation k
  graded n z hz := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    change GradedAlgebra.proj P.degree n (x + y) ∈ _
    rw [map_add]
    exact Submodule.add_mem_sup (P.commutator_graded n x hx) (P.ideal_graded _ n y hy)
  stable z hz := by
    obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hz
    rw [map_add]
    exact Submodule.add_mem_sup (P.commutator_stable x hx) (P.ideal_stable _ y hy)
  square z := by
    rw [P.diff_square]
    apply Submodule.mem_sup_left
    simpa [bracket] using P.bracket_mem P.curvature z

end TruthMines.Core.Geometry.Hodge.Semiregularity.Pair
