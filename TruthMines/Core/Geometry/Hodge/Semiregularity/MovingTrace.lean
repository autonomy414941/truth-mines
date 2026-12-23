module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.MovingIdeal
import Mathlib.Tactic.Ring

/-!
# The period discrepancy of the Chern character

At a small extension, the shift of the trace of the curvature
power is given by insertion of the error, modulo exact cochains
and traces of the moving filtration. The trace after extension
need not be the extension of a trace on the central fibre.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Pair

open DirectSum TensorProduct

variable {K B R V : Type*} [Field K] [CommRing B] [Algebra K B]
  [Ring R] [Algebra K R] [AddCommGroup V] [Module K V]
  {P : Pair K R} (T : P.Trace V)
  {m J : Ideal B} {x z : B ⊗[K] R}

namespace Trace

/-- The scalar trace obtained by retaining one even cohomological degree
and testing in a quotient of the de Rham complex. -/
def testB (i : ℤ) (l : B ⊗[K] V →ₗ[K] K) : B ⊗[K] R →ₗ[K] K :=
  (l.comp (T.tr.lTensor B)).comp ((GradedAlgebra.proj P.degree i).lTensor B)

theorem testB_tmul (i : ℤ) (l : B ⊗[K] V →ₗ[K] K) (b : B) (r : R) :
    T.testB i l (b ⊗ₜ[K] r) = l (b ⊗ₜ[K] T.tr (GradedAlgebra.proj P.degree i r)) := by
  simp only [testB, LinearMap.comp_apply, LinearMap.lTensor_tmul]

theorem testB_isTrace (i : ℤ) (hi : Even i) (l : B ⊗[K] V →ₗ[K] K)
    (hl : ∀ y, l (T.d.lTensor B y) = 0) :
    IsTrace (P.signB B).toRingHom (P.D.lTensor B).toAddMonoidHom
      (T.testB i l).toAddMonoidHom := by
  let f (b : B) := (T.testB i l).comp (TensorProduct.mk K B R b)
  have hf (b : B) : IsTrace P.s.toRingHom P.D.toAddMonoidHom (f b).toAddMonoidHom := by
    refine P.trace_of_even _ ?_ ?_ ?_
    · intro r
      change T.testB i l (b ⊗ₜ[K] P.s r) = T.testB i l (b ⊗ₜ[K] r)
      rw [T.testB_tmul,T.testB_tmul,P.project_sign,GradedAlgebra.proj_apply,
        P.parity _ _ (decompose P.degree r i).property, ite_eq_left hi]
    · intro r hr
      change T.testB i l (b ⊗ₜ[K] r) = 0
      rw [T.testB_tmul, ← T.project, T.cyclic r hr, decompose_zero, DirectSum.zero_apply,
        Submodule.coe_zero, tmul_zero, map_zero]
    · intro r
      change T.testB i l (b ⊗ₜ[K] P.D r) = 0
      rw [T.testB_tmul, show GradedAlgebra.proj P.degree i (P.D r) =
        P.D (GradedAlgebra.proj P.degree (i-1) r) by rw [P.diff_proj, sub_add_cancel],
        T.chain, ← LinearMap.lTensor_tmul, hl]
  constructor
  · intro a b
    change T.testB i l (a*b) = T.testB i l (b * P.signB B a)
    induction a using TensorProduct.inductionOn with
    | add a c h₁ h₂ => rw [add_mul, map_add, h₁, h₂, map_add, mul_add, map_add]
    | tmul a r =>
      induction b using TensorProduct.inductionOn with
      | add b c h₁ h₂ => rw [mul_add, map_add, h₁, h₂, add_mul, map_add]
      | tmul b s =>
        rw [Algebra.TensorProduct.tmul_mul_tmul, P.signB_tmul B,
          Algebra.TensorProduct.tmul_mul_tmul, mul_comm b a]
        exact (hf (a*b)).cyclic r s
  · intro a
    change T.testB i l (P.D.lTensor B a) = 0
    induction a using TensorProduct.inductionOn with
    | add a c h₁ h₂ => rw [map_add,map_add,h₁,h₂,add_zero]
    | tmul b r =>
      rw [LinearMap.lTensor_tmul]
      exact (hf b).closed r

theorem testB_eq {i : ℤ} (l : B ⊗[K] V →ₗ[K] K) {y : B ⊗[K] R}
    (hy : y ∈ coefficients (⊤ : Ideal B) (P.degree i)) :
    T.testB i l y = l (T.tr.lTensor B y) := by
  apply coefficients.induction hy
  · intro b _ r hr
    rw [T.testB_tmul,LinearMap.lTensor_tmul,GradedAlgebra.proj_apply,
      decompose_of_mem_same _ hr]
  · intro a b ha hb
    rw [map_add,ha,hb,map_add,map_add]

end Trace
end TruthMines.Core.Geometry.Hodge.Semiregularity.Pair

namespace TruthMines.Core.Geometry.Hodge.Semiregularity.Pair

open TensorProduct

variable {K B R V : Type*} [Field K] [CommRing B] [Algebra K B]
  [Ring R] [Algebra K R] [AddCommGroup V] [Module K V]
  {P : Pair K R} {m J : Ideal B} {x z : B ⊗[K] R}

theorem degree_two_pow {a : B ⊗[K] R} (ha : a ∈ coefficients (⊤ : Ideal B) (P.degree 2))
    (k : ℕ) : a^k ∈ coefficients (⊤ : Ideal B) (P.degree (2*(k:ℤ))) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, mul_zero]
    exact coefficients.tmul (b := 1) (x := 1) Submodule.mem_top (SetLike.one_mem_graded P.degree)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact coefficients.mono le_top le_rfl
      (coefficients.mul ih ha (fun _ h₁ _ h₂ => SetLike.mul_mem_graded h₁ h₂))

namespace MovingIdeal.Error

variable {M : P.MovingIdeal J} (h : M.Error m x z) (T : P.Trace V)

include h in
theorem inserted_degree (k : ℕ) :
    P.curvatureB B^k * z ∈ coefficients J (P.degree (2*(k:ℤ)+2)) := by
  have ha : P.curvatureB B ∈ coefficients (⊤ : Ideal B) (P.degree 2) :=
    coefficients.tmul Submodule.mem_top P.curvature
  have h' := coefficients.mul (W := P.degree (2*(k:ℤ)+2)) (degree_two_pow ha k) h.degree
    (fun _ h₁ _ h₂ => SetLike.mul_mem_graded h₁ h₂)
  rwa [Ideal.top_mul] at h'

variable [CharZero K]

include h in
/-- The period discrepancy equals the small-ideal error paired with
the curvature power, modulo traces of moving filtered powers and exact
cochains. All powers are ordered products. -/
theorem variation (k : ℕ) (l : B ⊗[K] V →ₗ[K] K)
    (hl : ∀ y, l (T.d.lTensor B y) = 0)
    (hp : ∀ r ∈ M.sub, r ∈ coefficients (⊤ : Ideal B) (P.degree 2) →
      l (T.tr.lTensor B (r^(k+1))) = 0) :
    l (T.tr.lTensor B (P.curvatureB B^(k+1))) =
      (k+1) • l (T.tr.lTensor B (P.curvatureB B^k * z)) := by
  let _ := unique_div K K
  have hf : P.curvatureB B ∈ coefficients (⊤ : Ideal B) (P.degree 2) :=
    coefficients.tmul Submodule.mem_top P.curvature
  have hr : curvature P x - z ∈ coefficients (⊤ : Ideal B) (P.degree 2) :=
    Submodule.sub_mem _ (Submodule.add_mem _ hf
      (coefficients.mono le_top le_rfl (P.defect_degree h.point)))
      (coefficients.mono le_top le_rfl h.degree)
  have hi : Even (2*(k:ℤ)+2) := ⟨k+1,by ring⟩
  have hh := trace_linearize (T.testB_isTrace _ hi l hl) h.small h.point
    (coefficients.mono le_rfl le_top h.degree) k
  change T.testB _ l (P.curvatureB B^(k+1)) - T.testB _ l ((curvature P x - z)^(k+1)) =
    (k+1) • T.testB _ l (P.curvatureB B^k * z) at hh
  have hd {a : B ⊗[K] R} (ha : a ∈ coefficients (⊤ : Ideal B) (P.degree 2)) :
      a^(k+1) ∈ coefficients (⊤ : Ideal B) (P.degree (2*(k:ℤ)+2)) := by
    simpa only [Nat.cast_add,Nat.cast_one,mul_add,mul_one] using degree_two_pow ha (k+1)
  rw [T.testB_eq l (hd hf), T.testB_eq l (hd hr),
    T.testB_eq l (coefficients.mono le_top le_rfl (h.inserted_degree k)),
    hp _ h.residual hr,sub_zero] at hh
  exact hh

end MovingIdeal.Error
end TruthMines.Core.Geometry.Hodge.Semiregularity.Pair
