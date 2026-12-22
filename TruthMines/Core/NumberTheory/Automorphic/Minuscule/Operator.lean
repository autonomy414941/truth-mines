/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Cosets

/-!
# Spherical double-coset action on the actual fixed space

One sums over the cosets xK, i.e. classes under right multiplication by K.
The resulting operator applies to any complex representation, and its
evaluation on unramified induction gives the familiar pointwise formula.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic

open scoped BigOperators

noncomputable section

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Representatives of a coset act identically on a vector fixed by the
actual finite-place integer subgroup. -/
theorem sphericalAction_eq_of_coset_eq (v : Arith.FinPlace K)
    (ρ : Representation ℂ (FinitePlaceGL n v) V) (w : sphericalInvariants v ρ)
    {x y : FinitePlaceGL n v}
    (h : QuotientGroup.mk (s := finitePlaceIntegralSubgroup n v) x = QuotientGroup.mk y) :
    ρ x w.val = ρ y w.val := by
  have hm : x⁻¹*y ∈ finitePlaceIntegralSubgroup n v := QuotientGroup.eq.mp h
  have hy : ρ (x⁻¹*y) w.val = w.val := w.property ⟨_,hm⟩
  calc
    ρ x w.val = ρ x (ρ (x⁻¹*y) w.val) := by rw [hy]
    _ = ρ (x*(x⁻¹*y)) w.val := by
      exact congrArg (fun m : Module.End ℂ V => m w.val) (map_mul ρ x (x⁻¹*y)).symm
    _ = ρ y w.val := by rw [← mul_assoc, mul_inv_cancel, one_mul]

theorem sphericalCosetSupport_smul_mem (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (k : finitePlaceIntegralSubgroup n v) {c : FinitePlaceGL n v ⧸ finitePlaceIntegralSubgroup n v}
    (hc : c ∈ sphericalCosetSupport v a) : k.val • c ∈ sphericalCosetSupport v a := by
  obtain ⟨g,hg,rfl⟩ := hc
  obtain ⟨x,hx,y,hy,rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  refine ⟨k.val*(x*a*y),?_,rfl⟩
  exact DoubleCoset.mem_doubleCoset.mpr
    ⟨k.val*x,(finitePlaceIntegralSubgroup n v).mul_mem k.property hx,y,hy,by group⟩

/-- Summing over the actual cosets lands in the fixed space: left
multiplication by an integral element is a permutation of the sum. -/
theorem sphericalHeckeSum_mem_invariants (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (ρ : Representation ℂ (FinitePlaceGL n v) V) (w : sphericalInvariants v ρ) :
    (∑ c ∈ (sphericalCosetSupport_finite v a).toFinset, ρ (Quotient.out c) w.val) ∈
      sphericalInvariants v ρ := by
  classical
  intro k
  let P := (sphericalCosetSupport_finite v a).toFinset
  let T : Equiv.Perm (FinitePlaceGL n v ⧸ finitePlaceIntegralSubgroup n v) :=
    MulAction.toPerm k.val
  let f (c : FinitePlaceGL n v ⧸ finitePlaceIntegralSubgroup n v) : V := ρ (Quotient.out c) w.val
  have hP c : c ∈ P ↔ c ∈ sphericalCosetSupport v a := by simp [P]
  have hperm : P.map T.toEmbedding = P := by
    ext c
    constructor
    · intro hc
      obtain ⟨d,hd,rfl⟩ := Finset.mem_map.mp hc
      have hd' : d ∈ sphericalCosetSupport v a := (hP _).mp hd
      exact (hP _).mpr (sphericalCosetSupport_smul_mem v a k hd')
    · intro hc
      refine Finset.mem_map.mpr ⟨T.symm c,?_,T.apply_symm_apply c⟩
      have hc' : c ∈ sphericalCosetSupport v a := (hP _).mp hc
      exact (hP _).mpr (sphericalCosetSupport_smul_mem v a k⁻¹ hc')
  change ρ k.val (∑ c ∈ P, f c) = ∑ c ∈ P, f c
  rw [map_sum]
  calc
    _ = ∑ c ∈ P, f (T c) := by
      apply Finset.sum_congr rfl
      intro c _
      change ρ k.val (ρ (Quotient.out c) w.val) = ρ (Quotient.out (T c)) w.val
      rw [← Module.End.mul_apply, ← map_mul]
      apply sphericalAction_eq_of_coset_eq v ρ w
      have hOut (d : FinitePlaceGL n v ⧸ finitePlaceIntegralSubgroup n v) :
          QuotientGroup.mk (Quotient.out d) = d := Quotient.out_eq d
      rw [hOut (T c)]
      change k.val • (QuotientGroup.mk (Quotient.out c) :
        FinitePlaceGL n v ⧸ finitePlaceIntegralSubgroup n v) = k.val • c
      rw [hOut c]
    _ = ∑ c ∈ P.map T.toEmbedding, f c := (Finset.sum_map P T.toEmbedding f).symm
    _ = _ := by rw [hperm]

/-- The unnormalized spherical double-coset operator, with the integer
subgroup of volume one. -/
def sphericalHeckeOperator (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (ρ : Representation ℂ (FinitePlaceGL n v) V) :
    sphericalInvariants v ρ →ₗ[ℂ] sphericalInvariants v ρ where
  toFun w := ⟨∑ c ∈ (sphericalCosetSupport_finite v a).toFinset, ρ (Quotient.out c) w.val,
    sphericalHeckeSum_mem_invariants v a ρ w⟩
  map_add' x y := by
    apply Subtype.ext
    simp [map_add,Finset.sum_add_distrib]
  map_smul' z x := by
    apply Subtype.ext
    simp [Finset.smul_sum]

private def principalValueAtLinear (v : Arith.FinPlace K) (α : Fin n → ℂˣ)
    (g : FinitePlaceGL n v) : UnramifiedPrincipalSeriesSpace v α →ₗ[ℂ] ℂ where
  toFun w := w.val.val g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of the reusable fixed-space operator is the actual
coset sum on normalized unramified induction. -/
theorem sphericalHeckeOperator_valueAt (v : Arith.FinPlace K) (a : FinitePlaceGL n v)
    (α : Fin n → ℂˣ) (w : UnramifiedSphericalSpace v α) (g : FinitePlaceGL n v) :
    UnramifiedSphericalSpace.valueAt v α
      (sphericalHeckeOperator (V := UnramifiedPrincipalSeriesSpace v α)
        v a (unramifiedPrincipalSeries v α) w) g =
      sphericalDoubleCosetValue v a α w g := by
  change principalValueAtLinear v α g
    (∑ c ∈ (sphericalCosetSupport_finite v a).toFinset,
      unramifiedPrincipalSeries v α (Quotient.out c) w.val) = _
  rw [map_sum]
  rfl

end

end TruthMines.Core.NumberTheory.Automorphic
