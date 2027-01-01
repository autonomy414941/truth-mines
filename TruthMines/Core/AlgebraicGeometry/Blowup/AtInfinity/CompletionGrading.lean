/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.CompletionInitialForms
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalAffine

/-! # All degrees of the projective-completion grading

The independent polynomial grading on gr(I)[S] assigns every old
linear initial form and S degree one. Its nth component is the centre
span of products of n such linear forms. The true normal-algebra
isomorphism takes these components exactly to the actual pieces of
gr((I,s)), for every degree over an arbitrary coefficient ring. -/

@[expose] public noncomputable section
open Polynomial
open scoped Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
universe u
variable {R : Type u} [CommRing R] (I : Ideal R)
local notation "Jt" => center I
local notation "P" => (normalRing I)[X]

def completionLinear : Submodule (R ⧸ I) P :=
  (normalHomogeneous I 1).map (Polynomial.CAlgHom (R := R ⧸ I) (A := normalRing I)).toLinearMap ⊔
    Submodule.span (R ⧸ I) {X}

def completionComponent (n : ℕ) : Submodule (R ⧸ I) P := (completionLinear I)^n

private theorem one_iff {D : Type u} [CommRing D] (K : Ideal D) (v : normalRing K) :
    v ∈ normalHomogeneous K 1 ↔ ∃ a : K, normalLinearInitial K a = v := by
  rw [← normalHomogeneous_one_range]
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := K.toCotangent_surjective x
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨K.toCotangent a,rfl⟩

private theorem center_smul_X (r : R) : (Ideal.Quotient.mk I r) • (X : P) =
    C (algebraMap R (normalRing I) r) * X := by
  rw [Algebra.smul_def]
  rfl

private theorem mem_completionLinear (p : P) :
    p ∈ completionLinear I ↔ ∃ (a : I) (r : R),
      C (normalLinearInitial I a) + C (algebraMap R (normalRing I) r) * X = p := by
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨z,hz,rfl⟩ := hu
    obtain ⟨a,rfl⟩ := (one_iff I z).mp hz
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hv
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨a,r,congrArg (C (normalLinearInitial I a) + ·) (center_smul_X I r).symm⟩
  · rintro ⟨a,r,rfl⟩
    refine Submodule.mem_sup.mpr ⟨_,⟨_,(one_iff I _).mpr ⟨a,rfl⟩,rfl⟩,_,?_,rfl⟩
    exact Submodule.mem_span_singleton.mpr ⟨Ideal.Quotient.mk I r,center_smul_X I r⟩

theorem linear_iff (p : P) :
    p ∈ completionLinear I ↔ conormalCompletionEquiv I p ∈ normalHomogeneous Jt 1 := by
  rw [mem_completionLinear,one_iff]
  constructor
  · rintro ⟨a,r,rfl⟩
    exact ⟨_,(completion_linear_realize I a r).symm⟩
  · rintro ⟨b,hb⟩
    obtain ⟨a,r,ha⟩ := completion_linear_decompose I b
    exact ⟨a,r,(conormalCompletionEquiv I).injective (ha.symm.trans hb)⟩

theorem degree_zero_iff (p : P) :
    p ∈ completionComponent I 0 ↔ conormalCompletionEquiv I p ∈ normalHomogeneous Jt 0 := by
  rw [completionComponent,pow_zero,normalHomogeneous_zero,Submodule.mem_one,Submodule.mem_one]
  constructor
  · rintro ⟨c,rfl⟩
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨Ideal.Quotient.mk Jt (C r),(completion_base I r).symm⟩
  · rintro ⟨b,hb⟩
    obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective b
    refine ⟨Ideal.Quotient.mk I (q.eval 0),(conormalCompletionEquiv I).injective ?_⟩
    change conormalCompletionEquiv I (C (algebraMap R (normalRing I) (q.eval 0))) = _
    rw [completion_base,← hb]
    exact (time_scalar_eval I q).symm

/-- Both inclusions of the genuine nth components, not just a
bijection of the underlying ungraded rings. -/
theorem completionComponent_iff (n : ℕ) (p : P) :
    p ∈ completionComponent I n ↔ conormalCompletionEquiv I p ∈ normalHomogeneous Jt n := by
  induction n generalizing p with
  | zero => exact degree_zero_iff I p
  | succ n ih =>
    have hw : completionComponent I (n+1) = completionComponent I n * completionLinear I := pow_succ ..
    rw [hw,← normalHomogeneous_mul]
    constructor
    · intro hp
      apply Submodule.mul_induction_on (C := fun z : P ↦ conormalCompletionEquiv I z ∈
        normalHomogeneous Jt n * normalHomogeneous Jt 1) hp
      · intro x hx y hy
        rw [(conormalCompletionEquiv I).map_mul]
        exact Submodule.mul_mem_mul ((ih _).mp hx) ((linear_iff I _).mp hy)
      · intro x y hx hy
        rw [(conormalCompletionEquiv I).map_add]
        exact Submodule.add_mem _ hx hy
    · intro hp
      have back (v : normalRing Jt) (hv : v ∈ normalHomogeneous Jt n * normalHomogeneous Jt 1) :
          (conormalCompletionEquiv I).symm v ∈ completionComponent I n * completionLinear I := by
        apply Submodule.mul_induction_on (C := fun z : normalRing Jt ↦
          (conormalCompletionEquiv I).symm z ∈ completionComponent I n * completionLinear I) hv
        · intro x hx y hy
          rw [(conormalCompletionEquiv I).symm.map_mul]
          apply Submodule.mul_mem_mul
          · apply (ih _).mpr
            rwa [RingEquiv.apply_symm_apply]
          · apply (linear_iff I _).mpr
            rwa [RingEquiv.apply_symm_apply]
        · intro x y hx hy
          rw [(conormalCompletionEquiv I).symm.map_add]
          exact Submodule.add_mem _ hx hy
      simpa only [RingEquiv.symm_apply_apply] using back _ hp

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
