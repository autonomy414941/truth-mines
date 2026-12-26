/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.DoubleCentralizer

/-!
# Tensor decomposition and maximal commutative subalgebras

The centers of two mutual centralizers are identical as subalgebras
of the ambient algebra. A central simple subalgebra factors the
ambient algebra as its tensor product with the centralizer. For a
commutative simple subalgebra the square-dimension, self-centralizer,
and maximal commutative subalgebra conditions are equivalent.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open Module

namespace TruthMines.Core.Algebra.CentralSimple

universe u v
variable {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
variable (B : Subalgebra K A) [IsSimpleRing B]

local notation "C" => Subalgebra.centralizer K (B : Set A)

/-- The centers of mutual centralizers agree in the ambient algebra. -/
theorem centers_of_centralizers : (Subalgebra.center K C).map (C).val = (Subalgebra.center K B).map B.val := by
  ext x
  constructor
  · rintro ⟨c,hc,rfl⟩
    have hcc : c.val ∈ Subalgebra.centralizer K (C : Set A) := by
      apply (Subalgebra.mem_centralizer_iff K).mpr
      intro y hy
      exact congrArg Subtype.val ((Subalgebra.mem_center_iff.mp hc) ⟨y,hy⟩)
    rw [double_centralizer B] at hcc
    refine ⟨⟨c.val,hcc⟩,?_ ,rfl⟩
    apply Subalgebra.mem_center_iff.mpr
    intro d
    apply Subtype.ext
    exact (Subalgebra.mem_centralizer_iff K).mp c.prop d.val d.prop
  · rintro ⟨b,hb,rfl⟩
    have hbc : b.val ∈ C := by
      apply (Subalgebra.mem_centralizer_iff K).mpr
      intro y hy
      exact congrArg Subtype.val ((Subalgebra.mem_center_iff.mp hb) ⟨y,hy⟩)
    refine ⟨⟨b.val,hbc⟩,?_ ,rfl⟩
    apply Subalgebra.mem_center_iff.mpr
    intro c
    apply Subtype.ext
    exact ((Subalgebra.mem_centralizer_iff K).mp c.prop b.val b.prop).symm

/-- If the given simple subalgebra is central, the centralizer is
central as well. -/
theorem centralizer_isCentral [Algebra.IsCentral K B] : Algebra.IsCentral K C := by
  constructor
  intro x hx
  have hx' : x.val ∈ (Subalgebra.center K C).map (C).val := ⟨x,hx,rfl⟩
  rw [centers_of_centralizers B] at hx'
  obtain ⟨b,hb,he⟩ := hx'
  obtain ⟨a,ha⟩ := Algebra.IsCentral.out hb
  refine ⟨a,Subtype.ext ?_⟩
  change algebraMap K A a = x.val
  exact (congrArg Subtype.val ha).trans he

/-- Tensor factorization by a central simple subalgebra and its
centralizer, via the actual multiplication map. -/
def centralizerTensorEquiv [Algebra.IsCentral K B] : B ⊗[K] C ≃ₐ[K] A := by
  let : IsSimpleRing C := (centralizer_simple_finrank B).1
  let : IsSimpleRing (B ⊗[K] C) := centralSimple_tensor_simple K B C
  let f : B ⊗[K] C →ₐ[K] A := Algebra.TensorProduct.lift B.val (C).val
    (fun b c => (Subalgebra.mem_centralizer_iff K).mp c.prop b.val b.prop)
  have hd : Module.finrank K (B ⊗[K] C) = Module.finrank K A := by
    rw [Module.finrank_tensorProduct,(centralizer_simple_finrank B).2]
  exact AlgEquiv.ofBijective f ⟨f.toRingHom.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f.toLinearMap) hd).1 f.toRingHom.injective⟩

@[simp] theorem centralizerTensorEquiv_tmul [Algebra.IsCentral K B] (b : B) (c : C) :
    centralizerTensorEquiv B (b ⊗ₜ[K] c) = b.val*c.val := rfl

variable [IsMulCommutative B]

/-- The square dimension criterion for a commutative simple
subalgebra to be its own centralizer. -/
theorem square_finrank_iff_selfCentralizer : Module.finrank K A = Module.finrank K B ^ 2 ↔ C = B := by
  have hdim := (centralizer_simple_finrank B).2
  constructor
  · intro h
    have hle : B ≤ C := by
      intro x hx
      exact (Subalgebra.mem_centralizer_iff K).mpr (fun y hy => setLike_mul_comm hy hx)
    have he : Module.finrank K B = Module.finrank K C := by
      apply Nat.eq_of_mul_eq_mul_left (Module.finrank_pos (R := K) (M := B))
      rw [hdim,h,pow_two]
    symm
    apply Subalgebra.toSubmodule_injective
    exact Submodule.eq_of_le_of_finrank_eq hle he
  · intro h
    rw [h] at hdim
    rw [pow_two,hdim]

omit [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A] [IsSimpleRing B] in
/-- A commutative subalgebra is its own centralizer precisely when
it is maximal among commutative subalgebras. -/
theorem selfCentralizer_iff_maximalCommutative : C = B ↔
    ∀ D : Subalgebra K A, B ≤ D → IsMulCommutative D → D = B := by
  constructor
  · intro h D hBD hcomm
    let : IsMulCommutative D := hcomm
    apply le_antisymm ?_ hBD
    intro x hx
    rw [← h]
    exact (Subalgebra.mem_centralizer_iff K).mpr (fun y hy => setLike_mul_comm (hBD hy) hx)
  · intro h
    apply le_antisymm ?_ (fun x hx => (Subalgebra.mem_centralizer_iff K).mpr fun y hy => setLike_mul_comm hy hx)
    intro x hx
    let D := Algebra.adjoin K (insert x (B : Set A))
    have hcomm : IsMulCommutative D := by
      apply Algebra.isMulCommutative_adjoin
      intro a ha b hb hab
      have ha' : a = x ∨ a ∈ B := Set.mem_insert_iff.mp ha
      have hb' : b = x ∨ b ∈ B := Set.mem_insert_iff.mp hb
      rcases ha' with haeq | haB
      · subst a
        rcases hb' with hbeq | hbB
        · subst b; exact Commute.refl _
        · exact ((Subalgebra.mem_centralizer_iff K).mp hx b hbB).symm
      · rcases hb' with hbeq | hbB
        · subst b; exact (Subalgebra.mem_centralizer_iff K).mp hx a haB
        · exact setLike_mul_comm haB hbB
    have hBD : B ≤ D := fun y hy => Algebra.subset_adjoin (Set.mem_insert_of_mem _ hy)
    have hD := h D hBD hcomm
    have hxD : x ∈ D := Algebra.subset_adjoin (Set.mem_insert _ _)
    exact hD ▸ hxD

/-- The full maximal commutative subalgebra criterion, in particular
for every embedded field extension. -/
theorem square_finrank_iff_maximalCommutative : Module.finrank K A = Module.finrank K B ^ 2 ↔
    ∀ D : Subalgebra K A, B ≤ D → IsMulCommutative D → D = B :=
  (square_finrank_iff_selfCentralizer B).trans (selfCentralizer_iff_maximalCommutative B)

end TruthMines.Core.Algebra.CentralSimple
