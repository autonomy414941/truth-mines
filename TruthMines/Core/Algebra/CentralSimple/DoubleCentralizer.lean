/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SimpleModuleCommutant
public import TruthMines.Core.Algebra.CentralSimple.EmbeddingBimodule
public import TruthMines.Core.Algebra.CentralSimple.TensorSimple
public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The double centralizer theorem

The centralizer of a simple subalgebra of a finite central simple
algebra is simple, its dimension is complementary, and its own
centralizer is the original subalgebra. Neither centrality of the
subalgebra nor separability of its center is assumed.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct Module MulOpposite

namespace TruthMines.Core.Algebra.CentralSimple

universe u v
variable {K : Type u} {A : Type v} [Field K] [Ring A] [Algebra K A]
variable (B : Subalgebra K A)

local notation "S" => B ⊗[K] Aᵐᵒᵖ
local notation "V" => EmbeddingBimodule B.val
local notation "C" => Subalgebra.centralizer K (B : Set A)

/-- The centralizer acts by left multiplication on the actual
embedding bimodule, commuting with both of its actions. -/
def centralizerEndHom : C →ₐ[K] Module.End S V where
  toFun c := {
    toFun := fun x => (show V from c.val * (show A from x))
    map_add' := by intro x y; change c.val*((show A from x)+(show A from y)) = _; rw [mul_add]; rfl
    map_smul' := by
      intro t x
      change (show V from c.val * (show A from t • x)) = t • (show V from c.val * (show A from x))
      induction t using TensorProduct.inductionOn with
      | add t s ht hs =>
        rw [add_smul,add_smul]
        change c.val * ((show A from t • x) + (show A from s • x)) = _
        rw [mul_add]
        exact congrArg₂ (· + ·) ht hs
      | tmul b a =>
        rw [embeddingBimodule_tmul_smul,embeddingBimodule_tmul_smul]
        change c.val * (b.val * (show A from x) * unop a) = b.val * (c.val * (show A from x)) * unop a
        have hc := ((Subalgebra.mem_centralizer_iff K).mp c.prop) b.val b.prop
        let xA : A := x
        change c.val * (b.val * xA * unop a) = b.val * (c.val * xA) * unop a
        calc
          c.val * (b.val * xA * unop a) = (c.val*b.val)*xA*unop a := by simp [mul_assoc]
          _ = (b.val*c.val)*xA*unop a := by rw [hc]
          _ = _ := by simp [mul_assoc] }
  map_one' := by apply LinearMap.ext; intro x; exact one_mul (show A from x)
  map_mul' c d := by apply LinearMap.ext; intro x; exact mul_assoc c.val d.val (show A from x)
  map_zero' := by apply LinearMap.ext; intro x; exact zero_mul (show A from x)
  map_add' c d := by apply LinearMap.ext; intro x; exact add_mul c.val d.val (show A from x)
  commutes' a := by
    apply LinearMap.ext
    intro x
    change algebraMap K A a * (show A from x) = a • (show A from x)
    exact (Algebra.smul_def a _).symm

/-- The endomorphism algebra of the embedding bimodule is exactly the
ordinary centralizer in A, with evaluation at one as inverse. -/
def centralizerEndEquiv : C ≃ₐ[K] Module.End S V := by
  apply AlgEquiv.ofBijective (centralizerEndHom B)
  constructor
  · intro c d h
    have hh := congrArg (fun f : Module.End S V => (show A from f (show V from (1 : A)))) h
    change c.val * 1 = d.val * 1 at hh
    exact Subtype.ext (by simpa using hh)
  · intro f
    let c : A := f (show V from (1 : A))
    have hright (x : A) : (show A from f (show V from x)) = c * x := by
      have h := f.map_smul ((1 : B) ⊗ₜ[K] op x) (show V from (1 : A))
      rw [embeddingBimodule_tmul_smul,embeddingBimodule_tmul_smul] at h
      change (show A from f (show V from (B.val 1 * 1 * unop (op x)))) = B.val 1 * c * unop (op x) at h
      simpa using h
    have hc : c ∈ C := by
      apply (Subalgebra.mem_centralizer_iff K).mpr
      intro b hb
      let b' : B := ⟨b,hb⟩
      have h := f.map_smul (b' ⊗ₜ[K] (1 : Aᵐᵒᵖ)) (show V from (1 : A))
      rw [embeddingBimodule_tmul_smul,embeddingBimodule_tmul_smul] at h
      change (show A from f (show V from (b*1*1))) = b*c*1 at h
      have hb1 : (show V from b*1*1) = (show V from b) := (mul_one (b*1)).trans (mul_one b)
      have hL : (show A from f (show V from b)) = b*c :=
        (congrArg (fun x : V => (show A from f x)) hb1.symm).trans (h.trans (mul_one (b*c)))
      exact hL.symm.trans (hright b)
    refine ⟨⟨c,hc⟩,?_⟩
    apply LinearMap.ext
    intro x
    exact (hright (show A from x)).symm

variable [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]

/-- The simple centralizer and complementary dimension parts of the
classical centralizer theorem. -/
theorem centralizer_simple_finrank [IsSimpleRing B] : IsSimpleRing C ∧
    Module.finrank K B * Module.finrank K C = Module.finrank K A := by
  let : IsSimpleRing S := IsSimpleRing.of_ringEquiv (Algebra.TensorProduct.comm K Aᵐᵒᵖ B).toRingEquiv
    (centralSimple_tensor_simple K Aᵐᵒᵖ B)
  let : Nontrivial V := inferInstanceAs (Nontrivial A)
  have h := simpleArtinian_end_simple_finrank K S V
  let : IsSimpleRing C := IsSimpleRing.of_ringEquiv (centralizerEndEquiv B).symm.toRingEquiv h.1
  refine ⟨inferInstance,?_⟩
  have hd := h.2
  rw [← (centralizerEndEquiv B).toLinearEquiv.finrank_eq,Module.finrank_tensorProduct,
    ← (MulOpposite.opLinearEquiv K (M := A)).finrank_eq] at hd
  change (Module.finrank K B * Module.finrank K A) * Module.finrank K C = Module.finrank K A ^ 2 at hd
  apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := A))
  calc
    (Module.finrank K B * Module.finrank K C) * Module.finrank K A =
        (Module.finrank K B * Module.finrank K A) * Module.finrank K C := by ring
    _ = _ := by rw [hd,pow_two]

/-- The double centralizer is the original subalgebra. -/
theorem double_centralizer [IsSimpleRing B] :
    Subalgebra.centralizer K (C : Set A) = B := by
  let : IsSimpleRing C := (centralizer_simple_finrank B).1
  have hB := (centralizer_simple_finrank B).2
  have hC := (centralizer_simple_finrank C).2
  apply Subalgebra.toSubmodule_injective
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · intro x hx
    apply (Subalgebra.mem_centralizer_iff K).mpr
    intro y hy
    exact (((Subalgebra.mem_centralizer_iff K).mp hy) x hx).symm
  · change Module.finrank K B = Module.finrank K (Subalgebra.centralizer K (C : Set A))
    apply Nat.eq_of_mul_eq_mul_right (Module.finrank_pos (R := K) (M := C))
    rw [hB,mul_comm _ (Module.finrank K C),hC]

/-- The full double centralizer theorem for any simple subalgebra. -/
theorem centralizer_theorem [IsSimpleRing B] :
    IsSimpleRing C ∧ Module.finrank K B * Module.finrank K C = Module.finrank K A ∧
    Subalgebra.centralizer K (C : Set A) = B :=
  ⟨(centralizer_simple_finrank B).1,(centralizer_simple_finrank B).2,double_centralizer B⟩

end TruthMines.Core.Algebra.CentralSimple
