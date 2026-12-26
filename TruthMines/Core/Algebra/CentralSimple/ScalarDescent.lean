/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.RingTheory.SimpleRing.Basic
public import Mathlib.Algebra.Central.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Descent of centrality and simplicity along field extension

An algebra that becomes central and simple after extension of the
scalar field was already central and simple. Use genuine base change
of submodules, which reflects order and equality by faithful flatness.
In particular this applies to the actual regular splitting of crossed
products.
-/

@[expose] public noncomputable section

open scoped TensorProduct
open TensorProduct

namespace TruthMines.Core.Algebra.CentralSimple

variable (K L A : Type*) [Field K] [Field L] [Algebra K L]
  [Ring A] [Algebra K A]

/-- Centrality descends from a field extension. -/
theorem isCentral_of_baseChange [Algebra.IsCentral L (L ⊗[K] A)] : Algebra.IsCentral K A := by
  let P := (Subalgebra.center K A).toSubmodule
  let Q := (⊥ : Subalgebra K A).toSubmodule
  have hle : P.baseChange L ≤ Q.baseChange L := by
    rw [Submodule.baseChange_eq_span,Submodule.span_le]
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x ∈ Subalgebra.center K A := hx
    rw [Subalgebra.mem_center_iff] at hx'
    have hc : (1 : L) ⊗ₜ[K] x ∈ Subalgebra.center L (L ⊗[K] A) := by
      rw [Subalgebra.mem_center_iff]
      intro y
      induction y using TensorProduct.inductionOn with
      | add a b ha hb => rw [add_mul,mul_add,ha,hb]
      | tmul a b => simp only [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul,hx' b]
    obtain ⟨l,hl⟩ := Algebra.IsCentral.out hc
    change l ⊗ₜ[K] (1 : A) = 1 ⊗ₜ[K] x at hl
    change (1 : L) ⊗ₜ[K] x ∈ Q.baseChange L
    rw [← hl]
    exact Submodule.tmul_mem_baseChange_of_mem l (show (1 : A) ∈ Q from (⊥ : Subalgebra K A).one_mem)
  have hpq : P ≤ Q := (Submodule.baseChange_le_iff (A := L)).1 hle
  exact ⟨fun x hx => hpq hx⟩

/-- A two-sided ideal extends to a two-sided ideal of the scalar
extension, with underlying submodule the usual base change. -/
def extendTwoSidedIdeal (I : TwoSidedIdeal A) : TwoSidedIdeal (L ⊗[K] A) := by
  let P := I.asIdeal.restrictScalars K
  let Q := P.baseChange L
  have hleft : ∀ (a b : L ⊗[K] A), b ∈ Q → a*b ∈ Q := by
    intro a b hb
    obtain ⟨w,hw⟩ := P.toBaseChange_surjective' L hb
    rw [← hw]
    clear hw hb b
    induction w using TensorProduct.inductionOn with
    | add u v hu hv =>
      rw [map_add,Submodule.coe_add,mul_add]
      exact Q.add_mem hu hv
    | tmul l x =>
      rw [Submodule.coe_toBaseChange_tmul]
      induction a using TensorProduct.inductionOn with
      | add u v hu hv => rw [add_mul]; exact Q.add_mem hu hv
      | tmul r y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.tmul_mem_baseChange_of_mem _ (show y * (x : A) ∈ P from
          I.mul_mem_left y x (show (x : A) ∈ I from x.prop))
  have hright : ∀ (a b : L ⊗[K] A), a ∈ Q → a*b ∈ Q := by
    intro a b ha
    obtain ⟨w,hw⟩ := P.toBaseChange_surjective' L ha
    rw [← hw]
    clear hw ha a
    induction w using TensorProduct.inductionOn with
    | add u v hu hv =>
      rw [map_add,Submodule.coe_add,add_mul]
      exact Q.add_mem hu hv
    | tmul l x =>
      rw [Submodule.coe_toBaseChange_tmul]
      induction b using TensorProduct.inductionOn with
      | add u v hu hv => rw [mul_add]; exact Q.add_mem hu hv
      | tmul r y =>
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.tmul_mem_baseChange_of_mem _ (show (x : A) * y ∈ P from
          I.mul_mem_right x y (show (x : A) ∈ I from x.prop))
  exact TwoSidedIdeal.mk' (Q : Set (L ⊗[K] A)) Q.zero_mem Q.add_mem Q.neg_mem
    (fun {a b} hb => hleft a b hb) (fun {a b} ha => hright a b ha)

@[simp] theorem mem_extendTwoSidedIdeal (I : TwoSidedIdeal A) (x : L ⊗[K] A) :
    x ∈ extendTwoSidedIdeal K L A I ↔ x ∈ (I.asIdeal.restrictScalars K).baseChange L := by
  simp [extendTwoSidedIdeal]

/-- Simplicity descends from a field extension. Faithful flatness implies
that a two-sided ideal whose extension is zero or the whole ring was
itself zero or the whole original ring. -/
theorem isSimpleRing_of_baseChange [Nontrivial A] [IsSimpleRing (L ⊗[K] A)] : IsSimpleRing A := by
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  let P := I.asIdeal.restrictScalars K
  let J := extendTwoSidedIdeal K L A I
  rcases eq_bot_or_eq_top J with hJ | hJ
  · left
    have hQ : P.baseChange L = ⊥ := by
      ext x
      change x ∈ P.baseChange L ↔ x ∈ (⊥ : Submodule L (L ⊗[K] A))
      have h := mem_extendTwoSidedIdeal K L A I x
      change x ∈ J ↔ x ∈ P.baseChange L at h
      rw [hJ] at h
      simpa using h.symm
    have hP : P = ⊥ := Submodule.baseChange_injective (by rw [hQ,Submodule.baseChange_bot])
    ext x
    change x ∈ P ↔ x ∈ (⊥ : TwoSidedIdeal A)
    rw [hP]
    simp
  · right
    have hQ : P.baseChange L = ⊤ := by
      ext x
      have h := mem_extendTwoSidedIdeal K L A I x
      change x ∈ J ↔ x ∈ P.baseChange L at h
      rw [hJ] at h
      simpa using h.symm
    have hP : P = ⊤ := Submodule.baseChange_injective (by rw [hQ,Submodule.baseChange_top])
    ext x
    change x ∈ P ↔ x ∈ (⊤ : TwoSidedIdeal A)
    rw [hP]
    simp

end TruthMines.Core.Algebra.CentralSimple
