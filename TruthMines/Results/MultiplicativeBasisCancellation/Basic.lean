/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.MultiplicativeBasisCancellation.Statement
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic

@[expose] public section
namespace TruthMines.Results.MultiplicativeBasisCancellation

open Module Finset
open scoped Classical

noncomputable section

variable {K V W Z : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] [AddCommGroup Z] [Module K Z]

@[simp] theorem directProduct_apply (μ : BilinearProduct K V) (ν : BilinearProduct K W)
    (x y : V × W) : directProduct μ ν x y=(μ x.1 y.1,ν x.2 y.2) := rfl

@[simp] theorem scalarProduct_apply (x y : K) : scalarProduct K x y=x*y := rfl

theorem transport {μ : BilinearProduct K V} {ν : BilinearProduct K W}
    (e : V ≃ₗ[K] W) (he : ∀ x y,e (μ x y)=ν (e x) (e y))
    (h : HasMultiplicativeBasis μ) : HasMultiplicativeBasis ν := by
  obtain ⟨I,hI,b,hb⟩ := h
  refine ⟨I,hI,b.map e,fun i j => ?_⟩
  obtain ⟨k,c,hk⟩ := hb i j
  refine ⟨k,c,?_⟩
  simp only [Basis.map_apply,← he,hk,map_smul]

theorem directProduct_has {μ : BilinearProduct K V} {ν : BilinearProduct K W}
    (h : HasMultiplicativeBasis μ) (h' : HasMultiplicativeBasis ν) :
    HasMultiplicativeBasis (directProduct μ ν) := by
  obtain ⟨I,hI,b,hb⟩ := h
  obtain ⟨J,hJ,c,hc⟩ := h'
  letI : Fintype I := hI
  letI : Fintype J := hJ
  refine ⟨I⊕J,inferInstance,b.prod c,?_⟩
  intro i j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      obtain ⟨k,a,ha⟩ := hb i j
      exact ⟨Sum.inl k,a,by ext <;> simp [ha]⟩
    | inr j => exact ⟨Sum.inl i,0,by ext <;> simp⟩
  | inr i =>
    cases j with
    | inl j => exact ⟨Sum.inr i,0,by ext <;> simp⟩
    | inr j =>
      obtain ⟨k,a,ha⟩ := hc i j
      exact ⟨Sum.inr k,a,by ext <;> simp [ha]⟩

theorem directProduct_assoc {μ : BilinearProduct K V} {ν : BilinearProduct K W}
    {τ : BilinearProduct K Z}
    (h : HasMultiplicativeBasis (directProduct (directProduct μ ν) τ)) :
    HasMultiplicativeBasis (directProduct μ (directProduct ν τ)) :=
  transport (LinearEquiv.prodAssoc K V W Z) (fun _ _ => rfl) h

theorem directProduct_comm {μ : BilinearProduct K V} {ν : BilinearProduct K W}
    (h : HasMultiplicativeBasis (directProduct μ ν)) :
    HasMultiplicativeBasis (directProduct ν μ) :=
  transport (LinearEquiv.prodComm K V W) (fun _ _ => rfl) h

theorem zero_has (m : ℕ) : HasMultiplicativeBasis (0 : BilinearProduct K (Fin m→K)) :=
  ⟨Fin m,inferInstance,Pi.basisFun K (Fin m),fun i _ => ⟨i,0,by simp⟩⟩

/-- Retain every nonzero product target and extend using only projected
basis vectors. This is cancellation for a zero-product direct summand. -/
theorem zero_cancel (μ : BilinearProduct K V)
    (h : HasMultiplicativeBasis (directProduct μ (0 : BilinearProduct K W))) :
    HasMultiplicativeBasis μ := by
  classical
  obtain ⟨I,hI,b,hb⟩ := h
  letI : Fintype I := hI
  let v (i : I) := (b i).1
  let S : Set I := {i | (b i).2=0}
  have hS : LinearIndepOn K v S := by
    change LinearIndependent K (fun i : S => v i.val)
    apply LinearIndependent.of_comp (LinearMap.inl K V W)
    have he : (LinearMap.inl K V W) ∘ (fun i : S => v i.val) = fun i : S => b i.val := by
      funext i
      exact Prod.ext rfl i.prop.symm
    rw [he]
    exact b.linearIndependent.comp Subtype.val Subtype.val_injective
  let T := hS.extend (Set.subset_univ S)
  have hST : S⊆T := hS.subset_extend _
  have hvspan : Submodule.span K (Set.range v)=⊤ := by
    apply top_unique
    intro x _
    have he := congrArg (LinearMap.fst K V W) (b.sum_repr (x,0))
    simp only [map_sum,map_smul,LinearMap.fst_apply] at he
    rw [← he]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨i,rfl⟩))
  have hTspan : Submodule.span K (Set.range (fun i : T => v i.val))=⊤ := by
    have he := hS.span_image_extend_eq_span_image (Set.subset_univ S)
    rw [Set.image_univ,hvspan] at he
    simpa only [T,Set.image_eq_range] using he
  letI : Fintype T := Fintype.ofFinite T
  let b' : Basis T K V := Basis.mk (hS.linearIndepOn_extend _).linearIndependent_restrict
    (by change ⊤ ≤ Submodule.span K (Set.range (fun i : T => v i.val)); rw [hTspan])
  refine ⟨T,inferInstance,b',fun i j => ?_⟩
  obtain ⟨k,a,ha⟩ := hb i.val j.val
  simp only [directProduct_apply,LinearMap.zero_apply,Prod.smul_mk] at ha
  have hfirst := congrArg Prod.fst ha
  by_cases hzero : a=0
  · exact ⟨i,0,by simpa [b',Basis.mk_apply,v,hzero] using hfirst⟩
  have hsecond : a • (b k).2=0 := (congrArg Prod.snd ha).symm
  have hk : k∈S := (smul_eq_zero.mp hsecond).resolve_left hzero
  exact ⟨⟨k,hST hk⟩,a,by simpa [b',Basis.mk_apply,v] using hfirst⟩

end
end TruthMines.Results.MultiplicativeBasisCancellation
