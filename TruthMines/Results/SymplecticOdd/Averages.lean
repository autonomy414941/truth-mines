module

public import TruthMines.Results.SymplecticOdd.Block
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus
open SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] [Finite G] {Λ : Submodule ℤ V} {A : Action G V Λ} {g k : G} {x : V}
  {W U : Submodule ℝ V} {H : Subgroup G}

/-- Sum without division. This works for every subgroup, also the trivial one. -/
def total (A : Action G V Λ) (H : Subgroup G) : V →ₗ[ℝ] V :=
  let := Fintype.ofFinite H
  ∑ h : H, (A.ρ h).toLinearMap

lemma total_apply (A : Action G V Λ) (H : Subgroup G) [Fintype H] (x : V) :
    total A H x = ∑ h : H, A.ρ h x := by
  unfold total
  rw [Subsingleton.elim (Fintype.ofFinite H) (inferInstance : Fintype H)]
  exact LinearMap.sum_apply _ _ _

lemma total_mem (A : Action G V Λ) (H : Subgroup G) (x : V) :
    total A H x ∈ tangent A H := by
  let := Fintype.ofFinite H
  intro a ha
  rw [total_apply,map_sum]
  apply Fintype.sum_equiv (Equiv.mulLeft (⟨a,ha⟩ : H))
  intro i
  exact (A.rho_mul a i x).symm

lemma total_act (ha : g ∈ H) (A : Action G V Λ) (x : V) :
    total A H (A.ρ g x) = total A H x := by
  let := Fintype.ofFinite H
  rw [total_apply,total_apply]
  apply Fintype.sum_equiv (Equiv.mulRight (⟨g,ha⟩ : H))
  intro i
  exact (A.rho_mul i g x).symm

lemma total_comm (hc : ∀ a ∈ H, Commute k a) (A : Action G V Λ) (x : V) :
    A.ρ k (total A H x) = total A H (A.ρ k x) := by
  let := Fintype.ofFinite H
  rw [total_apply,total_apply,map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← rho_mul,(hc a a.property).eq,rho_mul]

lemma total_of_mem [Fintype H] (hx : x ∈ tangent A H) :
    total A H x = (Fintype.card H : ℝ) • x := by
  rw [total_apply]
  simp only [show ∀ i : H, A.ρ i x = x from fun i => hx i i.property,
    Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]

lemma mem_of_total (hx : x ∈ tangent A H) (hw : total A H x ∈ W) : x ∈ W := by
  let := Fintype.ofFinite H
  have h : (Fintype.card H : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rwa [total_of_mem hx,W.smul_mem_iff h] at hw

/-- The part of the fixed space contributed by one orbit of blocks. -/
def part (A : Action G V Λ) (H : Subgroup G) (W : Submodule ℝ V) : Submodule ℝ V :=
  W.map (total A H)

lemma part_le (A : Action G V Λ) (H : Subgroup G) (W : Submodule ℝ V) :
    part A H W ≤ tangent A H := by
  rintro _ ⟨y,_,rfl⟩
  exact total_mem _ _ _

lemma part_push (h : g ∈ H) (A : Action G V Λ) (W : Submodule ℝ V) :
    part A H (push A g W) = part A H W := by
  ext v
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,(total_act h A y).symm⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨_,push_mem _ _ hy,total_act h A y⟩

lemma part_axis (A : Action G V Λ) (H : Subgroup G) (W : Submodule ℝ V) :
    part A H W = (axis A H W).map (total A H) := by
  refine le_antisymm ?_ (Submodule.map_mono inf_le_left)
  rintro _ ⟨v,hv,rfl⟩
  let K := steady A H W
  let := Fintype.ofFinite K
  have h : (Fintype.card K : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hv' : total A K v ∈ W := by
    rw [total_apply]
    exact W.sum_mem fun i _ => steady_mem i.property hv
  have e : total A H (total A K v) = (Fintype.card K : ℝ) • (total A H v) := by
    rw [total_apply A K v,map_sum]
    have eq (i : K) : total A H (A.ρ i v) = total A H v := total_act i.property.1 _ _
    simp only [eq,Finset.sum_const,Finset.card_univ,Nat.cast_smul_eq_nsmul]
  exact (((axis A H W).map (total A H)).smul_mem_iff h).mp
    ⟨_,⟨hv',total_mem A K v⟩,e⟩

lemma part_span (hw : Block A W) (hx : x ∈ tangent A H) :
    x ∈ Submodule.span ℝ (⋃ a : G, (part A H (push A a W) : Set V)) := by
  let S := Submodule.span ℝ (⋃ a : G, (part A H (push A a W) : Set V))
  apply mem_of_total hx
  change total A H x ∈ S
  apply hw.induction (P := fun v => total A H v ∈ S) _ _ _ x
  · intro a v hv
    apply Submodule.subset_span
    exact Set.mem_iUnion.mpr ⟨a,⟨_,push_mem A a hv,rfl⟩⟩
  · rw [map_zero]; exact S.zero_mem
  · intro x y hx hy
    rw [map_add]
    exact S.add_mem hx hy

end TruthMines.Results.SymplecticOdd
