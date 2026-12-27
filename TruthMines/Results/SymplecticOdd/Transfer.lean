module

public import TruthMines.Results.SymplecticOdd.Copies
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticOdd

open SymplecticTorus
open SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V} {A : Action G V Λ} {r a b k : G} {x y d z : V}
  {W : Submodule ℝ V} {H : Subgroup G} {s : Finset G}

def Away (A : Action G V Λ) (H : Subgroup G) (W : Submodule ℝ V) (b : G) : Prop :=
  ∀ a ∈ H, push A b W ≠ push A a W

lemma Away.mul (hb : Away A H W b) (ha : a ∈ H) : Away A H W (a*b) := by
  intro i hi e
  apply hb (a⁻¹*i) (H.mul_mem (H.inv_mem ha) hi)
  rw [push_mul A a⁻¹ i,← e,← push_mul,inv_mul_cancel_left]

lemma Copies.invariant (c : Copies A x W r d s k z) (hw : Block A W)
    (hs : ∀ i, i ∈ s ↔ i ∈ H) (ha : a ∈ H) (v : V) :
    A.ρ k (A.ρ a v) = A.ρ a (A.ρ k v) ∧ ⟪A.ρ a v,z⟫ = ⟪v,z⟫ := by
  apply hw.induction (P := fun y =>
    A.ρ k (A.ρ a y) = A.ρ a (A.ρ k y) ∧ ⟪A.ρ a y,z⟫ = ⟪y,z⟫) _ _ _ v
  · intro b y hy
    by_cases hb : Away A H W b
    · have h₁ := c.outside b (fun i hi => hb i ((hs i).mp hi)) _ hy
      have h₂ := c.outside (a*b) (fun i hi => hb.mul ha i ((hs i).mp hi)) _ hy
      rw [h₁.1,h₁.2,← rho_mul A a b,h₂.1,h₂.2]
      exact ⟨rfl,rfl⟩
    unfold Away at hb
    push Not at hb
    obtain ⟨i,hi,e⟩ := hb
    obtain ⟨u,hu,eu⟩ := show A.ρ b y ∈ push A i W from e ▸ push_mem A b hy
    change A.ρ i u = _ at eu
    have h₁ := c.onBlock i ((hs i).mpr hi) _ hu
    have h₂ := c.onBlock (a*i) ((hs _).mpr (H.mul_mem ha hi)) _ hu
    rw [← eu,h₁.1,h₁.2,← rho_mul A a i,h₂.1,h₂.2,rho_mul]
    exact ⟨rfl,rfl⟩
  · simp
  · rintro u v ⟨hu,hu'⟩ ⟨hv,hv'⟩
    simp only [map_add,hu,hv,inner_add_left,hu',hv',and_self]

lemma Copies.preserves (c : Copies A x W r d s k z) (hw : Block A W)
    (hs : ∀ i, i ∈ s ↔ i ∈ H) : preserves A H x k := by
  constructor
  · intro a ha
    apply A.faithful
    ext v
    rw [rho_mul,rho_mul]
    exact (c.invariant hw hs ha _).1
  refine ⟨_,c.shift,?_⟩
  rw [sub_sub_cancel]
  intro a ha
  apply hw.detect
  intro b v _
  have e := A.iso a (A.ρ a⁻¹ (A.ρ b v)) z
  rw [rho_apply_inv] at e
  exact e.trans (c.invariant hw hs (H.inv_mem ha) _).2

variable [Finite G]

/-- A centralizing motion on one block extends across its H-orbit.
The lattice need not split as a sum of the block lattices. -/
lemma Local.transfer (l : Local A H x W r d) (hw : Block A W)
    (hx : ∀ a ∈ H, A.act a x - x ∈ Λ) :
    ∃ k, preserves A H x k ∧ (∀ v ∈ W, A.ρ k v = A.ρ r v) ∧
      ∀ a, Away A H W a → ∀ v ∈ W, A.ρ k (A.ρ a v) = A.ρ a v := by
  classical
  let := Fintype.ofFinite G
  let s := Finset.univ.filter fun a => a ∈ H
  have hs (i) : i ∈ s ↔ i ∈ H := by simp [s]
  obtain ⟨k,z,c⟩ := l.copies hw hx (s := s) (fun i hi => (hs i).mp hi)
  refine ⟨k,c.preserves hw hs,?_,?_⟩
  · intro v hv
    simpa using (c.onBlock 1 ((hs _).mpr H.one_mem) v hv).1
  · intro a ha v hv
    exact (c.outside a (fun i hi => ha i ((hs _).mp hi)) v hv).1

end TruthMines.Results.SymplecticOdd
