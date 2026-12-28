module

public import TruthMines.Results.SymplecticTorus.Vertices
import Mathlib.Data.Finset.Card

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

open scoped Classical
variable {p : V} {i j : A.Vertex p}

lemma Seed.large (s : A.Seed g p) (i : A.Vertex p) :
    ∃ j k : A.Vertex p, A.linked g i j ∧ A.linked g i k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k := by
  obtain ⟨u,rfl⟩ := from_first i
  let b := A.first p
  let c := A.permute p g b
  obtain ⟨a,ha,hb⟩ := s.third
  have e : A.permute p a b = b := Subtype.ext ha
  have f : c ≠ A.permute p a c := fun h => hb (congrArg Subtype.val h.symm)
  have t : A.linked g b c := Or.inr ⟨1,by simp [b],by simp [b,c]⟩
  have t' := t.translate a
  rw [e] at t'
  have h₁ : b ≠ A.permute p a c := by
    intro he
    exact s.distinct ((A.permute p a).injective (e.trans he))
  exact ⟨_,_,t.translate u,t'.translate u,(A.permute p u).injective.ne s.distinct,
    (A.permute p u).injective.ne h₁,(A.permute p u).injective.ne f⟩

variable [Fintype (A.Vertex p)]

def Seed.blocks (s : A.Seed g p) : Blocks G (A.Vertex p) where
  σ := A.permute p
  block i := Finset.univ.filter (A.linked g i)
  self i := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl rfl⟩
  same i j he := by
    have t := (Finset.mem_filter.mp he).2
    ext k
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨s.trans t,s.trans (s.symm t)⟩
  size i := by
    obtain ⟨j,k,t,u,a,b,c⟩ := s.large i
    simp only [Finset.two_lt_card,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨i,Or.inl rfl,j,t,k,u,a,b,c⟩
  transitive := vertex_transitive
  permutes a i j h := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.translate a⟩

lemma Seed.link (s : A.Seed g p) : j ∈ s.blocks.block i ↔ A.linked g i j := by
  simp [Seed.blocks]

lemma Seed.ends (s : A.Seed g p) :
    s.blocks.σ g = Equiv.swap (A.first p) (A.permute p g (A.first p)) := s.transposition

lemma Seed.origin_pair (s : A.Seed g p) :
    A.permute p g (A.first p) ∈ s.blocks.block (A.first p) := by
  exact s.link.mpr (Or.inr ⟨1,by simp,by simp⟩)

end TruthMines.Results.SymplecticTorus.Action
