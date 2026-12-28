module

public import TruthMines.Results.SymplecticTorus.Projection
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

open scoped Classical
variable {p : V} {i j : A.Vertex p}

/-- A tuple supported on an ordered pair with opposite entries. -/
def pairRow {P : Type} (i j : P) (x : V) (k : P) : V :=
  (if i = k then x else 0) - (if j = k then x else 0)

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma Seed.root (s : A.Seed g p) (ht : A.hasThird) (hx : x ∈ A.normal g)
    (i : A.Vertex p) : A.row g i x = pairRow (A.first p) (A.permute p g (A.first p)) x i := by
  obtain ⟨y,rfl⟩ := hx
  have he : A.row g i (A.ρ g y) = A.row g (A.permute p g i) y := by
    rw [row_shift A g g i,(involutions ht s.mirror).inv_eq]
  have h := s.distinct
  have h₀ : A.row g i (A.move g y) = A.row g i y - A.row g (A.permute p g i) y := by
    rw [move_apply,map_sub,he]
  rw [s.transposition] at h₀
  rw [h₀]
  by_cases hi : A.first p = i
  · subst i
    rw [Equiv.swap_apply_left,s.first_difference ht]
    simp [pairRow,Ne.symm h]
  by_cases hj : A.permute p g (A.first p) = i
  · subst i
    rw [Equiv.swap_apply_right,← neg_sub,s.first_difference ht]
    simp [pairRow,h]
  rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (Ne.symm hj)]
  simp [pairRow,hi,hj]

lemma Seed.root_orbit (s : A.Seed g p) (ht : A.hasThird) (hx : x ∈ A.normal g)
    (a : G) (i : A.Vertex p) : A.row g i (A.ρ a x) = pairRow (A.permute p a (A.first p))
      (A.permute p a (A.permute p g (A.first p))) x i := by
  obtain ⟨k,rfl⟩ := (A.permute p a).surjective i
  rw [row_equivariant,s.root ht hx]
  simp only [pairRow,EmbeddingLike.apply_eq_iff_eq]
  split_ifs <;> rfl

lemma Seed.pair (s : A.Seed g p) (ht : A.hasThird) (hx : x ∈ A.normal g)
    (hi : A.linked g i j) :
    ∃ z, (x ∈ Λ → z ∈ Λ) ∧ ∀ k, A.row g k z = pairRow i j x k := by
  rcases hi with rfl | ⟨a,rfl,rfl⟩
  · exact ⟨0,fun _ => Λ.zero_mem,fun k => by simp [pairRow]⟩
  · exact ⟨A.ρ a x,A.integral _ _,s.root_orbit ht hx a⟩

variable {P : Type} {D : Blocks G P} {u v w : P}
omit [FiniteDimensional ℝ V] in
lemma Blocks.inside (he : v ∈ D.block u) : u ∈ D.block v := by
  rw [D.same _ _ he]
  exact D.self u

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma Blocks.pair_total (he : v ∈ D.block u) (w : P) (x : V) :
    ∑ k ∈ D.block w, pairRow u v x k = 0 := by
  have e : u ∈ D.block w ↔ v ∈ D.block w := by
    constructor
    · intro h
      rw [← D.same _ _ h]; exact he
    · intro h
      rw [← D.same _ _ h]; exact Blocks.inside he
  simp only [pairRow,Finset.sum_sub_distrib,Finset.sum_ite_eq,e,sub_self]

lemma Seed.total [Fintype (A.Vertex p)] (s : A.Seed g p) (ht : A.hasThird)
    (i : A.Vertex p) (x : V) : ∑ j ∈ s.blocks.block i, A.row g j x = 0 := by
  refine s.mirror.on_orbit (P := fun y => ∑ j ∈ s.blocks.block i, A.row g j y = 0)
    ?_ (by simp) ?_ x
  · intro a y hy
    rw [normal_conj] at hy
    obtain ⟨u,hu,rfl⟩ := hy
    simp only [LinearEquiv.coe_coe,s.root_orbit ht hu]
    exact Blocks.pair_total (s.blocks.permutes a _ _ s.origin_pair) i u
  · intro u v hu hv
    simp only [map_add,Finset.sum_add_distrib,hu,hv,add_zero]

end TruthMines.Results.SymplecticTorus.Action
