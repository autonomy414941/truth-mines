module

public import TruthMines.Results.SymplecticTorus.Seed
import Mathlib.GroupTheory.Perm.Support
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

/-- The orbit of one endpoint. -/
abbrev Vertex (A : Action G V Λ) (p : V) := ↥(Set.range fun a => A.ρ a p)

def first (A : Action G V Λ) (p : V) : A.Vertex p := ⟨p,1,A.rho_one p⟩

def permute (A : Action G V Λ) (p : V) : G →* Equiv.Perm (A.Vertex p) where
  toFun a :=
    { toFun := fun i => ⟨A.ρ a i.val, by
        obtain ⟨k,hk⟩ := i.property
        exact ⟨a*k, by dsimp only at hk ⊢; rw [rho_mul,hk]⟩⟩
      invFun := fun i => ⟨A.ρ a⁻¹ i.val, by
        obtain ⟨k,hk⟩ := i.property
        exact ⟨a⁻¹*k, by dsimp only at hk ⊢; rw [rho_mul,hk]⟩⟩
      left_inv := fun i => Subtype.ext (A.rho_inv_apply _ _)
      right_inv := fun i => Subtype.ext (A.rho_apply_inv _ _) }
  map_one' := Equiv.Perm.ext fun i => Subtype.ext (A.rho_one _)
  map_mul' a b := Equiv.Perm.ext fun i => Subtype.ext (A.rho_mul a b _)

variable {p : V}

/-- Endpoints of an edge are the images of the two initial vertices.
Allow equality so this can serve as the block relation. -/
def linked (A : Action G V Λ) (g : G) (i j : A.Vertex p) : Prop :=
  i = j ∨ ∃ a, A.permute p a (A.first p) = i ∧ A.permute p a (A.permute p g (A.first p)) = j

variable {i j k : A.Vertex p}

omit [FiniteDimensional ℝ V] in
lemma from_first (i : A.Vertex p) : ∃ a, A.permute p a (A.first p) = i := by
  obtain ⟨a,ha⟩ := i.property
  exact ⟨a,Subtype.ext ha⟩

omit [FiniteDimensional ℝ V] in
lemma vertex_transitive (i j : A.Vertex p) : ∃ a, A.permute p a i = j := by
  obtain ⟨a,rfl⟩ := from_first i
  obtain ⟨b,rfl⟩ := from_first j
  exact ⟨b*a⁻¹,by simp⟩

omit [FiniteDimensional ℝ V] in
lemma Seed.distinct (s : A.Seed g p) : A.first p ≠ A.permute p g (A.first p) :=
  fun h => s.moved (congrArg Subtype.val h.symm)

omit [FiniteDimensional ℝ V] in
lemma Seed.transposition (s : A.Seed g p) :
    A.permute p g = Equiv.swap (A.first p) (A.permute p g (A.first p)) := by
  apply Equiv.Perm.ext
  intro i
  by_cases h : i = A.first p
  · rw [h,Equiv.swap_apply_left]
  by_cases e : i = A.permute p g (A.first p)
  · rw [e,Equiv.swap_apply_right]
    apply Subtype.ext
    change A.ρ g (A.ρ g p) = p
    have h₁ : A.ρ g⁻¹ p ≠ p := fun e => s.moved (by simpa only [e] using A.rho_apply_inv g p)
    have t := (s.two g⁻¹ (by rw [rho_apply_inv]; exact Ne.symm h₁)).resolve_left h₁
    exact (congrArg (A.ρ g) t.symm).trans (A.rho_apply_inv _ _)
  rw [Equiv.swap_apply_of_ne_of_ne h e]
  obtain ⟨a,ha⟩ := i.property
  apply Subtype.ext
  change A.ρ g i.val = i.val
  rw [← ha]
  by_contra hn
  rcases s.two a hn with h₁ | h₂
  · exact h (Subtype.ext (ha.symm.trans h₁))
  · exact e (Subtype.ext (ha.symm.trans h₂))

omit [FiniteDimensional ℝ V] in
lemma linked.translate (hi : A.linked g i j) (a : G) :
    A.linked g (A.permute p a i) (A.permute p a j) := by
  rcases hi with rfl | ⟨k,rfl,rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨a*k,by rw [map_mul,Equiv.Perm.mul_apply],by rw [map_mul,Equiv.Perm.mul_apply]⟩

omit [FiniteDimensional ℝ V] in
lemma Seed.edge (s : A.Seed g p) (hi : A.linked g i j) (hne : i ≠ j) :
    ∃ a, A.permute p (a*g*a⁻¹) = Equiv.swap i j := by
  obtain ⟨a,rfl,rfl⟩ := hi.resolve_left hne
  refine ⟨a,?_⟩
  rw [map_mul,map_mul,map_inv,s.transposition,Equiv.mul_swap_eq_swap_mul,mul_inv_cancel_right]
  simp

omit [FiniteDimensional ℝ V] in
lemma Seed.symm (s : A.Seed g p) (hi : A.linked g i j) : A.linked g j i := by
  by_cases h : i = j
  · exact Or.inl h.symm
  obtain ⟨a,ha⟩ := s.edge hi h
  simpa only [ha,Equiv.swap_apply_left,Equiv.swap_apply_right] using hi.translate (a*g*a⁻¹)

omit [FiniteDimensional ℝ V] in
lemma Seed.trans (s : A.Seed g p) (hi : A.linked g i j) (hj : A.linked g j k) :
    A.linked g i k := by
  by_cases h : i = k
  · exact Or.inl h
  by_cases he : i = j
  · exact he.symm ▸ hj
  by_cases hk : k = j
  · exact hk.symm ▸ hi
  obtain ⟨a,ha⟩ := s.edge hi he
  simpa only [ha,Equiv.swap_apply_right,Equiv.swap_apply_of_ne_of_ne (Ne.symm h) hk] using hj.translate (a*g*a⁻¹)

end TruthMines.Results.SymplecticTorus.Action
