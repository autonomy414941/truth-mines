module

public import TruthMines.Results.SymplecticTorus.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

/-- On a reflection line the sum of the two complementary displacements is scalar. -/
structure Scale (A : Action G V Λ) (g : G) (d : ℝ) : Prop where
  mirror : A.Mirror g
  pos : 0 < d
  eq : ∀ u ∈ A.normal g, A.delta g u = d • u

variable {d e : ℝ}

lemma Scale.norm_move (hg : A.Scale g d) (hx : x ∈ A.normal g) :
    ⟪A.move g x, A.move g x⟫ = d * ⟪x,x⟫ := by
  rw [← delta_inner, hg.eq _ hx, real_inner_smul_left]

lemma Scale.normal_mem (hg : A.Scale g d) (hx : x ∈ A.normal g) :
    A.ρ g x + A.ρ g⁻¹ x = (2-d) • x := by
  have e := hg.eq _ hx
  rw [delta_apply, move_apply, move_apply] at e
  calc
    _ = (2:ℝ) • x - ((x - A.ρ g x) + (x - A.ρ g⁻¹ x)) := by module
    _ = _ := by rw [e, sub_smul]

lemma Scale.minus (hg : A.Scale g 4) (hx : x ∈ A.normal g) :
    A.ρ g x = -x := by
  apply eq_neg_iff_add_eq_zero.mpr
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  have h := hg.norm_move hx
  rw [move_apply, inner_sub_left, inner_sub_right, inner_sub_right, A.iso] at h
  rw [inner_add_left, inner_add_right, inner_add_right, A.iso]
  linarith

lemma Scale.sq (hg : A.Scale g d) (hx : x ∈ A.normal g) :
    A.ρ g (A.ρ g x) = (2-d) • (A.ρ g x) - x := by
  have h := hg.normal_mem (rho_self_mem hx)
  rw [rho_inv_apply] at h
  exact eq_sub_of_add_eq h

lemma Scale.invol (hg : A.Scale g 4) : g * g = 1 := by
  apply A.faithful
  ext v
  rw [rho_mul, rho_one]
  have hh := hg.minus (A.move_mem g v)
  rw [move_apply, map_sub] at hh
  calc
    _ = A.ρ g v - (A.ρ g v - A.ρ g (A.ρ g v)) := by abel
    _ = _ := by rw [hh]; abel

lemma Scale.inv_eq (hg : A.Scale g 4) : g⁻¹ = g :=
  inv_eq_of_mul_eq_one_right hg.invol

lemma Scale.delta_invol (hg : A.Scale g 4) (v : V) :
    A.delta g v = (2 : ℝ) • A.move g v := by
  rw [delta_apply, hg.inv_eq, two_smul]

lemma Scale.cube (hg : A.Scale g 3) (hx : x ∈ A.normal g) :
    A.ρ g (A.ρ g (A.ρ g x)) = x := by
  rw [hg.sq (rho_self_mem hx), hg.sq hx]
  module

lemma Scale.inv [FiniteDimensional ℝ V] (hg : A.Scale g d) : A.Scale g⁻¹ d := by
  obtain ⟨x,hx⟩ := hg.mirror
  refine ⟨⟨_, sector_inv hx⟩,hg.pos,fun u hu => ?_⟩
  rw [normal_inv] at hu
  rw [delta_apply, inv_inv, add_comm, ← delta_apply, hg.eq _ hu]

lemma Scale.conj (hg : A.Scale g d) (a : G) : A.Scale (a * g * a⁻¹) d := by
  refine ⟨hg.mirror.conj a,hg.pos,fun u hu => ?_⟩
  rw [normal_conj] at hu
  obtain ⟨v,hv,rfl⟩ := hu
  change A.delta _ (A.ρ a v) = d • (A.ρ a v)
  rw [delta_apply, show (a*g*a⁻¹)⁻¹ = a*g⁻¹*a⁻¹ by group, move_conj, move_conj,
      ← map_add, ← delta_apply, hg.eq _ hv, map_smul]

lemma Scale.sqr [FiniteDimensional ℝ V] (hg : A.Scale g d) (hl : d < 4) :
    A.normal (g*g) = A.normal g ∧ A.Scale (g*g) (d * (4-d)) := by
  have hp := mul_pos hg.pos (sub_pos.mpr hl)
  have e (u) (hu : u ∈ A.normal g) : A.delta (g*g) u = (d * (4-d)) • u := by
    have hu' : u ∈ A.normal g⁻¹ := by rw [normal_inv]; exact hu
    rw [delta_apply, move_apply, move_apply, mul_inv_rev, rho_mul, rho_mul,
        hg.sq hu, hg.inv.sq hu']
    calc
      _ = (4:ℝ) • u - (2-d) • (A.ρ g u + A.ρ g⁻¹ u) := by module
      _ = _ := by rw [hg.normal_mem hu]; module
  have he : A.normal (g*g) = A.normal g := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      have h := (A.normal g).add_mem (A.move_mem g u) (A.move_mem g (A.ρ g u))
      rw [move_apply, move_apply, sub_add_sub_cancel] at h
      rw [move_apply, rho_mul]
      exact h
    · intro u hu
      have h := A.delta_mem (g*g) u
      rw [e u hu] at h
      exact (A.normal _).smul_mem_iff hp.ne' |>.mp h
  obtain ⟨x,hx⟩ := hg.mirror
  refine ⟨he,⟨x,by rw [he,hx.1],fixed_mul hx.2 hx.2⟩,hp,?_⟩
  rw [he]
  exact e

lemma Mirror.scale_cases [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ]
    (hg : A.Mirror g) : A.Scale g 1 ∨ A.Scale g 2 ∨ A.Scale g 3 ∨ A.Scale g 4 := by
  obtain ⟨d,hd,h₁,he⟩ := hg.delta_scalar
  interval_cases d <;> norm_num at he
  · exact Or.inl ⟨hg,by norm_num,by simpa using he⟩
  · exact Or.inr (Or.inl ⟨hg,by norm_num,he⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨hg,by norm_num,he⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨hg,by norm_num,he⟩))

end TruthMines.Results.SymplecticTorus.Action
