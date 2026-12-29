module

public import TruthMines.Results.SymplecticTorus.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}


def proj (A : Action G V Λ) (g : G) : V →ₗ[ℝ] V :=
  (A.normal g).starProjection.toLinearMap

lemma proj_mem (A : Action G V Λ) (g : G) (x : V) : A.proj g x ∈ A.normal g :=
  (A.normal g).starProjection_apply_mem x

lemma proj_id (hx : x ∈ A.normal g) : A.proj g x = x :=
  Submodule.starProjection_eq_self_iff.mpr hx

lemma proj_perp (A : Action G V Λ) (g : G) (x : V) : x - A.proj g x ∈ (A.normal g)ᗮ :=
  (A.normal g).sub_starProjection_mem_orthogonal x

lemma inner_proj (hy : y ∈ A.normal g) : ⟪A.proj g x, y⟫ = ⟪x, y⟫ := by
  have ht := (Submodule.mem_orthogonal' _ _).mp (A.proj_perp g x) y hy
  rw [inner_sub_left] at ht
  exact (sub_eq_zero.mp ht).symm

lemma proj_symm (A : Action G V Λ) (g : G) (x y : V) : ⟪A.proj g x, y⟫ = ⟪x, A.proj g y⟫ := by
  rw [← inner_proj (x := x) (A.proj_mem g y), real_inner_comm (A.proj g y),
      inner_proj (A.proj_mem g x), real_inner_comm]

lemma move_proj (A : Action G V Λ) (g : G) (x : V) :
    A.move g (A.proj g x) = A.move g x := by
  have ht := mem_perp_move.mp (A.proj_perp g x)
  rw [map_sub] at ht
  exact (sub_eq_zero.mp ht).symm

lemma proj_I (A : Action G V Λ) (g : G) (x : V) :
    A.proj g (A.I x) = A.I (A.proj g x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (normal_I (A.proj_mem g x))
  rw [← map_sub, mem_perp_iff, ← A.commI, mem_perp_iff.mp (A.proj_perp g x)]

lemma proj_J (A : Action G V Λ) (g : G) (x : V) :
    A.proj g (A.J x) = A.J (A.proj g x) := by
  apply Submodule.eq_starProjection_of_mem_orthogonal (normal_J (A.proj_mem g x))
  rw [← map_sub, mem_perp_iff, ← A.commJ, mem_perp_iff.mp (A.proj_perp g x)]

lemma Scale.delta {d : ℝ} (hg : A.Scale g d) (v : V) :
    A.delta g v = d • A.proj g v := by
  rw [← hg.eq _ (A.proj_mem g v), delta_eq, delta_eq, move_proj]

lemma Scale.two_proj (hg : A.Scale g 4) (v : V) :
    A.move g v = (2:ℝ) • A.proj g v := by
  rw [← move_proj A g v, move_apply, hg.minus (A.proj_mem g v)]
  module

lemma Scale.reflect (hg : A.Scale g 4) (v : V) :
    A.ρ g v = v - (2:ℝ) • A.proj g v := by
  rw [← hg.two_proj v, move_apply]; abel

lemma proj_eq_of_normal_eq (e : A.normal g = A.normal h) : A.proj g = A.proj h := by
  simp only [proj, e]

lemma Scale.mul_proj {d : ℝ} (hg : A.Scale g d) (v : V) :
    ⟪A.move g v, A.move g v⟫ = d * ⟪A.proj g v, A.proj g v⟫ := by
  rw [← move_proj A g v]
  exact hg.norm_move (A.proj_mem g v)

lemma Mirror.comp_proj (hg : A.Mirror g) (h : G) :
    ∃ a : ℝ, ∀ u ∈ A.normal g, A.proj g (A.proj h u) = a • u := by
  let f := (A.proj g).comp (A.proj h)
  refine hg.scalar f (fun u _ => A.proj_mem g _) ?_ ?_ ?_
  · intro v
    simp only [f, LinearMap.comp_apply, proj_I]
  · intro v
    simp only [f, LinearMap.comp_apply, proj_J]
  · intro u hu v hv
    dsimp only [f, LinearMap.comp_apply]
    rw [inner_proj hv, proj_symm _ h, ← proj_symm _ g u (A.proj h v), proj_id hu]

/-- Squared cosine between two distinct nonorthogonal quaternionic lines. -/
structure Overlap (A : Action G V Λ) (g h : G) (a : ℝ) : Prop where
  pos : 0 < a
  lt : a < 1
  left : ∀ u ∈ A.normal g, A.proj g (A.proj h u) = a • u
  right : ∀ u ∈ A.normal h, A.proj h (A.proj g u) = a • u

variable {a : ℝ}

lemma Overlap.symm (p : A.Overlap g h a) : A.Overlap h g a := ⟨p.pos,p.lt,p.right,p.left⟩

lemma proj_norm (hp : ∀ u ∈ A.normal g, A.proj g (A.proj h u) = a • u)
    (hx : x ∈ A.normal g) :
    ⟪A.proj h x, A.proj h x⟫ = a * ⟪x,x⟫ := by
  rw [inner_proj (A.proj_mem h x), real_inner_comm, ← inner_proj (x := A.proj h x) hx,
      hp _ hx, real_inner_smul_left]

lemma Mirror.alternatives (hg : A.Mirror g) (hh : A.Mirror h) :
    A.normal g = A.normal h ∨ A.normal h ≤ (A.normal g)ᗮ ∨ ∃ a, A.Overlap g h a := by
  obtain ⟨a,ha⟩ := hg.comp_proj h
  obtain ⟨b,hb⟩ := hh.comp_proj g
  by_cases hv : ∀ x ∈ A.normal g, A.proj h x = 0
  · right; left
    intro y hy
    apply (Submodule.mem_orthogonal _ _).mpr
    intro v h₁
    rw [← inner_proj (x := v) hy, hv v h₁, inner_zero_left]
  push Not at hv
  obtain ⟨v,hv,hn⟩ := hv
  have hab : a = b := by
    have he := hb _ (A.proj_mem h v)
    rw [ha _ hv, map_smul] at he
    exact (smul_left_injective ℝ hn) he
  have hp : 0 < a := pos_of_mul_pos_left (by
    rw [← proj_norm ha hv]; exact real_inner_self_pos.mpr hn) real_inner_self_nonneg
  by_cases hlt : a < 1
  · right; right; exact ⟨a,hp,hlt,ha,hab.symm ▸ hb⟩
  left
  apply Submodule.eq_of_le_of_finrank_eq _ (hg.dim.trans hh.dim.symm)
  intro u hu
  have e : A.proj h u = u := by
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    refine le_antisymm ?_ real_inner_self_nonneg
    have h₁ := proj_norm ha hu
    have h₂ := inner_proj (x := u) (A.proj_mem h u)
    rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_comm u (A.proj h u)]
    have h₃ := mul_nonneg (sub_nonneg.mpr (le_of_not_gt hlt))
      (real_inner_self_nonneg (x := u))
    linarith
  exact e ▸ A.proj_mem h u

end TruthMines.Results.SymplecticTorus.Action
