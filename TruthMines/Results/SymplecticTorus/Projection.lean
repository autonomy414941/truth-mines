module

public import TruthMines.Results.SymplecticTorus.Blocks
public import TruthMines.Results.SymplecticTorus.Coefficient
import Mathlib.Tactic.Module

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

/-- Coordinates in the first normal, normalized so their first
difference is the displacement of the original reflection. -/
def row (A : Action G V Λ) (g : G) (i : A.Vertex p) : V →ₗ[ℝ] V :=
  let d := A.move g p
  (⟪d,d⟫⁻¹ * 2) • A.coefficient d i.val

omit [FiniteDimensional ℝ V] in
lemma row_target (A : Action G V Λ) (g : G) (i : A.Vertex p) (x : V) :
    A.row g i x ∈ A.normal g :=
  (A.normal g).smul_mem _ (coefficient_mem (A.move_mem g p) _ x)

omit [FiniteDimensional ℝ V] in
lemma row_I (A : Action G V Λ) (g : G) (i : A.Vertex p) (x : V) :
    A.row g i (A.I x) = A.I (A.row g i x) := by
  simp only [row,LinearMap.smul_apply,coefficient_I,map_smul]

omit [FiniteDimensional ℝ V] in
lemma row_J (A : Action G V Λ) (g : G) (i : A.Vertex p) (x : V) :
    A.row g i (A.J x) = A.J (A.row g i x) := by
  simp only [row,LinearMap.smul_apply,coefficient_J,map_smul]

omit [FiniteDimensional ℝ V] in
lemma row_equivariant (A : Action G V Λ) (g a : G) (i : A.Vertex p) (x : V) :
    A.row g (A.permute p a i) (A.ρ a x) = A.row g i x := by
  have he : (A.permute p a i).val = A.ρ a i.val := rfl
  simp only [row,LinearMap.smul_apply,he,coefficient_equivariant]

omit [FiniteDimensional ℝ V] in
lemma row_shift (A : Action G V Λ) (g a : G) (i : A.Vertex p) (x : V) :
    A.row g (A.permute p a i) x = A.row g i (A.ρ a⁻¹ x) := by
  simpa only [rho_apply_inv] using A.row_equivariant g a i (A.ρ a⁻¹ x)

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma Seed.first_difference (s : A.Seed g p) (ht : A.hasThird) (x : V) :
    A.row g (A.first p) x - A.row g (A.permute p g (A.first p)) x = A.move g x := by
  let d := A.move g p
  have hd : d ∈ A.normal g := A.move_mem _ _
  have hn : d ≠ 0 := sub_ne_zero.mpr (Ne.symm s.moved)
  have hx := coefficient_self s.mirror hd hn (A.move_mem g x)
  have he := coefficient_move (involutions ht s.mirror) hd x
  let c : ℝ := ⟪d,d⟫⁻¹
  change (c * 2) • A.coefficient d p x - (c * 2) • A.coefficient d (A.ρ g p) x = _
  rw [← smul_sub,← coefficient_sub,mul_smul]
  change c • (2:ℝ) • A.coefficient d d x = _
  rw [← he,hx,smul_smul,inv_mul_cancel₀ (real_inner_self_pos.mpr hn).ne',one_smul]

lemma Seed.every_difference (s : A.Seed g p) (ht : A.hasThird)
    (hi : A.linked g i j) (hne : i ≠ j) :
    ∃ a, ∀ x, A.row g i x - A.row g j x = A.move g (A.ρ a⁻¹ x) := by
  obtain ⟨a,rfl,rfl⟩ := hi.resolve_left hne
  exact ⟨a,fun x => by rw [row_shift A g a,row_shift A g a,s.first_difference ht]⟩

lemma Seed.weight (s : A.Seed g p) (ht : A.hasThird) (hx : x ∈ Λ) (hi : A.linked g i j) :
    A.row g i x - A.row g j x ∈ Λ := by
  by_cases he : i = j
  · rw [he,sub_self]
    exact Λ.zero_mem
  obtain ⟨a,ha⟩ := s.every_difference ht hi he
  rw [ha]
  exact A.move_integral _ (A.integral _ _ hx)

lemma Seed.separates (s : A.Seed g p) (ht : A.hasThird)
    (hz : ∀ i : A.Vertex p, A.row g i x = 0) : x = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  refine s.mirror.on_orbit (P := fun y => ⟪y,x⟫ = 0) ?_ (inner_zero_left x)
    (fun u v hu hv => by rw [inner_add_left,hu,hv,add_zero]) x
  intro a y hy
  rw [normal_conj] at hy
  obtain ⟨u,hu,rfl⟩ := hy
  change ⟪A.ρ a u,x⟫ = 0
  rw [inner_rho]
  have hh : A.move g (A.ρ a⁻¹ x) = 0 := by
    rw [← s.first_difference ht,← row_shift,← row_shift,hz,hz,sub_zero]
  exact (Submodule.mem_orthogonal _ _).mp (mem_perp_move.mpr hh) u hu

end TruthMines.Results.SymplecticTorus.Action
