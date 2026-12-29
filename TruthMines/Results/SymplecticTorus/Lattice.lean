module

public import TruthMines.Results.SymplecticTorus.Lines
import TruthMines.Core.NumberTheory.Arith.Geometry.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

def delta (A : Action G V Λ) (g : G) : V →ₗ[ℝ] V := A.move g + A.move g⁻¹

lemma delta_apply (A : Action G V Λ) (g : G) (x : V) :
    A.delta g x = A.move g x + A.move g⁻¹ x := rfl

lemma delta_integral (A : Action G V Λ) (g : G) (hx : x ∈ Λ) : A.delta g x ∈ Λ :=
  Λ.add_mem (A.move_integral g hx) (A.move_integral g⁻¹ hx)

lemma delta_I (A : Action G V Λ) (g : G) (x : V) :
    A.delta g (A.I x) = A.I (A.delta g x) := by
  simp only [delta_apply, move_apply, map_add, map_sub, A.commI]

lemma delta_J (A : Action G V Λ) (g : G) (x : V) :
    A.delta g (A.J x) = A.J (A.delta g x) := by
  simp only [delta_apply, move_apply, map_add, map_sub, A.commJ]

lemma delta_eq (A : Action G V Λ) (g : G) (x : V) :
    A.delta g x = A.move g⁻¹ (A.move g x) := by
  simp only [delta_apply, move_apply, map_sub, rho_inv_apply]
  abel

lemma delta_eq' (A : Action G V Λ) (g : G) (x : V) :
    A.delta g x = A.move g (A.move g⁻¹ x) := by
  simp only [delta_apply, move_apply, map_sub, rho_apply_inv]
  abel

lemma delta_mem (A : Action G V Λ) (g : G) (x : V) : A.delta g x ∈ A.normal g := by
  rw [delta_eq']
  exact A.move_mem _ _

lemma delta_inner (A : Action G V Λ) (g : G) (x y : V) :
    ⟪A.delta g x, y⟫ = ⟪A.move g x, A.move g y⟫ := by
  rw [delta_eq, inner_move, inv_inv]

lemma delta_symm (A : Action G V Λ) (g : G) (x y : V) :
    ⟪A.delta g x, y⟫ = ⟪x, A.delta g y⟫ := by
  rw [delta_inner, real_inner_comm (A.delta g y), delta_inner, real_inner_comm]

lemma delta_upper (A : Action G V Λ) (g : G) (x : V) :
    ⟪A.delta g x, x⟫ ≤ 4 * ⟪x, x⟫ := by
  have h := real_inner_self_nonneg (x := x + A.ρ g x)
  rw [inner_add_left, inner_add_right, inner_add_right, A.iso] at h
  rw [delta_inner, move_apply, inner_sub_left, inner_sub_right, inner_sub_right, A.iso]
  linarith

lemma move_ne_zero (hx : x ∈ A.normal g) (hn : x ≠ 0) : A.move g x ≠ 0 := by
  intro he
  exact hn ((inner_self_eq_zero (𝕜 := ℝ)).mp
    ((Submodule.mem_orthogonal _ _).mp (mem_perp_move.mpr he) _ hx))

lemma delta_pos (hx : x ∈ A.normal g) (hn : x ≠ 0) : 0 < ⟪A.delta g x, x⟫ := by
  rw [delta_inner, real_inner_self_pos]
  exact move_ne_zero hx hn

variable [FiniteDimensional ℝ V] [DiscreteTopology Λ] [IsZLattice ℝ Λ]

omit [FiniteDimensional ℝ V] in
lemma Mirror.lattice_ne (hg : A.Mirror g) : ∃ u ∈ Λ, u ∈ A.normal g ∧ u ≠ 0 := by
  by_contra! h
  have e : Submodule.span ℝ (Λ : Set V) ≤ LinearMap.ker (A.move g) :=
    Submodule.span_le.mpr fun v hv => h _ (A.move_integral g hv) (A.move_mem g v)
  rw [IsZLattice.span_top, top_le_iff, LinearMap.ker_eq_top] at e
  exact hg.ne_bot (LinearMap.range_eq_bot.mpr e)

lemma Mirror.shortest (hg : A.Mirror g) :
    ∃ u ∈ Λ, u ∈ A.normal g ∧ u ≠ 0 ∧
      ∀ y ∈ Λ, y ∈ A.normal g → y ≠ 0 → ‖u‖ ≤ ‖y‖ := by
  let S := {y : V | y ∈ Λ ∧ y ∈ A.normal g ∧ y ≠ 0}
  have hs : S ⊆ (Λ : Set V) := fun _ hy => hy.1
  obtain ⟨v, hv, hv', hn⟩ := hg.lattice_ne
  obtain ⟨u, hu, hm⟩ :=
    (TruthMines.Core.NumberTheory.Arith.discreteCost_lattice Λ).exists_min hs
      ⟨v, hv, hv', hn⟩
  exact ⟨u, hu.1, hu.2.1, hu.2.2, fun y hy hy' hn' => hm y ⟨hy, hy', hn'⟩⟩

lemma Mirror.integral_scalar (hg : A.Mirror g) {r : ℝ}
    (hi : ∀ u ∈ Λ, u ∈ A.normal g → r • u ∈ Λ) : ∃ k : ℤ, r = (k : ℝ) := by
  obtain ⟨v,hv,hv',hn,hm⟩ := hg.shortest
  refine ⟨⌊r⌋, ?_⟩
  by_contra he
  have hf : 0 < r - ↑⌊r⌋ := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le r) (Ne.symm he))
  have hs : (r - ↑⌊r⌋) • v ∈ Λ := by
    rw [sub_smul, Int.cast_smul_eq_zsmul]
    exact Λ.sub_mem (hi v hv hv') (Λ.smul_mem _ hv)
  have h := hm _ hs ((A.normal g).smul_mem _ hv') (smul_ne_zero hf.ne' hn)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hf] at h
  exact (not_lt.mpr h) (mul_lt_of_lt_one_left (norm_pos_iff.mpr hn)
    (by linarith [Int.lt_floor_add_one r]))

lemma Mirror.delta_scalar (hg : A.Mirror g) :
    ∃ d : ℤ, 1 ≤ d ∧ d ≤ 4 ∧ ∀ x ∈ A.normal g, A.delta g x = (d:ℝ) • x := by
  obtain ⟨r,hr⟩ := hg.scalar (A.delta g) (fun u _ => A.delta_mem g u)
    (A.delta_I g) (A.delta_J g) (fun x _ y _ => A.delta_symm g x y)
  obtain ⟨k,rfl⟩ := hg.integral_scalar (r := r) fun u hu hu' => by
    rw [← hr _ hu']; exact A.delta_integral g hu
  obtain ⟨u,hu,hn⟩ := hg.exists_ne
  have h₀ := delta_pos hu hn
  have h₁ := A.delta_upper g u
  rw [hr u hu, real_inner_smul_left] at h₀ h₁
  have h₂ := real_inner_self_pos.mpr hn
  have h₃ : 0 < (k:ℝ) := pos_of_mul_pos_left h₀ h₂.le
  have h₄ : (k:ℝ) ≤ 4 := le_of_mul_le_mul_right h₁ h₂
  have hk : 0 < k := by exact_mod_cast h₃
  exact ⟨k,by omega,by exact_mod_cast h₄,hr⟩

end TruthMines.Results.SymplecticTorus.Action
