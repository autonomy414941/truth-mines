module

public import TruthMines.Results.SymplecticTorus.Twist
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Group

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

/-- A linear functional on the fixed tangent space, extended by zero on the
normal. Both parts of third cohomology give such a functional. The final
condition needs only those centralizing symmetries acting as minus one on
the normal, and only for a connected fixed set. -/
structure Test (A : Action G V Λ) (g : G) (f : V →ₗ[ℝ] ℝ) : Prop where
  mirror : A.Mirror g
  ne : f ≠ 0
  zero : ∀ v ∈ A.normal g, f v = 0
  perp : ∀ h, A.Mirror h → A.normal h ≤ (A.normal g)ᗮ → ∀ v ∈ A.normal h, f v = 0
  minus : ∀ k, Commute k g → A.ConnectedFixed g →
    (∀ v ∈ A.normal g, A.ρ k v = -v) → ∀ v, f (A.ρ k v) = f v

def Central (A : Action G V Λ) (g : G) (f : V →ₗ[ℝ] ℝ) : Prop :=
  ∀ k, Commute k g → A.ConnectedFixed g → ∀ v, f (A.ρ k v) = f v

variable {f : V →ₗ[ℝ] ℝ} {a d : ℝ}

lemma Test.pick (t : A.Test g f) (hh : A.Mirror h) :
    ∃ k : G, ∃ a : ℝ, A.Overlap g (k * h * k⁻¹) a ∧
      ∃ v ∈ A.normal (k * h * k⁻¹), f v ≠ 0 := by
  by_contra! hx
  apply t.ne
  ext v
  change f v = 0
  refine hh.on_orbit (P := fun u => f u = 0) ?_ (map_zero f)
    (fun u w hu hw => by rw [map_add, hu, hw, add_zero]) v
  intro k u hu
  rcases t.mirror.alternatives (hh.conj k) with e | hp | ⟨a,ha⟩
  · rw [← e] at hu
    exact t.zero u hu
  · exact t.perp _ (hh.conj k) hp u hu
  · exact hx k a ha u hu

lemma Test.half (t : A.Test g f) (p : A.Overlap g h (1/2)) (hh : A.Scale h 4)
    (hy : y ∈ A.normal h) : f y = 0 := by
  have hp : A.normal (h * g * h⁻¹) ≤ (A.normal g)ᗮ := by
    rw [normal_conj]
    rintro _ ⟨v,hv,rfl⟩
    apply proj_zero.mp
    change A.proj g (A.ρ h v) = _
    rw [hh.reflect, map_sub, map_smul, proj_id hv, p.left _ hv]
    module
  have ht := t.perp _ (t.mirror.conj h) hp
  have h₁ : A.ρ h (A.proj g y) ∈ A.normal (h * g * h⁻¹) := by
    rw [normal_conj]
    exact ⟨_, A.proj_mem _ _, rfl⟩
  have h₂ := ht _ h₁
  rw [hh.reflect, p.right _ hy, show (2:ℝ) • (1/2:ℝ) • y = y by module, map_sub,
      t.zero _ (A.proj_mem _ _)] at h₂
  linarith

lemma Test.three_quarters (t : A.Test g f) (p : A.Overlap g h (3/4))
    (hg : A.Scale g 4) (hh : A.Scale h 4) (hy : y ∈ A.normal h) : f y = 0 := by
  have h₁ (v : V) (hv : v ∈ A.normal h) :
      A.ρ (h * g) v = (2:ℝ) • (v - A.proj g v) := by
    rw [rho_mul, hh.reflect, hg.reflect, map_sub, map_smul, p.right v hv, proj_id hv]
    module
  have hp : A.normal (h*g*h*(h*g)⁻¹) ≤ (A.normal g)ᗮ := by
    rw [normal_conj]
    rintro _ ⟨v,hv,rfl⟩
    change A.ρ (h*g) v ∈ _
    rw [h₁ v hv]
    exact Submodule.smul_mem _ _ (A.proj_perp g v)
  have h₂ : A.ρ (h*g) y ∈ A.normal (h*g*h*(h*g)⁻¹) := by
    rw [normal_conj]
    exact ⟨y,hy,rfl⟩
  have h₃ := t.perp _ (hh.mirror.conj (h*g)) hp _ h₂
  rw [h₁ y hy, map_smul, map_sub, t.zero _ (A.proj_mem g y), smul_eq_mul] at h₃
  linarith

/-- In the mixed case `g` swaps two perpendicular cubic lines. The diagonal
cubic rotation centralizes `g`. Its use requires connectedness, obtained from
the conjugate involution with overlap one quarter. -/
lemma Central.mixed (hc : A.Central g f)
    (p : A.Overlap g h (1/2)) (hg : A.Scale g 4) (hh : A.Scale h 3)
    (hy : y ∈ A.normal h) : f y = 0 := by
  have pp := p.twist hg.mirror hh (by norm_num) (by norm_num)
  rw [show (1 - 3 * (1/2) * (1-1/2) : ℝ) = 1/4 by norm_num] at pp
  have conn := (pp.quarter hg (hg.conj h)).1
  let k := g * h * g⁻¹
  have ho : A.normal k ≤ (A.normal h)ᗮ := by
    dsimp [k]
    rw [normal_conj]
    rintro _ ⟨u,hu,rfl⟩
    apply proj_zero.mp
    change A.proj h (A.ρ g u) = _
    rw [hg.reflect, map_sub, map_smul, proj_id hu, p.right _ hu]
    module
  have comm : Commute (h*k) g := by
    have he : Commute k h := commute_of_perp ho
    change h*k*g = g*(h*k)
    calc
      _ = k*h*g := by rw [he.eq]
      _ = _ := by simp only [k, hg.inv_eq, mul_assoc]
  obtain ⟨u,hu⟩ := hy
  have hkv : A.ρ k (A.proj h u) = A.proj h u :=
    mem_perp_iff.mp ((Submodule.mem_orthogonal _ _).mpr fun v hv =>
      (Submodule.mem_orthogonal' _ _).mp (ho hv) _ (A.proj_mem h u))
  have hf := hc _ comm conn (A.proj h u)
  rw [rho_mul, hkv] at hf
  rw [← hu, ← move_proj A h u, move_apply, map_sub, hf, sub_self]

end TruthMines.Results.SymplecticTorus.Action
