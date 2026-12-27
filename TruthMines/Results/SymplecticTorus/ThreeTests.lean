module

public import TruthMines.Results.SymplecticTorus.Intertwiner
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable {f a b : V →ₗ[ℝ] V}

lemma skew_product (ha : Skew a) (hb : Skew b) (hc : ∀ u, b (a u) = -a (b u)) :
    Skew (a.comp b) := by
  intro u v
  rw [LinearMap.comp_apply,LinearMap.comp_apply, ha,hb,hc,inner_neg_right,neg_neg]

variable [FiniteDimensional ℝ V]

lemma three_anti (ha : A.Intertwiner a) (hb : A.Intertwiner b) (hf : A.Intertwiner f)
    (sa : Skew a) (sb : Skew b) (sf : Skew f) (hx : x ≠ 0)
    (na : a ≠ 0) (nb : b ≠ 0) (e : ⟪b x,a x⟫ = 0)
    (e₁ : ⟪f x,a x⟫ = 0) (e₂ : ⟪f x,b x⟫ = 0) (e₃ : ⟪f x,a (b x)⟫ = 0) :
    f = 0 := by
  have sc := skew_product sa sb (ha.anti hb sa sb hx e)
  have hc := (ha.comp hb).anti hf sc sf hx e₃
  ext y
  have h := hc y
  rw [LinearMap.comp_apply,ha.anti hf sa sf hx e₁,
    hb.anti hf sb sf hx e₂,map_neg,neg_neg,LinearMap.comp_apply] at h
  have hz : a (b (f y)) = 0 := by
    have eq := congrArg (fun v => ⟪v,a (b (f y))⟫) h
    simp only [inner_neg_left] at eq
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    linarith
  apply hb.injective nb
  apply ha.injective na
  rw [LinearMap.zero_apply,map_zero,map_zero,hz]

/-- The skew part of the quaternionic-linear commutant is detected by
at most three matrix entries. A fourth orthogonal element would have to
both commute and anticommute with the product of the first two. -/
lemma three_tests (A : Action G V Λ) (hx : x ≠ 0) :
    ∃ u v w : V, ∀ f : V →ₗ[ℝ] V, A.Intertwiner f → Skew f →
      ⟪f x,u⟫ = 0 → ⟪f x,v⟫ = 0 → ⟪f x,w⟫ = 0 → f = 0 := by
  by_cases h : ∃ a : V →ₗ[ℝ] V, A.Intertwiner a ∧ Skew a ∧ a ≠ 0
  · obtain ⟨a,ha,sa,na⟩ := h
    by_cases h' : ∃ b : V →ₗ[ℝ] V, A.Intertwiner b ∧ Skew b ∧ ⟪b x,a x⟫ = 0 ∧ b ≠ 0
    · obtain ⟨b,hb,sb,e,nb⟩ := h'
      exact ⟨a x,b x,a (b x),fun f hf sf => three_anti ha hb hf sa sb sf hx na nb e⟩
    refine ⟨a x,0,0,?_⟩
    intro f hf sf e _ _
    exact Classical.byContradiction fun hn => h' ⟨f,hf,sf,e,hn⟩
  refine ⟨0,0,0,?_⟩
  intro f hf sf _ _ _
  exact Classical.byContradiction fun hn => h ⟨f,hf,sf,hn⟩

end TruthMines.Results.SymplecticTorus.Action
