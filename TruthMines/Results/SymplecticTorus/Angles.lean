module

public import TruthMines.Results.SymplecticTorus.Overlap
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

open Module
open scoped RealInnerProductSpace

namespace TruthMines.Results.SymplecticTorus.Action

variable {V G : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [Group G] {Λ : Submodule ℤ V}
  {A : Action G V Λ} {g h : G} {x y z : V}

variable {d e a : ℝ}

def IntegralProj (A : Action G V Λ) (g : G) (d : ℝ) : Prop :=
  ∀ u ∈ Λ, d • A.proj g u ∈ Λ

lemma Scale.integral (hg : A.Scale g d) : A.IntegralProj g d := by
  intro u hu
  rw [← hg.delta]
  exact A.delta_integral g hu

lemma Scale.integral_two (hg : A.Scale g 4) : A.IntegralProj g 2 := by
  intro u hu
  rw [← hg.two_proj]
  exact A.move_integral g hu

variable [DiscreteTopology Λ] [IsZLattice ℝ Λ]

lemma Overlap.int_proj (p : A.Overlap g h a) (hg : A.Mirror g)
    (ig : A.IntegralProj g d) (ih : A.IntegralProj h e) :
    ∃ k : ℤ, d * e * a = (k:ℝ) := by
  apply hg.integral_scalar
  intro u hu hu'
  have ht := ig _ (ih u hu)
  rw [map_smul, p.left _ hu', ← mul_smul, ← mul_smul] at ht
  exact ht

/-- Multiplying the compressed displacement by the one using the inverse gives a
second integer. This avoids all determinants and trace field assumptions. -/
lemma Overlap.int_square (p : A.Overlap g h a) (hg : A.Scale g d)
    (ih : A.IntegralProj h e) :
    ∃ k : ℤ, (d * e * a) ^ 2 = d * (k:ℝ) := by
  have hi : ∃ k : ℤ, (e*a)^2 * d = (k:ℝ) := by
    apply hg.mirror.integral_scalar
    intro u hu hu'
    have aux (b : G) (he : A.normal b = A.normal g) (v : V) (hv : v ∈ Λ)
        (hn : v ∈ A.normal g) : (e*a) • A.move b v ∈ Λ := by
      have h₁ := A.move_integral b (ih v hv)
      rw [map_smul, ← move_proj A b (A.proj h v), proj_eq_of_normal_eq he,
          p.left v hn, map_smul, ← mul_smul] at h₁
      exact h₁
    have h₀ := aux g rfl u hu hu'
    have h₁ := aux g⁻¹ (A.normal_inv _) _ h₀ ((A.normal g).smul_mem _ (A.move_mem g _))
    rw [map_smul, ← delta_eq, hg.eq u hu', ← mul_smul, ← mul_smul, ← sq] at h₁
    exact h₁
  obtain ⟨k,hk⟩ := hi
  refine ⟨k, ?_⟩
  rw [← hk]
  ring

lemma Overlap.ints (p : A.Overlap g h a) (hg : A.Scale g d) (ih : A.IntegralProj h e)
    (he : 0 < e) :
    ∃ k : ℤ, 0 < k ∧ (k:ℝ) < d*e ∧ d*e*a = (k:ℝ) ∧ ∃ n : ℤ, (k:ℝ)^2 = d * (n:ℝ) := by
  obtain ⟨k,hk⟩ := p.int_proj hg.mirror hg.integral ih
  have hp := mul_pos hg.pos he
  have h₀ : (0:ℝ) < k := hk ▸ mul_pos hp p.pos
  refine ⟨k, by exact_mod_cast h₀, ?_, hk, ?_⟩
  · rw [← hk]; exact mul_lt_of_lt_one_right hp p.lt
  · rw [← hk]; exact p.int_square hg ih

lemma Overlap.involutions (p : A.Overlap g h a) (hg : A.Scale g 4) (hh : A.Scale h 4) :
    a = 1/4 ∨ a = 1/2 ∨ a = 3/4 := by
  obtain ⟨k,hk⟩ := p.int_proj hg.mirror hg.integral_two hh.integral_two
  have hn : (0:ℝ) < k := by linarith [p.pos]
  have hm : (k:ℝ) < 4 := by linarith [p.lt]
  have h₁ : 0 < k := by exact_mod_cast hn
  have h₂ : k < 4 := by exact_mod_cast hm
  interval_cases k
  · left; norm_num at hk; linarith
  · right; left; norm_num at hk; linarith
  · right; right; norm_num at hk; linarith

lemma Overlap.quartic (p : A.Overlap g h a) (hg : A.Scale g 2) (ih : A.IntegralProj h 2) :
    a = 1/2 := by
  obtain ⟨k,hk,h₁,h₂,n,hn⟩ := p.ints hg ih (by norm_num)
  norm_num at h₁
  have h₃ : k < 4 := by exact_mod_cast h₁
  have h₄ : k^2 = 2*n := by exact_mod_cast hn
  have h₅ : k = 2 := by interval_cases k <;> norm_num at h₄ ⊢ <;> omega
  rw [h₅] at h₂
  norm_num at h₂
  linarith

lemma Overlap.cubic_invol (p : A.Overlap g h a) (hg : A.Scale g 3)
    (ih : A.IntegralProj h 2) : a = 1/2 := by
  obtain ⟨k,hk,h₁,h₂,n,hn⟩ := p.ints hg ih (by norm_num)
  norm_num at h₁
  have h₃ : k < 6 := by exact_mod_cast h₁
  have h₄ : k^2 = 3*n := by exact_mod_cast hn
  have h₅ : k = 3 := by interval_cases k <;> norm_num at h₄ ⊢ <;> omega
  rw [h₅] at h₂
  norm_num at h₂
  linarith

lemma Overlap.cubics (p : A.Overlap g h a) (hg : A.Scale g 3)
    (hh : A.Scale h 3) : a = 1/3 ∨ a = 2/3 := by
  obtain ⟨k,hk,h₁,h₂,n,hn⟩ := p.ints hg hh.integral (by norm_num)
  norm_num at h₁
  have h₃ : k < 9 := by exact_mod_cast h₁
  have h₄ : k^2 = 3*n := by exact_mod_cast hn
  have h₅ : k = 3 ∨ k = 6 := by interval_cases k <;> norm_num at h₄ ⊢ <;> omega
  rcases h₅ with rfl | rfl
  · left; norm_num at h₂; linarith
  · right; norm_num at h₂; linarith

lemma Overlap.not_cubic_six (p : A.Overlap g h a) (hg : A.Scale g 3) (hh : A.Scale h 1) :
    False := by
  obtain ⟨k,hk,h₁,h₂,n,hn⟩ := p.ints hg hh.integral (by norm_num)
  norm_num at h₁
  have h₃ : k < 3 := by exact_mod_cast h₁
  have h₄ : k^2 = 3*n := by exact_mod_cast hn
  interval_cases k <;> norm_num at h₄ <;> omega

lemma Overlap.not_cubic_four (p : A.Overlap g h a) (hg : A.Scale g 3) (hh : A.Scale h 2) :
    False := by
  have e := p.cubic_invol hg hh.integral
  obtain ⟨k,hk⟩ := p.symm.int_square hh hg.integral
  rw [e] at hk
  norm_num at hk
  have h₁ : (9:ℤ) = 2*k := by exact_mod_cast hk
  omega

end TruthMines.Results.SymplecticTorus.Action
