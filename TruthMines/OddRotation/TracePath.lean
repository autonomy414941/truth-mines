module

public import TruthMines.OddRotation.Polarization

/-!
# Uniform incidence for the quadratic trace form and its totally positive twists
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

variable {E : Type*} [Field E] [CharZero E] [FiniteDimensional ℚ E]
variable {σ τ : E →ₐ[ℚ] ℝ} {a : Quad E}

/-- The same positive three-space at the starting point works for every
ternary endpoint and every totally positive multiplier. Rational classes
and orthogonality refer only to this rank-eight trace space. -/
theorem trace_paths (hd : finrank ℚ E = 2) (hne : σ ≠ τ) (hs : signature σ τ a)
    {l r : ℝ} (h : l < r) (hl : -1 ≤ l) (hr : r ≤ 1) :
    ∃ s ∈ Set.Ioo l r, positiveSpace (triple 0 0 s) 3 ∧ period 0 0 ≤ triple 0 0 s ∧
    (∀ p : ℝ, p ≠ 0 → ∀ q, ordinary σ τ a p q (triple 0 0 s)) ∧
    ∀ P : Submodule ℝ V, positiveSpace P 2 → P ≤ ternary →
    ∃ Q T : Submodule ℝ V, positiveSpace Q 2 ∧ positiveSpace T 3 ∧
      Q ≤ triple 0 0 s ∧ Q ≤ T ∧ P ≤ T ∧
      ∀ b : E, 0 < σ b → 0 < τ b →
      ordinary σ τ a 1 1 Q ∧ ordinary σ τ a (σ b) (τ b) Q ∧
      ∃ x : Quad E, 0 < Algebra.trace ℚ E (diagonal a x x) ∧
        0 < Algebra.trace ℚ E (b * diagonal a x x) ∧
        ∀ v ∈ P, realForm 1 1 (realPoint σ τ a x) (active v) = 0 ∧
          realForm (σ b) (τ b) (realPoint σ τ a x) (active v) = 0 := by
  obtain ⟨s, hs', hi, hc, reach⟩ := ordinary_reach hs h hl hr
  refine ⟨s, hs', hi, period_le _ _ _, hc, ?_⟩
  intro P hp ht
  have go : ∃ Q T : Submodule ℝ V, positiveSpace Q 2 ∧ positiveSpace T 3 ∧
      Q ≤ triple 0 0 s ∧ Q ≤ T ∧ P ≤ T ∧
      ∀ p : ℝ, p ≠ 0 → ∀ q, ordinary σ τ a p q Q := by
    by_cases e : P = period 0 0
    · have hn : period (1/2) 0 ≠ period 0 0 := by
        intro he
        have hx : xAxis ∈ period 0 0 := by simp [xAxis]
        rw [← he] at hx
        norm_num [xAxis] at hx
      obtain ⟨Q, _, hq, _, h₁, _, _, h₂⟩ :=
        reach (period (1/2) 0) (period_pos (by norm_num)) inf_le_right hn
      exact ⟨Q, _, hq, hi, h₁, h₁, e ▸ period_le 0 0 s, h₂⟩
    exact reach P hp ht e
  obtain ⟨Q, T, hq, hT, h₁, h₂, h₃, ho⟩ := go
  refine ⟨Q, T, hq, hT, h₁, h₂, h₃, fun b hb _ => ?_⟩
  obtain ⟨x, hx, hy, hz⟩ := common_positive hd hne hs hb
  exact ⟨ho 1 one_ne_zero 1, ho _ hb.ne' _, x, hx, hy, fun v hv =>
    ⟨hz _ _ v (ht hv), hz _ _ v (ht hv)⟩⟩

/-- The adjoint of the identity between the two trace forms commutes with
the simultaneous lifts of every real linear operator on the active place. -/
theorem twist_commutes (p q : ℝ) (hp : p ≠ 0) (R : V →ₗ[ℝ] V) (x : Slots) :
    extend (realForm 1 1) active 1 R x = extend (realForm p q) active p R x ∧
    weight p q (extend (realForm p q) active p R x) =
      extend (realForm 1 1) active 1 R (weight p q x) :=
  ⟨commute_map _ _ active LinearMap.id _ _ (real_adjoint p q) (real_eigen p q) hp
    (realForm_symm 1 1) (realForm_symm p q) R x,
    commute_adjoint _ _ active LinearMap.id _ _ (real_adjoint p q) (real_eigen p q) hp R x⟩

end

end TruthMines.OddRotation
