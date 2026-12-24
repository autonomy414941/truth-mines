module

public import TruthMines.OddRotation.Diagonal
public import TruthMines.OddRotation.Reach

/-!
# Rational classes perpendicular to the intermediate plane
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

variable {E : Type*} [Field E] [CharZero E]
variable {σ τ : E →ₐ[ℚ] ℝ} {a : Quad E}

def rationalTest (σ : E →ₐ[ℚ] ℝ) (a x : Quad E) : V →ₗ[ℝ] ℝ :=
  lorentz (atPlace σ a x)

theorem test_trace (σ τ : E →ₐ[ℚ] ℝ) (a x : Quad E) (p q : ℝ) (v : V) :
    realForm p q (realPoint σ τ a x) (active v) = p * rationalTest σ a x v := by
  rw [realForm_apply, active_apply]
  simp only [map_zero, mul_zero, add_zero]
  rfl

theorem test_zero (hs : signature σ τ a) (x : Quad E) :
    rationalTest σ a x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply place_inj σ a (coeff_ne hs)
    apply lorentz_ext
    intro v
    have hv := DFunLike.congr_fun h v
    simp only [LinearMap.zero_apply, rationalTest, lorentz_apply] at hv
    rw [map_zero, map_zero, lorentz_apply]
    linear_combination hv
  · rintro rfl
    simp [rationalTest]

def ordinary (σ τ : E →ₐ[ℚ] ℝ) (a : Quad E) (p q : ℝ) (P : Submodule ℝ V) : Prop :=
  ∀ x : Quad E, (∀ v ∈ P, realForm p q (realPoint σ τ a x) (active v) = 0) → x = 0

theorem ordinary_of_clean (hs : signature σ τ a) {P : Submodule ℝ V}
    (hc : walls (rationalTest σ a) P = {x | rationalTest σ a x = 0})
    {p : ℝ} (hp : p ≠ 0) (q : ℝ) : ordinary σ τ a p q P := by
  intro x h
  have hw : x ∈ walls (rationalTest σ a) P := by
    intro v hv
    rw [LinearMap.mem_ker]
    have hh := h v hv
    rw [test_trace] at hh
    exact (mul_eq_zero.mp hh).resolve_left hp
  rw [hc] at hw
  exact (test_zero hs x).mp hw

theorem ordinary_reach [FiniteDimensional ℚ E] (hs : signature σ τ a)
    {l r : ℝ} (h : l < r) (hl : -1 ≤ l) (hr : r ≤ 1) :
    ∃ s ∈ Set.Ioo l r, positiveSpace (triple 0 0 s) 3 ∧
      (∀ p : ℝ, p ≠ 0 → ∀ q, ordinary σ τ a p q (triple 0 0 s)) ∧
      ∀ P : Submodule ℝ V, positiveSpace P 2 → P ≤ ternary → P ≠ period 0 0 →
      ∃ Q T : Submodule ℝ V, positiveSpace Q 2 ∧ positiveSpace T 3 ∧
        Q ≤ triple 0 0 s ∧ Q ≤ T ∧ P ≤ T ∧
        ∀ p : ℝ, p ≠ 0 → ∀ q, ordinary σ τ a p q Q := by
  let : Countable E := (finBasis ℚ E).equivFun.injective.countable
  obtain ⟨s, he, hc⟩ := generic_axis (rationalTest σ a) h
  have hp := mul_pos (sub_pos.mpr (hl.trans_lt he.1)) (sub_pos.mpr (he.2.trans_le hr))
  have hp' : s ^ 2 < 1 := by nlinarith
  refine ⟨s, he, axis_positive hp', fun _ h₀ => ordinary_of_clean hs hc h₀, ?_⟩
  intro P hP ht hn
  obtain ⟨_, _, _, _, Q, T, hQ, hT, h₁, h₂, h₃, h₄⟩ :=
    two_rotations _ hp' hc hP ht hn
  exact ⟨Q, T, hQ, hT, h₁, h₂, h₃, fun _ h₀ => ordinary_of_clean hs h₄ h₀⟩

end

end TruthMines.OddRotation
