module

public import TruthMines.OddRotation.Middle
public import TruthMines.OddRotation.Avoid

/-!
# Simultaneous control of all rational orthogonality conditions
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

theorem kill_axes {a b : ℝ} (h : a ^ 2 + b ^ 2 ≠ 0) (l : V →ₗ[ℝ] ℝ)
    (h₀ : l (shared a b) = 0) (h₁ : l (a • xAxis + b • yAxis) = 0) :
    l xAxis = 0 ∧ l yAxis = 0 := by
  simp only [shared, map_add, map_sub, map_smul, smul_eq_mul] at h₀ h₁
  constructor
  · apply (mul_eq_zero.mp (show (a ^ 2 + b ^ 2) * l xAxis = 0 from
      by linear_combination b * h₀ + a * h₁)).resolve_left h
  · apply (mul_eq_zero.mp (show (a ^ 2 + b ^ 2) * l yAxis = 0 from
      by linear_combination -a * h₀ + b * h₁)).resolve_left h

def walls {ι : Type*} (test : ι → V →ₗ[ℝ] ℝ) (P : Submodule ℝ V) : Set ι :=
  {i | P ≤ LinearMap.ker (test i)}

theorem walls_middle {ι : Type*} [Countable ι] (test : ι → V →ₗ[ℝ] ℝ)
    {a b : ℝ} (s : ℝ) (hr : a ^ 2 + b ^ 2 < 1) (hne : a ^ 2 + b ^ 2 ≠ 0) :
    ∃ t : ℝ, a ^ 2 + b ^ 2 + t ^ 2 < 1 ∧
      walls test (middle a b s t) = walls test (triple 0 0 s) := by
  let dir := a • xAxis + b • yAxis
  obtain ⟨t, ht, h⟩ := avoid_disc (fun i =>
    (a ^ 2 + b ^ 2) * test i (extra s) + s * test i dir)
    (fun i => -test i dir) hr
  refine ⟨t, ht, Set.ext fun i => ⟨fun hi => ?_, fun hi _ hx => hi hx.1⟩⟩
  change middle a b s t ≤ LinearMap.ker (test i) at hi
  have e₀ := LinearMap.mem_ker.mp (hi (tilted_mem a b s t))
  change test i ((a ^ 2 + b ^ 2) • extra s + (s - t) • dir) = 0 at e₀
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at e₀
  obtain ⟨h₁, h₂⟩ := h i (by linear_combination e₀)
  have he := neg_eq_zero.mp h₂
  obtain ⟨hu, hv⟩ := kill_axes hne (test i)
    (LinearMap.mem_ker.mp (hi (shared_mem a b s t))) he
  rw [he, mul_zero, add_zero] at h₁
  have hw := (mul_eq_zero.mp h₁).resolve_left hne
  change triple 0 0 s ≤ LinearMap.ker (test i)
  intro x hx
  rw [LinearMap.mem_ker, expand hx]
  simp only [map_add, map_smul, hu, hv, hw, smul_zero, add_zero]

end

end TruthMines.OddRotation
