module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import TruthMines.Core.Probability.StatMech.TriangularLattice.EquilateralTriangle

/-!
# Lattice sums and contour integrals

The integral of a continuous function along the boundary of a parallelogram with corners in the
lattice of mesh `1 / N` is compared with the corresponding lattice sum
(`norm_integral_contour_le`).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory Filter Topology

variable {N : ℕ}

theorem norm_cubeRootPow (i : ZMod 3) : ‖cubeRootPow i‖ = 1 := by
  rw [cubeRootPow, norm_pow, norm_cubeRoot, one_pow]

/-- An integral over an interval between lattice points is close to a sum. -/
theorem norm_sum_sub_integral_le {φ : ℝ → ℂ} (hφ : Continuous φ) {u : ℕ → ℂ} {a : ℤ} {m : ℕ}
    {ε : ℝ} (hN : 0 < N) (h : ∀ i < m, ∀ x : ℝ, (a + i : ℝ) ≤ N * x → N * x ≤ a + i + 1 →
      ‖u i - φ x‖ ≤ ε) :
    ‖(∑ i ∈ Finset.range m, u i) / N - ∫ x in (a / N : ℝ)..((a + m : ℝ) / N), φ x‖ ≤
      ε * m / N := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction m with
  | zero => simp
  | succ m ih =>
    have h₁ := ih fun i hi ↦ h i (by omega)
    have h₂ : ‖u m / N - ∫ x in ((a + m : ℝ) / N)..((a + (m + 1 : ℕ) : ℝ) / N), φ x‖ ≤ ε / N := by
      have h₃ : ∫ x in ((a + m : ℝ) / N)..((a + (m + 1 : ℕ) : ℝ) / N), (u m - φ x) =
          u m / N - ∫ x in ((a + m : ℝ) / N)..((a + (m + 1 : ℕ) : ℝ) / N), φ x := by
        rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
          (hφ.intervalIntegrable _ _), intervalIntegral.integral_const, Complex.real_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [← h₃]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε) fun x hx ↦ ?_).trans
        (le_of_eq ?_)
      · rw [Set.uIoc_of_le (by gcongr; linarith)] at hx
        obtain ⟨hx, hx'⟩ := hx
        rw [div_lt_iff₀' hN'] at hx
        rw [le_div_iff₀' hN'] at hx'
        push_cast at hx'
        exact h m (by omega) x hx.le (by linarith)
      · rw [← sub_div, abs_of_pos (by push_cast; field_simp; linarith)]
        push_cast
        ring
    have h₄ := intervalIntegral.integral_add_adjacent_intervals
      (hφ.intervalIntegrable (μ := volume) (a / N : ℝ) ((a + m : ℝ) / N))
      (hφ.intervalIntegrable ((a + m : ℝ) / N) ((a + (m + 1 : ℕ) : ℝ) / N))
    rw [Finset.sum_range_succ, ← h₄, add_div, add_sub_add_comm]
    refine (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans (le_of_eq ?_))
    push_cast
    ring

theorem tendsto_intervalIntegral {φ : ℝ → ℂ} (hφ : Continuous φ) {l : Filter ℕ} {a b : ℕ → ℝ}
    {s t : ℝ} (ha : Tendsto a l (𝓝 s)) (hb : Tendsto b l (𝓝 t)) :
    Tendsto (fun n ↦ ∫ x in a n..b n, φ x) l (𝓝 (∫ x in s..t, φ x)) := by
  have hφ' (a b : ℝ) : IntervalIntegrable φ volume a b := hφ.intervalIntegrable a b
  have h := intervalIntegral.continuous_primitive hφ' 0
  have h₁ (a b : ℝ) : ∫ x in a..b, φ x = (∫ x in 0..b, φ x) - ∫ x in 0..a, φ x :=
    (intervalIntegral.integral_interval_sub_left (hφ' 0 b) (hφ' 0 a)).symm
  rw [h₁, funext fun n ↦ h₁ (a n) (b n)]
  exact ((h.tendsto t).comp hb).sub ((h.tendsto s).comp ha)

/-- If a sum along the boundary of a lattice parallelogram vanishes, then the integral is small. -/
theorem norm_integral_contour_le {φ₁ φ₂ φ₃ φ₄ : ℝ → ℂ} (hφ₁ : Continuous φ₁) (hφ₂ : Continuous φ₂)
    (hφ₃ : Continuous φ₃) (hφ₄ : Continuous φ₄) {u₁ u₂ u₃ u₄ : ℕ → ℂ} {a b : ℤ} {m l : ℕ} {ε : ℝ}
    (hN : 0 < N) (hε : 0 < ε) (hm : m ≤ N) (hl : l ≤ N)
    (h₁ : ∀ i < m, ∀ x : ℝ, (a + i : ℝ) ≤ N * x → N * x ≤ a + i + 1 → ‖u₁ i - φ₁ x‖ ≤ ε)
    (h₂ : ∀ i < m, ∀ x : ℝ, (a + i : ℝ) ≤ N * x → N * x ≤ a + i + 1 → ‖u₂ i - φ₂ x‖ ≤ ε)
    (h₃ : ∀ i < l, ∀ x : ℝ, (b + i : ℝ) ≤ N * x → N * x ≤ b + i + 1 → ‖u₃ i - φ₃ x‖ ≤ ε)
    (h₄ : ∀ i < l, ∀ x : ℝ, (b + i : ℝ) ≤ N * x → N * x ≤ b + i + 1 → ‖u₄ i - φ₄ x‖ ≤ ε)
    (h : ∑ i ∈ Finset.range m, u₁ i - ∑ i ∈ Finset.range m, u₂ i +
      cubeRoot * (∑ i ∈ Finset.range l, u₃ i - ∑ i ∈ Finset.range l, u₄ i) = 0) :
    ‖(∫ x in (a / N : ℝ)..((a + m : ℝ) / N), φ₁ x) - (∫ x in (a / N : ℝ)..((a + m : ℝ) / N), φ₂ x) +
      cubeRoot * ((∫ x in (b / N : ℝ)..((b + l : ℝ) / N), φ₃ x) -
        ∫ x in (b / N : ℝ)..((b + l : ℝ) / N), φ₄ x)‖ ≤ 4 * ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hle {n : ℕ} (hn : n ≤ N) : ε * n / N ≤ ε := by
    rw [div_le_iff₀ hN']
    gcongr
  have h₁ := (norm_sum_sub_integral_le hφ₁ hN h₁).trans (hle hm)
  have h₂ := (norm_sum_sub_integral_le hφ₂ hN h₂).trans (hle hm)
  have h₃ := (norm_sum_sub_integral_le hφ₃ hN h₃).trans (hle hl)
  have h₄ := (norm_sum_sub_integral_le hφ₄ hN h₄).trans (hle hl)
  generalize ∑ i ∈ Finset.range m, u₁ i = S₁ at *
  generalize ∑ i ∈ Finset.range m, u₂ i = S₂ at *
  generalize ∑ i ∈ Finset.range l, u₃ i = S₃ at *
  generalize ∑ i ∈ Finset.range l, u₄ i = S₄ at *
  generalize ∫ x in (a / N : ℝ)..((a + m : ℝ) / N), φ₁ x = I₁ at *
  generalize ∫ x in (a / N : ℝ)..((a + m : ℝ) / N), φ₂ x = I₂ at *
  generalize ∫ x in (b / N : ℝ)..((b + l : ℝ) / N), φ₃ x = I₃ at *
  generalize ∫ x in (b / N : ℝ)..((b + l : ℝ) / N), φ₄ x = I₄ at *
  have h₅ : I₁ - I₂ + cubeRoot * (I₃ - I₄) = (S₂ / N - I₂) - (S₁ / N - I₁) +
      cubeRoot * ((S₄ / N - I₄) - (S₃ / N - I₃)) := by
    linear_combination (1 / (N : ℂ)) * h
  rw [h₅]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_cubeRoot, one_mul]
  linarith [norm_sub_le (S₂ / N - I₂) (S₁ / N - I₁), norm_sub_le (S₄ / N - I₄) (S₃ / N - I₃)]

theorem tendsto_floor_div (s : ℝ) : Tendsto (fun N : ℕ ↦ (⌊N * s⌋ / N : ℝ)) atTop (𝓝 s) := by
  have h : Tendsto (fun N : ℕ ↦ s - 1 / (N : ℝ)) atTop (𝓝 s) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_ <;>
    filter_upwards [eventually_gt_atTop 0] with N hN
  · have hN : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_div_iff₀ hN, sub_mul, one_div, inv_mul_cancel₀ hN.ne', mul_comm]
    exact (Int.sub_one_lt_floor _).le
  · have hN : (0 : ℝ) < N := by exact_mod_cast hN
    rw [div_le_iff₀ hN, mul_comm s]
    exact Int.floor_le _

end TruthMines.Core.Probability.StatMech.TriangularLattice
