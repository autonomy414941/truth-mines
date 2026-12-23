module

public import TruthMines.Core.Probability.StatMech.TriangularLattice.ScalingLimit
public import TruthMines.Core.Probability.StatMech.TriangularLattice.TriangleCrossing

/-!
# Cardy's formula on the triangular lattice

Every site of the triangular lattice is open with probability `1 / 2`, independently. In the
equilateral triangle with the sides `b = 0`, `a = n` and `a = b`, the probability that an open path
joins the side `b = 0` to the part of the side `a = b` between the points at distance `x n` and `n`
from the corner `(0, 0)` tends to `1 - x` (`cardy_formula_triangular`).

This is the formula of Cardy (1992) in the form of Carleson for the equilateral triangle, proved by
Smirnov (2001).
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval Filter Topology

/-- **Cardy's formula** for site percolation at `p = 1 / 2` on the triangular lattice, in Carleson's
form for the equilateral triangle. -/
theorem cardy_formula_triangular {p : I} (hp : (p : ℝ) = 1 / 2) {k : ℕ → ℤ}
    (hk : ∀ᶠ n : ℕ in atTop, 0 ≤ k n ∧ k n ≤ n) {x : ℝ}
    (hx : Tendsto (fun n : ℕ ↦ (k n / n : ℝ)) atTop (𝓝 x)) :
    Tendsto (fun n : ℕ ↦ setBer(Set.univ, p).real (triangleCrossing n (k n))) atTop
      (𝓝 (1 - x)) := by
  -- The crossing probability is a separation probability in the triangle of size `n + 3`.
  let f (N : ℕ) : Face := ⟨k (N - 3) + 1, k (N - 3) + 1, true⟩
  have hf : ∀ᶠ N : ℕ in atTop, f N ∈ triangleFaces N := by
    filter_upwards [(tendsto_sub_atTop_nat 3).eventually hk, eventually_ge_atTop 3] with N hN hN₃
    exact mem_up.2 (by omega)
  have hlim : Tendsto (fun N : ℕ ↦ ((k (N - 3) + 1 : ℤ) / N : ℝ)) atTop (𝓝 x) := by
    rw [← tendsto_add_atTop_iff_nat 3]
    have h₁ : Tendsto (fun n : ℕ ↦ (n / (n + 3) : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_natCast_div_add_atTop (3 : ℝ)
    have h₂ : Tendsto (fun n : ℕ ↦ (1 / (n + 3) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h₃ := (hx.mul h₁).add h₂
    rw [mul_one, add_zero] at h₃
    refine h₃.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Nat.add_sub_cancel]
    push_cast
    field_simp
  have h := (tendsto_add_atTop_iff_nat 3).2 (tendsto_separation hp hf hlim hlim 0)
  refine h.congr' ?_
  filter_upwards [hk] with n hn
  rw [measureReal_triangleCrossing hp hn.1 hn.2]
  simp only [f, Nat.add_sub_cancel]
  push_cast
  rfl

end TruthMines.Core.Probability.StatMech.TriangularLattice
