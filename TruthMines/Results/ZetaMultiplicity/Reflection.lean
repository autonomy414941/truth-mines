module

public import TruthMines.Results.ZetaMultiplicity.Integral
import Mathlib.Tactic.Linarith

/-! # Extending the reflection formula up to the edge of the strip -/

@[expose] public noncomputable section

open Filter Topology

namespace TruthMines.ZetaMultiplicity

theorem reflection_edge (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : s.re = 0) (hn : s ≠ 0) (hp : completedZeta K (1 - s) ≠ 0) :
    completedZeta K s ≠ 0 := by
  obtain ⟨a, b, hr⟩ := reflection K
  have ht : Tendsto (fun t : ℝ => s - t) (𝓝[>] 0) (𝓝 s) := by
    simpa using tendsto_const_nhds (x := s) |>.sub
      (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hu := tendsto_const_nhds (x := (1 : ℂ)) |>.sub ht
  have hl := ((completed_analytic K hn (by intro h; simp [h] at hs)).continuousAt.tendsto.comp ht).norm
  have ht' := (completed_analytic K (s := 1 - s) (by intro h; simp [sub_eq_zero.mp h |>.symm] at hs)
    (by simpa using hn)).continuousAt.tendsto.comp hu
  have hv := ((((Complex.continuous_re.tendsto _).comp hu).const_mul a).add_const b).rexp.mul ht'.norm
  have he : ‖completedZeta K s‖ = Real.exp (a * (1 - s).re + b) * ‖completedZeta K (1 - s)‖ := by
    apply tendsto_nhds_unique hl (hv.congr' _)
    filter_upwards [self_mem_nhdsWithin] with t ht0
    exact (hr _ (by simp [hs, show 0 < t from ht0])).symm
  rw [← norm_ne_zero_iff, he]
  exact mul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr hp)

end TruthMines.ZetaMultiplicity
