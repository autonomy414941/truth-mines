module

public import TruthMines.Results.CycleColoring.Statement
import TruthMines.Results.CycleColoring.Positivity

/-!
# The one-dependent case of the cycle coloring problem

An affirmative answer for `(1, q)`, every `q ≥ 5`, in Holroyd, Hutchcroft and
Levy, *Finitely dependent cycle coloring*, §6(i), Electron. Commun. Probab. 23
(2018), Paper No. 64, `arXiv:1707.09374`.
-/

namespace TruthMines.Results.CycleColoring

open Series

/-- For every `q ≥ 5` there are dihedral- and color-symmetric one-dependent
proper `q`-colorings of all cycles, with common interval marginals. -/
public theorem one_dependent_cycles : Claim.one_dependent_cycles := by
  intro q hq
  obtain ⟨t, hcard⟩ := Tuning.exists_tuning hq
  obtain ⟨C, hc⟩ := t.solve t.alphabet
  let p_law : List (Fin q) → ℝ := fun w =>
    if 2 ≤ w.length then cyc (t.cyclicSeries C) w / t.mult w.length else 0
  refine ⟨p_law, cf C, ?_⟩
  refine
    { empty := hc.one
      nonneg := fun w => by
        dsimp only [p_law]
        split_ifs with hw
        · exact div_nonneg (t.cyc_cyclicSeries_nonneg hc w) (t.mult_pos hcard hw).le
        · exact le_rfl
      rotate := fun i w => by
        have hlen : (w ++ [i]).length = w.length + 1 := by simp
        simp only [p_law, List.length_cons, hlen, cyc_rotate_one]
      reverse := fun w => by
        simp only [p_law, List.length_reverse, t.cyc_cyclicSeries_reverse hc w]
      proper := fun i w => by
        have h2 : 2 ≤ (i :: i :: w).length := by simp
        simp only [p_law, h2, ↓reduceIte, t.cyc_cyclicSeries_proper hc i w, zero_div]
      symmetric := fun e w => by
        simp only [p_law, List.length_map, ← cyc_relabel e (t.cyclicSeries C) w,
          t.relabel_cyclicSeries hc e]
      independent := fun blocks h => by
        refine marginal_cycle (t.gap hcard hc) (fun w hw => ?_) blocks h
        have hlen : 2 ≤ w.length + 1 := by
          have := List.length_pos_iff.mpr hw
          omega
        simp only [p_law, List.length_cons, hlen, ↓reduceIte, div_eq_mul_inv,
          ← Finset.sum_mul, t.sum_cyc_cyclicSeries hcard hc w]
        rw [mul_comm (t.mult (w.length + 1)) (cf C w),
          mul_inv_cancel_right₀ (t.mult_pos hcard hlen).ne'] }

end TruthMines.Results.CycleColoring
