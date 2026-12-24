module

public import TruthMines.Results.CycleColoring.Statement
import TruthMines.Results.CycleColoring.Positivity
import TruthMines.Results.CycleColoring.KGap

/-!
# Symmetric finitely dependent cycle colorings and the Mallows cycle analogue

Symmetric finitely dependent cycle colorings and affirmative resolution of the
Mallows cycle-analogue question in Holroyd, Hutchcroft and Levy, *Finitely dependent
cycle coloring* (Electron. Commun. Probab. **23** (2018), Paper No. 64, §6,
Problem 1, p. 11; `arXiv:1707.09374v1`, §6, Open Problem (i), p. 13): both the
`(1, q)` existence theorem (`q ≥ 5`) and the general Mallows `(k, q)` cycle
analogue with exact `mallowsColoring q t` interval marginals for all `k ≥ 1`,
`q ≥ 3` satisfying `2 (k + 1) < q * k`.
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

/-- Affirmative resolution of the Mallows cycle-analogue question in Holroyd, Hutchcroft
and Levy (`arXiv:1707.09374v1`, §6, Open Problem (i), p. 13): for every `k ≥ 1` and
`q ≥ 3` with `2 (k + 1) < q * k`—including `(1, 5)`, `(2, 4)`, `(3, 3)`, and all larger
`(k, q)` in the Mallows regime—there exist `t ∈ (0, 1)` solving the Mallows tuning
equation `q * t * [k]_t = (1 + t) * [k + 1]_t` (`arXiv:1706.09526v1`, §3, eq. (7)) and
dihedral- and color-symmetric `k`-dependent proper `q`-colorings of all cycles (`n ≥ 2`,
hence all `n ≥ 3`) whose contiguous-interval marginals agree with the Mallows coloring
law `P^{col}_{t, q}` (`mallowsColoring q t`). -/
public theorem mallows_k_dependent_cycles : Claim.mallows_k_dependent_cycles := by
  intro k q hk hq hbound
  obtain ⟨t, ht0, ht1, htune⟩ := exists_mallows_tuning hk hq hbound
  let p : Tuning q := ⟨t, ht0, ht1⟩
  obtain ⟨C, hc⟩ := p.solve p.alphabet
  exact ⟨t, ht0, ht1, htune, mallows_k_cycle_laws hk hq p htune hc⟩

end TruthMines.Results.CycleColoring
