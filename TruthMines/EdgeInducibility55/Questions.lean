import TruthMines.Frontier
import TruthMines.EdgeInducibility55.AsymptoticSqueeze
import TruthMines.EdgeInducibility55.DoubleCounting

/-!
# Named Questions and Open Frontier for `(5, 5)`-Edge-Inducibility

Registers the **Bodnár–Pikhurko `(5, 5)`-Edge-Inducibility Conjecture** (`λ_{5, 5} = 45 / 128`,
*Electron. J. Combin.* **33**(2), #P2.39, May 2026, Section 6 & Table 4), the sole remaining open
5-vertex `(5, ℓ)`-edge-inducibility constant in the problem of Alon, Hefetz, Krivelevich, and
Tyomkyn (*Combin. Probab. Comput.* **29**(1), 2020), together with the unconditional blow-up
lower bound `45 / 128 ≤ edgeInducibility 5 5`.
-/

set_option autoImplicit false

open scoped Topology

namespace TruthMines.EdgeInducibility55

/-- Unconditional asymptotic lower bound `45 / 128 ≤ λ_{5, 5}` proved from the balanced
4-part looped-path blow-up `blowupGraph n` (`BlowupLowerBound.lean`). -/
theorem edgeInducibility_55_ge :
    (45 : ℝ) / 128 ≤ edgeInducibility 5 5 := by
  unfold edgeInducibility
  by_contra hlt
  push Not at hlt
  set L := Filter.liminf (maxEdgeInducibilityDensity 5 5) Filter.atTop
  let ε : ℝ := ((45 : ℝ) / 128 - L) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨N0, hN0⟩ := exists_nat_gt (45 / ε)
  have hle : (45 : ℝ) / 128 - ε ≤ L := by
    apply Filter.le_liminf_of_le
    · refine Filter.IsBoundedUnder.isCoboundedUnder_ge
        ⟨1, Filter.eventually_atTop.mpr ⟨0, fun n _ => maxEdgeInducibilityDensity_le_one 5 5 n⟩⟩
    · rw [Filter.eventually_atTop]
      refine ⟨max 20 N0, fun n hn => ?_⟩
      have hn20 : 20 ≤ n := (le_max_left 20 N0).trans hn
      have hnN0 : N0 ≤ n := (le_max_right 20 N0).trans hn
      have hn_gt : 45 / ε < (n : ℝ) := lt_of_lt_of_le hN0 (by exact_mod_cast hnN0)
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans (div_pos (by norm_num) hε) hn_gt
      have herr : (45 : ℝ) / (n : ℝ) < ε := by
        rw [div_lt_iff₀ hn_pos]
        have h1 := (div_lt_iff₀ hε).mp hn_gt
        linarith
      have hlo := maxEdgeInducibilityDensity_55_ge hn20
      linarith
  dsimp [ε] at hle
  linarith

/-- **Bodnár–Pikhurko `(5, 5)`-Edge-Inducibility Conjecture (2026)**:
Does `maxEdgeInducibilityDensity 5 5 n = Λ_{5, 5}(n) / C(n, 5)` converge to `45 / 128`
as `n → ∞`? -/
@[open_question,
  search_keys "10.37236/14612" "edge-inducibility" "Bodnar Pikhurko" "45/128" "lambda_{5,5}"]
def BodnarPikhurkoEdgeInducibility55Conjecture : Prop :=
  Filter.Tendsto (maxEdgeInducibilityDensity 5 5) Filter.atTop (𝓝 ((45 : ℝ) / 128))

#frontier

end TruthMines.EdgeInducibility55
