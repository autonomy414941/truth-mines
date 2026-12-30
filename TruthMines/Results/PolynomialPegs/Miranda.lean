module

public import TruthMines.Core.Topology.BrouwerFixedPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public noncomputable section
namespace TruthMines.PolynomialPegs
open TruthMines.Core.Topology.BrouwerFixedPoint
variable {ι : Type} [Fintype ι]

/-- Arbitrarily indexed cube with both signs prescribed on opposite faces. -/
theorem box_zero (F : (ι → ℝ) → ι → ℝ) (hc : Continuous F)
    (lo : ∀ x, (∀ j, |x j| ≤ 1) → ∀ i, x i = -1 → 0 < F x i)
    (hi : ∀ x, (∀ j, |x j| ≤ 1) → ∀ i, x i = 1 → F x i < 0) :
    ∃ x, (∀ j, |x j| ≤ 1) ∧ ∀ i, F x i = 0 := by
  let e := Fintype.equivFin ι
  let w (u : Fin (Fintype.card ι) → ℝ) := fun j => u (e j)
  let G (u : Fin (Fintype.card ι) → ℝ) (j : Fin (Fintype.card ι)) :=
    max (-1) (min 1 (u j + F (w u) (e.symm j)))
  have cw : Continuous w := continuous_pi fun i => continuous_apply _
  have cg : Continuous G := continuous_pi fun j => continuous_const.max
    (continuous_const.min ((continuous_apply _).add ((continuous_apply _).comp (hc.comp cw))))
  obtain ⟨u,hu,he⟩ := brouwer_fixed_point_box zero_lt_one cg (fun u _ j =>
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have hw (j : ι) : |w u j| ≤ 1 := hu (e j)
  refine ⟨w u,hw,?_⟩
  intro i
  have hh : max (-1) (min 1 (w u i + F (w u) i)) = w u i := by
    simpa [G,w] using congrFun he (e i)
  have hb := abs_le.mp (hw i)
  rcases lt_trichotomy (F (w u) i) 0 with hn|hn|hn
  · have hl : -1 < w u i := lt_of_le_of_ne hb.1 (fun h => hn.not_ge (lo _ hw _ h.symm).le)
    exact False.elim ((max_lt hl (lt_of_le_of_lt (min_le_right _ _) (by linarith))).ne hh)
  · exact hn
  · have hh' : w u i < 1 := lt_of_le_of_ne hb.2 (fun h => hn.not_ge (hi _ hw _ h).le)
    exact False.elim ((lt_of_lt_of_le (lt_min hh' (show w u i < w u i + F (w u) i by
      linarith)) (le_max_right (-1) _)).ne hh.symm)

end TruthMines.PolynomialPegs
