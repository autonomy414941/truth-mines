module

public import TruthMines.ThermalPressure.LocalBound

/-!
# One-step transport with uniform accuracy
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

theorem choose_small {f : ℝ → ℝ} (hf : ContinuousAt f 0) {b : ℝ} (h : f 0 < b) :
    ∃ u : ℝ, 0 < u ∧ f u < b := by
  obtain ⟨δ,hδ,he⟩ := Metric.continuousAt_iff.mp hf (b - f 0) (sub_pos.mpr h)
  obtain ⟨u,hu,hu'⟩ := exists_between hδ
  have hm := he (x := u) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hu])
  rw [Real.dist_eq] at hm
  exact ⟨u, hu, by linarith [(abs_lt.mp hm).2]⟩

/-- Shift across one time step, increasing a local word's support by
one shell. First choose the desired precision. Then the new norm bound
is independent of the period, the spatial volume and the particular word. -/
theorem local_step {β ε : ℝ} (hβ : 0 < β) (n : ℕ) (b : ℝ) (he : 0 < ε) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (L : ℕ) [NeZero L] (s : Finset (Edge L)) (X : Op L),
      s.card ≤ n → Inside s X → Tame X b →
      ∃ Y Z : Op L, Inside (shell s) Y ∧ Tame Y M ∧ ‖dress β Y‖ ≤ M ∧ ‖Z‖ ≤ M ∧
        dress β Y * (transfer 2 (cube L) hβ.le).op = (transfer 2 (cube L) hβ.le).op * Z ∧
        ∀ p : ℕ, 3 ≤ p →
          thermalSq (transfer 2 (cube L) hβ.le) p (Z - dress β X) ≤ ε ∧
          thermalSq (transfer 2 (cube L) hβ.le) p (star (Z - dress β X)) ≤ ε := by
  obtain ⟨δ,hd,ha⟩ := choose_small (f := approxCost n β b)
    (by unfold approxCost residual; fun_prop) (b := ε) (by simpa [approxCost,residual] using he)
  obtain ⟨q,hq,hnear⟩ := approx_step hβ hd
  let u := 2 * (2 * linkCost n (stepK β) * b) * linkCost n q
  let v := 2 * b * 6^n
  let m := dressedCost n (-(2*β)) u
  let d := dressedCost n (-β) u
  let z := dressedCost n β v
  let M := max (max 1 m) (max d z)
  refine ⟨M, (le_max_left ..).trans (le_max_left ..), ?_⟩
  intro L inst s X hs hx ht
  let F := layer s (stepK_central β) * X * layer s hq
  have hF : Inside s F := ((Inside.layer_mem _ _).mul hx).mul (Inside.layer_mem _ _)
  have hFt : Tame F u :=
    ((tame_layer hs (stepK_central β)).mul ht).mul (tame_layer hs hq)
  let Y := dress (-(2*β)) F
  let Z := smoothed s β hq X
  have hY : Tame Y m := tame_dress hs hF hFt _
  have hD : Tame (forward s β hq X) d := tame_dress hs hF hFt _
  have hZ : Tame Z z := tame_dress hs (hx.mul (Inside.layer_mem _ _))
    (ht.mul (layer_tame hs (hq.smooth β) hnear)) _
  have hy : dress β Y = forward s β hq X := next_dress s β hq X
  refine ⟨Y,Z,inside_dress hF _,hY.enlarge ((le_max_right ..).trans (le_max_left ..)), ?_,
    hZ.norm_le.trans ((le_max_right ..).trans (le_max_right ..)), ?_, ?_⟩
  · rw [hy]
    exact hD.norm_le.trans ((le_max_left ..).trans (le_max_right ..))
  · rw [hy]
    exact forward_transfer hx hβ.le hq
  intro p hp
  have hb := approx_bound hβ.le hp hs hx ht hq hnear
  exact ⟨hb.1.trans ha.le, hb.2.trans ha.le⟩

end TruthMines.ThermalPressure
