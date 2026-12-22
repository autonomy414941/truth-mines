/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SmallField.LogMean.WilsonContour
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Topology of native SU(N) small-curvature coordinates

The trace-sector logarithmic chart is closed in the native matrix topology.
The quantitative Federbush estimate also makes mixing of a finite cloud continuous,
including at the boundary of its common-center domain.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.LogMean

open Set Filter NormedSpace Matrix
open scoped Matrix.Norms.L2Operator NNReal BigOperators Topology

local notation "Mat" => (fun N : ℕ => Matrix (Fin N) (Fin N) ℂ)

private theorem isClosed_smallChartMatrix (N : ℕ) (ρ : ℝ) :
    IsClosed {x : Mat N | isSkewTraceless x ∧ ‖x‖ ≤ ρ} := by
  change IsClosed (({x : Mat N | star x = -x} ∩ {x : Mat N | x.trace = 0}) ∩
    {x : Mat N | ‖x‖ ≤ ρ})
  exact ((isClosed_eq (continuous_star : Continuous (star : Mat N → Mat N)) continuous_neg).inter
    (isClosed_eq
      (continuous_finsetSum _ (fun j _ => (continuous_apply j).comp (continuous_apply j)) :
        Continuous (trace : Mat N → ℂ)) continuous_const)).inter
    (isClosed_le continuous_norm continuous_const)

theorem isClosed_sunLogWithin_pairs {N : ℕ} {ρ : ℝ} (hr : ρ < 1) :
    IsClosed {p : SUN N × SUN N | sunLogWithin ρ p.1 p.2} := by
  let B : Set (Mat N) := {x | isSkewTraceless x ∧ ‖x‖ ≤ ρ}
  have hBsub : B ⊆ Metric.closedBall (0 : Mat N) ρ := by
    intro X hX
    rw [Metric.mem_closedBall, dist_eq_norm, sub_zero]
    exact hX.2
  have hBc : IsCompact B :=
    (isCompact_closedBall 0 ρ).of_isClosed_subset (isClosed_smallChartMatrix N ρ) hBsub
  let K : ℝ≥0 := ⟨(1-ρ)⁻¹, by positivity⟩
  have hLip : LipschitzOnWith K (exp : Mat N → Mat N) B := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change dist (exp x) (exp y) ≤ (1-ρ)⁻¹ * dist x y
    simpa only [dist_eq_norm] using norm_exp_sub_exp_le_geometric hr hx.2 hy.2
  have hImage : IsClosed (exp '' B) := (hBc.image_of_continuousOn hLip.continuousOn).isClosed
  have hEq : {p : SUN N × SUN N | sunLogWithin ρ p.1 p.2} =
      (fun p : SUN N × SUN N => ((p.1⁻¹*p.2 : SUN N) : Mat N)) ⁻¹' (exp '' B) := by
    ext p
    change (∃ X : Mat N, star X = -X ∧ X.trace = 0 ∧ ‖X‖ ≤ ρ ∧
      ((p.1⁻¹*p.2 : SUN N) : Mat N) = exp X) ↔
      ∃ X : Mat N, X ∈ B ∧ exp X = ((p.1⁻¹*p.2 : SUN N) : Mat N)
    constructor
    · rintro ⟨X, hs, ht, hn, he⟩
      exact ⟨X, ⟨⟨hs, ht⟩, hn⟩, he.symm⟩
    · rintro ⟨X, ⟨⟨hs, ht⟩, hn⟩, he⟩
      exact ⟨X, hs, ht, hn, he.symm⟩
  rw [hEq]
  refine hImage.preimage ?_
  exact continuous_subtype_val.comp (continuous_fst.inv.mul continuous_snd)

/-- Closedness of the native Wilson small-curvature configuration set,
with the actual trace-sector chart rather than a norm-only substitute. -/
theorem isClosed_wilson_smallCurvature {N : ℕ} {L : Fin 4 → ℕ} {ρ : ℝ} (hr : ρ < 1) :
    IsClosed {U : GaugeConfig N L | ∀ p : Plaquette4D L, sunLogWithin ρ 1 (plaquetteHolonomy U p)} := by
  rw [show {U : GaugeConfig N L | ∀ p : Plaquette4D L, sunLogWithin ρ 1 (plaquetteHolonomy U p)} =
    ⋂ p : Plaquette4D L, {U : GaugeConfig N L | sunLogWithin ρ 1 (plaquetteHolonomy U p)} by
      ext U; simp]
  apply isClosed_iInter
  intro p
  exact (isClosed_sunLogWithin_pairs hr).preimage
    (continuous_const.prodMk (continuous_plaquetteHolonomy p))

/-- Continuity of the actual group mean on the full common-center chart
domain, including its boundary. -/
theorem continuous_sunLogMean {N : ℕ} [NeZero N] {ι : Type*} [Fintype ι]
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsmall : ρ ≤ 1/128)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i = 1) (C : SUN N) :
    Continuous (fun v : {u : ι → SUN N // ∀ i, sunLogWithin ρ C (u i)} =>
      sunLogMean hρ hsmall w hw hsum C v.1 v.2) := by
  let D := {u : ι → SUN N // ∀ i, sunLogWithin ρ C (u i)}
  let M (v : D) := (sunLogMean hρ hsmall w hw hsum C v.1 v.2 : Mat N)
  rw [Topology.IsInducing.subtypeVal.continuous_iff]
  change Continuous M
  rw [continuous_iff_continuousAt]
  intro v
  have hcoord (i : ι) : Continuous (fun u : D => (u.1 i : Mat N)) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_subtype_val)
  have hd (i : ι) : Tendsto (fun u : D => w i * ‖(u.1 i : Mat N)-(v.1 i : Mat N)‖)
      (𝓝 v) (𝓝 0) := by
    have hc : Continuous (fun u : D => w i * ‖(u.1 i : Mat N)-(v.1 i : Mat N)‖) :=
      continuous_const.mul (((hcoord i).sub continuous_const).norm)
    have hh : Tendsto (fun u : D => w i*‖(u.1 i : Mat N)-(v.1 i : Mat N)‖) (𝓝 v)
        (𝓝 (w i*‖(v.1 i : Mat N)-(v.1 i : Mat N)‖)) := hc.continuousAt
    simpa only [sub_self, norm_zero, mul_zero] using hh
  have hsum0 : Tendsto (fun u : D => 6*∑ i, w i*‖(u.1 i : Mat N)-(v.1 i : Mat N)‖)
      (𝓝 v) (𝓝 0) := by
    have h := tendsto_finsetSum Finset.univ (fun i _ => hd i)
    simpa only [Finset.sum_const_zero, mul_zero] using tendsto_const_nhds.mul h
  have hbound (u : D) := sunLogMean_lipschitz hρ hsmall w hw hsum C u.1 v.1 u.2 v.2
  have hz : Tendsto (fun u => ‖M u - M v‖) (𝓝 v) (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) hbound hsum0
  exact tendsto_iff_norm_sub_tendsto_zero.2 hz

end TruthMines.Core.MeasureTheory.GaugeTheory.LogMean
