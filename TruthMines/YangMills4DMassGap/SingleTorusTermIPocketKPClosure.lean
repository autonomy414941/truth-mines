module

public import TruthMines.YangMills4DMassGap.SingleTorusAnisoPlaquetteAlignmentAndPocketKP
public import TruthMines.YangMills4DMassGap.SingleTorusTermIPocketKPAndBarycenterConditioning

/-!
# Unconditional Term-I `SU(2)` Bad-Pocket Contour & Kotecký–Preiss `< 1` Closure (`β ≥ 41 / 20 = 2.05`)

Unconditional integration of **Theorem A** (`planeAnisoExpectation_halfTrace_ge_besselRatio` and
`anisoMultiPlane_partition_le_exp_integral_of_evenPlanes` in
`SingleTorusAnisoPlaquetteAlignmentAndPocketKP.lean`) with the reflection-symmetric trapezoidal
`(1 / 2, 1, 1 / 2)` closed-`2⁴`-block chessboard dissemination and bad-pocket Kotecký–Preiss
machinery (`SingleTorusTermIPocketKPAndBarycenterConditioning.lean`), discharging all `hThmA` and
`hAlign` hypotheses on the unmodified 4D pure `SU(2)` Wilson Gibbs measure `wilsonMeasure 2 L β`:

1. **Exact Identification of Plane-Anisotropic `SU(2)` Partition Functions & Expectations**:
   - `anisoPlaneWilsonAction_su2_eq_planeAnisoAction`,
     `anisoPlanePartitionFunction_su2_eq_planeAnisoPartition`, and
     `anisoPlaneExpectation_su2_eq_planeAnisoExpectation`.
2. **Unconditional Multi-Plane Anisotropic Partition Upper Bound (`0 ≤ s₀ ≤ β`)**:
   - `anisoPlanePartitionFunction_su2_le_exp_integral_of_evenPlanes` and
     `anisoPlanePartitionFunction_su2_le_exp_integral`.
3. **Unconditional Volume-Independent Bad-Pocket Contour & All-Pocket KP `< 1` Bounds on
   `wilsonMeasure 2 L β`**:
   - `su2_wilsonMeasure_trapezoidalPocket_contour_le`: unconditional cluster contour bound
     `μ_β { ∀ t ∈ S, |𝒮| q ≤ ∑_{P ∈ 𝒮} q̄_P(U_t) } ≤ exp(-termIPocketRate |𝒮| q s₀ β) ^ S.card`
     for all `0 ≤ s₀ ≤ β`;
   - `su2_wilsonMeasure_termI_allBadPockets_kp_lt_one`: unconditional all-pocket KP `< 1` closure
     for all `β ≥ termIKPBetaFloor = 20521 / 10000`;
   - `su2_wilsonMeasure_termI_allBadPockets_kp_lt_one_ge_205`: strengthened unconditional all-pocket
     KP `< 1` closure valid down to **`β ≥ 41 / 20 = 2.05`** (strictly overlapping the `(0, 2.0521]`
     strong-coupling window).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open _root_.MeasureTheory Set Finset Matrix Filter Topology
open scoped BigOperators Matrix Topology

open _root_.TruthMines.Core.MeasureTheory.GaugeTheory
open _root_.TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel

attribute [local instance 10000] _root_.TruthMines.Core.MeasureTheory.GaugeTheory.instMeasurableSpaceSUN

/-- Exact equality of `anisoPlaneWilsonAction` (`N = 2`) and `planeAnisoAction` under
`anisoMultiPlaneCoupling 𝒮 s₀ β`. -/
theorem anisoPlaneWilsonAction_su2_eq_planeAnisoAction
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (β s₀ : ℝ) (𝒮 : Finset Plane4D) (U : GaugeConfig 2 L) :
    anisoPlaneWilsonAction β s₀ 𝒮 U =
      planeAnisoAction (anisoMultiPlaneCoupling 𝒮 s₀ β) U := by
  unfold anisoPlaneWilsonAction planeAnisoAction anisoMultiPlaneCoupling plaqPlane halfTrace
  push_cast
  rfl

/-- Exact equality of `anisoPlanePartitionFunction 2 L β s₀ 𝒮` and
`planeAnisoPartition L (anisoMultiPlaneCoupling 𝒮 s₀ β)`. -/
theorem anisoPlanePartitionFunction_su2_eq_planeAnisoPartition
    (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β s₀ : ℝ) (𝒮 : Finset Plane4D) :
    anisoPlanePartitionFunction 2 L β s₀ 𝒮 =
      planeAnisoPartition L (anisoMultiPlaneCoupling 𝒮 s₀ β) := by
  unfold anisoPlanePartitionFunction planeAnisoPartition planeAnisoWeight
  simp_rw [anisoPlaneWilsonAction_su2_eq_planeAnisoAction]

/-- Exact equality of `anisoPlaneExpectation 2 L β s₀ 𝒮 F` and
`planeAnisoExpectation (anisoMultiPlaneCoupling 𝒮 s₀ β) F`. -/
theorem anisoPlaneExpectation_su2_eq_planeAnisoExpectation
    (L : Fin 4 → ℕ) [∀ i, NeZero (L i)]
    (β s₀ : ℝ) (𝒮 : Finset Plane4D) (F : GaugeConfig 2 L → ℝ) :
    anisoPlaneExpectation 2 L β s₀ 𝒮 F =
      planeAnisoExpectation (anisoMultiPlaneCoupling 𝒮 s₀ β) F := by
  unfold anisoPlaneExpectation planeAnisoExpectation planeAnisoWeight
  rw [anisoPlanePartitionFunction_su2_eq_planeAnisoPartition]
  simp_rw [anisoPlaneWilsonAction_su2_eq_planeAnisoAction]

/-- **Unconditional Discharge of `hThmA` (`0 ≤ s₀ ≤ β`)**:
Whenever every tilted plane `P ∈ 𝒮` contains at least one even torus axis `L μ₀ = 2 K ≥ 4`
(which holds for all `6` planes whenever at least `3` of `4` axes of `L` are even `≥ 4`),
`anisoPlanePartitionFunction 2 L β s₀ 𝒮 ≤ exp(|𝒮| |Site4D L| ∫_{s₀}^β (1 - normalizedRatio 1 s) ds) * partitionFunction 2 L β`. -/
theorem anisoPlanePartitionFunction_su2_le_exp_integral_of_evenPlanes
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (𝒮 : Finset Plane4D)
    (hEven : ∀ P ∈ 𝒮, ∃ μ₀ : Fin 4, (μ₀ = P.1.1 ∨ μ₀ = P.1.2) ∧
      ∃ K : ℕ, L μ₀ = 2 * K ∧ 2 ≤ K)
    {s₀ β : ℝ} (hs₀ : 0 ≤ s₀) (hsβ : s₀ ≤ β) :
    anisoPlanePartitionFunction 2 L β s₀ 𝒮 ≤
      Real.exp ((𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
        ∫ s in s₀..β, (1 - normalizedRatio 1 s)) *
      partitionFunction 2 L β := by
  rw [anisoPlanePartitionFunction_su2_eq_planeAnisoPartition]
  exact anisoMultiPlane_partition_le_exp_integral_of_evenPlanes 𝒮 hEven hs₀ hsβ

/-- Every `2⁴`-tiled torus `L i = 2 * (M i * twoBlockWidth i)` (`M i ≥ 1`) satisfies `L i = 2 * K_i`
with `2 ≤ K_i` on all four spacetime axes. -/
theorem evenAxes_of_twoBlockTiled
    {L M : Fin 4 → ℕ} [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i)) :
    ∀ μ : Fin 4, ∃ K : ℕ, L μ = 2 * K ∧ 2 ≤ K := by
  intro μ
  refine ⟨M μ * twoBlockWidth μ, hL μ, ?_⟩
  have hM : 1 ≤ M μ := NeZero.pos (M μ)
  unfold twoBlockWidth
  omega

/-- **Unconditional Discharge of `hThmA` on `2⁴`-Tiled Tori (`0 ≤ s₀ ≤ β`)**. -/
theorem anisoPlanePartitionFunction_su2_le_exp_integral
    {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    (𝒮 : Finset Plane4D)
    {s₀ β : ℝ} (hs₀ : 0 ≤ s₀) (hsβ : s₀ ≤ β) :
    anisoPlanePartitionFunction 2 L β s₀ 𝒮 ≤
      Real.exp ((𝒮.card : ℝ) * (Fintype.card (Site4D L) : ℝ) *
        ∫ s in s₀..β, (1 - normalizedRatio 1 s)) *
      partitionFunction 2 L β := by
  rw [anisoPlanePartitionFunction_su2_eq_planeAnisoPartition]
  exact anisoMultiPlane_partition_le_exp_integral (evenAxes_of_twoBlockTiled hL) 𝒮 hs₀ hsβ

/-- **Unconditional Volume-Independent `SU(2)` Bad-Pocket Contour Bound (`0 ≤ s₀ ≤ β`)**:
On any `2⁴`-tiled 4D periodic torus `L i = 2 * (M i * 2)`, for all `0 ≤ s₀ ≤ β`, any coordinate-plane
subset `𝒮 : Finset Plane4D`, any defect threshold `q : ℝ`, and any finite set of `2⁴` blocks
`S : Finset (WilsonBlockIndex M)`,
`(wilsonMeasure 2 L β).real { ∀ t ∈ S, |𝒮| * q ≤ ∑_{P ∈ 𝒮} q̄_P(U_t) } ≤ exp(-termIPocketRate |𝒮| q s₀ β) ^ S.card`. -/
theorem su2_wilsonMeasure_trapezoidalPocket_contour_le
    {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    {β s₀ : ℝ} (hs₀_nn : 0 ≤ s₀) (hs₀ : s₀ ≤ β)
    (𝒮 : Finset Plane4D) (q : ℝ)
    (S : Finset (WilsonBlockIndex M)) :
    (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∀ t ∈ S,
          (𝒮.card : ℝ) * q ≤
            ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U } ≤
      Real.exp (- termIPocketRate 𝒮.card q s₀ β) ^ S.card :=
  su2_wilsonMeasure_trapezoidalPocket_contour_le_of_theoremA hL hs₀ 𝒮 q
    (anisoPlanePartitionFunction_su2_le_exp_integral hL 𝒮 hs₀_nn hs₀) S

/-- **Unconditional Master Term-I `wilsonMeasure 2 L β` Bad-Pocket KP `< 1` Closure (`β ≥ 2.0521`)**:
Discharges `hThmA` in `su2_wilsonMeasure_termI_allBadPockets_kp_lt_one_of_theoremA` unconditionally
via Theorem A (`planeAnisoExpectation_halfTrace_ge_besselRatio`) across all `β ≥ 20521 / 10000`. -/
theorem su2_wilsonMeasure_termI_allBadPockets_kp_lt_one
    {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    {β : ℝ} (hβ : termIKPBetaFloor ≤ β)
    (t₀ : WilsonBlockIndex M) :
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∃ P : Plane4D,
          (61 / 50 : ℝ) ≤ wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 ∧
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∃ 𝒮 ∈ Finset.powersetCard 2 (Finset.univ : Finset Plane4D),
          2 * (47 / 50 : ℝ) ≤
            ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 ∧
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L |
          6 * (47 / 50 : ℝ) ≤
            ∑ P : Plane4D, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 := by
  have hs₀_nn : 0 ≤ β - termIKPShift := by
    unfold termIKPBetaFloor termIKPShift at *; linarith
  have hs₀_le : β - termIKPShift ≤ β := by
    unfold termIKPShift; linarith
  exact su2_wilsonMeasure_termI_allBadPockets_kp_lt_one_of_theoremA hL hβ
    (fun 𝒮 => anisoPlanePartitionFunction_su2_le_exp_integral hL 𝒮 hs₀_nn hs₀_le) t₀

private theorem measureReal_subset_finset_iUnion_le_local
    {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (F : Finset ι) (A : ι → Set Ω) {E : Set Ω}
    (hsub : E ⊆ ⋃ x ∈ F, A x) :
    μ.real E ≤ ∑ x ∈ F, μ.real (A x) := by
  have hle : μ E ≤ ∑ x ∈ F, μ (A x) :=
    (measure_mono hsub).trans (measure_biUnion_finset_le F A)
  have htr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun x _ => measure_ne_top _ _) hle
  rwa [ENNReal.toReal_sum fun x _ => measure_ne_top _ _] at htr

private theorem termIPocketRate_eq_cramer (k : ℕ) (q s₀ β : ℝ) :
    termIPocketRate k q s₀ β =
      16 * (k : ℝ) * (q * (β - s₀) -
        Real.log (wilsonCharacterCoeff 0 s₀ / wilsonCharacterCoeff 0 β)) := by
  unfold termIPocketRate
  rw [← log_wilsonCharacterCoeff_ratio_eq_integral]
  ring

private theorem cubic_le_exp_local {y : ℝ} (hy : 0 ≤ y) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y := by
  have hquad : ∀ u : ℝ, 0 ≤ u → 1 + u + u ^ 2 / 2 ≤ Real.exp u := by
    intro u hu
    let f₂ : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2)
    have hf₂_der : ∀ t : ℝ, HasDerivAt f₂ (Real.exp t - (1 + t)) t := by
      intro t
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
        simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      exact (Real.hasDerivAt_exp t).sub
        ((((hasDerivAt_id' t).const_add 1).add hsq).congr_deriv (by ring))
    have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      (continuous_iff_continuousAt.mpr fun t => (hf₂_der t).continuousAt).continuousOn
      (fun t _ => (hf₂_der t).differentiableAt.differentiableWithinAt)
      (fun t _ => by rw [(hf₂_der t).deriv]; linarith [Real.add_one_le_exp t])
    have h0u : f₂ 0 ≤ f₂ u := hmono ⟨le_rfl, hu⟩ ⟨hu, le_rfl⟩ hu
    dsimp only [f₂] at h0u; norm_num at h0u; linarith
  let f₃ : ℝ → ℝ := fun t => Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6)
  have hf₃_der : ∀ t : ℝ, HasDerivAt f₃ (Real.exp t - (1 + t + t ^ 2 / 2)) t := by
    intro t
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) t t := by
      simpa using ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
    have hcb : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (t ^ 2 / 2) t := by
      simpa using ((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp t).sub
      (((((hasDerivAt_id' t).const_add 1).add hsq).add hcb).congr_deriv (by ring))
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc 0 y)
    (continuous_iff_continuousAt.mpr fun t => (hf₃_der t).continuousAt).continuousOn
    (fun t _ => (hf₃_der t).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [(hf₃_der t).deriv]; linarith [hquad t (interior_subset ht).1])
  have h0y : f₃ 0 ≤ f₃ y := hmono ⟨le_rfl, hy⟩ ⟨hy, le_rfl⟩ hy
  dsimp only [f₃] at h0y; norm_num at h0y; linarith

private theorem mul_exp_one_mul_exp_neg_lt_one_cubic {C E y : ℝ}
    (hy : 0 ≤ y) (hE : 1 + 8 * y ≤ E)
    (hpow : C < (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ^ 8) :
    C * Real.exp 1 * Real.exp (-E) < 1 := by
  have hexp8 : (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ^ 8 ≤ Real.exp (8 * y) := by
    calc
      (1 + y + y ^ 2 / 2 + y ^ 3 / 6) ^ 8
        ≤ (Real.exp y) ^ 8 := pow_le_pow_left₀ (by positivity) (cubic_le_exp_local hy) 8
      _ = Real.exp (8 * y) := by rw [← Real.exp_nat_mul]; norm_num
  have hlt : C < Real.exp (E - 1) :=
    (hpow.trans_le hexp8).trans_le (Real.exp_le_exp.mpr (by linarith))
  have hpos : 0 < Real.exp (1 - E) := Real.exp_pos _
  have hmul := mul_lt_mul_of_pos_right hlt hpos
  rw [← Real.exp_add, show (E - 1) + (1 - E) = 0 by ring, Real.exp_zero] at hmul
  calc
    C * Real.exp 1 * Real.exp (-E)
      = C * (Real.exp 1 * Real.exp (-E)) := by ring
    _ = C * Real.exp (1 - E) := by
        rw [← Real.exp_add, show (1 : ℝ) + (-E) = 1 - E by ring]
    _ < 1 := hmul

/-- **Strengthened Unconditional Master Term-I `wilsonMeasure 2 L β` Bad-Pocket KP `< 1` Closure
Down to `β ≥ 41 / 20 = 2.05` (Overlapping `(0, 2.0521]` IR Strong-Coupling Closure)**:
For any `2⁴`-tiled 4D periodic torus `L i = 2 * (M i * 2)` (`M i ≥ 1`), any `β ≥ 41 / 20 = 2.05`,
and any reference block `t₀ : WilsonBlockIndex M`:
1. **1-Plane Localized 4-Tube Pocket (`q ≥ 61 / 50 = 1.22`, union over all `6` planes)**:
   `80 * e * μ_β { ∃ P : Plane4D, 61 / 50 ≤ q̄_P(t₀) } < 1`;
2. **2-Plane Non-Abelian Commutator Pair (`q ≥ 47 / 50 = 0.94`, union over all `15` plane-pairs)**:
   `80 * e * μ_β { ∃ 𝒮 ∈ powersetCard 2 univ, 2 * (47 / 50) ≤ ∑ P ∈ 𝒮, q̄_P(t₀) } < 1`;
3. **96-Plaquette Isotropic `2⁴`-Cell Average (`q₉₆ ≥ 47 / 50 = 0.94`)**:
   `80 * e * μ_β { 6 * (47 / 50) ≤ ∑ P : Plane4D, q̄_P(t₀) } < 1`. -/
theorem su2_wilsonMeasure_termI_allBadPockets_kp_lt_one_ge_205
    {L M : Fin 4 → ℕ} [∀ i, NeZero (L i)] [∀ i, NeZero (M i)]
    (hL : ∀ i, L i = 2 * (M i * twoBlockWidth i))
    {β : ℝ} (hβ : (41 / 20 : ℝ) ≤ β)
    (t₀ : WilsonBlockIndex M) :
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∃ P : Plane4D,
          (61 / 50 : ℝ) ≤ wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 ∧
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L | ∃ 𝒮 ∈ Finset.powersetCard 2 (Finset.univ : Finset Plane4D),
          2 * (47 / 50 : ℝ) ≤
            ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 ∧
    (80 : ℝ) * Real.exp 1 *
      (wilsonMeasure 2 L β).real
        { U : GaugeConfig 2 L |
          6 * (47 / 50 : ℝ) ≤
            ∑ P : Plane4D, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } < 1 := by
  have h80e_pos : 0 < (80 : ℝ) * Real.exp 1 := mul_pos (by norm_num) (Real.exp_pos 1)
  let μ := wilsonMeasure 2 L β
  refine ⟨?_, ?_, ?_⟩
  · -- (1) 1-plane 4-tube at `s₀ = 0` (`q_c = 61 / 50`)
    let A₁ (P : Plane4D) : Set (GaugeConfig 2 L) :=
      { U : GaugeConfig 2 L | ∀ t ∈ ({t₀} : Finset (WilsonBlockIndex M)),
        (({P} : Finset Plane4D).card : ℝ) * (61 / 50 : ℝ) ≤
          ∑ Q ∈ ({P} : Finset Plane4D),
            wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect Q) U }
    have hsub : { U : GaugeConfig 2 L | ∃ P : Plane4D,
        (61 / 50 : ℝ) ≤ wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ⊆
        ⋃ P ∈ (Finset.univ : Finset Plane4D), A₁ P := by
      intro U ⟨P, hP⟩
      refine Set.mem_iUnion.mpr ⟨P, Set.mem_iUnion.mpr ⟨Finset.mem_univ P, ?_⟩⟩
      intro t ht; rcases Finset.mem_singleton.mp ht with rfl; simpa using hP
    have hprob : μ.real { U : GaugeConfig 2 L | ∃ P : Plane4D,
        (61 / 50 : ℝ) ≤ wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ≤
        (6 : ℝ) * Real.exp (- termIPocketRate 1 (61 / 50) 0 β) := by
      refine (measureReal_subset_finset_iUnion_le_local μ Finset.univ A₁ hsub).trans ?_
      calc
        _ ≤ ∑ _P : Plane4D, Real.exp (- termIPocketRate 1 (61 / 50) 0 β) := by
              refine Finset.sum_le_sum fun P _ => ?_
              have h1 := su2_wilsonMeasure_trapezoidalPocket_contour_le hL
                le_rfl (by linarith : (0 : ℝ) ≤ β) {P} (61 / 50) {t₀}
              rw [Finset.card_singleton, Finset.card_singleton, pow_one] at h1
              exact h1
        _ = (6 : ℝ) * Real.exp (- termIPocketRate 1 (61 / 50) 0 β) := by
              rw [Finset.sum_const, Finset.card_univ, card_anisoPlane4D, nsmul_eq_mul]; norm_num
    have hcramer := fixedEndpoint_cramerMargin_ge_of_beta_ge
      (s₀ := 0) (β₀ := 41 / 20) (q_c := 61 / 50) (c := 85 / 100)
      (by norm_num) (by norm_num) 2 (K := 6) (by decide)
      (by norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep])
      (by norm_num [riemannBesselDefectUB, normalizedRationalBounds, adjacentRationalBounds,
        adjacentRationalStep, Finset.sum_range_succ])
      (by simpa using hβ)
    have hE : 16 * (85 / 100 : ℝ) ≤ termIPocketRate 1 (61 / 50) 0 β := by
      rw [termIPocketRate_eq_cramer]
      norm_num at hcramer ⊢
      linarith
    calc
      (80 : ℝ) * Real.exp 1 * _
        ≤ (80 : ℝ) * Real.exp 1 * ((6 : ℝ) * Real.exp (- termIPocketRate 1 (61 / 50) 0 β)) :=
          mul_le_mul_of_nonneg_left hprob h80e_pos.le
      _ = (6 * 80 : ℝ) * Real.exp 1 * Real.exp (- termIPocketRate 1 (61 / 50) 0 β) := by ring
      _ < 1 := mul_exp_one_mul_exp_neg_lt_one_cubic (y := 63 / 40) (by norm_num)
          (by linarith) (by norm_num)
  · -- (2) 2-plane commutator pair at `s₀ = 3 / 10` (`q_c = 47 / 50`)
    let Pairs := Finset.powersetCard 2 (Finset.univ : Finset Plane4D)
    let A₂ (𝒮 : Finset Plane4D) : Set (GaugeConfig 2 L) :=
      { U : GaugeConfig 2 L | ∀ t ∈ ({t₀} : Finset (WilsonBlockIndex M)),
        (𝒮.card : ℝ) * (47 / 50 : ℝ) ≤
          ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U }
    have hsub : { U : GaugeConfig 2 L | ∃ 𝒮 ∈ Pairs,
        2 * (47 / 50 : ℝ) ≤
          ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ⊆
        ⋃ 𝒮 ∈ Pairs, A₂ 𝒮 := by
      intro U ⟨𝒮, h𝒮, hle⟩
      refine Set.mem_iUnion.mpr ⟨𝒮, Set.mem_iUnion.mpr ⟨h𝒮, ?_⟩⟩
      intro t ht; rcases Finset.mem_singleton.mp ht with rfl
      have hc : 𝒮.card = 2 := (Finset.mem_powersetCard.mp h𝒮).2
      rwa [hc, Nat.cast_ofNat]
    have hcard_pairs : Pairs.card = 15 := by decide
    have hprob : μ.real { U : GaugeConfig 2 L | ∃ 𝒮 ∈ Pairs,
        2 * (47 / 50 : ℝ) ≤
          ∑ P ∈ 𝒮, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ≤
        (15 : ℝ) * Real.exp (- termIPocketRate 2 (47 / 50) (3 / 10) β) := by
      refine (measureReal_subset_finset_iUnion_le_local μ Pairs A₂ hsub).trans ?_
      calc
        _ ≤ ∑ _𝒮 ∈ Pairs, Real.exp (- termIPocketRate 2 (47 / 50) (3 / 10) β) := by
              refine Finset.sum_le_sum fun 𝒮 h𝒮 => ?_
              have hc : 𝒮.card = 2 := (Finset.mem_powersetCard.mp h𝒮).2
              have h1 := su2_wilsonMeasure_trapezoidalPocket_contour_le hL
                (by norm_num : (0 : ℝ) ≤ 3 / 10) (by linarith : (3 / 10 : ℝ) ≤ β) 𝒮 (47 / 50) {t₀}
              dsimp only [μ, A₂]
              rw [hc]
              rw [Finset.card_singleton, pow_one, hc] at h1
              exact h1
        _ = (15 : ℝ) * Real.exp (- termIPocketRate 2 (47 / 50) (3 / 10) β) := by
              rw [Finset.sum_const, hcard_pairs, nsmul_eq_mul]; norm_num
    have hcramer := fixedEndpoint_cramerMargin_ge_of_beta_ge
      (s₀ := 3 / 10) (β₀ := 41 / 20) (q_c := 47 / 50) (c := 34 / 100)
      (by norm_num) (by norm_num) 2 (K := 12) (by decide)
      (by norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep])
      (by norm_num [riemannBesselDefectUB, normalizedRationalBounds, adjacentRationalBounds,
        adjacentRationalStep, Finset.sum_range_succ])
      (by simpa using hβ)
    have hE : 16 * (68 / 100 : ℝ) ≤ termIPocketRate 2 (47 / 50) (3 / 10) β := by
      rw [termIPocketRate_eq_cramer]
      norm_num at hcramer ⊢
      linarith
    calc
      (80 : ℝ) * Real.exp 1 * _
        ≤ (80 : ℝ) * Real.exp 1 * ((15 : ℝ) * Real.exp (- termIPocketRate 2 (47 / 50) (3 / 10) β)) :=
          mul_le_mul_of_nonneg_left hprob h80e_pos.le
      _ = (15 * 80 : ℝ) * Real.exp 1 * Real.exp (- termIPocketRate 2 (47 / 50) (3 / 10) β) := by ring
      _ < 1 := mul_exp_one_mul_exp_neg_lt_one_cubic (y := 247 / 200) (by norm_num)
          (by linarith) (by norm_num)
  · -- (3) 6-plane `96`-plaquette `2⁴`-cell average at `s₀ = 0` (`q_c = 47 / 50`)
    have hsingle := su2_wilsonMeasure_trapezoidalPocket_contour_le hL
      le_rfl (by linarith : (0 : ℝ) ≤ β) (Finset.univ : Finset Plane4D) (47 / 50) {t₀}
    have hcard6 : (Finset.univ : Finset Plane4D).card = 6 := by
      rw [Finset.card_univ, card_anisoPlane4D]
    rw [hcard6, Finset.card_singleton, pow_one] at hsingle
    have hsub : { U : GaugeConfig 2 L |
        6 * (47 / 50 : ℝ) ≤
          ∑ P : Plane4D, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ⊆
      { U : GaugeConfig 2 L | ∀ t ∈ ({t₀} : Finset (WilsonBlockIndex M)),
        ((6 : ℕ) : ℝ) * (47 / 50 : ℝ) ≤
          ∑ P ∈ (Finset.univ : Finset Plane4D),
            wilsonRectBlockPlace hL t (trapezoidalPlaneBlockDefect P) U } := by
      intro U hU t ht; rcases Finset.mem_singleton.mp ht with rfl; simpa using hU
    have hprob : μ.real { U : GaugeConfig 2 L |
        6 * (47 / 50 : ℝ) ≤
          ∑ P : Plane4D, wilsonRectBlockPlace hL t₀ (trapezoidalPlaneBlockDefect P) U } ≤
        Real.exp (- termIPocketRate 6 (47 / 50) 0 β) :=
      (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans hsingle
    have hcramer := fixedEndpoint_cramerMargin_ge_of_beta_ge
      (s₀ := 0) (β₀ := 41 / 20) (q_c := 47 / 50) (c := 57 / 200)
      (by norm_num) (by norm_num) 2 (K := 6) (by decide)
      (by norm_num [normalizedRationalBounds, adjacentRationalBounds, adjacentRationalStep])
      (by norm_num [riemannBesselDefectUB, normalizedRationalBounds, adjacentRationalBounds,
        adjacentRationalStep, Finset.sum_range_succ])
      (by simpa using hβ)
    have hE : 16 * (171 / 100 : ℝ) ≤ termIPocketRate 6 (47 / 50) 0 β := by
      rw [termIPocketRate_eq_cramer]
      norm_num at hcramer ⊢
      linarith
    calc
      (80 : ℝ) * Real.exp 1 * _
        ≤ (80 : ℝ) * Real.exp 1 * Real.exp (- termIPocketRate 6 (47 / 50) 0 β) :=
          mul_le_mul_of_nonneg_left hprob h80e_pos.le
      _ < 1 := mul_exp_one_mul_exp_neg_lt_one_cubic (y := 111 / 200) (by norm_num)
          (by linarith) (by norm_num)

end TruthMines.YangMills4DMassGap
