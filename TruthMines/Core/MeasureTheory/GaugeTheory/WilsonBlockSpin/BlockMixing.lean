module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.ConditionalRefresh
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.SlotGeometry
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Exponential Haar approximation under genuine straight Wilson blocking

All finite real couplings are allowed. The claim is about the unrenormalized
straight holonomy law; it is not a continuum physical mass-gap statement.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Function Filter Set
open scoped BigOperators Topology
namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockMixing
open WilsonGradient
variable {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b]

theorem faceIndependent_blockSlots (e : Link4D L) : FaceIndependent (blockSlots b e) :=
  blockSlots_unique_in_face b e

private def blockedTest (F : C(GaugeConfig N L, ℂ)) : C(GaugeConfig N (straightBlockFineDim b L), ℂ) :=
  ⟨fun U => F (straightBlockConfig b 0 U), F.continuous.comp (continuous_straightBlockConfig b 0)⟩

private theorem blockedTest_centered_on_slots {F : C(GaugeConfig N L, ℂ)} (e : Link4D L)
    (hF : ∀ V, (∫ a, F (Function.update V e a) ∂sunHaar N) = 0)
    (d : Link4D (straightBlockFineDim b L)) (hd : d ∈ blockSlots b e)
    (U : GaugeConfig N (straightBlockFineDim b L)) :
    (∫ a, blockedTest b F (Function.update U d a) ∂sunHaar N) = 0 := by
  obtain ⟨j,rfl⟩ := (mem_blockSlots b e d).mp hd
  change (∫ a, F (straightBlockConfig b 0 (Function.update U (blockSlot b e j) a))
    ∂sunHaar N) = 0
  simp_rw [straightBlockConfig_update_slot]
  let V := straightBlockConfig b 0 U
  let x := straightBlockBase b e.1
  let l := straightHolonomy U e.2 j.val x
  let r := straightHolonomy U e.2 (b-j.val-1) (shiftSiteN x e.2 (j.val+1))
  change (∫ a, F (Function.update V e (l*a*r)) ∂sunHaar N) = 0
  rw [integral_mul_left_eq_self (μ := sunHaar N) (fun a => F (Function.update V e (a*r))) l,
      integral_mul_right_eq_self (μ := sunHaar N) (fun a => F (Function.update V e a)) r]
  exact hF V

/-- Each coarse Haar-centered test contracts by the full length of its
fine straight path. The estimate is uniform in the fine and coarse
volume and rank. -/
theorem norm_straightBlock_centered_le (hN : 1 ≤ N) (β M : ℝ)
    (e : Link4D L) (F : C(GaugeConfig N L, ℂ)) (hM : ∀ V, ‖F V‖ ≤ M)
    (hF : ∀ V, (∫ a, F (Function.update V e a) ∂sunHaar N) = 0) :
    ‖∫ U, F (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β‖ ≤
      M * (1 - wilsonHaarFraction β) ^ b := by
  have h := norm_wilsonExpectation_centered_le hN (blockSlots b e)
    (faceIndependent_blockSlots b e) β M (blockedTest b F) (fun _ => hM _)
    (blockedTest_centered_on_slots b e hF)
  simpa only [card_blockSlots, blockedTest, ContinuousMap.coe_mk] using h

private theorem average_dependsOn_erase {S : Finset (Link4D L)}
    (e : Link4D L) (F : C(GaugeConfig N L, ℂ))
    (hF : DependsOn F (S : Set (Link4D L))) :
    DependsOn (haarCoordinateAverage e F) (S.erase e : Set (Link4D L)) := by
  intro V W hVW
  simp only [haarCoordinateAverage_apply]
  apply integral_congr_ae
  filter_upwards with a
  apply hF
  intro d hd
  by_cases h : d = e
  · subst d; simp
  · rw [Function.update_of_ne h, Function.update_of_ne h]
    exact hVW d (Finset.mem_erase.mpr ⟨h,hd⟩)

/-- Exponential mixing to the native product-Haar law of every continuous
local test on the actual blocked Wilson configuration. The error depends
only on the coarse support, not on the rest of the fine or coarse lattice.
The constant is explicit for any finite real beta. -/
theorem norm_straightBlock_expectation_sub_haar (hN : 1 ≤ N) (β : ℝ)
    (S : Finset (Link4D L)) (F : C(GaugeConfig N L, ℂ))
    (hF : DependsOn F (S : Set (Link4D L))) :
    ‖(∫ U, F (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β) -
      (∫ V, F V ∂configHaar N L)‖ ≤
      2 * ‖F‖ * S.card * (1 - wilsonHaarFraction β) ^ b := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty =>
    have hf (V : GaugeConfig N L) : F V = F 1 := hF (fun d hd => by simpa using hd)
    simp [hf, Measure.real]
  | @insert e S he ih =>
    let A := haarCoordinateAverage e F
    let G := F - A
    have hA : DependsOn A (S : Set (Link4D L)) := by
      simpa only [Finset.erase_insert he] using average_dependsOn_erase e F hF
    have hGcenter (V : GaugeConfig N L) :
        (∫ a, G (Function.update V e a) ∂sunHaar N) = 0 :=
      haarCoordinateAverage_center e F V
    have hGbound (V : GaugeConfig N L) : ‖G V‖ ≤ 2 * ‖F‖ := by
      calc
        _ ≤ ‖F V‖ + ‖A V‖ := norm_sub_le _ _
        _ ≤ ‖F‖ + ‖F‖ := add_le_add (F.norm_coe_le_norm V)
          ((A.norm_coe_le_norm V).trans (norm_haarCoordinateAverage_le e F))
        _ = _ := by ring
    have hB := norm_straightBlock_centered_le b hN β (2*‖F‖) e G hGbound hGcenter
    have hR := ih A hA
    have hInt (K : C(GaugeConfig N L, ℂ)) :
        Integrable (fun U => K (straightBlockConfig b 0 U))
          (wilsonMeasure N (straightBlockFineDim b L) β) :=
      (K.continuous.comp (continuous_straightBlockConfig b 0)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hI : (∫ U, G (straightBlockConfig b 0 U)
        ∂wilsonMeasure N (straightBlockFineDim b L) β) =
        (∫ U, F (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β) -
        (∫ U, A (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β) := by
      exact integral_sub (hInt F) (hInt A)
    have hH : (∫ V, A V ∂configHaar N L) = ∫ V, F V ∂configHaar N L :=
      integral_haarCoordinateAverage e F
    rw [hI] at hB
    rw [hH] at hR
    have hq : 0 ≤ (1 - wilsonHaarFraction β) ^ b :=
      pow_nonneg (sub_nonneg.mpr (wilsonHaarFraction_le_one β)) _
    have hA_bound := norm_haarCoordinateAverage_le e F
    calc
      _ ≤ ‖(∫ U, F (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β) -
        (∫ U, A (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β)‖ +
        ‖(∫ U, A (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β) -
          (∫ V, F V ∂configHaar N L)‖ := by
        have hh := norm_add_le
          ((∫ U, F (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β) -
            (∫ U, A (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β))
          ((∫ U, A (straightBlockConfig b 0 U) ∂wilsonMeasure N (straightBlockFineDim b L) β) -
            (∫ V, F V ∂configHaar N L))
        convert hh using 2 <;> abel
      _ ≤ 2*‖F‖*(1-wilsonHaarFraction β)^b +
        2*‖A‖*S.card*(1-wilsonHaarFraction β)^b := add_le_add hB hR
      _ ≤ 2*‖F‖*(1-wilsonHaarFraction β)^b +
        2*‖F‖*S.card*(1-wilsonHaarFraction β)^b :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_bound (by norm_num : 0 ≤ (2:ℝ)))
            (Nat.cast_nonneg _)) hq)
      _ = _ := by rw [Finset.card_insert_of_notMem he, Nat.cast_add, Nat.cast_one]; ring

/-- In particular the exact straight block-spin law converges to Haar
on the entire fixed coarse lattice, in all continuous test integrals
at every fixed finite real coupling. -/
theorem tendsto_straightBlock_expectation_haar (hN : 1 ≤ N) (β : ℝ)
    (F : C(GaugeConfig N L, ℂ)) :
    Tendsto (fun n : ℕ => ∫ U, F (straightBlockConfig (n+1) 0 U)
      ∂wilsonMeasure N (straightBlockFineDim (n+1) L) β) atTop
      (𝓝 (∫ V, F V ∂configHaar N L)) := by
  have hs : DependsOn F ((Finset.univ : Finset (Link4D L)) : Set (Link4D L)) :=
    fun _ _ h => congrArg F (funext fun e => h e (Finset.mem_univ _))
  have hq₀ : 0 ≤ 1 - wilsonHaarFraction β := sub_nonneg.mpr (wilsonHaarFraction_le_one β)
  have hq₁ : 1 - wilsonHaarFraction β < 1 := by linarith [wilsonHaarFraction_pos β]
  have hpow : Tendsto (fun n : ℕ => (1 - wilsonHaarFraction β) ^ (n+1)) atTop (𝓝 0) := by
    have habs : |1-wilsonHaarFraction β| < 1 := abs_lt.mpr ⟨by linarith,hq₁⟩
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs
    simpa [pow_succ] using h.mul_const (1 - wilsonHaarFraction β)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n =>
    norm_straightBlock_expectation_sub_haar (n+1) hN β Finset.univ F hs)
  simpa using tendsto_const_nhds.mul hpow

/-- Weak convergence of the actual decimated probability measures (not just
a sequence of formal character coefficients) to the independent Haar law
on the fixed coarse torus at every fixed finite coupling. -/
theorem tendsto_straightBlockLaw_haar (hN : 1 ≤ N) (β : ℝ) :
    Tendsto (fun n : ℕ => ProbabilityMeasure.map
      (⟨wilsonMeasure N (straightBlockFineDim (n+1) L) β, inferInstance⟩ :
        ProbabilityMeasure (GaugeConfig N (straightBlockFineDim (n+1) L)))
      (straightBlockConfig (n+1) 0)) atTop
      (𝓝 (⟨configHaar N L, inferInstance⟩ : ProbabilityMeasure (GaugeConfig N L))) := by
  apply (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto (Ω := GaugeConfig N L) ℂ).mpr
  intro f
  let F : C(GaugeConfig N L, ℂ) := ⟨f, f.continuous⟩
  have h (n : ℕ) :
      (∫ V, f V ∂((ProbabilityMeasure.map
        (⟨wilsonMeasure N (straightBlockFineDim (n+1) L) β, inferInstance⟩ :
          ProbabilityMeasure (GaugeConfig N (straightBlockFineDim (n+1) L)))
        (straightBlockConfig (n+1) 0)).toMeasure)) =
      ∫ U, F (straightBlockConfig (n+1) 0 U) ∂wilsonMeasure N (straightBlockFineDim (n+1) L) β := by
    change (∫ V, f V ∂Measure.map (straightBlockConfig (n+1) 0)
      (wilsonMeasure N (straightBlockFineDim (n+1) L) β)) = _
    exact integral_map (continuous_straightBlockConfig (n+1) 0).measurable.aemeasurable
      f.continuous.aestronglyMeasurable
  simp_rw [h]
  exact tendsto_straightBlock_expectation_haar hN β F

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockMixing
