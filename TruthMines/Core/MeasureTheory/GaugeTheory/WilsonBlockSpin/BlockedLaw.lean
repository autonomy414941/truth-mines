module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.FourAxis
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import Mathlib.MeasureTheory.Measure.FiniteMeasure

/-!
# Stationary straight Wilson block laws at every depth

A translation-invariant law chooses the aligned origin without loss in
the exact action bound. Its true coarse pushforward retains translation
invariance, permitting iteration without requiring its density to remain
of Wilson form.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

noncomputable section

open _root_.MeasureTheory

theorem straightHolonomy_translateConfig {N : ℕ} {L : Fin 4 → ℕ} (s : Site4D L)
    (U : GaugeConfig N L) (μ : Fin 4) (n : ℕ) (x : Site4D L) :
    straightHolonomy (translateConfig s U) μ n x = straightHolonomy U μ n (x+s) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [straightHolonomy, ih, shiftSite_add, translateConfig, translateLinkEquiv_apply]

theorem straightBlockConfig_origin_translate {N : ℕ} {L : Fin 4 → ℕ} (b : ℕ)
    (s : Site4D (straightBlockFineDim b L)) (U : GaugeConfig N (straightBlockFineDim b L)) :
    straightBlockConfig b 0 (translateConfig s U) = straightBlockConfig b s U := by
  funext e
  simp only [straightBlockConfig, straightHolonomy_translateConfig, add_zero]

private theorem straightBlockBase_add {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (b : ℕ) (x y : Site4D L) :
    straightBlockBase b (x+y) = straightBlockBase b x + straightBlockBase b y := by
  funext i
  let m := L i
  have hc : ((((x i).val + (y i).val : ℕ) : ZMod m)) = x i + y i := by
    simp [m]
  have hv : (x i + y i).val = ((x i).val + (y i).val) % m :=
    (congrArg ZMod.val hc.symm).trans (ZMod.val_natCast _ _)
  change (((b * (x i + y i).val : ℕ) : ZMod (b*m))) = _ + _
  rw [hv, ← Nat.mul_mod_mul_left, ZMod.natCast_mod, Nat.mul_add, Nat.cast_add]
  rfl

theorem straightBlockConfig_intertwines_translation {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (b : ℕ) (s : Site4D L)
    (U : GaugeConfig N (straightBlockFineDim b L)) :
    straightBlockConfig b 0 (translateConfig (straightBlockBase b s) U) =
      translateConfig s (straightBlockConfig b 0 U) := by
  rw [straightBlockConfig_origin_translate]
  funext e
  simp [translateConfig, straightBlockConfig, straightBlockBase_add]

/-- Positivity and the exact offset average imply one good deterministic
origin. The stationary-law theorem below instead uses a fixed origin. -/
theorem exists_straightBlockConfig_wilsonAction_le {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (b : ℕ) [NeZero b]
    (U : GaugeConfig N (straightBlockFineDim b L)) :
    ∃ s : Site4D (straightBlockFineDim b L), wilsonAction 1 (straightBlockConfig b s U) ≤ wilsonAction 1 U := by
  by_contra! hn
  have hbig := Finset.sum_lt_sum_of_nonempty (s := Finset.univ) Finset.univ_nonempty
    (fun s _ => hn s)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hbig
  exact (not_lt_of_ge (wilsonAction_straightBlockConfig_average_le hN b U)) hbig

/-- A translation-invariant finite law preserves the action bound at the
aligned origin. This is a statement about the exact pushforward of the
given law, not an assumption that its effective action is a Wilson action. -/
theorem integral_wilsonAction_straightBlockConfig_le {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (b : ℕ) [NeZero b]
    (μ : Measure (GaugeConfig N (straightBlockFineDim b L))) [IsFiniteMeasure μ]
    (hμ : ∀ a, MeasurePreserving (translateConfig a) μ μ) :
    (∫ U, wilsonAction 1 (straightBlockConfig b 0 U) ∂μ) ≤ ∫ U, wilsonAction 1 U ∂μ := by
  let Fine := Site4D (straightBlockFineDim b L)
  let C (s : Fine) (U : GaugeConfig N (straightBlockFineDim b L)) :=
    wilsonAction 1 (straightBlockConfig b s U)
  have hC (s : Fine) : Continuous (C s) :=
    (continuous_wilsonAction 1).comp (continuous_straightBlockConfig b s)
  have iC (s : Fine) : Integrable (C s) μ :=
    (hC s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have iA : Integrable (wilsonAction (N := N) 1) μ :=
    (continuous_wilsonAction 1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMean (s : Fine) : (∫ U, C s U ∂μ) = ∫ U, C 0 U ∂μ := by
    have hMap : Measure.map (translateConfig s) μ = μ := (hμ s).map_eq
    calc
      _ = ∫ U, C 0 (translateConfig s U) ∂μ := by simp only [C, straightBlockConfig_origin_translate]
      _ = ∫ U, C 0 U ∂(Measure.map (translateConfig s) μ) :=
        (integral_map (hμ s).measurable.aemeasurable (hC 0).aestronglyMeasurable).symm
      _ = _ := by rw [hMap]
  have hAvg := integral_mono
      (integrable_finsetSum Finset.univ (fun s _ => iC s))
      (iA.const_mul (Fintype.card Fine : ℝ))
      (fun U => wilsonAction_straightBlockConfig_average_le hN b U)
  rw [integral_finsetSum Finset.univ (fun s _ => iC s), integral_const_mul] at hAvg
  simp only [hMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hAvg
  exact le_of_mul_le_mul_left hAvg (Nat.cast_pos.2 Fintype.card_pos)

theorem measurePreserving_translateConfig_wilsonMeasure {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (β : ℝ) (a : Site4D L) :
    MeasurePreserving (translateConfig a) (wilsonMeasure N L β) (wilsonMeasure N L β) := by
  let μ := wilsonMeasure N L β
  have hm := (continuous_translateConfig (N := N) a).measurable
  refine ⟨hm, ?_⟩
  have he : (⟨Measure.map (translateConfig a) μ, inferInstance⟩ : FiniteMeasure _) =
      ⟨μ, inferInstance⟩ := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    change (∫ U, f U ∂(Measure.map (translateConfig a) μ)) = ∫ U, f U ∂μ
    rw [integral_map hm.aemeasurable f.continuous.aestronglyMeasurable]
    simpa only [μ, integral_wilsonMeasure] using wilsonExpectation_translateConfig β a f.continuous
  exact congrArg FiniteMeasure.toMeasure he

/-- Genuine finite Wilson Gibbs law is a concrete input to the stationary
coarse-energy theorem, at any real law coupling. -/
theorem wilsonExpectation_straightBlockConfig_action_le {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (b : ℕ) [NeZero b] (β : ℝ) :
    wilsonExpectation N (straightBlockFineDim b L) β (fun U => wilsonAction 1 (straightBlockConfig b 0 U)) ≤
      wilsonExpectation N (straightBlockFineDim b L) β (wilsonAction 1) := by
  simpa only [integral_wilsonMeasure] using
    integral_wilsonAction_straightBlockConfig_le hN b (wilsonMeasure N (straightBlockFineDim b L) β)
      (measurePreserving_translateConfig_wilsonMeasure β)


/-- The exact pushforward of a fine law by the aligned straight-link block. -/
def straightBlockedLaw {N : ℕ} {L : Fin 4 → ℕ} (b : ℕ)
    (μ : Measure (GaugeConfig N (straightBlockFineDim b L))) : Measure (GaugeConfig N L) :=
  Measure.map (straightBlockConfig b 0) μ

theorem measurePreserving_translateConfig_straightBlockedLaw {N : ℕ} {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (b : ℕ) [NeZero b] (μ : Measure (GaugeConfig N (straightBlockFineDim b L)))
    (hμ : ∀ a, MeasurePreserving (translateConfig a) μ μ) (s : Site4D L) :
    MeasurePreserving (translateConfig s) (straightBlockedLaw b μ) (straightBlockedLaw b μ) := by
  have hm := (continuous_straightBlockConfig (N := N) b (L := L) 0).measurable
  have hT := (continuous_translateConfig (N := N) s).measurable
  refine ⟨hT, ?_⟩
  have hComm : translateConfig s ∘ straightBlockConfig (N := N) b 0 =
      straightBlockConfig b 0 ∘ translateConfig (straightBlockBase b s) :=
    funext fun U => (straightBlockConfig_intertwines_translation b s U).symm
  unfold straightBlockedLaw
  rw [Measure.map_map hT hm, hComm, ← Measure.map_map hm (hμ (straightBlockBase b s)).measurable,
    (hμ (straightBlockBase b s)).map_eq]

/-- Fine torus after `n` equal four-axis refinements. -/
def straightBlockTowerDim (b : ℕ) (L : Fin 4 → ℕ) : ℕ → Fin 4 → ℕ
  | 0 => L
  | n+1 => straightBlockFineDim b (straightBlockTowerDim b L n)

instance straightBlockTowerDim_neZero (b : ℕ) (L : Fin 4 → ℕ)
    [NeZero b] [∀ i, NeZero (L i)] (n : ℕ) (i : Fin 4) :
    NeZero (straightBlockTowerDim b L n i) := by
  induction n with
  | zero => exact inferInstanceAs (NeZero (L i))
  | succ n ih => exact ⟨mul_ne_zero (NeZero.ne b) ih.out⟩

/-- Iterated aligned holonomy decimation. No regeneration of a Gibbs
equilibrium at the intermediate scales is performed. -/
def straightBlockTower (N b : ℕ) (L : Fin 4 → ℕ) :
    (n : ℕ) → GaugeConfig N (straightBlockTowerDim b L n) → GaugeConfig N L
  | 0 => id
  | n+1 => straightBlockTower N b L n ∘ straightBlockConfig (L := straightBlockTowerDim b L n) b 0

theorem continuous_straightBlockTower (N b : ℕ) (L : Fin 4 → ℕ) (n : ℕ) :
    Continuous (straightBlockTower N b L n) := by
  induction n with
  | zero => exact continuous_id
  | succ n ih => exact ih.comp (continuous_straightBlockConfig b 0)

private theorem measure_lt_translate_straightBlockTower {N b : ℕ} [NeZero b] {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hN : 0 < N) (n : ℕ) (μ : Measure (GaugeConfig N (straightBlockTowerDim b L n)))
    [IsFiniteMeasure μ] (hμ : ∀ a, MeasurePreserving (translateConfig a) μ μ) :
    (∫ U, wilsonAction 1 (straightBlockTower N b L n U) ∂μ) ≤ ∫ U, wilsonAction 1 U ∂μ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    let μ' : Measure (GaugeConfig N (straightBlockFineDim b (straightBlockTowerDim b L n))) := μ
    have : IsFiniteMeasure μ' := (inferInstance : IsFiniteMeasure μ)
    let Q := straightBlockConfig (N := N) (L := straightBlockTowerDim b L n) b 0
    let ν := straightBlockedLaw b μ'
    have hQ : Measurable Q :=
      (continuous_straightBlockConfig (N := N) (L := straightBlockTowerDim b L n) b 0).measurable
    have : IsFiniteMeasure ν := μ'.isFiniteMeasure_map Q
    have hν := measurePreserving_translateConfig_straightBlockedLaw b μ' hμ
    have hC (f : GaugeConfig N L → ℝ) (hf : Continuous f) :=
      hf.comp (continuous_straightBlockTower N b L n)
    calc
      _ = ∫ W, wilsonAction 1 (straightBlockTower N b L n W) ∂ν := by
        exact (integral_map hQ.aemeasurable
          ((hC (wilsonAction 1) (continuous_wilsonAction 1)).aestronglyMeasurable)).symm
      _ ≤ ∫ W, wilsonAction 1 W ∂ν := ih ν hν
      _ = ∫ U, wilsonAction 1 (Q U) ∂μ' :=
        integral_map hQ.aemeasurable (continuous_wilsonAction 1).aestronglyMeasurable
      _ ≤ _ := integral_wilsonAction_straightBlockConfig_le hN b μ' hμ

/-- Four-dimensional action stability at every depth for the actual
periodic Wilson law, with fine couplings arbitrary and translation
invariance retained by exact coarse pushforwards. -/
theorem wilsonExpectation_straightBlockTower_action_le {N b : ℕ} [NeZero b]
    {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)] (hN : 0 < N) (n : ℕ) (β : ℝ) :
    wilsonExpectation N (straightBlockTowerDim b L n) β
        (fun U => wilsonAction 1 (straightBlockTower N b L n U)) ≤
      wilsonExpectation N (straightBlockTowerDim b L n) β (wilsonAction 1) := by
  simpa only [integral_wilsonMeasure] using
    measure_lt_translate_straightBlockTower hN n (wilsonMeasure N (straightBlockTowerDim b L n) β)
      (measurePreserving_translateConfig_wilsonMeasure β)

end

end TruthMines.Core.MeasureTheory.GaugeTheory

end
