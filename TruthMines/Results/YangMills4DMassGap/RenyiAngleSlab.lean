module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockHeatBath
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeShift

/-! # Arbitrarily many internal block heat-bath updates

The exact separation bound uses only the actual Wilson probability,
plaquette-separated blocks, and translation of the very same block.
There is no mixing-time assumption.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Results.YangMills4DMassGap.RenyiAngle

open TruthMines.Core.MeasureTheory.GaugeTheory
open _root_.MeasureTheory Finset Set Filter
open scoped BigOperators

noncomputable section

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- The genuine translated link block. -/
def translatedBlock (τ : ZMod (L 0)) (B : Finset (Link4D L)) : Finset (Link4D L) :=
  B.map (timeShiftLinkEquiv L τ).toEmbedding

omit [∀ μ, NeZero (L μ)] in
private theorem mem_translatedBlock (τ : ZMod (L 0)) (B : Finset (Link4D L)) (e : Link4D L) :
    timeShiftLinkEquiv L τ e ∈ translatedBlock τ B ↔ e ∈ B := by
  simp [translatedBlock]

omit [∀ μ, NeZero (L μ)] in
private theorem splice_timeShift (τ : ZMod (L 0)) (B : Finset (Link4D L))
    (W U : GaugeConfig N L) :
    timeShiftConfig τ (spliceConfig (translatedBlock τ B) W U) =
      spliceConfig B (timeShiftConfig τ W) (timeShiftConfig τ U) := by
  funext e
  rcases e with ⟨x,i⟩
  simp only [timeShiftConfig_apply, spliceConfig, Finset.piecewise]
  have h := mem_translatedBlock τ B (x,i)
  change ((timeShiftSite τ x,i) ∈ translatedBlock τ B ↔ (x,i) ∈ B) at h
  by_cases he : (x,i) ∈ B
  · simp [he,h.mpr he]
  · have hn : (timeShiftSite τ x,i) ∉ translatedBlock τ B := fun h' => he (h.mp h')
    simp [he,hn]

/-- Shift equivariance of the actual conditional Wilson integrals, not an
assumption on an abstract Markov operator. -/
theorem blockHeatBath_timeShift (b : ℝ) (τ : ZMod (L 0))
    (B : Finset (Link4D L)) (f : GaugeConfig N L → ℝ) (U : GaugeConfig N L) :
    blockHeatBath N b (translatedBlock τ B) (fun X => f (timeShiftConfig τ X)) U =
      blockHeatBath N b B f (timeShiftConfig τ U) := by
  unfold blockHeatBath blockPartition
  have hbw (X : GaugeConfig N L) :
      boltzmannWeight b (timeShiftConfig τ X) = boltzmannWeight b X := by
    unfold boltzmannWeight
    rw [wilsonAction_timeShiftConfig]
  have hmp := measurePreserving_timeShiftConfig N L τ
  have hn : (∫ W : GaugeConfig N L, boltzmannWeight b (spliceConfig B W (timeShiftConfig τ U)) *
      f (spliceConfig B W (timeShiftConfig τ U)) ∂configHaar N L) =
    ∫ W : GaugeConfig N L, boltzmannWeight b (spliceConfig (translatedBlock τ B) W U) *
      f (timeShiftConfig τ (spliceConfig (translatedBlock τ B) W U)) ∂configHaar N L := by
    rw [← hmp.integral_comp' (fun W => boltzmannWeight b (spliceConfig B W (timeShiftConfig τ U)) *
      f (spliceConfig B W (timeShiftConfig τ U)))]
    apply integral_congr_ae
    exact Eventually.of_forall fun W => by
      dsimp only
      rw [← splice_timeShift, hbw]
  have hd : (∫ W : GaugeConfig N L, boltzmannWeight b (spliceConfig B W (timeShiftConfig τ U))
      ∂configHaar N L) =
    ∫ W : GaugeConfig N L, boltzmannWeight b (spliceConfig (translatedBlock τ B) W U)
      ∂configHaar N L := by
    rw [← hmp.integral_comp' (fun W => boltzmannWeight b (spliceConfig B W (timeShiftConfig τ U)))]
    apply integral_congr_ae
    exact Eventually.of_forall fun W => by
      dsimp only
      rw [← splice_timeShift, hbw]
  rw [hn,hd]

/-- Finite ordered composition of genuine Wilson block heat baths. -/
def applyHeatBaths (b : ℝ) : List (Finset (Link4D L)) →
    (GaugeConfig N L → ℝ) → GaugeConfig N L → ℝ
  | [], f => f
  | B :: bs, f => blockHeatBath N b B (applyHeatBaths b bs f)

theorem continuous_applyHeatBaths (b : ℝ) (bs : List (Finset (Link4D L)))
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) :
    Continuous (applyHeatBaths b bs f) := by
  induction bs with
  | nil => exact hf
  | cons B bs ih => exact continuous_blockHeatBath N b B ih

/-- No bound on the number or order of updates is used. -/
theorem blockHeatBath_applyHeatBaths (b : ℝ) (B : Finset (Link4D L))
    (bs : List (Finset (Link4D L))) (hbs : ∀ C ∈ bs, C ⊆ B)
    {f : GaugeConfig N L → ℝ} (hf : Continuous f) (U : GaugeConfig N L) :
    blockHeatBath N b B (applyHeatBaths b bs f) U = blockHeatBath N b B f U := by
  induction bs with
  | nil => rfl
  | cons C cs ih =>
    change blockHeatBath N b B (blockHeatBath N b C (applyHeatBaths b cs f)) U = _
    rw [blockHeatBath_nested N b (hbs C (by simp)) (continuous_applyHeatBaths b cs hf)]
    exact ih (fun D hD => hbs D (List.mem_cons_of_mem _ hD))

private theorem integral_shift_sq (b : ℝ) (τ : ZMod (L 0)) (f : GaugeConfig N L → ℝ) :
    (∫ U, (f (timeShiftConfig τ U))^2 ∂wilsonMeasure N L b) =
      ∫ U, (f U)^2 ∂wilsonMeasure N L b := by
  rw [integral_wilsonMeasure, integral_wilsonMeasure]
  exact wilsonExpectation_timeShiftConfig b τ (fun U => (f U)^2)

/-- Actual covariance domination for arbitrary translated,
plaquette-separated blocks. The input `f` depends only on `B` and is
the centered observable. Its translated copy is centered by stationarity.
Both the block norm and any finite internal-update norm bound the
absolute covariance. -/
theorem shifted_block_covariance_le (b : ℝ) (τ : ZMod (L 0))
    (B : Finset (Link4D L)) (hsep : PlaquetteSeparated B (translatedBlock τ B))
    {f : GaugeConfig N L → ℝ} (hf : Continuous f)
    (hsupp : ∀ U V : GaugeConfig N L, (∀ e ∈ B, U e = V e) → f U = f V)
    (bs : List (Finset (Link4D L))) (hbs : ∀ C ∈ bs, C ⊆ B) :
    |∫ U, f U * f (timeShiftConfig τ U) ∂wilsonMeasure N L b| ≤
      (∫ U, (blockHeatBath N b B f U)^2 ∂wilsonMeasure N L b) ∧
    (∫ U, (blockHeatBath N b B f U)^2 ∂wilsonMeasure N L b) ≤
      ∫ U, (applyHeatBaths b bs f U)^2 ∂wilsonMeasure N L b := by
  let C := translatedBlock τ B
  let g : GaugeConfig N L → ℝ := fun U => f (timeShiftConfig τ U)
  let μ := wilsonMeasure N L b
  have hg : Continuous g := hf.comp (continuous_timeShiftConfig τ)
  have h1 : ∀ W X : GaugeConfig N L, f (spliceConfig C W X) = f X := by
    intro W X
    apply hsupp
    intro e he
    have hn := Finset.disjoint_left.mp hsep.1 he
    simp [spliceConfig,Finset.piecewise,show e ∉ C from hn]
  have h2 : ∀ W X : GaugeConfig N L, g (spliceConfig B W X) = g X := by
    intro W X
    apply hsupp
    intro e he
    rcases e with ⟨x,i⟩
    have hm := (mem_translatedBlock τ B (x,i)).mpr he
    have hn : timeShiftLinkEquiv L τ (x,i) ∉ B :=
      fun hh => Finset.disjoint_left.mp hsep.1 hh hm
    change (timeShiftSite τ x,i) ∉ B at hn
    simp [timeShiftConfig_apply,spliceConfig,Finset.piecewise,hn]
  let P := blockHeatBath N b B f
  let Q := blockHeatBath N b C g
  have hP : Continuous P := continuous_blockHeatBath N b B hf
  have hQ : Continuous Q := continuous_blockHeatBath N b C hg
  have hpair : (∫ U, f U * g U ∂μ) = ∫ U, P U * Q U ∂μ := by
    rw [← integral_wilsonMeasure_blockHeatBath N b (B ∪ C) (F := fun U => f U*g U) (hf.mul hg)]
    apply integral_congr_ae
    exact Eventually.of_forall fun U => by
      rw [blockHeatBath_union_mul_of_plaquetteSeparated N b hsep hf hg h1 h2,
        blockHeatBath_union_of_indep_right N b hsep hf h1,
        blockHeatBath_union_of_indep_left N b hsep hg h2]
  have hQeq : Q = fun U => P (timeShiftConfig τ U) := by
    funext U
    exact blockHeatBath_timeShift b τ B f U
  have hs : (∫ U, (Q U)^2 ∂μ) = ∫ U, (P U)^2 ∂μ := by
    rw [hQeq]
    exact integral_shift_sq b τ P
  constructor
  · change |∫ U, f U*g U ∂μ| ≤ _
    rw [hpair]
    refine (abs_integral_le_integral_abs).trans ?_
    have hiP : Integrable (fun U => (P U)^2) μ :=
      (hP.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiQ : Integrable (fun U => (Q U)^2) μ :=
      (hQ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      ∫ U, |P U * Q U| ∂μ ≤ ∫ U, ((P U)^2+(Q U)^2)/2 ∂μ := by
        apply integral_mono
          ((hP.mul hQ).abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((hiP.add hiQ).div_const 2)
        intro U
        change |P U * Q U| ≤ ((P U)^2+(Q U)^2)/2
        rw [abs_mul]
        nlinarith [sq_abs (P U), sq_abs (Q U), sq_nonneg (|P U|-|Q U|)]
      _ = _ := by rw [integral_div, integral_add hiP hiQ, hs]; ring
  · have h := integral_wilsonMeasure_sq_blockHeatBath_le N b B (continuous_applyHeatBaths b bs hf)
    simp_rw [blockHeatBath_applyHeatBaths b B bs hbs hf] at h
    exact h

end

end TruthMines.Results.YangMills4DMassGap.RenyiAngle
