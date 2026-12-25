module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFiniteTemporalBlocks
public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeShift
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Exact time symmetries of the periodically lifted Wilson law
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InnerProductSpace Filter
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory Topology

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum

noncomputable section

variable {S : Fin 3 → ℕ} [∀ j, NeZero (S j)] {N : ℕ}
local notation "Cfg" => SliceSpace S N
local notation "Gg" => SliceGaugeGroup (S := S) (N := N)
local notation "μs" => sunProductHaar N (SliceLink S)
local notation "νg" => vertexHaar S N
local notation "H" => (gaugeFixed (S := S) (N := N))
local notation "A" => spatialPhysicalWilsonTransfer (S := S) (N := N)

section FiniteTimePathSymmetries

/-- Read the original periodic Wilson fields on the integer time axis. -/
def periodicWilsonTimePath {T : ℕ} (U : GaugeConfig N (Fin.cons T S)) :
    ℤ → Cfg × Gg :=
  fun t => (spatialSliceAt U (t : ZMod T), temporalVertexFieldAt U (t : ZMod T))

omit [∀ j, NeZero (S j)] in
theorem continuous_periodicWilsonTimePath {T : ℕ} :
    Continuous (periodicWilsonTimePath (S := S) (N := N) (T := T)) :=
  continuous_pi fun t =>
    (continuous_spatialSliceAt (N := N) (L := Fin.cons T S) (t : ZMod T)).prodMk
      (continuous_temporalVertexFieldAt (N := N) (L := Fin.cons T S) (t : ZMod T))

/-- The actual normalized periodic Gibbs law, periodically lifted to
integer time without any conditioning or gauge fixing of its links. -/
def periodicWilsonTimeLaw (β : ℝ) (T : ℕ) [NeZero T]
    [∀ i, NeZero ((Fin.cons T S : Fin 4 → ℕ) i)] :
    ProbabilityMeasure (ℤ → Cfg × Gg) :=
  ProbabilityMeasure.map (⟨wilsonMeasure N (Fin.cons T S) β, inferInstance⟩ :
    ProbabilityMeasure (GaugeConfig N (Fin.cons T S))) (periodicWilsonTimePath (S := S) (N := N) (T := T))

private theorem timeShiftSite_cons {L : Fin 4 → ℕ} (τ t : ZMod (L 0))
    (x : (i : Fin 3) → ZMod (L i.succ)) :
    timeShiftSite τ (Fin.cons t x) = Fin.cons (t+τ) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [timeShiftSite]
  · simp [timeShiftSite]

private theorem siteReflect_cons {L : Fin 4 → ℕ} (t : ZMod (L 0))
    (x : (i : Fin 3) → ZMod (L i.succ)) :
    siteReflect (Fin.cons t x) = Fin.cons (-t) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [siteReflect]
  · simp [siteReflect]

private theorem siteReflectShift_cons {L : Fin 4 → ℕ} (t : ZMod (L 0))
    (x : (i : Fin 3) → ZMod (L i.succ)) :
    siteReflectShift (Fin.cons t x) = Fin.cons (-t-1) x := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [siteReflectShift]
  · simp [siteReflectShift]

omit [∀ j, NeZero (S j)] in
private theorem spatialSliceAt_timeShift {T : ℕ} (U : GaugeConfig N (Fin.cons T S))
    (τ t : ZMod ((Fin.cons T S : Fin 4 → ℕ) 0)) : spatialSliceAt (timeShiftConfig τ U) t = spatialSliceAt U (t+τ) := by
  funext j
  unfold spatialSliceAt
  rw [timeShiftConfig_apply]
  exact congrArg (fun x : Site4D (Fin.cons T S) => U (x,j.val.2))
    (timeShiftSite_cons (L := Fin.cons T S) τ t (fun i => j.val.1 i.succ))

omit [∀ j, NeZero (S j)] in
private theorem temporalVertexFieldAt_timeShift {T : ℕ} (U : GaugeConfig N (Fin.cons T S))
    (τ t : ZMod ((Fin.cons T S : Fin 4 → ℕ) 0)) :
    temporalVertexFieldAt (timeShiftConfig τ U) t = temporalVertexFieldAt U (t+τ) := by
  funext j
  unfold temporalVertexFieldAt
  rw [timeShiftConfig_apply]
  exact congrArg (fun x : Site4D (Fin.cons T S) => U (x,0))
    (timeShiftSite_cons (L := Fin.cons T S) τ t (fun i => j i.succ))

omit [∀ j, NeZero (S j)] in
private theorem spatialSliceAt_siteReflect {T : ℕ} (U : GaugeConfig N (Fin.cons T S))
    (t : ZMod ((Fin.cons T S : Fin 4 → ℕ) 0)) : spatialSliceAt (siteReflectConfig U) t = spatialSliceAt U (-t) := by
  funext j
  simp only [spatialSliceAt, siteReflectConfig, reflectPartnerLink, j.property, ite_false]
  exact congrArg (fun x : Site4D (Fin.cons T S) => U (x,j.val.2))
    (siteReflect_cons (L := Fin.cons T S) t (fun i => j.val.1 i.succ))

omit [∀ j, NeZero (S j)] in
private theorem temporalVertexFieldAt_siteReflect {T : ℕ} (U : GaugeConfig N (Fin.cons T S))
    (t : ZMod ((Fin.cons T S : Fin 4 → ℕ) 0)) :
    temporalVertexFieldAt (siteReflectConfig U) t = (temporalVertexFieldAt U (-t-1))⁻¹ := by
  funext j
  simp only [temporalVertexFieldAt, siteReflectConfig, reflectPartnerLink, ite_true, Pi.inv_apply]
  exact congrArg (fun x : Site4D (Fin.cons T S) => (U (x,0))⁻¹)
    (siteReflectShift_cons (L := Fin.cons T S) t (fun i => j i.succ))

private def timeReflectionEquiv (N : ℕ) (L : Fin 4 → ℕ) :
    GaugeConfig N L ≃ᵐ GaugeConfig N L where
  toEquiv := ⟨siteReflectConfig,siteReflectConfig,siteReflectConfig_involutive,
    siteReflectConfig_involutive⟩
  measurable_toFun := measurable_siteReflectConfig
  measurable_invFun := measurable_siteReflectConfig

/-- Time translation preserves the original normalized Wilson probability. -/
theorem measurePreserving_wilsonTimeShift {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (β : ℝ) (τ : ZMod (L 0)) :
    MeasurePreserving (timeShiftConfig (N := N) τ) (wilsonMeasure N L β) (wilsonMeasure N L β) := by
  refine ⟨(timeShiftConfig τ).measurable, ?_⟩
  have hEq : wilsonDensityENN N L β = wilsonDensityENN N L β ∘ timeShiftConfig τ := by
    funext U
    simp only [Function.comp_apply, wilsonDensityENN, boltzmannWeight, wilsonAction_timeShiftConfig]
  unfold wilsonMeasure
  calc
    _ = Measure.map (timeShiftConfig τ) ((configHaar N L).withDensity
        (wilsonDensityENN N L β ∘ timeShiftConfig τ)) :=
      congrArg (fun d => Measure.map (timeShiftConfig τ) ((configHaar N L).withDensity d)) hEq
    _ = _ := map_weighted_from_equiv (timeShiftConfig τ) (measurePreserving_timeShiftConfig N L τ)
      (wilsonDensityENN N L β)

private theorem measurePreserving_wilsonTimeReflection {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (β : ℝ) :
    MeasurePreserving (timeReflectionEquiv N L) (wilsonMeasure N L β) (wilsonMeasure N L β) := by
  let e := timeReflectionEquiv N L
  refine ⟨e.measurable, ?_⟩
  have hEq : wilsonDensityENN N L β = wilsonDensityENN N L β ∘ e := by
    funext U
    change _ = wilsonDensityENN N L β (siteReflectConfig U)
    simp only [wilsonDensityENN, boltzmannWeight, wilsonAction_siteReflectConfig]
  unfold wilsonMeasure
  calc
    _ = Measure.map e ((configHaar N L).withDensity (wilsonDensityENN N L β ∘ e)) :=
      congrArg (fun d => Measure.map e ((configHaar N L).withDensity d)) hEq
    _ = _ := map_weighted_from_equiv e (measurePreserving_siteReflectConfig N L)
      (wilsonDensityENN N L β)

/-- A shift of the original integer-time cylinder coordinates. -/
def markedTimeTranslation (a : ℤ) (x : ℤ → Cfg × Gg) (t : ℤ) : Cfg × Gg := x (t+a)

/-- Euclidean time reversal with the physically correct oriented-edge
inversion and the half-step offset of temporal links. -/
def markedTimeReversal (x : ℤ → Cfg × Gg) (t : ℤ) : Cfg × Gg :=
  ((x (-t)).1, (x (-t-1)).2⁻¹)

omit [∀ j, NeZero (S j)] in
/-- Translation of the integer-time marked path is continuous. -/
theorem continuous_markedTimeTranslation (a : ℤ) :
    Continuous (markedTimeTranslation (S := S) (N := N) a) :=
  continuous_pi fun t => continuous_apply (t+a)

omit [∀ j, NeZero (S j)] in
omit [∀ j, NeZero (S j)] in
/-- Oriented reflection of the integer-time marked path is continuous. -/
theorem continuous_markedTimeReversal :
    Continuous (markedTimeReversal (S := S) (N := N)) :=
  continuous_pi fun t => by
    have hf : Continuous (fun x : ℤ → Cfg × Gg => (x (-t)).1) := (continuous_apply _).fst
    have hg : Continuous (fun x : ℤ → Cfg × Gg => (x (-t-1)).2) := (continuous_apply _).snd
    exact hf.prodMk (continuous_inv.comp hg)

omit [∀ j, NeZero (S j)] in
/-- Finite time translation commutes with periodic lifting. -/
theorem periodicWilsonTimePath_timeShift {T : ℕ}
    (U : GaugeConfig N (Fin.cons T S)) (a : ℤ) :
    periodicWilsonTimePath (timeShiftConfig (a : ZMod ((Fin.cons T S : Fin 4 → ℕ) 0)) U) =
      markedTimeTranslation a (periodicWilsonTimePath U) := by
  funext t
  simp only [periodicWilsonTimePath, markedTimeTranslation, Int.cast_add]
  exact Prod.ext (spatialSliceAt_timeShift U _ _) (temporalVertexFieldAt_timeShift U _ _)

omit [∀ j, NeZero (S j)] in
private theorem periodicWilsonTimePath_timeReflection {T : ℕ}
    (U : GaugeConfig N (Fin.cons T S)) :
    periodicWilsonTimePath (timeReflectionEquiv N (Fin.cons T S) U) =
      markedTimeReversal (periodicWilsonTimePath U) := by
  funext t
  change periodicWilsonTimePath (siteReflectConfig U) t = _
  simp only [periodicWilsonTimePath, markedTimeReversal, Int.cast_neg, Int.cast_sub, Int.cast_one]
  exact Prod.ext (spatialSliceAt_siteReflect U _) (temporalVertexFieldAt_siteReflect U _)

omit [∀ j, NeZero (S j)] in
/-- The original periodic configuration gives a measurable integer-time path. -/
theorem measurable_periodicWilsonTimePath {T : ℕ} :
    Measurable (periodicWilsonTimePath (S := S) (N := N) (T := T)) := by
  apply Measurable.of_eval
  intro t
  apply Measurable.prodMk
  · exact Measurable.of_eval fun _ => measurable_pi_apply _
  · exact Measurable.of_eval fun _ => measurable_pi_apply _

omit [∀ j, NeZero (S j)] in
private theorem measurable_markedTimeTranslation (a : ℤ) :
    Measurable (markedTimeTranslation (S := S) (N := N) a) :=
  Measurable.of_eval fun t => measurable_pi_apply (t+a)

omit [∀ j, NeZero (S j)] in
private theorem measurable_markedTimeReversal :
    Measurable (markedTimeReversal (S := S) (N := N)) := by
  apply Measurable.of_eval
  intro t
  have hf : Measurable (fun x : ℤ → Cfg × Gg => (x (-t)).1) := (measurable_pi_apply _).fst
  have hg : Measurable (fun x : ℤ → Cfg × Gg => (x (-t-1)).2) := (measurable_pi_apply _).snd
  exact hf.prodMk hg.inv

omit [∀ j, NeZero (S j)] in
/-- The finite periodic time law is exactly stationary on the integer
path space. -/
theorem periodicWilsonTimeLaw_stationary (β : ℝ) (T : ℕ) [NeZero T]
    [∀ i, NeZero ((Fin.cons T S : Fin 4 → ℕ) i)] (a : ℤ) :
    (periodicWilsonTimeLaw (S := S) (N := N) β T).map (markedTimeTranslation a) =
      periodicWilsonTimeLaw β T := by
  apply Subtype.ext
  change Measure.map (markedTimeTranslation a)
    (Measure.map periodicWilsonTimePath (wilsonMeasure N (Fin.cons T S) β)) = _
  have hF := measurable_periodicWilsonTimePath (S := S) (N := N) (T := T)
  have hG := measurable_markedTimeTranslation (S := S) (N := N) a
  have hm := measurePreserving_wilsonTimeShift (N := N) (L := Fin.cons T S) β (a : ZMod ((Fin.cons T S : Fin 4 → ℕ) 0))
  rw [Measure.map_map hG hF,
    ← show periodicWilsonTimePath (S := S) (N := N) ∘ timeShiftConfig (a : ZMod ((Fin.cons T S : Fin 4 → ℕ) 0)) =
      markedTimeTranslation a ∘ periodicWilsonTimePath from funext fun U =>
        periodicWilsonTimePath_timeShift U a,
    ← Measure.map_map hF hm.measurable, hm.map_eq]
  rfl

omit [∀ j, NeZero (S j)] in
/-- The finite periodic time law is reversible with the actual oriented
time-link reversal, before taking its time-length limit. -/
theorem periodicWilsonTimeLaw_reversible (β : ℝ) (T : ℕ) [NeZero T]
    [∀ i, NeZero ((Fin.cons T S : Fin 4 → ℕ) i)] :
    (periodicWilsonTimeLaw (S := S) (N := N) β T).map markedTimeReversal =
      periodicWilsonTimeLaw β T := by
  apply Subtype.ext
  change Measure.map markedTimeReversal
    (Measure.map periodicWilsonTimePath (wilsonMeasure N (Fin.cons T S) β)) = _
  have hF := measurable_periodicWilsonTimePath (S := S) (N := N) (T := T)
  have hG := measurable_markedTimeReversal (S := S) (N := N)
  have hm := measurePreserving_wilsonTimeReflection (N := N) (L := Fin.cons T S) β
  rw [Measure.map_map hG hF,
    ← show periodicWilsonTimePath (S := S) (N := N) ∘ timeReflectionEquiv N (Fin.cons T S) =
      markedTimeReversal ∘ periodicWilsonTimePath from funext periodicWilsonTimePath_timeReflection,
    ← Measure.map_map hF hm.measurable, hm.map_eq]
  rfl

end FiniteTimePathSymmetries

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
