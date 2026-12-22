module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonBlockSpin.BlockedLaw
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Projective gauge laws on aligned refinements of the four-torus

Use the genuine ordered edge projections of the finite Wilson lattice.
Consistent cylinder laws extend uniquely to coherent gauge fields, as in
Ashtekar–Lewandowski's projective construction. For arbitrary Wilson
couplings, one common weak cluster filter gives the cylinder probabilities.
This topology concerns compatible holonomies, not smooth connections.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Filter
open scoped Topology

noncomputable section

/-- All refinements of a periodic configuration, before imposing consistency. -/
abbrev StraightBlockFields (N b : ℕ) (L : Fin 4 → ℕ) :=
  (j : ℕ) → GaugeConfig N (straightBlockTowerDim b L j)

/-- The projective space for straight subdivision of the periodic lattice. -/
abbrev StraightBlockHistory (N b : ℕ) (L : Fin 4 → ℕ) :=
  {U : StraightBlockFields N b L //
    ∀ j, straightBlockConfig (L := straightBlockTowerDim b L j) b 0 (U (j + 1)) = U j}

/-- The field on level `j` of a coherent family. -/
def straightBlockHistoryAt {N b : ℕ} {L : Fin 4 → ℕ} (j : ℕ)
    (U : StraightBlockHistory N b L) : GaugeConfig N (straightBlockTowerDim b L j) :=
  U.1 j

/-- Exact backward holonomy projections from level `n`, padded with identity
fields above `n`. The padding is used only in compactness, not as a law. -/
def straightBlockFiniteFields (N b : ℕ) (L : Fin 4 → ℕ) :
    (n : ℕ) → GaugeConfig N (straightBlockTowerDim b L n) → StraightBlockFields N b L
  | 0, U, j => if h : j = 0 then h.symm ▸ U else 1
  | n+1, U, j => if h : j = n+1 then h.symm ▸ U
      else straightBlockFiniteFields N b L n (straightBlockConfig b 0 U) j

@[simp] theorem straightBlockFiniteFields_top {N b : ℕ} {L : Fin 4 → ℕ}
    (n : ℕ) (U : GaugeConfig N (straightBlockTowerDim b L n)) :
    straightBlockFiniteFields N b L n U n = U := by
  cases n <;> simp [straightBlockFiniteFields]

private theorem straightBlockFiniteFields_succ_of_le {N b : ℕ} {L : Fin 4 → ℕ}
    {j n : ℕ} (hj : j ≤ n) (U : GaugeConfig N (straightBlockTowerDim b L (n+1))) :
    straightBlockFiniteFields N b L (n+1) U j =
      straightBlockFiniteFields N b L n (straightBlockConfig b 0 U) j := by
  simp only [straightBlockFiniteFields, dite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le hj))]

theorem continuous_straightBlockFiniteFields (N b : ℕ) (L : Fin 4 → ℕ) (n : ℕ) :
    Continuous (straightBlockFiniteFields N b L n) := by
  induction n with
  | zero =>
    refine continuous_pi fun j => ?_
    by_cases h : j = 0
    · subst j
      simp only [straightBlockFiniteFields_top]
      exact continuous_id
    · simp only [straightBlockFiniteFields, dite_eq_right h]
      exact continuous_const
  | succ n ih =>
    refine continuous_pi fun j => ?_
    by_cases h : j = n+1
    · subst j
      simp only [straightBlockFiniteFields_top]
      exact continuous_id
    · simp only [straightBlockFiniteFields, dite_eq_right h]
      exact (continuous_apply j).comp (ih.comp (continuous_straightBlockConfig b 0))

private theorem straightBlockFiniteFields_adjacent {N b : ℕ} {L : Fin 4 → ℕ} {j n : ℕ}
    (hj : j < n) (U : GaugeConfig N (straightBlockTowerDim b L n)) :
    straightBlockConfig b 0 (straightBlockFiniteFields N b L n U (j+1)) =
      straightBlockFiniteFields N b L n U j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n
    · subst j
      rw [straightBlockFiniteFields_top, straightBlockFiniteFields_succ_of_le le_rfl,
        straightBlockFiniteFields_top]
    · have h' : j < n := by omega
      rw [straightBlockFiniteFields_succ_of_le (Nat.succ_le_of_lt h'),
        straightBlockFiniteFields_succ_of_le (Nat.le_of_lt h')]
      exact ih h' _

private theorem straightBlockFiniteFields_coherent {N b : ℕ} {L : Fin 4 → ℕ}
    (W : StraightBlockHistory N b L) {j n : ℕ} (hj : j ≤ n) :
    straightBlockFiniteFields N b L n (W.1 n) j = W.1 j := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact straightBlockFiniteFields_top 0 (W.1 0)
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      exact straightBlockFiniteFields_top _ _
    · have h' : j ≤ n := by omega
      rw [straightBlockFiniteFields_succ_of_le h', W.2 n]
      exact ih h'

private def blockHistoryCondition (N b : ℕ) (L : Fin 4 → ℕ) (j : ℕ) :
    Set (StraightBlockFields N b L) :=
  {U | straightBlockConfig (L := straightBlockTowerDim b L j) b 0 (U (j+1)) = U j}

private theorem isClosed_blockHistoryCondition (N b : ℕ) (L : Fin 4 → ℕ) (j : ℕ) :
    IsClosed (blockHistoryCondition N b L j) :=
  isClosed_eq ((continuous_straightBlockConfig b 0).comp (continuous_apply (j+1)))
    (continuous_apply j)

private theorem isClosed_straightBlockHistory (N b : ℕ) (L : Fin 4 → ℕ) :
    IsClosed ({U : StraightBlockFields N b L | ∀ j, U ∈ blockHistoryCondition N b L j}) := by
  convert isClosed_iInter (isClosed_blockHistoryCondition N b L) using 1
  ext U
  simp

private theorem probability_map_comp {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace Z] (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hf : Measurable f) (hg : Measurable g) :
    (μ.map f).map g = μ.map (g ∘ f) := Subtype.ext (Measure.map_map hg hf)

/-- The cylinder marginals of a coherent probability are consistent
under the actual straight Wilson link projections. -/
theorem straightBlockHistory_marginals_consistent {N b : ℕ} [NeZero b]
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (μ : ProbabilityMeasure (StraightBlockHistory N b L)) (j : ℕ) :
    (μ.map (straightBlockHistoryAt (j+1))).map (straightBlockConfig b 0) =
      μ.map (straightBlockHistoryAt j) := by
  have h₁ : Measurable (straightBlockHistoryAt (N := N) (b := b) (L := L) (j+1)) :=
    (measurable_pi_apply _).comp measurable_subtype_coe
  rw [probability_map_comp _ h₁ (continuous_straightBlockConfig b 0).measurable]
  congr 1
  funext U
  exact U.2 j

private theorem tendsto_coherent_probability_is_ae {N b : ℕ} [NeZero b]
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    {F : Filter ℕ} [F.NeBot] (hF : F ≤ atTop)
    (P : (n : ℕ) → ProbabilityMeasure (GaugeConfig N (straightBlockTowerDim b L n)))
    {ν : ProbabilityMeasure (StraightBlockFields N b L)}
    (hν : Tendsto (fun n => (P n).map (straightBlockFiniteFields N b L n)) F (𝓝 ν)) :
    ∀ᵐ U ∂ν.toMeasure, ∀ j, U ∈ blockHistoryCondition N b L j := by
  apply ae_all_iff.2
  intro j
  let C := blockHistoryCondition N b L j
  have hc := isClosed_blockHistoryCondition N b L j
  have hev : (fun n => ((P n).map (straightBlockFiniteFields N b L n)).toMeasure C)
      =ᶠ[F] fun _ => (1 : ENNReal) := by
    filter_upwards [hF (eventually_gt_atTop j)] with n hn
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply
      (continuous_straightBlockFiniteFields N b L n).measurable hc.measurableSet]
    rw [show straightBlockFiniteFields N b L n ⁻¹' C = univ from
      eq_univ_of_forall (straightBlockFiniteFields_adjacent hn)]
    exact measure_univ
  have hle := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hν hc
  rw [Filter.limsup_congr hev, Filter.limsup_const] at hle
  have hC : ν.toMeasure C = 1 := (prob_le_one : ν.toMeasure C ≤ 1).antisymm hle
  rw [ae_iff]
  exact (prob_compl_eq_zero_iff hc.measurableSet).2 hC

private theorem exists_probability_on_straightBlockHistory {N b : ℕ} [NeZero b]
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (ν : ProbabilityMeasure (StraightBlockFields N b L))
    (hν : ∀ᵐ U ∂ν.toMeasure, ∀ j, U ∈ blockHistoryCondition N b L j) :
    ∃ μ : ProbabilityMeasure (StraightBlockHistory N b L),
      μ.map (fun U => U.1) = ν := by
  let ρ : Measure (StraightBlockHistory N b L) := ν.toMeasure.comap Subtype.val
  let S : Set (StraightBlockFields N b L) :=
    {U | ∀ j, straightBlockConfig (L := straightBlockTowerDim b L j) b 0 (U (j + 1)) = U j}
  have hc : MeasurableSet S := (isClosed_straightBlockHistory N b L).measurableSet
  have hmap : ρ.map Subtype.val = ν.toMeasure :=
    (map_comap_subtype_coe hc ν.toMeasure).trans (Measure.restrict_eq_self_of_ae_mem hν)
  have hprob : IsProbabilityMeasure ρ := by
    constructor
    have hh := congrArg (fun m : Measure (StraightBlockFields N b L) => m univ) hmap
    simpa only [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ, measure_univ] using hh
  exact ⟨⟨ρ, hprob⟩, Subtype.ext hmap⟩

/-- All finite cylinder probabilities have weak limits along one common
ultrafilter refining refinement to infinity. The limiting laws belong to
one probability on exactly compatible lattice holonomies. -/
theorem exists_straightBlockHistory_clusterLaw {N b : ℕ} [NeZero b]
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (P : (n : ℕ) → ProbabilityMeasure (GaugeConfig N (straightBlockTowerDim b L n))) :
    ∃ (F : Ultrafilter ℕ) (μ : ProbabilityMeasure (StraightBlockHistory N b L)),
      (F : Filter ℕ) ≤ atTop ∧ ∀ j,
      Tendsto (fun n => (P n).map (fun U => straightBlockFiniteFields N b L n U j))
        (F : Filter ℕ) (𝓝 (μ.map (straightBlockHistoryAt j))) := by
  let P' n := (P n).map (straightBlockFiniteFields N b L n)
  obtain ⟨F, hF⟩ := Filter.exists_ultrafilter_le (f := (atTop : Filter ℕ))
  obtain ⟨ν, -, hν⟩ := isCompact_univ.ultrafilter_le_nhds (F.map P') (by simp)
  have hT : Tendsto P' (F : Filter ℕ) (𝓝 ν) := hν
  obtain ⟨μ, hμ⟩ := exists_probability_on_straightBlockHistory ν
    (tendsto_coherent_probability_is_ae hF P hT)
  refine ⟨F, μ, hF, fun j => ?_⟩
  have hl := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous P' ν hT (continuous_apply j)
  rw [← hμ, probability_map_comp μ measurable_subtype_coe (measurable_pi_apply j)] at hl
  change Tendsto _ _ (𝓝 (μ.map (fun x : StraightBlockHistory N b L => x.1 j)))
  simpa only [P', probability_map_comp _ (continuous_straightBlockFiniteFields N b L _).measurable
    (measurable_pi_apply j), Function.comp_def] using hl

private theorem straightBlockHistoryProbability_ext {N b : ℕ} [NeZero b]
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    {μ ν : ProbabilityMeasure (StraightBlockHistory N b L)}
    (hs : ∀ j, μ.map (straightBlockHistoryAt j) = ν.map (straightBlockHistoryAt j)) :
    μ = ν := by
  let u := μ.map (fun U => U.1)
  let v := ν.map (fun U => U.1)
  let P (I : Finset ℕ) := (u.map (fun U => I.restrict U)).toMeasure
  have hu : IsProjectiveLimit u.toMeasure P := fun _ => rfl
  have hv : IsProjectiveLimit v.toMeasure P := by
    intro I
    let n := I.sup id
    let p (U : GaugeConfig N (straightBlockTowerDim b L n)) (j : I) :=
      straightBlockFiniteFields N b L n U j
    have hp : Measurable p := by
      unfold p
      exact (continuous_pi fun j : I => (continuous_apply (j : ℕ)).comp
        (continuous_straightBlockFiniteFields N b L n)).measurable
    have hr : Measurable (I.restrict : StraightBlockFields N b L →
        (j : I) → GaugeConfig N (straightBlockTowerDim b L j)) :=
      Measurable.of_eval fun j => by
        change Measurable (fun U : StraightBlockFields N b L => U (j : ℕ))
        exact measurable_pi_apply _
    have hcomp : I.restrict ∘ (fun U : StraightBlockHistory N b L => U.1) =
        p ∘ straightBlockHistoryAt n := by
      funext U j
      exact (straightBlockFiniteFields_coherent U (Finset.le_sup (f := id) j.2)).symm
    have hat : Measurable (straightBlockHistoryAt (N := N) (b := b) (L := L) n) :=
      (measurable_pi_apply n).comp measurable_subtype_coe
    change (v.map I.restrict).toMeasure = (u.map I.restrict).toMeasure
    congr 1
    rw [probability_map_comp ν measurable_subtype_coe hr, probability_map_comp μ measurable_subtype_coe hr,
      hcomp, ← probability_map_comp ν hat hp, ← probability_map_comp μ hat hp, hs n]
  apply Subtype.ext
  exact (MeasurableEmbedding.subtype_coe (isClosed_straightBlockHistory N b L).measurableSet).map_injective
    (hu.unique hv)

private theorem finiteField_projection_eq_of_consistent {N b : ℕ} [NeZero b]
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (P : (n : ℕ) → ProbabilityMeasure (GaugeConfig N (straightBlockTowerDim b L n)))
    (hP : ∀ j, (P (j+1)).map (straightBlockConfig b 0) = P j)
    {j n : ℕ} (hj : j ≤ n) :
    (P n).map (fun U => straightBlockFiniteFields N b L n U j) = P j := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact Subtype.ext (by simp [straightBlockFiniteFields_top])
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      exact Subtype.ext (by simp [straightBlockFiniteFields_top])
    · have hle : j ≤ n := by omega
      simp only [straightBlockFiniteFields_succ_of_le hle]
      have hf := (continuous_straightBlockConfig (N := N) (L := straightBlockTowerDim b L n) b 0).measurable
      have hg : Measurable (fun U : GaugeConfig N (straightBlockTowerDim b L n) =>
          straightBlockFiniteFields N b L n U j) :=
        ((continuous_apply j).comp (continuous_straightBlockFiniteFields N b L n)).measurable
      rw [show (fun U => straightBlockFiniteFields N b L n (straightBlockConfig b 0 U) j) =
        (fun F => straightBlockFiniteFields N b L n F j) ∘ straightBlockConfig b 0 from rfl,
        ← probability_map_comp _ hf hg, hP n, ih hle]

/-- The Ashtekar–Lewandowski projective probability theorem specialized to the
actual four-torus lattice holonomy projections: consistent Borel
cylinder laws determine exactly one coherent gauge-field law. -/
theorem existsUnique_straightBlockHistory_probability {N b : ℕ} [NeZero b]
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)]
    (P : (n : ℕ) → ProbabilityMeasure (GaugeConfig N (straightBlockTowerDim b L n)))
    (hP : ∀ j, (P (j+1)).map (straightBlockConfig b 0) = P j) :
    ∃! μ : ProbabilityMeasure (StraightBlockHistory N b L),
      ∀ j, μ.map (straightBlockHistoryAt j) = P j := by
  obtain ⟨F, μ, hF, hμ⟩ := exists_straightBlockHistory_clusterLaw P
  have hs (j : ℕ) : μ.map (straightBlockHistoryAt j) = P j := by
    have he : (fun n => (P n).map (fun U => straightBlockFiniteFields N b L n U j))
        =ᶠ[(F : Filter ℕ)] fun _ => P j := by
      filter_upwards [hF (eventually_ge_atTop j)] with n hn
      exact finiteField_projection_eq_of_consistent P hP hn
    exact tendsto_nhds_unique ((hμ j).congr' he) tendsto_const_nhds
  exact ⟨μ, hs, fun ν hν => straightBlockHistoryProbability_ext (fun j => (hν j).trans (hs j).symm)⟩

/-- Gauge change by a family of site multipliers consistent under
restriction to the coarser sites. -/
def straightBlockHistoryGauge {N b : ℕ} [NeZero b] {L : Fin 4 → ℕ}
    [∀ i, NeZero (L i)] (g : (n : ℕ) → Site4D (straightBlockTowerDim b L n) → SUN N)
    (hg : ∀ n x, g (n+1) (straightBlockBase b x) = g n x)
    (U : StraightBlockHistory N b L) : StraightBlockHistory N b L :=
  ⟨fun j => gaugeTransform (g j) (U.1 j), fun j => by
    rw [straightBlockConfig_gaugeTransform]
    simp only [add_zero, hg, U.2]⟩

private theorem continuous_gaugeTransform_for_history {N : ℕ} {L : Fin 4 → ℕ}
    (g : Site4D L → SUN N) : Continuous (gaugeTransform g) :=
  continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const

private theorem measurable_straightBlockHistoryGauge {N b : ℕ} [NeZero b] {L : Fin 4 → ℕ}
    [∀ i, NeZero (L i)] (g : (n : ℕ) → Site4D (straightBlockTowerDim b L n) → SUN N)
    (hg : ∀ n x, g (n+1) (straightBlockBase b x) = g n x) :
    Measurable (straightBlockHistoryGauge g hg) :=
  (Measurable.of_eval fun j =>
    (continuous_gaugeTransform_for_history (g j)).measurable.comp
      ((measurable_pi_apply j).comp measurable_subtype_coe)).subtype_mk

private theorem straightBlockFiniteFields_gauge_of_le {N b : ℕ} [NeZero b] {L : Fin 4 → ℕ}
    [∀ i, NeZero (L i)] (g : (n : ℕ) → Site4D (straightBlockTowerDim b L n) → SUN N)
    (hg : ∀ n x, g (n+1) (straightBlockBase b x) = g n x)
    {j n : ℕ} (hj : j ≤ n) (U : GaugeConfig N (straightBlockTowerDim b L n)) :
    straightBlockFiniteFields N b L n (gaugeTransform (g n) U) j =
      gaugeTransform (g j) (straightBlockFiniteFields N b L n U j) := by
  induction n with
  | zero =>
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    simp only [straightBlockFiniteFields_top]
  | succ n ih =>
    by_cases h : j = n+1
    · subst j
      simp only [straightBlockFiniteFields_top]
    · have h' : j ≤ n := by omega
      rw [straightBlockFiniteFields_succ_of_le h', straightBlockFiniteFields_succ_of_le h',
        straightBlockConfig_gaugeTransform]
      simp only [add_zero, hg]
      exact ih h' _

/-- For the real periodic Wilson law at each fine level (with no assumption
of exact consistency between the Gibbs laws), one common filter gives its
jointly consistent limiting probabilities at every coarse level, and the
resulting law is invariant under all compatible local gauge changes. -/
theorem exists_wilson_straightBlockHistory_clusterLaw {N b : ℕ} [NeZero b]
    {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] (β : ℕ → ℝ) :
    ∃ (F : Ultrafilter ℕ) (μ : ProbabilityMeasure (StraightBlockHistory N b L)),
      (F : Filter ℕ) ≤ atTop ∧ (∀ j,
      Tendsto (fun n => ProbabilityMeasure.map
        (⟨wilsonMeasure N (straightBlockTowerDim b L n) (β n), inferInstance⟩ :
          ProbabilityMeasure (GaugeConfig N (straightBlockTowerDim b L n)))
        (fun U => straightBlockFiniteFields N b L n U j))
        (F : Filter ℕ) (𝓝 (μ.map (straightBlockHistoryAt j)))) ∧
      ∀ (g : (n : ℕ) → Site4D (straightBlockTowerDim b L n) → SUN N)
        (hg : ∀ n x, g (n+1) (straightBlockBase b x) = g n x),
        MeasurePreserving (straightBlockHistoryGauge g hg) μ.toMeasure μ.toMeasure := by
  let P (n : ℕ) : ProbabilityMeasure (GaugeConfig N (straightBlockTowerDim b L n)) :=
    ⟨wilsonMeasure N (straightBlockTowerDim b L n) (β n), inferInstance⟩
  obtain ⟨F, μ, hF, hμ⟩ := exists_straightBlockHistory_clusterLaw P
  refine ⟨F, μ, hF, hμ, fun g hg => ⟨measurable_straightBlockHistoryGauge g hg, ?_⟩⟩
  change (μ.map (straightBlockHistoryGauge g hg)).toMeasure = μ.toMeasure
  apply congrArg ProbabilityMeasure.toMeasure
  apply straightBlockHistoryProbability_ext
  intro j
  let atJ := straightBlockHistoryAt (N := N) (b := b) (L := L) j
  let G := gaugeTransform (g j)
  let Q n (U : GaugeConfig N (straightBlockTowerDim b L n)) :=
    straightBlockFiniteFields N b L n U j
  have hc : Continuous G := continuous_gaugeTransform_for_history (g j)
  have hA : Measurable atJ := (measurable_pi_apply j).comp measurable_subtype_coe
  have hQ n : Measurable (Q n) :=
    ((continuous_apply j).comp (continuous_straightBlockFiniteFields N b L n)).measurable
  change (μ.map (straightBlockHistoryGauge g hg)).map atJ = μ.map atJ
  rw [probability_map_comp _ (measurable_straightBlockHistoryGauge g hg) hA,
    show atJ ∘ straightBlockHistoryGauge g hg = G ∘ atJ from rfl,
    ← probability_map_comp μ hA hc.measurable]
  have hT := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ (hμ j) hc
  have he : (fun n => ((P n).map (Q n)).map G) =ᶠ[(F : Filter ℕ)]
      fun n => (P n).map (Q n) := by
    filter_upwards [hF (eventually_ge_atTop j)] with n hn
    have hNg := measurePreserving_gaugeTransform_wilsonMeasure (β n) (g n)
    have hPn : (P n).map (gaugeTransform (g n)) = P n := Subtype.ext hNg.map_eq
    rw [probability_map_comp _ (hQ n) hc.measurable,
      show G ∘ Q n = Q n ∘ gaugeTransform (g n) from
        funext fun U => (straightBlockFiniteFields_gauge_of_le g hg hn U).symm,
      ← probability_map_comp _ hNg.measurable (hQ n), hPn]
  exact tendsto_nhds_unique (hT.congr' he) (hμ j)

/-- The Ashtekar–Lewandowski cylinder law for the aligned periodic lattice
is the unique projective probability with the genuine zero-coupling
Wilson probabilities on every lattice. -/
theorem existsUnique_wilson_zero_straightBlockHistory_probability
    {N b : ℕ} [NeZero b] {L : Fin 4 → ℕ} [∀ i, NeZero (L i)] :
    ∃! μ : ProbabilityMeasure (StraightBlockHistory N b L), ∀ j,
      (μ.map (straightBlockHistoryAt j)).toMeasure = wilsonMeasure N (straightBlockTowerDim b L j) 0 := by
  let P (n : ℕ) : ProbabilityMeasure (GaugeConfig N (straightBlockTowerDim b L n)) :=
    ⟨wilsonMeasure N (straightBlockTowerDim b L n) 0, inferInstance⟩
  have hP j : (P (j+1)).map (straightBlockConfig b 0) = P j := by
    apply Subtype.ext
    change Measure.map (straightBlockConfig b 0) (wilsonMeasure N (straightBlockTowerDim b L (j+1)) 0)
      = wilsonMeasure N (straightBlockTowerDim b L j) 0
    simp only [wilsonMeasure_zero]
    exact (measurePreserving_straightBlockConfig_configHaar b).map_eq
  obtain ⟨μ, hμ, hu⟩ := existsUnique_straightBlockHistory_probability P hP
  exact ⟨μ, fun j => congrArg ProbabilityMeasure.toMeasure (hμ j),
    fun ν hν => hu ν (fun j => Subtype.ext (hν j))⟩

end

end TruthMines.Core.MeasureTheory.GaugeTheory

end
