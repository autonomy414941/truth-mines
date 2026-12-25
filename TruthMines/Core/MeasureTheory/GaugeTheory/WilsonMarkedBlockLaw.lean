module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonFiniteTemporalBlocks

/-!
# The fixed-spatial Wilson Markov block laws and their exact extension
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

section AppendBlock

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private def piSnocMeasurableEquiv (X : Type*) [MeasurableSpace X] (n : ℕ) :
    ((Fin n → X) × X) ≃ᵐ (Fin (n+1) → X) :=
  MeasurableEquiv.prodComm.trans (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => X)
    (Fin.last n)).symm

private theorem piSnocMeasurableEquiv_apply (n : ℕ) (z : (Fin n → X) × X) :
    piSnocMeasurableEquiv X n z = Fin.snoc z.1 z.2 := by
  unfold piSnocMeasurableEquiv
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_symm_apply]
  change Fin.insertNth (α := fun _ : Fin (n+1) => X) (Fin.last n) z.2 z.1 = _
  exact Fin.insertNth_last' z.2 z.1

private theorem measurePreserving_piSnocMeasurableEquiv (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    MeasurePreserving (piSnocMeasurableEquiv X n)
      ((Measure.pi fun _ : Fin n => μ).prod μ) (Measure.pi fun _ : Fin (n+1) => μ) :=
  (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)).symm.comp
    Measure.measurePreserving_swap

@[no_expose] def appendMarkedBlock (X Y : Type*) [MeasurableSpace X] [MeasurableSpace Y] (k : ℕ) :
    (((Fin (k+1) → X) × (Fin k → Y)) × (X × Y)) ≃ᵐ
      ((Fin (k+2) → X) × (Fin (k+1) → Y)) :=
  reorderFour.trans ((piSnocMeasurableEquiv X (k+1)).prodCongr (piSnocMeasurableEquiv Y k))

theorem appendMarkedBlock_apply (k : ℕ)
    (z : ((Fin (k+1) → X) × (Fin k → Y)) × (X × Y)) :
    appendMarkedBlock X Y k z = (Fin.snoc z.1.1 z.2.1, Fin.snoc z.1.2 z.2.2) := by
  unfold appendMarkedBlock
  rw [MeasurableEquiv.trans_apply, reorderFour_apply]
  apply Prod.ext
  · exact piSnocMeasurableEquiv_apply _ _
  · exact piSnocMeasurableEquiv_apply _ _

private theorem measurePreserving_appendMarkedBlock (μ : Measure X) (ν : Measure Y)
    [SigmaFinite μ] [SigmaFinite ν] (k : ℕ) :
    MeasurePreserving (appendMarkedBlock X Y k)
      (((Measure.pi fun _ : Fin (k+1) => μ).prod (Measure.pi fun _ : Fin k => ν)).prod (μ.prod ν))
      ((Measure.pi fun _ : Fin (k+2) => μ).prod (Measure.pi fun _ : Fin (k+1) => ν)) :=
  ((measurePreserving_piSnocMeasurableEquiv μ (k+1)).prod
    (measurePreserving_piSnocMeasurableEquiv ν k)).comp
    (measurePreserving_reorderFour (Measure.pi fun _ : Fin (k+1) => μ)
      (Measure.pi fun _ : Fin k => ν) μ ν)

end AppendBlock
section WilsonStationaryBlocks

/-- Markov block density for the original marked slabs: the intermediate
vacuum ratios telescope, leaving the two spatial endpoint factors. -/
def stationaryMarkedBlockDensity (β top : ℝ) (r : C(Cfg, ℝ)) (k : ℕ)
    (q : VisibleWilsonBlock S N k) : ℝ :=
  visibleWilsonBlockWeight β q * r (q.1 0) * r (q.1 (Fin.last k)) / top ^ k

/-- The marked Markov block density depends continuously on its actual fields. -/
theorem continuous_stationaryMarkedBlockDensity (β top : ℝ) (r : C(Cfg, ℝ)) (k : ℕ) :
    Continuous (stationaryMarkedBlockDensity β top r k) := by
  unfold stationaryMarkedBlockDensity
  exact (((continuous_visibleWilsonBlockWeight (S := S) (N := N) β k).mul
    (r.continuous.comp ((continuous_apply 0).comp continuous_fst))).mul
    (r.continuous.comp ((continuous_apply (Fin.last k)).comp continuous_fst))).div_const _

/-- The proposed joint law of the actual spatial fields and temporal
links in a finite consecutive window. -/
def stationaryMarkedBlockMeasure (β top : ℝ) (r : C(Cfg, ℝ)) (k : ℕ) :
    Measure (VisibleWilsonBlock S N k) :=
  (visibleWilsonBlockHaar S N k).withDensity
    (fun q => ENNReal.ofReal (stationaryMarkedBlockDensity β top r k q))

private theorem visibleWilsonBlockWeight_snoc (β : ℝ) (k : ℕ)
    (q : VisibleWilsonBlock S N k) (V : Cfg) (W : Gg) :
    visibleWilsonBlockWeight β (k := k+1) (Fin.snoc q.1 V,Fin.snoc q.2 W) =
      visibleWilsonBlockWeight β q * slabWilsonWeight β (q.1 (Fin.last k)) V W := by
  have hcast (i : Fin k) : i.castSucc.succ = i.succ.castSucc := Fin.ext rfl
  unfold visibleWilsonBlockWeight
  rw [Fin.prod_univ_castSucc]
  simp only [hcast, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]

private theorem markedBlockDensity_snoc (β top : ℝ) (htop : 0 < top) (r : C(Cfg, ℝ))
    (hr : ∀ U, 0 < r U) (k : ℕ) (q : VisibleWilsonBlock S N k) (z : Cfg × Gg) :
    stationaryMarkedBlockDensity β top r (k+1) (Fin.snoc q.1 z.1, Fin.snoc q.2 z.2) =
      stationaryMarkedBlockDensity β top r k q *
        vacuumSlabDensity β top r (q.1 (Fin.last k)) z := by
  unfold stationaryMarkedBlockDensity vacuumSlabDensity
  rw [visibleWilsonBlockWeight_snoc β k q, pow_succ]
  have h0 : (0 : Fin (k + 2)) = (0 : Fin (k+1)).castSucc := Fin.ext rfl
  simp only [h0, Fin.snoc_castSucc, Fin.snoc_last]
  field_simp [(hr (q.1 (Fin.last k))).ne', htop.ne']

/-- The marked Markov block density is nonnegative at positive vacuum. -/
theorem nonneg_stationaryMarkedBlockDensity (β top : ℝ) (htop : 0 ≤ top)
    (r : C(Cfg, ℝ)) (hr : ∀ U, 0 ≤ r U) (k : ℕ) (q : VisibleWilsonBlock S N k) :
    0 ≤ stationaryMarkedBlockDensity β top r k q :=
  div_nonneg (mul_nonneg (mul_nonneg (visibleWilsonBlockWeight_nonneg β k q) (hr _))
    (hr _)) (pow_nonneg htop _)

private theorem stationaryMarkedBlock_zero_isProbability {β : ℝ}
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r)) (hNorm : ‖ω‖ = 1) :
    IsProbabilityMeasure (stationaryMarkedBlockMeasure β ‖A β‖ r 0) := by
  let P := VisibleWilsonBlock S N 0
  let ν := visibleWilsonBlockHaar S N 0
  let q0 (x : P) : Cfg := x.1 0
  have hEval : MeasurePreserving q0 ν μs :=
    (measurePreserving_eval (μ := fun _ : Fin 1 => μs) (0 : Fin 1)).comp
      (measurePreserving_fst (μ := Measure.pi fun _ : Fin 1 => μs)
        (ν := Measure.pi fun _ : Fin 0 => νg))
  let _ : IsProbabilityMeasure (vacuumSpatialMeasure r) :=
    vacuumSpatialMeasure_isProbability ω r hr hRep hNorm
  have hM : Measurable (fun U : Cfg => ENNReal.ofReal (r U ^ 2)) :=
    (ENNReal.continuous_ofReal.comp (r.continuous.pow 2)).measurable
  have hInit : (∫⁻ x : Cfg, ENNReal.ofReal (r x ^ 2) ∂μs) = 1 := by
    have hh : vacuumSpatialMeasure r Set.univ = 1 := measure_univ
    rwa [vacuumSpatialMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hh
  have hD (x : P) : stationaryMarkedBlockDensity β ‖A β‖ r 0 x = r (q0 x) ^ 2 := by
    simp [stationaryMarkedBlockDensity, visibleWilsonBlockWeight, pow_two, q0]
  constructor
  unfold stationaryMarkedBlockMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [hD]
  exact (hEval.lintegral_comp hM).trans hInit



/-- The initial spatial marginal of the marked block law is exactly the
normalized Haar law tilted by the square of the Wilson vacuum. -/
theorem stationaryMarkedBlock_zero_map (β top : ℝ) (r : C(Cfg, ℝ)) :
    (stationaryMarkedBlockMeasure β top r 0).map (fun q => q.1 0) = vacuumSpatialMeasure r := by
  let P := VisibleWilsonBlock S N 0
  let m := visibleWilsonBlockHaar S N 0
  let q0 (x : P) : Cfg := x.1 0
  have hEval : MeasurePreserving q0 m μs :=
    (measurePreserving_eval (μ := fun _ : Fin 1 => μs) (0 : Fin 1)).comp
      (measurePreserving_fst (μ := Measure.pi fun _ : Fin 1 => μs)
        (ν := Measure.pi fun _ : Fin 0 => νg))
  let d (U : Cfg) := ENNReal.ofReal (r U ^ 2)
  have hd : Measurable d := (ENNReal.continuous_ofReal.comp (r.continuous.pow 2)).measurable
  have hEq : (fun q : P => ENNReal.ofReal (stationaryMarkedBlockDensity β top r 0 q)) =
      d ∘ q0 := by
    funext q
    simp [stationaryMarkedBlockDensity, visibleWilsonBlockWeight, pow_two, d, q0]
  change Measure.map q0 (m.withDensity fun q => ENNReal.ofReal
    (stationaryMarkedBlockDensity β top r 0 q)) = _
  rw [hEq]
  exact (measurePreserving_withDensity_pullback hEval hd).map_eq

section DirectMass

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

private theorem integral_appended_normalized_density
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν] (ρ : Measure Z)
    (e : X × Y ≃ᵐ Z) (he : MeasurePreserving e (μ.prod ν) ρ)
    (f : X → ℝ) (d : X → Y → ℝ) (h : Z → ℝ)
    (hi : Integrable h ρ) (hprod : ∀ z, h (e z) = f z.1 * d z.1 z.2)
    (hn : ∀ x, (∫ y, d x y ∂ν) = 1) :
    (∫ z, h z ∂ρ) = ∫ x, f x ∂μ := by
  have hI : Integrable (fun z : X × Y => h (e z)) (μ.prod ν) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hi
  calc
    _ = ∫ z : X × Y, h (e z) ∂(μ.prod ν) := (he.integral_comp' h).symm
    _ = ∫ x, ∫ y, h (e (x,y)) ∂ν ∂μ := integral_prod _ hI
    _ = ∫ x, f x ∂μ := by
      apply integral_congr_ae
      filter_upwards with x
      simp_rw [hprod]
      rw [integral_const_mul, hn x, mul_one]

end DirectMass

/-- The real marked Markov density has integral one at each block size. -/
theorem integral_actualStationaryMarkedBlock {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r)) (hNorm : ‖ω‖ = 1)
    (hω : A β ω = (‖A β‖ : ℂ) • ω) (k : ℕ) :
    (∫ q, stationaryMarkedBlockDensity β ‖A β‖ r k q ∂visibleWilsonBlockHaar S N k) = 1 := by
  let top := ‖A β‖
  have htop : 0 < top :=
    (norm_pos_iff (a := (A β : H →L[ℂ] H))).mpr (spatialPhysicalWilsonTransfer_ne_zero hβ)
  have hD (U : Cfg) : (∫ z, vacuumSlabDensity β top r U z ∂(Measure.prod μs νg)) = 1 := by
    simp only [vacuumSlabDensity, div_eq_mul_inv]
    rw [integral_mul_const, integral_originalSlab_mul_ground, real_ground_vacuumKernel hβ ω r hRep hω U,
      mul_inv_cancel₀ (mul_pos htop (hr U)).ne']
  induction k with
  | zero =>
      let _ := stationaryMarkedBlock_zero_isProbability (β := β) ω r hr hRep hNorm
      have hI : Integrable (stationaryMarkedBlockDensity β top r 0) (visibleWilsonBlockHaar S N 0) :=
        (continuous_stationaryMarkedBlockDensity (S := S) (N := N) β top r 0).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hp : ∀ z, 0 ≤ stationaryMarkedBlockDensity β top r 0 z :=
        nonneg_stationaryMarkedBlockDensity β top htop.le r (fun U => (hr U).le) 0
      have hh : stationaryMarkedBlockMeasure β top r 0 Set.univ = 1 := measure_univ
      rw [stationaryMarkedBlockMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hp)] at hh
      have hh' := congrArg ENNReal.toReal hh
      simpa only [ENNReal.toReal_ofReal (integral_nonneg hp), ENNReal.toReal_one] using hh'
  | succ k ih =>
      let f := stationaryMarkedBlockDensity β top r k
      let h := stationaryMarkedBlockDensity β top r (k+1)
      let e := appendMarkedBlock Cfg Gg k
      let d : VisibleWilsonBlock S N k → Cfg × Gg → ℝ :=
        fun q z => vacuumSlabDensity β top r (q.1 (Fin.last k)) z
      have hI : Integrable h (visibleWilsonBlockHaar S N (k+1)) :=
        (continuous_stationaryMarkedBlockDensity (S := S) (N := N) β top r (k+1)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hEq (z : (VisibleWilsonBlock S N k) × Cfg × Gg) : h (e z) = f z.1 * d z.1 z.2 := by
        rw [show e z = _ from appendMarkedBlock_apply k z]
        exact markedBlockDensity_snoc β top htop r hr k z.1 z.2
      exact (integral_appended_normalized_density _ _ _ e
        (measurePreserving_appendMarkedBlock μs νg k) f d h hI hEq (fun q => hD _)).trans ih

/-- The marked Markov density gives a true Borel probability. -/
theorem actualStationaryMarkedBlock_isProbability {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r)) (hNorm : ‖ω‖ = 1)
    (hω : A β ω = (‖A β‖ : ℂ) • ω) (k : ℕ) :
    IsProbabilityMeasure (stationaryMarkedBlockMeasure β ‖A β‖ r k) := by
  have hI : Integrable (stationaryMarkedBlockDensity β ‖A β‖ r k)
      (visibleWilsonBlockHaar S N k) :=
    (continuous_stationaryMarkedBlockDensity (S := S) (N := N) β ‖A β‖ r k).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hp : ∀ z, 0 ≤ stationaryMarkedBlockDensity β ‖A β‖ r k z :=
    nonneg_stationaryMarkedBlockDensity β ‖A β‖ (norm_nonneg (A β : H →L[ℂ] H))
      r (fun U => (hr U).le) k
  constructor
  rw [stationaryMarkedBlockMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hp),
    integral_actualStationaryMarkedBlock hβ ω r hr hRep hNorm hω k, ENNReal.ofReal_one]

/-- The marked one-step law is exactly the append of the old block
density against the real Wilson transition density in its two new
original Haar coordinates. -/
theorem stationaryMarkedBlock_append_density (β top : ℝ) (htop : 0 < top)
    (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U) (k : ℕ) :
    (((visibleWilsonBlockHaar S N k).prod (Measure.prod μs νg)).withDensity
        (fun z => ENNReal.ofReal (stationaryMarkedBlockDensity β top r k z.1) *
          ENNReal.ofReal (vacuumSlabDensity β top r (z.1.1 (Fin.last k)) z.2))).map
      (appendMarkedBlock Cfg Gg k) = stationaryMarkedBlockMeasure β top r (k+1) := by
  let m := (visibleWilsonBlockHaar S N k).prod (Measure.prod μs νg)
  let e := appendMarkedBlock Cfg Gg k
  let d (q : VisibleWilsonBlock S N (k+1)) :=
    ENNReal.ofReal (stationaryMarkedBlockDensity β top r (k+1) q)
  have hp (z : (VisibleWilsonBlock S N k) × (Cfg × Gg)) :
      ENNReal.ofReal (stationaryMarkedBlockDensity β top r k z.1) *
          ENNReal.ofReal (vacuumSlabDensity β top r (z.1.1 (Fin.last k)) z.2) = d (e z) := by
    rw [show e z = _ from appendMarkedBlock_apply k z]
    exact (ENNReal.ofReal_mul (nonneg_stationaryMarkedBlockDensity β top htop.le r
      (fun U => (hr U).le) k z.1)).symm.trans (congrArg ENNReal.ofReal
        (markedBlockDensity_snoc β top htop r hr k z.1 z.2).symm)
  let densityProduct := fun z : (VisibleWilsonBlock S N k) × (Cfg × Gg) =>
    ENNReal.ofReal (stationaryMarkedBlockDensity β top r k z.1) *
      ENNReal.ofReal (vacuumSlabDensity β top r (z.1.1 (Fin.last k)) z.2)
  have hEq : densityProduct = d ∘ e := funext hp
  change Measure.map e (m.withDensity densityProduct) = _
  rw [hEq]
  have hd : Measurable d :=
    (ENNReal.continuous_ofReal.comp
      (continuous_stationaryMarkedBlockDensity (S := S) (N := N) β top r (k + 1))).measurable
  exact (measurePreserving_withDensity_pullback
    (measurePreserving_appendMarkedBlock μs νg k) hd).map_eq


private theorem compProd_withDensity_eq_prod_withDensity
    {α γ : Type*} [MeasurableSpace α] [MeasurableSpace γ]
    (μ : Measure α) [SFinite μ] (ν : Measure γ) [SFinite ν]
    (f : α → ℝ≥0∞) (hf : Measurable f)
    (g : α → γ → ℝ≥0∞) (hg : Measurable (Function.uncurry g))
    (κ : ProbabilityTheory.Kernel α γ) [ProbabilityTheory.IsSFiniteKernel κ]
    (hκ : ∀ a, κ a = ν.withDensity (g a))
    [SFinite (μ.withDensity f)] :
    (μ.withDensity f).compProd κ =
      (μ.prod ν).withDensity (fun p => f p.1 * g p.1 p.2) := by
  have hKerEq : κ = (ProbabilityTheory.Kernel.const α ν).withDensity g := by
    ext a s hs
    rw [hκ a, ProbabilityTheory.Kernel.withDensity_apply _ hg, ProbabilityTheory.Kernel.const_apply]
  have : ProbabilityTheory.IsSFiniteKernel ((ProbabilityTheory.Kernel.const α ν).withDensity g) := by
    rw [← hKerEq]
    infer_instance
  rw [hKerEq, Measure.withDensity_compProd_withDensity hf hg, Measure.compProd_const]

private theorem stationaryMarkedBlock_compProd_vacuumSlabKernel_of_top (β top : ℝ) (htop : 0 < top)
    (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U) (k : ℕ)
    (hProb : IsProbabilityMeasure (stationaryMarkedBlockMeasure β top r k))
    (hMarkov : ProbabilityTheory.IsMarkovKernel (vacuumSlabKernel β top r)) :
    ((stationaryMarkedBlockMeasure β top r k).compProd
      ((vacuumSlabKernel β top r).comap
        (fun q : VisibleWilsonBlock S N k => q.1 (Fin.last k))
        ((measurable_pi_apply (Fin.last k)).comp measurable_fst))).map
      (appendMarkedBlock Cfg Gg k) =
      stationaryMarkedBlockMeasure β top r (k + 1) := by
  have : IsProbabilityMeasure (stationaryMarkedBlockMeasure β top r k) := hProb
  have : ProbabilityTheory.IsMarkovKernel (vacuumSlabKernel β top r) := hMarkov
  have hSFinM : SFinite ((visibleWilsonBlockHaar S N k).withDensity
      (fun q => ENNReal.ofReal (stationaryMarkedBlockDensity β top r k q))) := by
    change SFinite (stationaryMarkedBlockMeasure β top r k)
    infer_instance
  have hLastMeas : Measurable (fun q : VisibleWilsonBlock S N k => q.1 (Fin.last k)) :=
    (measurable_pi_apply (Fin.last k)).comp measurable_fst
  have hF : Measurable (fun q : VisibleWilsonBlock S N k =>
      ENNReal.ofReal (stationaryMarkedBlockDensity β top r k q)) :=
    (ENNReal.continuous_ofReal.comp
      (continuous_stationaryMarkedBlockDensity (S := S) (N := N) β top r k)).measurable
  have hDMeas : Measurable (fun p : Cfg × (Cfg × Gg) => vacuumSlabDensity β top r p.1 p.2) :=
    (continuous_vacuumSlabDensity (S := S) (N := N) β top r htop hr).measurable
  have hG : Measurable (Function.uncurry fun (q : VisibleWilsonBlock S N k) (z : Cfg × Gg) =>
      ENNReal.ofReal (vacuumSlabDensity β top r (q.1 (Fin.last k)) z)) := by
    have hEq : (Function.uncurry fun (q : VisibleWilsonBlock S N k) (z : Cfg × Gg) =>
        ENNReal.ofReal (vacuumSlabDensity β top r (q.1 (Fin.last k)) z)) =
        (fun p : (VisibleWilsonBlock S N k) × (Cfg × Gg) =>
          ENNReal.ofReal (vacuumSlabDensity β top r (p.1.1 (Fin.last k)) p.2)) := by
      funext ⟨q, z⟩; rfl
    rw [hEq]
    have hPair : Measurable (fun p : (VisibleWilsonBlock S N k) × (Cfg × Gg) =>
        (p.1.1 (Fin.last k), p.2)) :=
      (hLastMeas.comp (measurable_fst (α := VisibleWilsonBlock S N k) (β := Cfg × Gg))).prodMk
        (measurable_snd (α := VisibleWilsonBlock S N k) (β := Cfg × Gg))
    have hCompM := ENNReal.continuous_ofReal.measurable.comp (hDMeas.comp hPair)
    exact hCompM
  have hComp := @compProd_withDensity_eq_prod_withDensity
    (VisibleWilsonBlock S N k) (Cfg × Gg) _ _
    (visibleWilsonBlockHaar S N k) _ (Measure.prod μs νg) _
    (fun q => ENNReal.ofReal (stationaryMarkedBlockDensity β top r k q)) hF
    (fun q z => ENNReal.ofReal (vacuumSlabDensity β top r (q.1 (Fin.last k)) z)) hG
    ((vacuumSlabKernel β top r).comap (fun q => q.1 (Fin.last k)) hLastMeas)
    inferInstance
    (fun q => by
      rw [ProbabilityTheory.Kernel.comap_apply,
        vacuumSlabKernel_apply β top r htop hr (q.1 (Fin.last k))])
    hSFinM
  exact (congrArg (Measure.map (appendMarkedBlock Cfg Gg k)) hComp).trans
    (stationaryMarkedBlock_append_density β top htop r hr k)

/-- Extending the stationary `k`-block law by `vacuumSlabKernel` from its
last spatial slice produces the stationary `(k + 1)`-block law. -/
theorem stationaryMarkedBlock_compProd_vacuumSlabKernel {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r)) (hNorm : ‖ω‖ = 1)
    (hω : A β ω = (‖A β‖ : ℂ) • ω) (k : ℕ) :
    ((stationaryMarkedBlockMeasure β ‖A β‖ r k).compProd
      ((vacuumSlabKernel β ‖A β‖ r).comap
        (fun q : VisibleWilsonBlock S N k => q.1 (Fin.last k))
        ((measurable_pi_apply (Fin.last k)).comp measurable_fst))).map
      (appendMarkedBlock Cfg Gg k) =
      stationaryMarkedBlockMeasure β ‖A β‖ r (k + 1) :=
  stationaryMarkedBlock_compProd_vacuumSlabKernel_of_top β ‖A β‖
    ((norm_pos_iff (a := (A β : H →L[ℂ] H))).mpr (spatialPhysicalWilsonTransfer_ne_zero hβ))
    r hr k
    (actualStationaryMarkedBlock_isProbability hβ ω r hr hRep hNorm hω k)
    (vacuumSlabKernel_isMarkov hβ ω r hr hRep hω)

/-- Reading the endpoints and mark `(U₀, (U₁, W₀))` of the one-step
stationary block law recovers `vacuumWilsonEdgeLaw`. -/
theorem stationaryMarkedBlock_one_map_eq_edgeLaw {β : ℝ} (hβ : 0 ≤ β)
    (ω : H) (r : C(Cfg, ℝ)) (hr : ∀ U, 0 < r U)
    (hRep : ω.1 = sliceToLp (realSlice r))
    (hω : A β ω = (‖A β‖ : ℂ) • ω) :
    (stationaryMarkedBlockMeasure β ‖A β‖ r 1).map
      (fun q : VisibleWilsonBlock S N 1 => (q.1 0, (q.1 1, q.2 0))) =
      vacuumWilsonEdgeLaw β ‖A β‖ r := by
  let f : VisibleWilsonBlock S N 1 → Cfg × (Cfg × Gg) := fun q => (q.1 0, (q.1 1, q.2 0))
  let e1 : (Fin 2 → Cfg) ≃ᵐ Cfg × Cfg :=
    (MeasurableEquiv.piFinTwo (fun _ => Cfg))
  let e2 : (Fin 1 → Gg) ≃ᵐ Gg :=
    (MeasurableEquiv.funUnique (Fin 1) Gg)
  have hPres1 : MeasurePreserving e1 (Measure.pi fun _ : Fin 2 => μs) (Measure.prod μs μs) :=
    measurePreserving_piFinTwo (fun _ : Fin 2 => μs)
  have hPres2 : MeasurePreserving e2 (Measure.pi fun _ : Fin 1 => νg) νg :=
    measurePreserving_funUnique νg (Fin 1)
  have hPres : MeasurePreserving f (visibleWilsonBlockHaar S N 1)
      (Measure.prod μs (Measure.prod μs νg)) := by
    have hComp : f = (MeasurableEquiv.prodAssoc : (Cfg × Cfg) × Gg ≃ᵐ Cfg × (Cfg × Gg)) ∘
        (e1.prodCongr e2) := by
      funext q; rfl
    rw [hComp]
    exact (measurePreserving_prodAssoc μs μs νg).comp (hPres1.prod hPres2)
  let d : Cfg × (Cfg × Gg) → ℝ≥0∞ := fun z =>
    ENNReal.ofReal (r z.1 * r z.2.1 * slabWilsonWeight β z.1 z.2.1 z.2.2 / ‖A β‖)
  have hd : Measurable d :=
    (ENNReal.continuous_ofReal.comp
      ((((r.continuous.comp continuous_fst).mul (r.continuous.comp continuous_snd.fst)).mul
        (continuous_unaveragedSlab β)).div_const _)).measurable
  have hEq : (fun q : VisibleWilsonBlock S N 1 =>
      ENNReal.ofReal (stationaryMarkedBlockDensity β ‖A β‖ r 1 q)) = d ∘ f := by
    funext q
    change ENNReal.ofReal (stationaryMarkedBlockDensity β ‖A β‖ r 1 q) =
      ENNReal.ofReal (r (q.1 0) * r (q.1 1) * slabWilsonWeight β (q.1 0) (q.1 1) (q.2 0) / ‖A β‖)
    congr 1
    unfold stationaryMarkedBlockDensity visibleWilsonBlockWeight
    rw [Fin.prod_univ_one, pow_one]
    have h0 : ((0 : Fin 1).castSucc : Fin 2) = 0 := rfl
    have h1 : ((0 : Fin 1).succ : Fin 2) = 1 := rfl
    have hlast : (Fin.last 1 : Fin 2) = 1 := rfl
    rw [h0, h1, hlast]
    ring
  rw [vacuumWilsonEdgeLaw_density hβ ω r hr hRep hω, stationaryMarkedBlockMeasure, hEq]
  exact (measurePreserving_withDensity_pullback hPres hd).map_eq

end WilsonStationaryBlocks

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
