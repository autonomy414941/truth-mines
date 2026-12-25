module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonClosingTailKernel
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPeriodicPartition
public import TruthMines.Core.MeasureTheory.GaugeTheory.FiniteVolumeWilsonMeasure

/-!
# Exact finite-period Wilson measures on marked time blocks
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

section PeriodicCut

variable {X : Type*} [MeasurableSpace X]

private def periodicCutIndex (a b T : ℕ) (h : a + b = T) [NeZero T] :
    Fin a ⊕ Fin b ≃ ZMod T :=
  finSumFinEquiv.trans ((finCongr h).trans (ZMod.finEquiv T).toEquiv)

/-- Split canonical time coordinates at a fixed index, without
renormalizing their independent reference Haar measures. -/
@[no_expose] def periodicCut (X : Type*) [MeasurableSpace X]
    (a b T : ℕ) (h : a + b = T) [NeZero T] :
    (ZMod T → X) ≃ᵐ (Fin a → X) × (Fin b → X) :=
  (MeasurableEquiv.piCongrLeft (fun _ : ZMod T => X) (periodicCutIndex a b T h)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ => X))

theorem periodicCut_preserves_pi (μ : Measure X) [SigmaFinite μ]
    (a b T : ℕ) (h : a + b = T) [NeZero T] :
    MeasurePreserving (periodicCut X a b T h) (Measure.pi fun _ : ZMod T => μ)
      ((Measure.pi fun _ : Fin a => μ).prod (Measure.pi fun _ : Fin b => μ)) := by
  unfold periodicCut
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin a ⊕ Fin b => μ)).comp
    (measurePreserving_piCongrLeft (fun _ : ZMod T => μ) (periodicCutIndex a b T h)).symm

theorem periodicCut_fst (a b T : ℕ) (h : a + b = T) [NeZero T]
    (x : ZMod T → X) (i : Fin a) :
    (periodicCut X a b T h x).1 i =
      x (ZMod.finEquiv T (finCongr h (i.castAdd b))) := by
  unfold periodicCut periodicCutIndex
  rfl

theorem periodicCut_snd (a b T : ℕ) (h : a + b = T) [NeZero T]
    (x : ZMod T → X) (i : Fin b) :
    (periodicCut X a b T h x).2 i =
      x (ZMod.finEquiv T (finCongr h (i.natAdd a))) := by
  unfold periodicCut periodicCutIndex
  rfl

private theorem finEquiv_apply_natCast {T : ℕ} [NeZero T] (i : Fin T) :
    ZMod.finEquiv T i = (i.val : ZMod T) := by
  apply ZMod.val_injective T
  rw [ZMod.val_natCast_of_lt i.isLt]
  cases T with
  | zero => exact (Fin.elim0 i)
  | succ T => rfl

theorem periodicCut_fst_nat (a b T : ℕ) (h : a + b = T) [NeZero T]
    (x : ZMod T → X) (i : Fin a) :
    (periodicCut X a b T h x).1 i = x (i.val : ZMod T) := by
  rw [periodicCut_fst, finEquiv_apply_natCast]
  rfl

theorem periodicCut_snd_nat (a b T : ℕ) (h : a + b = T) [NeZero T]
    (x : ZMod T → X) (i : Fin b) :
    (periodicCut X a b T h x).2 i = x ((a + i.val : ℕ) : ZMod T) := by
  rw [periodicCut_snd, finEquiv_apply_natCast]
  rfl

end PeriodicCut

section ExactCycle

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

abbrev blockPeriod (k n : ℕ) := k + (n + 2)

instance blockPeriod_neZero (k n : ℕ) : NeZero (blockPeriod k n) := ⟨by unfold blockPeriod; omega⟩

private def visibleSpatial {k n : ℕ} (x : ZMod (blockPeriod k n) → X) :
    Fin (k+1) → X :=
  (periodicCut X (k+1) (n+1) (blockPeriod k n) (by unfold blockPeriod; omega) x).1

private def interiorSpatial {k n : ℕ} (x : ZMod (blockPeriod k n) → X) :
    Fin (n+1) → X :=
  (periodicCut X (k+1) (n+1) (blockPeriod k n) (by unfold blockPeriod; omega) x).2

private def visibleTemporal {k n : ℕ} (w : ZMod (blockPeriod k n) → Y) :
    Fin k → Y := (periodicCut Y k (n+2) (blockPeriod k n) rfl w).1

private def closingTemporal {k n : ℕ} (w : ZMod (blockPeriod k n) → Y) :
    Fin (n+2) → Y := (periodicCut Y k (n+2) (blockPeriod k n) rfl w).2

private def closingPath {k n : ℕ} (visible : Fin (k+1) → X) (inside : Fin (n+1) → X) :
    Fin (n+3) → X :=
  Fin.cons (visible (Fin.last k)) (Fin.snoc inside (visible 0))

private theorem closingPath_eval {k n : ℕ} (x : ZMod (blockPeriod k n) → X)
    (i : Fin (n+3)) :
    closingPath (visibleSpatial x) (interiorSpatial x) i =
      x ((k + i.val : ℕ) : ZMod (blockPeriod k n)) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [closingPath, visibleSpatial, periodicCut_fst_nat]
  · refine Fin.lastCases ?_ (fun l => ?_) j
    · simp [closingPath, visibleSpatial, periodicCut_fst_nat, blockPeriod, Nat.add_assoc]
    · simp only [closingPath, Fin.cons_succ, Fin.snoc_castSucc, interiorSpatial,
        periodicCut_snd_nat, Fin.val_succ, Fin.val_castSucc]
      congr 2
      omega

private theorem cutIndex_inl {k n : ℕ} (i : Fin k) :
    periodicCutIndex k (n+2) (blockPeriod k n) rfl (.inl i) =
      (i.val : ZMod (blockPeriod k n)) := by
  change ZMod.finEquiv (blockPeriod k n) (finCongr rfl (i.castAdd (n+2))) = _
  rw [finEquiv_apply_natCast]
  rfl

private theorem cutIndex_inr {k n : ℕ} (i : Fin (n+2)) :
    periodicCutIndex k (n+2) (blockPeriod k n) rfl (.inr i) =
      ((k+i.val : ℕ) : ZMod (blockPeriod k n)) := by
  change ZMod.finEquiv (blockPeriod k n) (finCongr rfl (i.natAdd k)) = _
  rw [finEquiv_apply_natCast]
  rfl

/-- Exact separation into an observed open block and its remaining
oriented closing path. The first interior slice follows the last visible
slice and the last unobserved step really returns to time zero. -/
private theorem periodic_cycle_eq_visible_mul_closing {R : Type*} [CommMonoid R]
    {k n : ℕ} (x : ZMod (blockPeriod k n) → X) (w : ZMod (blockPeriod k n) → Y)
    (W : X → X → Y → R) :
    (∏ t : ZMod (blockPeriod k n), W (x t) (x (t+1)) (w t)) =
      (∏ i : Fin k, W (visibleSpatial x i.castSucc) (visibleSpatial x i.succ)
        (visibleTemporal w i)) *
      (∏ j : Fin (n+2),
        let q := closingPath (visibleSpatial x) (interiorSpatial x)
        W (q j.castSucc) (q j.succ) (closingTemporal w j)) := by
  let e := periodicCutIndex k (n+2) (blockPeriod k n) rfl
  have h : (∏ t : ZMod (blockPeriod k n), W (x t) (x (t+1)) (w t)) =
      ∏ s : Fin k ⊕ Fin (n+2), W (x (e s)) (x (e s+1)) (w (e s)) :=
    (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  rw [h, Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    simp only [e, cutIndex_inl, visibleSpatial, visibleTemporal, periodicCut_fst_nat,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
  · apply Finset.prod_congr rfl
    intro j _
    change W (x (e (.inr j))) (x (e (.inr j) + 1)) (w (e (.inr j))) =
      W (closingPath (visibleSpatial x) (interiorSpatial x) j.castSucc)
        (closingPath (visibleSpatial x) (interiorSpatial x) j.succ) (closingTemporal w j)
    simp only [e, cutIndex_inr, closingPath_eval, closingTemporal, periodicCut_snd_nat,
      Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_assoc]

end ExactCycle

section Reorder
variable {X₁ X₂ X₃ X₄ : Type*}
  [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace X₃] [MeasurableSpace X₄]

/-- Gather the two retained coordinates and the two integrated-out
coordinates without modifying any of their product reference measures. -/
@[no_expose] def reorderFour : ((X₁ × X₂) × (X₃ × X₄)) ≃ᵐ ((X₁ × X₃) × (X₂ × X₄)) :=
  MeasurableEquiv.prodAssoc.trans <| (MeasurableEquiv.refl X₁).prodCongr
    (MeasurableEquiv.prodAssoc.symm.trans <| MeasurableEquiv.prodComm.prodCongr
      (MeasurableEquiv.refl X₄) |>.trans MeasurableEquiv.prodAssoc) |>.trans
        MeasurableEquiv.prodAssoc.symm

theorem reorderFour_apply (z : (X₁ × X₂) × (X₃ × X₄)) :
    reorderFour z = ((z.1.1,z.2.1),(z.1.2,z.2.2)) := by
  unfold reorderFour
  rfl

theorem measurePreserving_reorderFour (μa : Measure X₁) (μb : Measure X₂)
    (μc : Measure X₃) (μd : Measure X₄)
    [SFinite μa] [SFinite μb] [SFinite μc] [SFinite μd] :
    MeasurePreserving reorderFour ((μa.prod μb).prod (μc.prod μd))
      ((μa.prod μc).prod (μb.prod μd)) := by
  have hBC : MeasurePreserving (Prod.swap : X₂ × X₃ → X₃ × X₂) (μb.prod μc) (μc.prod μb) :=
    Measure.measurePreserving_swap
  have hMid := (measurePreserving_prodAssoc μc μb μd).comp <|
    (hBC.prod (MeasurePreserving.id μd)).comp (measurePreserving_prodAssoc μb μc μd).symm
  exact (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm.comp <|
    ((MeasurePreserving.id μa).prod hMid).comp (measurePreserving_prodAssoc μa μb (μc.prod μd))


end Reorder

section ProductMarginal

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Integrate out the second block of a product reference measure,
retaining the exact density in the first block. -/
theorem map_fst_withDensity_prod_eq (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (f : X × Y → ℝ≥0∞) (hf : Measurable f) :
    ((μ.prod ν).withDensity f).map Prod.fst =
      μ.withDensity (fun x => ∫⁻ y, f (x,y) ∂ν) := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, withDensity_apply _ (measurable_fst hs),
    withDensity_apply _ hs, ← lintegral_indicator (measurable_fst hs), ← lintegral_indicator hs,
    lintegral_prod _ (hf.indicator (measurable_fst hs)).aemeasurable]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s
  · simp [hx, Set.indicator_of_mem]
  · simp [hx, Set.indicator_of_notMem]


end ProductMarginal

section ActualWilsonBlock

/-- Consecutive original spatial fields and the actual time-oriented
vertex links between them. -/
abbrev VisibleWilsonBlock (S : Fin 3 → ℕ) (N k : ℕ) :=
  (Fin (k+1) → SliceSpace S N) × (Fin k → SliceGaugeGroup (S := S) (N := N))

/-- The unobserved internal spatial slices and their temporal vertex fields. -/
abbrev WilsonClosingBlock (S : Fin 3 → ℕ) (N n : ℕ) :=
  (Fin (n+1) → SliceSpace S N) × (Fin (n+2) → SliceGaugeGroup (S := S) (N := N))

private abbrev PeriodicWilsonFields (S : Fin 3 → ℕ) (N T : ℕ) :=
  (ZMod T → SliceGaugeGroup (S := S) (N := N)) × (ZMod T → SliceSpace S N)

private instance visibleWilsonLayoutNeZero (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (T : ℕ) [NeZero T] (i : Fin 4) : NeZero ((Fin.cons T S : Fin 4 → ℕ) i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change NeZero T
    infer_instance
  · change NeZero (S j)
    infer_instance

/-- All extents of a fixed-spatial periodic block layout are positive. -/
theorem periodicConsLengths_positive (S : Fin 3 → ℕ) [∀ j, NeZero (S j)]
    (T : ℕ) [NeZero T] : ∀ i, NeZero ((Fin.cons T S : Fin 4 → ℕ) i) :=
  visibleWilsonLayoutNeZero S T

/-- Head coordinates read from the original Wilson configuration. -/
def periodicVisibleWilsonBlock {k n : ℕ}
    (U : GaugeConfig N (Fin.cons (blockPeriod k n) S)) : VisibleWilsonBlock S N k :=
  (fun i => spatialSliceAt U (i.val : ZMod (blockPeriod k n)),
    fun j => temporalVertexFieldAt U (j.val : ZMod (blockPeriod k n)))

omit [∀ (j : Fin 3), NeZero (S j)] in
theorem continuous_periodicVisibleWilsonBlock {k n : ℕ} :
    Continuous (periodicVisibleWilsonBlock (S := S) (N := N) (k := k) (n := n)) :=
  (continuous_pi fun (i : Fin (k+1)) => continuous_spatialSliceAt (N := N)
    (L := Fin.cons (blockPeriod k n) S) (i.val : ZMod (blockPeriod k n))).prodMk
    (continuous_pi fun (j : Fin k) => continuous_temporalVertexFieldAt (N := N)
      (L := Fin.cons (blockPeriod k n) S) (j.val : ZMod (blockPeriod k n)))

/-- The reference Haar probability on the actual head variables. -/
def visibleWilsonBlockHaar (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N k : ℕ) :
    Measure (VisibleWilsonBlock S N k) :=
  (Measure.pi fun _ : Fin (k+1) => sunProductHaar N (SliceLink S)).prod
    (Measure.pi fun _ : Fin k => vertexHaar S N)

instance visibleWilsonBlockHaar_isProbability (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N k : ℕ) :
    IsProbabilityMeasure (visibleWilsonBlockHaar S N k) := by
  unfold visibleWilsonBlockHaar
  infer_instance

private def wilsonClosingBlockHaar (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N n : ℕ) :
    Measure (WilsonClosingBlock S N n) :=
  (Measure.pi fun _ : Fin (n+1) => sunProductHaar N (SliceLink S)).prod
    (Measure.pi fun _ : Fin (n+2) => vertexHaar S N)

private instance (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N n : ℕ) :
    IsProbabilityMeasure (wilsonClosingBlockHaar S N n) := by
  unfold wilsonClosingBlockHaar
  infer_instance

private def wilsonVisibleCut (S : Fin 3 → ℕ) [∀ j, NeZero (S j)] (N k n : ℕ) :
    PeriodicWilsonFields S N (blockPeriod k n) ≃ᵐ
      VisibleWilsonBlock S N k × WilsonClosingBlock S N n :=
  MeasurableEquiv.prodComm.trans <|
    ((periodicCut (SliceSpace S N) (k+1) (n+1) (blockPeriod k n)
      (by unfold blockPeriod; omega)).prodCongr
        (periodicCut (SliceGaugeGroup (S := S) (N := N)) k (n+2) (blockPeriod k n) rfl)).trans
      reorderFour

private theorem wilsonVisibleCut_apply {k n : ℕ} (z : PeriodicWilsonFields S N (blockPeriod k n)) :
    wilsonVisibleCut S N k n z =
      ((visibleSpatial z.2,visibleTemporal z.1),(interiorSpatial z.2,closingTemporal z.1)) := by
  unfold wilsonVisibleCut
  rw [MeasurableEquiv.trans_apply, MeasurableEquiv.trans_apply, reorderFour_apply]
  rfl

private theorem measurePreserving_wilsonVisibleCut (k n : ℕ) :
    MeasurePreserving (wilsonVisibleCut S N k n)
      ((Measure.pi fun _ : ZMod (blockPeriod k n) => νg).prod
        (Measure.pi fun _ : ZMod (blockPeriod k n) => μs))
      ((visibleWilsonBlockHaar S N k).prod (wilsonClosingBlockHaar S N n)) := by
  have hv := periodicCut_preserves_pi μs (k+1) (n+1) (blockPeriod k n)
    (by unfold blockPeriod; omega)
  have hw := periodicCut_preserves_pi νg k (n+2) (blockPeriod k n) rfl
  have hSwap : MeasurePreserving Prod.swap
      ((Measure.pi fun _ : ZMod (blockPeriod k n) => νg).prod
        (Measure.pi fun _ : ZMod (blockPeriod k n) => μs))
      ((Measure.pi fun _ : ZMod (blockPeriod k n) => μs).prod
        (Measure.pi fun _ : ZMod (blockPeriod k n) => νg)) := Measure.measurePreserving_swap
  exact (measurePreserving_reorderFour (Measure.pi fun _ : Fin (k+1) => μs)
    (Measure.pi fun _ : Fin (n+1) => μs) (Measure.pi fun _ : Fin k => νg)
    (Measure.pi fun _ : Fin (n+2) => νg)).comp ((hv.prod hw).comp hSwap)

/-- Boltzmann factors for every marked slab in the observed block. -/
def visibleWilsonBlockWeight (β : ℝ) {k : ℕ} (z : VisibleWilsonBlock S N k) : ℝ :=
  ∏ i : Fin k, slabWilsonWeight β (z.1 i.castSucc) (z.1 i.succ) (z.2 i)

private theorem continuous_markedVisibleWeight {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (W : C(X × (X × Y), ℝ)) (k : ℕ) :
    Continuous (fun z : (Fin (k+1) → X) × (Fin k → Y) =>
      ∏ i : Fin k, W (z.1 i.castSucc,z.1 i.succ,z.2 i)) := by
  refine continuous_finsetProd _ fun i _ => ?_
  exact W.continuous.comp (((continuous_apply i.castSucc).comp continuous_fst).prodMk
    (((continuous_apply i.succ).comp continuous_fst).prodMk
      ((continuous_apply i).comp continuous_snd)))

theorem continuous_visibleWilsonBlockWeight (β : ℝ) (k : ℕ) :
    Continuous (visibleWilsonBlockWeight (S := S) (N := N) β (k := k)) := by
  unfold visibleWilsonBlockWeight
  exact continuous_markedVisibleWeight (markedWilsonSlab β) k

private theorem originalWeight_eq_visible_cut {k n : ℕ} (β : ℝ)
    (z : PeriodicWilsonFields S N (blockPeriod k n)) :
    let q := wilsonVisibleCut S N k n z
    (∏ t : ZMod (blockPeriod k n), slabWilsonWeight β (z.2 t) (z.2 (t+1)) (z.1 t)) =
      visibleWilsonBlockWeight β q.1 *
        rawClosingTailWeight β (q.1.1 (Fin.last k)) (q.1.1 0) n q.2 := by
  dsimp only
  rw [wilsonVisibleCut_apply]
  simpa only [visibleWilsonBlockWeight, rawClosingTailWeight_apply, closingPath,
    Fin.cons_snoc_eq_snoc_cons] using periodic_cycle_eq_visible_mul_closing
      (k := k) (n := n) z.2 z.1 (slabWilsonWeight (S := S) (N := N) β)



/-- A measure-preserving equivalence transports a pulled-back density. -/
theorem map_weighted_from_equiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν)
    (d : Y → ℝ≥0∞) : (μ.withDensity (d ∘ e)).map e = ν.withDensity d := by
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (e.measurable hs), ← lintegral_indicator hs]
  refine Eq.trans ?_ (he.lintegral_comp_emb e.measurableEmbedding (s.indicator d))
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ s <;> simp [hx]

/-- The unaveraged closing weight is nonnegative. -/
theorem rawClosingTailWeight_nonneg (β : ℝ) (U V : Cfg) (n : ℕ)
    (z : WilsonClosingBlock S N n) : 0 ≤ rawClosingTailWeight β U V n z := by
  rw [rawClosingTailWeight_apply]
  refine Finset.prod_nonneg fun i hi => ?_
  exact (slabWilsonWeight_pos β _ _ _).le

/-- The retained original Wilson slab product is nonnegative. -/
theorem visibleWilsonBlockWeight_nonneg (β : ℝ) (k : ℕ) (q : VisibleWilsonBlock S N k) :
    0 ≤ visibleWilsonBlockWeight β q := by
  exact Finset.prod_nonneg fun i hi => (slabWilsonWeight_pos β _ _ _).le

private theorem lintegral_ofReal_mul_div_of_integrable {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (f : X → ℝ) (hf : Integrable f μ) (hp : ∀ x, 0 ≤ f x)
    (b Z : ℝ) (hb : 0 ≤ b) (hZ : 0 ≤ Z) :
    (∫⁻ x, ENNReal.ofReal ((b * f x) / Z) ∂μ) =
      ENNReal.ofReal ((b * (∫ x, f x ∂μ)) / Z) := by
  have hI : Integrable (fun z => (b * f z) / Z) μ := (hf.const_mul b).div_const Z
  have hPos : ∀ z, 0 ≤ (b * f z) / Z := fun z => div_nonneg (mul_nonneg hb (hp z)) hZ
  rw [← ofReal_integral_eq_lintegral_ofReal hI (Eventually.of_forall hPos),
    integral_div Z, integral_const_mul]

private theorem integrate_rawClosing_density {β : ℝ} (hβ : 0 ≤ β) (U V : Cfg) (n : ℕ)
    (b Z : ℝ) (hb : 0 ≤ b) (hZ : 0 ≤ Z) :
    (∫⁻ z, ENNReal.ofReal ((b * rawClosingTailWeight β U V n z) / Z)
      ∂(wilsonClosingBlockHaar S N n)) =
      ENNReal.ofReal ((b * (vacuumOperatorKernel β (A β ^ n) (U,V)).re) / Z) := by
  have hI : Integrable (rawClosingTailWeight β U V n) (wilsonClosingBlockHaar S N n) := by
    exact integrable_rawClosingTailWeight β U V n
  have hRe : (∫ z, rawClosingTailWeight β U V n z ∂(wilsonClosingBlockHaar S N n)) =
      (vacuumOperatorKernel β (A β ^ n) (U,V)).re :=
    congrArg Complex.re (integral_rawClosingTailWeight_eq_physical hβ U V n)
  rw [lintegral_ofReal_mul_div_of_integrable _ hI (rawClosingTailWeight_nonneg β U V n) b Z hb hZ,
    hRe]

set_option maxHeartbeats 650000 in
/-- The exact Borel pushforward of the actual finite periodic Wilson
measure onto its observed spatial fields and oriented temporal links.
There is no continuity or gauge-invariance restriction on the events
to which this measure identity applies. -/
theorem map_periodicVisibleWilsonBlock_eq_withDensity {β : ℝ} (hβ : 0 ≤ β)
    (k n : ℕ) [∀ i, NeZero ((Fin.cons (blockPeriod k n) S : Fin 4 → ℕ) i)] :
    (wilsonMeasure N (Fin.cons (blockPeriod k n) S) β).map
        (periodicVisibleWilsonBlock (k := k) (n := n)) =
      (visibleWilsonBlockHaar S N k).withDensity
        (fun q => ENNReal.ofReal (visibleWilsonBlockWeight β q *
          (vacuumOperatorKernel β (A β ^ n) (q.1 (Fin.last k),q.1 0)).re /
            partitionFunction N (Fin.cons (blockPeriod k n) S) β)) := by
  let T := blockPeriod k n
  let L : Fin 4 → ℕ := Fin.cons T S
  let _ : NeZero T := blockPeriod_neZero k n
  let P := VisibleWilsonBlock S N k
  let B := WilsonClosingBlock S N n
  let e : GaugeConfig N L ≃ᵐ P × B :=
    (originalTemporalSpatialEquiv N T S).trans (wilsonVisibleCut S N k n)
  let Z := partitionFunction N L β
  let D (z : P × B) :=
    ENNReal.ofReal (visibleWilsonBlockWeight β z.1 *
      rawClosingTailWeight β (z.1.1 (Fin.last k)) (z.1.1 0) n z.2 / Z)
  have he : MeasurePreserving e (configHaar N L)
      ((visibleWilsonBlockHaar S N k).prod (wilsonClosingBlockHaar S N n)) :=
    (measurePreserving_wilsonVisibleCut (S := S) (N := N) k n).comp
      (measurePreserving_originalTemporalSpatialEquiv (N := N) (S := S) (T := T))
  have hW (U : GaugeConfig N L) : wilsonDensityENN N L β U = D (e U) := by
    let q := originalTemporalSpatialEquiv N T S U
    have hh := originalWeight_eq_visible_cut (k := k) (n := n) β q
    change ENNReal.ofReal (boltzmannWeight β U / Z) = ENNReal.ofReal
      (visibleWilsonBlockWeight β (wilsonVisibleCut S N k n q).1 *
        rawClosingTailWeight β ((wilsonVisibleCut S N k n q).1.1 (Fin.last k))
          ((wilsonVisibleCut S N k n q).1.1 0) n (wilsonVisibleCut S N k n q).2 / Z)
    rw [← hh]
    dsimp only [q]
    rw [originalTemporalSpatialEquiv_apply,
      boltzmannWeight_eq_temporalSpatial_product (N := N) (S := S) (T := T) β U]
  have hM : Measurable D := by
    have hEq : D = wilsonDensityENN N L β ∘ e.symm := by
      funext z
      exact ((hW (e.symm z)).trans (congrArg D (e.apply_symm_apply z))).symm
    rw [hEq]
    have hOrig : Measurable (wilsonDensityENN N L β) :=
      (ENNReal.continuous_ofReal.comp ((continuous_boltzmannWeight β).div_const _)).measurable
    exact hOrig.comp e.symm.measurable
  have hProj : periodicVisibleWilsonBlock (S := S) (N := N) (k := k) (n := n) = Prod.fst ∘ e := by
    funext U
    change _ = (wilsonVisibleCut S N k n (originalTemporalSpatialEquiv N T S U)).1
    rw [wilsonVisibleCut_apply, originalTemporalSpatialEquiv_apply]
    apply Prod.ext
    · funext i
      change spatialSliceAt U (i.val : ZMod T) =
        (periodicCut Cfg (k+1) (n+1) T (by unfold T blockPeriod; omega)
          (fun t => spatialSliceAt U t)).1 i
      exact (periodicCut_fst_nat _ _ _ _ _ _).symm
    · funext i
      change temporalVertexFieldAt U (i.val : ZMod T) =
        (periodicCut Gg k (n+2) T rfl (fun t => temporalVertexFieldAt U t)).1 i
      exact (periodicCut_fst_nat _ _ _ _ _ _).symm
  have hDorig : wilsonDensityENN N L β = D ∘ e := funext hW
  rw [hProj, ← Measure.map_map measurable_fst e.measurable, wilsonMeasure]
  change Measure.map Prod.fst (Measure.map e
    ((configHaar N L).withDensity (wilsonDensityENN N L β))) = _
  rw [hDorig, map_weighted_from_equiv e he D, map_fst_withDensity_prod_eq _ _ D hM]
  congr 1
  funext q
  exact integrate_rawClosing_density hβ (q.1 (Fin.last k)) (q.1 0) n
    (visibleWilsonBlockWeight β q) Z (visibleWilsonBlockWeight_nonneg β k q)
    (partitionFunction_pos N L β).le

end ActualWilsonBlock

end
end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonTransfer.FixedSpatialVacuum
