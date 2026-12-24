module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TimeZeroAlgebra
public import TruthMines.Core.MeasureTheory.GaugeTheory.SpacetimeTranslation
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerWeakCompactness
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Positive-time Schwartz samples of the existing lattice boundary fields

Spatial coordinates use lattice cells, while time is interpolated linearly.
This makes site reflection and whole-step translations exact even at grid points.
A genuine ordered Schwartz word can be cut in time and placed in the existing
future-observable submodule, without making a spatial compact-support assumption.
The uncut reflected product is recovered by Fubini and uniform tail control.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Filter Set
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open scoped SchwartzMap Topology ENNReal NNReal

namespace TruthMines.Core.MeasureTheory.GaugeTheory

noncomputable section

private noncomputable def timeInterpolation (a : ℤ → ℝ) (t : ℝ) : ℝ :=
  let k := ⌊t⌋
  let d := t - (k : ℝ)
  (1 - d) * a k + d * a (k + 1)

private theorem timeInterpolation_add_int (a : ℤ → ℝ) (t : ℝ) (k : ℤ) :
    timeInterpolation a (t + k) = timeInterpolation (fun m => a (m + k)) t := by
  have hd : t + (k : ℝ) - (↑(⌊t⌋ + k) : ℝ) = t - ↑⌊t⌋ := by push_cast; ring
  simp only [timeInterpolation, Int.floor_add_intCast, hd]
  rw [show ⌊t⌋ + k + 1 = ⌊t⌋ + 1 + k by omega]

private theorem timeInterpolation_neg (a : ℤ → ℝ) (t : ℝ) :
    timeInterpolation a (-t) = timeInterpolation (fun m => a (-m)) t := by
  let k : ℤ := ⌊t⌋
  change
    (1 - (-t - ↑⌊-t⌋)) * a ⌊-t⌋ + (-t - ↑⌊-t⌋) * a (⌊-t⌋ + 1) =
      (1 - (t - (k : ℝ))) * a (-k) + (t - (k : ℝ)) * a (-(k + 1))
  by_cases ht : t = (k : ℝ)
  · have hk : ⌊-t⌋ = -k := by rw [ht, ← Int.cast_neg, Int.floor_intCast]
    rw [hk, ht]
    push_cast
    ring
  · have hlo : (k : ℝ) < t := lt_of_le_of_ne (Int.floor_le _) (Ne.symm ht)
    have hhi : t < (k : ℝ) + 1 := Int.lt_floor_add_one _
    have hk : ⌊-t⌋ = -k - 1 := by
      apply Int.floor_eq_iff.2
      push_cast
      constructor <;> linarith
    rw [hk, show -k - 1 + 1 = -k by omega, show -k - 1 = -(k + 1) by omega]
    push_cast
    ring

private theorem timeInterpolation_norm_le (a : ℤ → ℝ) (t B : ℝ)
    (h : ∀ j, ‖a j‖ ≤ B) : ‖timeInterpolation a t‖ ≤ B := by
  have h0 : 0 ≤ t - (↑⌊t⌋ : ℝ) := sub_nonneg.mpr (Int.floor_le t)
  have h1 : 0 ≤ 1 - (t - (↑⌊t⌋ : ℝ)) := by linarith [Int.lt_floor_add_one t]
  unfold timeInterpolation
  calc
    _ ≤ ‖(1 - (t - (↑⌊t⌋ : ℝ))) * a ⌊t⌋‖ + ‖(t - (↑⌊t⌋ : ℝ)) * a (⌊t⌋ + 1)‖ :=
      norm_add_le _ _
    _ ≤ (1 - (t - (↑⌊t⌋ : ℝ))) * B + (t - (↑⌊t⌋ : ℝ)) * B := by
      rw [norm_mul, norm_mul, Real.norm_of_nonneg h0, Real.norm_of_nonneg h1]
      exact add_le_add (mul_le_mul_of_nonneg_left (h _) h1) (mul_le_mul_of_nonneg_left (h _) h0)
    _ = B := by ring

private theorem timeInterpolation_eq_of_window
    {t : ℝ} {a b : ℤ → ℝ} {m : ℤ} (hl : 0 ≤ t) (hu : t ≤ m)
    (h : ∀ j : ℤ, 0 ≤ j → j ≤ m + 1 → a j = b j) :
    timeInterpolation a t = timeInterpolation b t := by
  have hl' : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr hl
  have hu' : ⌊t⌋ ≤ m := by simpa using Int.floor_mono hu
  simp only [timeInterpolation, h _ hl' (by omega), h (⌊t⌋+1) (by omega) (by omega)]


private theorem latticeTranslate_cons {G : Type*} (t : ℤ) (k : Fin 3 → ℤ) (u : LinkField G) :
    latticeTranslate (Fin.cons t k) u = translate t (latticeTranslate (spatialOffset k) u) := by
  funext e
  unfold latticeTranslate translate
  congr 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [timeSite]
  · simp [timeSite]

private noncomputable def spatialCell (a : ℝ) (x : Euclidean4) (k : Fin 3) : ℤ :=
  ⌊x k.succ / a⌋

/-- Linear time interpolation between adjacent real boundary values, in fixed spatial cells. -/
@[no_expose] noncomputable def boundaryInterpolate {G : Type*} [Group G] [TopologicalSpace G]
    (A : TimeZero.algebra G) (a : ℝ) (x : Euclidean4) (u : LinkField G) : ℝ :=
  timeInterpolation (fun k => (A.val (latticeTranslate (Fin.cons k (spatialCell a x)) u)).re)
    (x 0 / a)

/-- Evaluation uses the two adjacent true time-zero slice values, at the
spatial lattice cell of the given physical point. -/
theorem boundaryInterpolate_apply {G : Type*} [Group G] [TopologicalSpace G]
    (A : TimeZero.algebra G) (a : ℝ) (x : Euclidean4) (u : LinkField G) :
    boundaryInterpolate A a x u =
      let t : ℝ := x 0 / a
      let k : ℤ := ⌊t⌋
      let d : ℝ := t - (k : ℝ)
      let z : Fin 3 → ℤ := fun j => ⌊x j.succ / a⌋
      (1-d) * (A.val (latticeTranslate (Fin.cons k z) u)).re +
        d * (A.val (latticeTranslate (Fin.cons (k+1) z) u)).re := by rfl

private theorem boundaryInterpolate_gauge {G : Type*} [Group G] [TopologicalSpace G]
    (A : TimeZero.algebra G) (a : ℝ) (x : Euclidean4) (g : SiteZ4 → G) (u : LinkField G) :
    boundaryInterpolate A a x (gaugeTransformZ4 g u) = boundaryInterpolate A a x u := by
  unfold boundaryInterpolate
  congr 1
  funext k
  rw [latticeTranslate_gauge]
  exact congrArg Complex.re (A.property.1 _ _)

theorem boundaryInterpolate_reflection {G : Type*} [Group G] [TopologicalSpace G]
    (A : TimeZero.algebra G) (a : ℝ) (x : Euclidean4) (u : LinkField G) :
    boundaryInterpolate A a x (reflection u) = boundaryInterpolate A a (timeFlip x) u := by
  have hsp : spatialCell a (timeFlip x) = spatialCell a x := by
    funext i
    simp [spatialCell]
  simp only [boundaryInterpolate, hsp]
  have ht : (timeFlip x) 0 / a = -(x 0 / a) := by simp [timeFlip, neg_div]
  rw [ht, timeInterpolation_neg]
  congr 1
  funext k
  rw [latticeTranslate_cons, latticeTranslate_cons, spatialTranslate_reflection, translate_reflection,
    TimeZero.reflection_apply]

theorem boundaryInterpolate_translate {G : Type*} [Group G] [TopologicalSpace G]
    (A : TimeZero.algebra G) {a : ℝ} (ha : a ≠ 0) (x : Euclidean4)
    (k : SiteZ4) (u : LinkField G) :
    boundaryInterpolate A a (x + latticeDisplacement a k) u =
      boundaryInterpolate A a x (latticeTranslate k u) := by
  have hx (j : Fin 4) : (x + latticeDisplacement a k) j / a = x j / a + (k j : ℝ) := by
    change (x j + a * (k j : ℝ)) / a = _
    rw [add_div, mul_comm a, mul_div_cancel_right₀ _ ha]
  have hsp : spatialCell a (x + latticeDisplacement a k) =
      fun j => spatialCell a x j + k j.succ := by
    funext j
    simp only [spatialCell, hx, Int.floor_add_intCast]
  simp only [boundaryInterpolate, hx, timeInterpolation_add_int, hsp, latticeTranslate_add]
  congr 1
  funext t
  have h : Fin.cons (t + k 0) (fun j => spatialCell a x j + k j.succ) =
      Fin.cons t (spatialCell a x) + k := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  rw [h]

private theorem continuous_boundaryInterpolate {G : Type*} [Group G] [TopologicalSpace G]
    (A : TimeZero.algebra G) (a : ℝ) (x : Euclidean4) :
    Continuous (boundaryInterpolate A a x) := by
  unfold boundaryInterpolate timeInterpolation
  exact (continuous_const.mul (Complex.continuous_re.comp
    (A.val.continuous.comp (continuous_latticeTranslate _)))).add
    (continuous_const.mul (Complex.continuous_re.comp
      (A.val.continuous.comp (continuous_latticeTranslate _))))

private theorem measurable_boundaryInterpolate {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (A : TimeZero.algebra G) (a : ℝ) :
    Measurable (fun p : Euclidean4 × LinkField G => boundaryInterpolate A a p.1 p.2) := by
  let r (x : Euclidean4) : ℝ := x 0 / a
  have hr : Measurable r :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) (0 : Fin 4)).measurable).div_const a
  have hcell : Measurable (spatialCell a) := by
    apply Measurable.of_eval
    intro j
    exact (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) j.succ).measurable).div_const a).floor
  have hsample : Measurable (fun p : SiteZ4 × LinkField G => (A.val (latticeTranslate p.1 p.2)).re) :=
    measurable_from_prod_countable_right fun z =>
      (Complex.continuous_re.comp (A.val.continuous.comp (continuous_latticeTranslate z))).measurable
  have hk : Measurable (fun x : Euclidean4 => ⌊r x⌋) := hr.floor
  have hkp : Measurable (fun x : Euclidean4 => ⌊r x⌋ + 1) := hk.add_const 1
  have h₀ : Measurable (fun x : Euclidean4 => (Fin.cons ⌊r x⌋ (spatialCell a x) : SiteZ4)) := by
    apply Measurable.of_eval
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using hk
    · change Measurable (fun x : Euclidean4 => spatialCell a x k)
      exact (measurable_pi_apply k).comp hcell
  have h₁ : Measurable (fun x : Euclidean4 => (Fin.cons (⌊r x⌋+1) (spatialCell a x) : SiteZ4)) := by
    apply Measurable.of_eval
    intro j
    refine Fin.cases ?_ (fun k => ?_) j
    · simpa using hkp
    · change Measurable (fun x : Euclidean4 => spatialCell a x k)
      exact (measurable_pi_apply k).comp hcell
  have hcast : Measurable (fun k : ℤ => (k : ℝ)) := measurable_of_countable _
  have hd : Measurable (fun p : Euclidean4 × LinkField G => r p.1 - (⌊r p.1⌋ : ℝ)) :=
    (hr.comp measurable_fst).sub (hcast.comp (hk.comp measurable_fst))
  exact (measurable_const.sub hd).mul
      (hsample.comp ((h₀.comp measurable_fst).prodMk measurable_snd)) |>.add
    (hd.mul (hsample.comp ((h₁.comp measurable_fst).prodMk measurable_snd)))

private theorem boundaryInterpolate_supported {G : Type*} [Group G] [TopologicalSpace G]
    (A : TimeZero.algebra G) {a : ℝ} {x : Euclidean4} {m : ℤ}
    (hl : 0 ≤ x 0 / a) (hu : x 0 / a ≤ m)
    (u v : LinkField G) (h : ∀ e : LinkZ4, 0 ≤ e.1 0 → e.1 0 ≤ m + 1 → u e = v e) :
    boundaryInterpolate A a x u = boundaryInterpolate A a x v := by
  apply timeInterpolation_eq_of_window hl hu
  intro j hj hJ
  apply congrArg Complex.re
  apply A.property.2
  intro e he
  unfold latticeTranslate
  apply h
  · simpa [he.2] using hj
  · simpa [he.2] using hJ

theorem boundaryInterpolate_norm_le {G : Type*} [Group G] [TopologicalSpace G]
    (A : TimeZero.algebra G) (a : ℝ) (x : Euclidean4) (u : LinkField G)
    {B : ℝ} (hB : ∀ v : LinkField G, ‖A.val v‖ ≤ B) :
    ‖boundaryInterpolate A a x u‖ ≤ B := by
  apply timeInterpolation_norm_le
  intro j
  rw [Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (hB _)


local notation "Tuple" n => (Fin n → Euclidean4)

local instance testVolumeTemperate (n : ℕ) :
    (volume : Measure (Tuple n)).HasTemperateGrowth :=
  testVolumeHasTemperateGrowth n

variable {G Label : Type*} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G]

def boundaryWordProduct (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (x : Tuple n) (u : LinkField G) : ℂ :=
  ∏ j : Fin n, (boundaryInterpolate (A (w j)) a (x j) u : ℂ)

def boundaryWordBound (A : Label → TimeZero.algebra G)
    {n : ℕ} (w : Fin n → Label) : ℝ :=
  ∏ j : Fin n, ‖(A (w j)).val‖

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem boundaryWordProduct_bound (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (x : Tuple n) (u : LinkField G) :
    ‖boundaryWordProduct A a w x u‖ ≤ boundaryWordBound A w := by
  rw [boundaryWordProduct, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => ?_)
  rw [Complex.norm_real]
  exact boundaryInterpolate_norm_le _ _ _ _ (fun v => ContinuousMap.norm_coe_le_norm _ v)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem boundaryWordBound_nonnegative (A : Label → TimeZero.algebra G)
    {n : ℕ} (w : Fin n → Label) : 0 ≤ boundaryWordBound A w := by
  exact Finset.prod_nonneg fun _ _ => norm_nonneg _

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
theorem continuous_boundaryWordProduct (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (x : Tuple n) :
    Continuous (boundaryWordProduct A a w x) := by
  exact continuous_finsetProd _ fun j _ =>
    Complex.continuous_ofReal.comp (continuous_boundaryInterpolate (A (w j)) a (x j))

omit [CompactSpace G] in
theorem measurable_boundaryWordProduct (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) :
    Measurable (fun p : (Tuple n) × LinkField G => boundaryWordProduct A a w p.1 p.2) := by
  unfold boundaryWordProduct
  refine Finset.measurable_prod _ (fun j _ => ?_)
  have hj : Measurable (fun p : (Tuple n) × LinkField G => p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hJ : Measurable (fun p : (Tuple n) × LinkField G => p.2) := measurable_snd
  have h : Measurable (fun p : (Tuple n) × LinkField G =>
      boundaryInterpolate (A (w j)) a (p.1 j) p.2) :=
    (measurable_boundaryInterpolate (A (w j)) a).comp (hj.prodMk hJ)
  exact Complex.continuous_ofReal.measurable.comp h

theorem integrable_test_mul_boundaryWordProduct (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (f : Test n) (u : LinkField G) :
    Integrable (fun x => f x * boundaryWordProduct A a w x u) := by
  refine (f.integrable.norm.mul_const (boundaryWordBound A w)).mono' ?_ (ae_of_all _ fun x => ?_)
  · exact (f.continuous.measurable.mul
      ((measurable_boundaryWordProduct A a w).comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (boundaryWordProduct_bound A a w x u) (norm_nonneg _)

/-- The actual Schwartz integral over the requested spacetime region. -/
noncomputable def smearBoundaryWord (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (f : Test n) (s : Set (Tuple n)) (u : LinkField G) : ℂ :=
  ∫ x in s, f x * boundaryWordProduct A a w x u

theorem continuous_smearBoundaryWord (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (f : Test n) (s : Set (Tuple n)) :
    Continuous (smearBoundaryWord A a w f s) := by
  refine continuous_of_dominated
    (bound := fun x => ‖f x‖ * boundaryWordBound A w)
    (fun u => (integrable_test_mul_boundaryWordProduct A a w f u).integrableOn.aestronglyMeasurable)
    (fun u => ae_of_all _ (fun x => ?_)) (f.integrable.norm.mul_const _).integrableOn
    (ae_of_all _ (fun x => continuous_const.mul (continuous_boundaryWordProduct A a w x)))
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (boundaryWordProduct_bound A a w x u) (norm_nonneg _)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
private theorem smearBoundaryWord_gauge (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (f : Test n) (s : Set (Tuple n)) :
    GaugeInvariant (smearBoundaryWord A a w f s) := by
  intro g u
  unfold smearBoundaryWord
  simp_rw [boundaryWordProduct, boundaryInterpolate_gauge]

private def wordTimeWindow (n : ℕ) (a : ℝ) (m : ℕ) : Set (Tuple n) :=
  {x | ∀ j, (x j) 0 / a ≤ (m : ℝ)}

private theorem measurableSet_wordTimeWindow (n : ℕ) (a : ℝ) (m : ℕ) :
    MeasurableSet (wordTimeWindow n a m) := by
  rw [show wordTimeWindow n a m = (⋂ j : Fin n, {x : Tuple n | (x j) 0 / a ≤ (m : ℝ)}) by
    ext x
    simp [wordTimeWindow]]
  refine MeasurableSet.iInter fun j => measurableSet_le ?_ measurable_const
  exact ((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) (0 : Fin 4)).comp
    (continuous_apply j)).measurable.div_const a

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
private theorem smearBoundaryWord_supported (A : Label → TimeZero.algebra G) {a : ℝ}
    (ha : 0 < a) (x : PositiveWord Label) (m : ℕ) :
    DependsOnWindow 0 (m+1 : ℕ) (smearBoundaryWord A a x.labels x.test (wordTimeWindow x.degree a m)) := by
  intro u v h
  unfold smearBoundaryWord
  apply integral_congr_ae
  refine (ae_restrict_iff' (measurableSet_wordTimeWindow _ _ _)).2 (ae_of_all _ fun z hz => ?_)
  by_cases hp : PositiveTimeChamber z
  · change x.test z * boundaryWordProduct A a x.labels z u =
      x.test z * boundaryWordProduct A a x.labels z v
    apply congrArg (x.test z * ·)
    unfold boundaryWordProduct
    refine Finset.prod_congr rfl fun j _ => congrArg Complex.ofReal ?_
    refine boundaryInterpolate_supported (m := (m : ℤ)) _ (div_nonneg (hp.1 j).le ha.le) ?_ u v ?_
    · simpa using hz j
    · intro e he he'
      exact h e he (by exact_mod_cast he')
  · simp [(x.future z hp).1]

/-- The original future submodule, sampled by actual Schwartz quadrature restricted
to times no larger than m in lattice units. The cutoff is in time only. -/
@[no_expose] noncomputable def boundarySchwingerSample (A : Label → TimeZero.algebra G) (a : ℝ)
    (ha : 0 < a) (m : ℕ) (w : PositiveWord Label) : futureObservables G :=
  ⟨⟨smearBoundaryWord A a w.labels w.test (wordTimeWindow w.degree a m),
      continuous_smearBoundaryWord A a w.labels w.test (wordTimeWindow w.degree a m)⟩,
    smearBoundaryWord_gauge _ _ _ _ _, m + 1, smearBoundaryWord_supported A ha w m⟩


omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
private theorem boundaryWordProduct_append (A : Label → TimeZero.algebra G) (a : ℝ)
    {m n : ℕ} (w : Fin m → Label) (v : Fin n → Label)
    (x : Tuple (m + n)) (u : LinkField G) :
    boundaryWordProduct A a (Fin.append w v) x u =
      boundaryWordProduct A a w (fun i => x (Fin.castAdd n i)) u *
      boundaryWordProduct A a v (fun j => x (Fin.natAdd m j)) u := by
  unfold boundaryWordProduct
  rw [Fin.prod_univ_add]
  simp

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
private theorem boundaryWordProduct_real (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (x : Tuple n) (u : LinkField G) :
    star (boundaryWordProduct A a w x u) = boundaryWordProduct A a w x u := by
  simp [boundaryWordProduct]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
private theorem boundaryWordProduct_reflection (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (x : Tuple n) (u : LinkField G) :
    boundaryWordProduct A a w (fun j => timeFlip (x j)) u =
      boundaryWordProduct A a w x (reflection u) := by
  unfold boundaryWordProduct
  exact Finset.prod_congr rfl fun j _ =>
    congrArg Complex.ofReal (boundaryInterpolate_reflection (A (w j)) a (x j) u).symm

private def splitTupleMeasurable (m n : ℕ) :
    (Tuple (m+n)) ≃ᵐ ((Tuple m) × (Tuple n)) :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin m ⊕ Fin n => Euclidean4) finSumFinEquiv.symm).trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => Euclidean4))

private theorem splitTupleMeasurable_preserves (m n : ℕ) :
    MeasurePreserving (splitTupleMeasurable m n) := by
  exact (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => Euclidean4)).comp
    (volume_measurePreserving_piCongrLeft (fun _ : Fin m ⊕ Fin n => Euclidean4) finSumFinEquiv.symm)

private theorem splitTupleMeasurable_eval {m n : ℕ} (x : Tuple (m+n)) :
    splitTupleMeasurable m n x = (fun i => x (Fin.castAdd n i), fun j => x (Fin.natAdd m j)) := by
  apply Prod.ext
  · funext i
    simp [splitTupleMeasurable, MeasurableEquiv.coe_sumPiEquivProdPi,
      MeasurableEquiv.coe_piCongrLeft, Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, Equiv.piCongrLeft']
  · funext j
    simp [splitTupleMeasurable, MeasurableEquiv.coe_sumPiEquivProdPi,
      MeasurableEquiv.coe_piCongrLeft, Equiv.sumPiEquivProdPi, Equiv.piCongrLeft, Equiv.piCongrLeft']

private noncomputable def flipTupleMeasurable (n : ℕ) :
    (Tuple n) ≃ᵐ (Tuple n) :=
  MeasurableEquiv.piCongrRight (fun _ : Fin n => timeFlip.toHomeomorph.toMeasurableEquiv)

private theorem flipTupleMeasurable_preserves (n : ℕ) :
    MeasurePreserving (flipTupleMeasurable n) :=
  volume_preserving_pi (fun _ : Fin n => timeFlip.measurePreserving)

private theorem integral_schwingerTuple_product {m n : ℕ}
    (f : (Tuple m) → ℂ) (g : (Tuple n) → ℂ) :
    (∫ x : Tuple (m+n), f (fun i => x (Fin.castAdd n i)) * g (fun j => x (Fin.natAdd m j))) =
      (∫ x, f x) * ∫ y, g y := by
  have he := (splitTupleMeasurable_preserves m n).integral_comp'
    (fun p : (Tuple m) × (Tuple n) => f p.1 * g p.2)
  change (∫ x : Tuple (m+n), f ((splitTupleMeasurable m n x).1) *
    g ((splitTupleMeasurable m n x).2)) = _ at he
  simp only [splitTupleMeasurable_eval] at he
  exact he.trans (integral_prod_mul (μ := volume) (ν := volume) f g)

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
private theorem smearBoundaryWord_tensor (A : Label → TimeZero.algebra G) (a : ℝ)
    {m n : ℕ} (w : Fin m → Label) (v : Fin n → Label)
    (f : Test m) (g : Test n) (u : LinkField G) :
    smearBoundaryWord A a (Fin.append w v) (combineTests f g) univ u =
      smearBoundaryWord A a w f univ u * smearBoundaryWord A a v g univ u := by
  simp only [smearBoundaryWord, Measure.restrict_univ, combineTests_apply, boundaryWordProduct_append]
  convert integral_schwingerTuple_product (fun x => f x * boundaryWordProduct A a w x u)
    (fun y => g y * boundaryWordProduct A a v y u) using 1
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  ring

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
private theorem smearBoundaryWord_reflected (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (f : Test n) (u : LinkField G) :
    smearBoundaryWord A a w ((rotateTest n timeFlip f).postcompCLM
      Complex.conjCLE.toContinuousLinearMap) univ u =
      star (smearBoundaryWord A a w f univ (reflection u)) := by
  let p (x : Tuple n) := star (f x * boundaryWordProduct A a w x (reflection u))
  have he := (flipTupleMeasurable_preserves n).integral_comp' p
  simp only [smearBoundaryWord, Measure.restrict_univ]
  have hs : (∫ x, p x) = star (∫ x, f x * boundaryWordProduct A a w x (reflection u)) := by
    exact integral_conj
  rw [← hs, ← he]
  apply integral_congr_ae (ae_of_all _ fun x => ?_)
  change ((rotateTest n timeFlip f).postcompCLM Complex.conjCLE.toContinuousLinearMap) x *
    boundaryWordProduct A a w x u =
    star (f (fun j => timeFlip (x j)) *
      boundaryWordProduct A a w (fun j => timeFlip (x j)) (reflection u))
  rw [boundaryWordProduct_reflection, reflection_involutive]
  simp [rotateTest_apply, SchwartzMap.postcompCLM_apply, boundaryWordProduct_real]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] [CompactSpace G] in
theorem smearBoundaryWord_reflected_pair (A : Label → TimeZero.algebra G) (a : ℝ)
    (x y : PositiveWord Label) (u : LinkField G) :
    smearBoundaryWord A a (Fin.append x.labels y.labels)
      (combineTests ((rotateTest x.degree timeFlip x.test).postcompCLM
        Complex.conjCLE.toContinuousLinearMap) y.test) univ u =
      star (smearBoundaryWord A a x.labels x.test univ (reflection u)) *
        smearBoundaryWord A a y.labels y.test univ u := by
  rw [smearBoundaryWord_tensor, smearBoundaryWord_reflected]

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem norm_smearBoundaryWord_le (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (f : Test n) (s : Set (Tuple n)) (u : LinkField G) :
    ‖smearBoundaryWord A a w f s u‖ ≤ boundaryWordBound A w * ∫ x, ‖f x‖ := by
  unfold smearBoundaryWord
  have hi : Integrable (fun x : Tuple n => boundaryWordBound A w * ‖f x‖) volume :=
    f.integrable.norm.const_mul (boundaryWordBound A w)
  refine (norm_integral_le_of_norm_le (hi.integrableOn (s := s)) (ae_of_all _ fun x => ?_)).trans ?_
  · rw [norm_mul, mul_comm (boundaryWordBound A w)]
    exact mul_le_mul_of_nonneg_left (boundaryWordProduct_bound A a w x u) (norm_nonneg _)
  · rw [← integral_const_mul]
    exact setIntegral_le_integral hi (ae_of_all _ fun x =>
      mul_nonneg (boundaryWordBound_nonnegative A w) (norm_nonneg (f x)))

private theorem timeWindow_compl_integral_tendsto {n : ℕ} (a : ℝ) (f : Test n) :
    Tendsto (fun m : ℕ => ∫ x in (wordTimeWindow n a m)ᶜ, ‖f x‖) atTop (𝓝 0) := by
  let F (m : ℕ) := (wordTimeWindow n a m)ᶜ.indicator (fun x => ‖f x‖)
  have hi (m : ℕ) : (∫ x, F m x) = ∫ x in (wordTimeWindow n a m)ᶜ, ‖f x‖ :=
    integral_indicator (measurableSet_wordTimeWindow _ _ _).compl
  have ht : Tendsto (fun m => ∫ x, F m x) atTop (𝓝 (∫ _ : Tuple n, (0 : ℝ))) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    · intro m
      exact (f.continuous.norm.measurable.indicator (measurableSet_wordTimeWindow _ _ _).compl).aestronglyMeasurable
    · exact f.integrable.norm
    · intro m
      refine ae_of_all _ fun x => ?_
      by_cases hx : x ∈ (wordTimeWindow n a m)ᶜ
      · simp [F, indicator_of_mem hx]
      · simp [F, indicator_of_notMem hx]
    · refine ae_of_all _ fun x => ?_
      have hs : ∃ m : ℕ, ∀ j : Fin n, (x j) 0 / a ≤ (m : ℝ) := by
        obtain ⟨m, hm⟩ := exists_nat_ge (∑ j : Fin n, max ((x j) 0 / a) 0)
        exact ⟨m, fun j => ((le_max_left _ _).trans
          (Finset.single_le_sum (fun k _ => le_max_right ((x k) 0 / a) 0) (Finset.mem_univ j))).trans hm⟩
      obtain ⟨m, hm⟩ := hs
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop m] with k hk
      have hx : x ∈ wordTimeWindow n a k := fun j =>
        (hm j).trans (Nat.cast_le.mpr hk)
      simp [F, hx]
  simpa only [hi, integral_zero] using ht

private theorem smearBoundaryWord_windowError (A : Label → TimeZero.algebra G) (a : ℝ)
    {n : ℕ} (w : Fin n → Label) (f : Test n) (m : ℕ) (u : LinkField G) :
    ‖smearBoundaryWord A a w f univ u -
      smearBoundaryWord A a w f (wordTimeWindow n a m) u‖ ≤
      boundaryWordBound A w * ∫ x in (wordTimeWindow n a m)ᶜ, ‖f x‖ := by
  let s := wordTimeWindow n a m
  have hInt := integrable_test_mul_boundaryWordProduct A a w f u
  have hEq : smearBoundaryWord A a w f univ u - smearBoundaryWord A a w f s u =
      smearBoundaryWord A a w f sᶜ u := by
    unfold smearBoundaryWord
    rw [Measure.restrict_univ, ← integral_add_compl (measurableSet_wordTimeWindow n a m) hInt,
      add_sub_cancel_left]
  change ‖smearBoundaryWord A a w f univ u - smearBoundaryWord A a w f s u‖ ≤
    boundaryWordBound A w * ∫ x in sᶜ, ‖f x‖
  rw [hEq, smearBoundaryWord, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (f.integrable.norm.const_mul _).integrableOn
    (ae_of_all _ fun x => ?_)
  rw [norm_mul, mul_comm (boundaryWordBound A w)]
  exact mul_le_mul_of_nonneg_left (boundaryWordProduct_bound A a w x u) (norm_nonneg _)

theorem exists_boundarySchwingerSample_approx (A : Label → TimeZero.algebra G)
    {a : ℝ} (ha : 0 < a) (w : PositiveWord Label) {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, ∀ u : LinkField G, ‖smearBoundaryWord A a w.labels w.test univ u -
      (boundarySchwingerSample A a ha m w).val u‖ ≤ ε := by
  have h := (timeWindow_compl_integral_tendsto a w.test).const_mul
    (boundaryWordBound A w.labels)
  rw [mul_zero] at h
  obtain ⟨m, hm⟩ := (h.eventually_lt_const hε).exists
  exact ⟨m, fun u => (smearBoundaryWord_windowError A a w.labels w.test m u).trans hm.le⟩


omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem boundaryWordBound_le_pow (A : Label → TimeZero.algebra G) {B : ℝ}
    (hB : ∀ w, ‖(A w).val‖ ≤ B) {n : ℕ} (w : Fin n → Label) :
    boundaryWordBound A w ≤ B ^ n := by
  unfold boundaryWordBound
  calc
    _ ≤ ∏ _j : Fin n, B := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun j _ => hB (w j))
    _ = B ^ n := by simp


/-- The sample integrates the genuine test over the indicated positive-time
window; the lower time restriction is already carried by the test itself. -/
theorem boundarySchwingerSample_apply (A : Label → TimeZero.algebra G) {a : ℝ}
    (ha : 0 < a) (m : ℕ) (w : PositiveWord Label) (u : LinkField G) :
    (boundarySchwingerSample A a ha m w).val u =
      smearBoundaryWord A a w.labels w.test {x | ∀ j, (x j) 0 / a ≤ (m : ℝ)} u := by rfl

end

end TruthMines.Core.MeasureTheory.GaugeTheory
