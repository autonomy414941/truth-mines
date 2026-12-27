module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonQuotientMixing

/-!
# Reducing single-source Wilson transport to a plaquette collar

Only compare block marginals at collar configurations differing at one
link. All other links in these inputs are set to one. The resulting local
plans lift to full-space witnesses by inserting the given exteriors.
Beyond the collar there is a canonical diagonal plan.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.WilsonQuotientMixing

open _root_.MeasureTheory
open scoped BigOperators Classical ENNReal

variable {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
  {β : ℝ} {B : Finset (Link4D L)} {w c : Link4D L → ℝ}
  {x y : GaugeConfig N L} {i : Link4D L} {u : ℝ}

def inside (B : Finset (Link4D L)) (w : Link4D L → ℝ)
    (z : GaugeConfig N L × GaugeConfig N L) :=
  ∑ j ∈ B, w j * (if z.1 j = z.2 j then (0:ℝ) else 1)

theorem measurable_inside (B : Finset (Link4D L)) (w : Link4D L → ℝ) :
    Measurable (inside (N := N) B w) := by
  apply Finset.measurable_fun_sum
  intro j _
  refine measurable_const.mul (Measurable.ite ?_ measurable_const measurable_const)
  exact (isClosed_eq ((continuous_apply j).comp continuous_fst)
    ((continuous_apply j).comp continuous_snd)).measurableSet

def restriction (B : Finset (Link4D L)) (x : GaugeConfig N L) :=
  spliceConfig (collarLinks B) x 1

def Marginal (β : ℝ) (B : Finset (Link4D L)) (x : GaugeConfig N L)
    (π : Measure (GaugeConfig N L × GaugeConfig N L))
    (side : GaugeConfig N L × GaugeConfig N L → GaugeConfig N L) :=
  ∀ f, Continuous f → DependsOn f (↑B : Set (Link4D L)) →
    (∫ z, f (side z) ∂π) = blockHeatBath N β B f x

/-- Only the restrictions of the paired fields to B are inspected. -/
structure LocalPlan (β : ℝ) (B : Finset (Link4D L)) (x y : GaugeConfig N L)
    (w : Link4D L → ℝ) (u : ℝ) where
  π : Measure (GaugeConfig N L × GaugeConfig N L)
  prob : IsProbabilityMeasure π
  left : Marginal β B x π Prod.fst
  right : Marginal β B y π Prod.snd
  integrable : Integrable (inside B w) π
  budget : ∫ z, inside B w z ∂π ≤ u

def redraw (β : ℝ) (B : Finset (Link4D L)) (x : GaugeConfig N L) :=
  (configHaar N L).withDensity fun W =>
    ENNReal.ofReal (boltzmannWeight β (spliceConfig B W x) / blockPartition N β B x)

theorem integral_redraw (f : GaugeConfig N L → ℝ)
    (dep : DependsOn f (↑B : Set (Link4D L))) :
    (∫ W, f W ∂redraw β B x) = blockHeatBath N β B f x := by
  have hZ := blockPartition_pos N β B x
  let d := fun W => boltzmannWeight β (spliceConfig B W x) / blockPartition N β B x
  have hc : Continuous d :=
    ((continuous_boltzmannWeight β).comp
      ((continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const))).div_const _
  have e (W : GaugeConfig N L) : 0 ≤ d W := div_nonneg (boltzmannWeight_pos _ _).le hZ.le
  have eq (W : GaugeConfig N L) : d W • f W =
      boltzmannWeight β (spliceConfig B W x) * f (spliceConfig B W x) /
        blockPartition N β B x := by
    have hf : f W = f (spliceConfig B W x) :=
      dep fun j hj => (Finset.piecewise_eq_of_mem _ _ _ hj).symm
    simp only [d, smul_eq_mul, hf, div_mul_eq_mul_div]
  change (∫ W, f W ∂(configHaar N L).withDensity (ENNReal.ofReal ∘ d)) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀
    (ENNReal.continuous_ofReal.comp hc).aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp_rw [Function.comp_apply, ENNReal.toReal_ofReal (e _), eq]
  exact integral_div _ _

instance redraw_probability (β : ℝ) (B : Finset (Link4D L)) (x : GaugeConfig N L) :
    IsProbabilityMeasure (redraw β B x) := by
  constructor
  have h := integral_redraw (x := x) (β := β) (B := B) (fun _ => 1) (fun _ _ _ => rfl)
  rw [blockHeatBath_const] at h
  simp only [integral_const, Measure.real, smul_eq_mul, mul_one] at h
  exact (ENNReal.toReal_eq_one_iff _).mp h

theorem diagonal (β : ℝ) (B : Finset (Link4D L)) (x : GaugeConfig N L) (w : Link4D L → ℝ)
    (hu : 0 ≤ u) : Nonempty (LocalPlan β B x x w u) := by
  let f := fun U : GaugeConfig N L => (U, U)
  have hf : Continuous f := continuous_id.prodMk continuous_id
  let π := (redraw β B x).map f
  have hp : IsProbabilityMeasure π := by
    constructor
    simp [π, Measure.map_apply hf.measurable]
  have me := (measurable_inside (N := N) B w).aestronglyMeasurable (μ := π)
  have hz : inside B w ∘ f = fun _ => 0 := by
    funext U
    simp [inside, f]
  refine ⟨⟨π,hp,?_,?_,?_,?_⟩⟩
  · intro g hg dep
    refine (integral_map (μ := redraw β B x) hf.aemeasurable
      (hg.comp continuous_fst).aestronglyMeasurable).trans ?_
    exact integral_redraw g dep
  · intro g hg dep
    refine (integral_map (μ := redraw β B x) hf.aemeasurable
      (hg.comp continuous_snd).aestronglyMeasurable).trans ?_
    exact integral_redraw g dep
  · rw [integrable_map_measure me hf.aemeasurable, hz]
    exact integrable_zero _ _ _
  · rw [integral_map hf.aemeasurable me]
    simpa [inside, f] using hu


theorem Marginal.extend {π : Measure (GaugeConfig N L × GaugeConfig N L)}
    {side : GaugeConfig N L × GaugeConfig N L → GaugeConfig N L}
    (h : Marginal β B (restriction B x) π side)
    {F : GaugeConfig N L → ℝ} (hf : Continuous F) :
    (∫ z, F (spliceConfig B (side z) x) ∂π) = blockHeatBath N β B F x := by
  let g := fun W => F (spliceConfig B W x)
  have hg : Continuous g :=
    hf.comp ((continuous_spliceConfig B).comp (continuous_id.prodMk continuous_const))
  have dep : DependsOn g (↑B : Set (Link4D L)) := by
    intro U V eq
    apply congrArg F
    funext j
    by_cases hj : j ∈ B
    · simp [spliceConfig, hj, eq j hj]
    · simp [spliceConfig, hj]
  have hi : blockHeatBath N β B g (restriction B x) = blockHeatBath N β B g x := by
    apply dependsOn_blockHeatBath N β B dep
    intro j hj
    have hm : j ∈ collarLinks B := by simpa using hj
    exact Finset.piecewise_eq_of_mem _ _ _ hm
  refine (h g hg dep).trans (hi.trans ?_)
  simp only [g, blockHeatBath, spliceConfig, Finset.piecewise_idem_left]

def restore (B : Finset (Link4D L)) (x y : GaugeConfig N L)
    (z : GaugeConfig N L × GaugeConfig N L) :=
  (spliceConfig B z.1 x, spliceConfig B z.2 y)

omit [∀ μ, NeZero (L μ)] in
theorem continuous_restore (B : Finset (Link4D L)) (x y : GaugeConfig N L) :
    Continuous (restore B x y) :=
  ((continuous_spliceConfig B).comp (continuous_fst.prodMk continuous_const)).prodMk
    ((continuous_spliceConfig B).comp (continuous_snd.prodMk continuous_const))

theorem restore_bound (hw : ∀ j, 0 ≤ w j) (hi : i ∉ B)
    (eq : ∀ j, j ≠ i → x j = y j) (z : GaugeConfig N L × GaugeConfig N L) :
    inside Finset.univ w (restore B x y z) ≤ w i + inside B w z := by
  have ex : w i + inside B w z =
      ∑ j, ((if j = i then w j else 0) +
        if j ∈ B then w j * (if z.1 j = z.2 j then (0:ℝ) else 1) else 0) := by
    have h1 : (∑ j, if j = i then w j else 0) = w i := by simp
    rw [Finset.sum_add_distrib, h1, ← Finset.sum_filter]
    simp [inside]
  rw [ex]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases h : j = i
  · subst j
    simp only [restore, spliceConfig, Finset.piecewise, hi, ↓reduceIte, add_zero]
    split <;> simp [hw]
  by_cases hj : j ∈ B
  · simp [restore, spliceConfig, hj, h]
  · simp [restore, spliceConfig, hj, h, eq j h]

/-- Lift a probability plan checked on a representative of the two collar
assignments. Relative gauge alignment may be incorporated in the plan
provided the two block marginals are still correct. -/
theorem LocalPlan.lift (P : LocalPlan β B (restriction B x) (restriction B y) w u)
    (hw : ∀ j, 0 ≤ w j) (hi : i ∉ B) (eq : ∀ j, j ≠ i → x j = y j) :
    Nonempty (Witness N β B w hw x y (w i + u)) := by
  let _ := P.prob
  let R := restore B x y
  have cr : Continuous R := continuous_restore _ _ _
  let ν := P.π.map R
  have hm : AEStronglyMeasurable (inside Finset.univ w) ν :=
    (measurable_inside _ _).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (inside Finset.univ w ∘ R) P.π :=
    ((measurable_inside _ _).comp cr.measurable).aestronglyMeasurable
  have hI : Integrable (fun z => w i + inside B w z) P.π :=
    (integrable_const _).add P.integrable
  have hiR : Integrable (inside Finset.univ w ∘ R) P.π := by
    refine hI.mono' hm' (Filter.Eventually.of_forall fun z => ?_)
    have nn : 0 ≤ inside Finset.univ w (R z) :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by split <;> norm_num)
    rw [Real.norm_eq_abs, Function.comp_apply, abs_of_nonneg nn]
    exact restore_bound hw hi eq z
  refine ⟨⟨ν,?_,?_,?_⟩⟩
  · exact (integrable_map_measure hm cr.aemeasurable).mpr hiR
  · change (∫ z, inside Finset.univ w z ∂ν) ≤ _
    rw [integral_map cr.aemeasurable hm]
    refine (integral_mono hiR hI (restore_bound hw hi eq)).trans ?_
    rw [integral_add (integrable_const _) P.integrable, integral_const, probReal_univ, one_smul]
    exact add_le_add le_rfl P.budget
  · intro f hf
    have hc : Continuous (fun z : GaugeConfig N L × GaugeConfig N L => f z.1 - f z.2) :=
      (hf.1.comp continuous_fst).sub (hf.1.comp continuous_snd)
    refine ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
    rw [integral_map cr.aemeasurable hc.aestronglyMeasurable]
    have il : Integrable (fun z => f (R z).1) P.π :=
      (hf.1.comp (continuous_fst.comp cr)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have ir : Integrable (fun z => f (R z).2) P.π :=
      (hf.1.comp (continuous_snd.comp cr)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_sub il ir]
    exact congrArg₂ (· - ·) (P.left.extend hf.1) (P.right.extend hf.1)

/-- The sole source comparisons concern links in the plaquette collar.
The two initial configurations equal the identity everywhere else. -/
def CollarTest (N : ℕ) (β : ℝ) (B : Finset (Link4D L)) (w c : Link4D L → ℝ) :=
  ∀ i ∈ collarLinks B, ∀ x y : GaugeConfig N L,
    (∀ j ∉ collarLinks B, x j = 1 ∧ y j = 1) →
    (∀ j, j ≠ i → x j = y j) → Nonempty (LocalPlan β B x y w (c i))

theorem CollarTest.single (h : CollarTest N β B w c) (hw : ∀ j, 0 ≤ w j)
    (hc : ∀ j, j ∉ collarLinks B → 0 ≤ c j) : Single N β B w hw c := by
  intro i hi x y eq
  have hp : Nonempty (LocalPlan β B (restriction B x) (restriction B y) w (c i)) := by
    by_cases hmem : i ∈ collarLinks B
    · apply h i hmem
      · intro j hj
        simp [restriction, spliceConfig, hj]
      · intro j hj
        simp [restriction, spliceConfig, Finset.piecewise, eq j hj]
    have he : restriction B x = restriction B y := by
      funext j
      by_cases hj : j ∈ collarLinks B
      · simp [restriction, spliceConfig, hj, eq j (fun e => hmem (e ▸ hj))]
      · simp [restriction, spliceConfig, hj]
    rw [he]
    exact diagonal β B _ w (hc i hmem)
  exact hp.some.lift hw hi eq


/-- A single unweighted plan serves for every exponential weight. -/
theorem LocalPlan.reweight (h : Nonempty (LocalPlan β B x y (fun _ => 1) u))
    (hw : ∀ j, 0 ≤ w j) {m : ℝ} (hm : 0 ≤ m) (top : ∀ j ∈ B, w j ≤ m) :
    Nonempty (LocalPlan β B x y w (m*u)) := by
  obtain ⟨P⟩ := h
  let one := fun _ : Link4D L => (1:ℝ)
  have bound (z : GaugeConfig N L × GaugeConfig N L) : inside B w z ≤ m * inside B one z := by
    unfold inside
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases e : z.1 j = z.2 j
    · simp [e]
    · simpa [one, e] using top j hj
  have it : Integrable (inside B w) P.π := by
    refine (P.integrable.const_mul m).mono' (measurable_inside B w).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    have h0 : 0 ≤ inside B w z :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hw j) (by split <;> norm_num)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact bound z
  refine ⟨⟨P.π,P.prob,P.left,P.right,it,?_⟩⟩
  refine (integral_mono it (P.integrable.const_mul m) bound).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left P.budget hm

variable {ι : Type*} [Fintype ι] {A : ι → Finset (Link4D L)}
  {p : ι → ℝ} {a : ι → Link4D L → ℝ} {D δ : ℝ}

/-- An inside link is removed. An exterior source is charged only for
its new interior disagreements, with the exponential tilt D. -/
def saving (D : ℝ) (A : Finset (Link4D L)) (a : Link4D L → ℝ) (j : Link4D L) :=
  if j ∈ A then 1 else -(Real.exp D * a j)

structure Budget (N : ℕ) (β : ℝ) (A : ι → Finset (Link4D L)) (p : ι → ℝ)
    (a : ι → Link4D L → ℝ) (D δ : ℝ) : Prop where
  pos : ∀ b, 0 ≤ p b
  total : ∑ b, p b = 1
  nonneg : ∀ b i, 0 ≤ a b i
  plan : ∀ b, CollarTest N β (A b) (fun _ => 1) (a b)
  margin : ∀ i, δ ≤ ∑ b, p b * saving D (A b) (a b) i

def weight (t : Link4D L → ℝ) (i : Link4D L) := Real.exp (-t i)

theorem Budget.certificate (H : Budget N β A p a D δ) (t : Link4D L → ℝ)
    (range : ∀ b, ∀ i ∈ collarLinks (A b), ∀ j ∈ A b, t i - t j ≤ D) :
    Certificate N β A p (weight t) (fun _ => (Real.exp_pos _).le)
      (fun b i => Real.exp D * weight t i * a b i) (1-δ) where
  pos := H.pos
  total := H.total
  one := by
    intro b
    have ht : CollarTest N β (A b) (weight t)
        (fun i => Real.exp D * weight t i * a b i) := by
      intro i hi x y out eq
      apply LocalPlan.reweight (H.plan b i hi x y out eq)
        (fun _ => (Real.exp_pos _).le) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      intro j hj
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith [range b i hi j hj]
    exact ht.single _ fun j _ => mul_nonneg
      (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (H.nonneg b j)
  col := by
    intro i
    have e (b : ι) :
        p b * charge (A b) (weight t) (fun j => Real.exp D * weight t j * a b j) i =
        (p b - p b * saving D (A b) (a b) i) * weight t i := by
      by_cases hi : i ∈ A b
      · simp [charge, saving, hi]
      · simp only [charge, saving, hi, ↓reduceIte]
        ring
    simp_rw [e]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, H.total]
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left (H.margin i) 1) (Real.exp_pos _).le

/-- A purely local, unweighted cost certificate implies the exponential
covariance estimate for the actual Wilson measure. A typical t is a small
multiple of distance to S. K bounds the normalized number of links in
blocks touching T divided by the margin. Both numerator and denominator
may shrink inversely with the volume. -/
theorem Budget.decay (H : Budget N β A p a D δ)
    (hδ : 0 < δ) (upper : δ ≤ 1) (t : Link4D L → ℝ)
    (range : ∀ b, ∀ i ∈ collarLinks (A b), ∀ j ∈ A b, t i - t j ≤ D)
    {S T : Finset (Link4D L)} {F G : GaugeConfig N L → ℝ}
    (base : ∀ i ∈ S, t i = 0)
    (hf : Test F) (hg : Continuous G)
    (df : DependsOn F (↑S : Set (Link4D L))) (dg : DependsOn G (↑T : Set (Link4D L)))
    {v : ℝ} (uf : ∀ x y, |F x - F y| ≤ u) (vg : ∀ x y, |G x - G y| ≤ v)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (s K : ℝ)
    (sep : ∀ b, ¬ Disjoint (A b) T → ∀ j ∈ A b, s ≤ t j)
    (size : ∑ b, p b * toll (fun _ => 1) T (A b) ≤ δ * K) :
    let μ := wilsonMeasure N L β
    |(∫ x, F x * G x ∂μ) - (∫ x, F x ∂μ) * ∫ x, G x ∂μ| ≤
      u * K * v * Real.exp (-s) := by
  intro μ
  have h1 : ∀ i ∈ S, 1 ≤ weight t i := fun i hi => by simp [weight, base i hi]
  have h2 : ∀ b, ¬ Disjoint (A b) T → ∀ j ∈ A b, weight t j ≤ Real.exp (-s) :=
    fun b hb j hj => Real.exp_le_exp.mpr (neg_le_neg (sep b hb j hj))
  refine (exponential (H.certificate t range) (sub_nonneg.mpr upper) (by linarith)
    h1 hf hg df dg uf vg hu hv s h2).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  rw [sub_sub_cancel, div_le_iff₀ hδ]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size hu) hv).trans_eq (by ring)


/-- At zero Wilson coupling the collar plan needs no randomization
beyond a common Haar draw. -/
theorem collar_zero (N : ℕ) (B : Finset (Link4D L)) (w : Link4D L → ℝ) :
    CollarTest N 0 B w (fun _ => 0) := by
  intro i _ X Y _ _
  obtain ⟨P⟩ := diagonal 0 B X w (show (0:ℝ) ≤ 0 from le_rfl)
  refine ⟨⟨P.π, P.prob, P.left, ?_, P.integrable, P.budget⟩⟩
  intro F hF dep
  refine (P.right F hF dep).trans ?_
  have eq (W) : F (spliceConfig B W X) = F (spliceConfig B W Y) :=
    dep (fun j hj => by simp [spliceConfig, Finset.mem_coe.mp hj])
  simp [blockHeatBath, blockPartition, boltzmannWeight, wilsonAction, eq]

/-- At zero coupling every covering family has exactly its site coverage
as a lower bound for the saving, for any exponential tilt. -/
theorem budget_zero (N : ℕ) (D : ℝ) (pos : ∀ b, 0 ≤ p b)
    (total : ∑ b, p b = 1)
    (cover : ∀ i, δ ≤ ∑ b, if i ∈ A b then p b else 0) :
    Budget N 0 A p (fun _ _ => 0) D δ where
  pos := pos
  total := total
  nonneg _ _ := le_rfl
  plan _ := collar_zero _ _ _
  margin := by
    intro i
    refine (cover i).trans_eq (Finset.sum_congr rfl fun b _ => ?_)
    by_cases h : i ∈ A b <;> simp [h, saving]

end TruthMines.Core.MeasureTheory.GaugeTheory.WilsonQuotientMixing
