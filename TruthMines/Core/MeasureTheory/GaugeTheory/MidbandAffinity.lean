module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Relative estimates for separated nonnegative insertions

Two changes of weight live on opposite sides of a separator. After
integrating each side the four unnormalized separator densities satisfy
a pointwise product identity. Their affinities then control a ratio
of partition functions, including in the presence of hard constraints.
The total variation hypothesis is on the separator only.

For two replicas, a product approximation on one short geometry suffices.
For arbitrary nonnegative observables this gives a relative covariance
estimate with no loss depending on the sizes of the individual means.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.MidbandAffinity

open _root_.MeasureTheory

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
  {μ : Measure X} {ν : Measure Y} {ξ : Measure Z}
  {p q r s : X → ℝ} {a b c d ε δ : ℝ}

/-- A probability density relative to a fixed reference. -/
structure Law (μ : Measure X) (p : X → ℝ) : Prop where
  pos : ∀ x, 0 ≤ p x
  int : Integrable p μ
  mass : ∫ x, p x ∂μ = 1

def tv (μ : Measure X) (p q : X → ℝ) : ℝ :=
  (∫ x, |p x - q x| ∂μ) / 2

def affinity (μ : Measure X) (p q : X → ℝ) : ℝ :=
  ∫ x, Real.sqrt (p x * q x) ∂μ

private theorem bounds {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v - |u - v|) / 2 ≤ Real.sqrt (u * v) ∧
      Real.sqrt (u * v) ≤ (u + v) / 2 := by
  constructor
  · rcases le_total u v with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h), show (u+v- -(u-v))/2 = u by ring]
      exact (Real.le_sqrt hu (mul_nonneg hu hv)).mpr (by nlinarith)
    · rw [abs_of_nonneg (sub_nonneg.mpr h), show (u+v-(u-v))/2 = v by ring]
      exact (Real.le_sqrt hv (mul_nonneg hu hv)).mpr (by nlinarith)
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [sq_nonneg (u-v)]⟩

theorem affinity_bounds (hp : Law μ p) (hq : Law μ q) :
    1 - tv μ p q ≤ affinity μ p q ∧ affinity μ p q ≤ 1 := by
  have hi : Integrable (fun x => p x + q x) μ := hp.int.add hq.int
  have hj : Integrable (fun x => |p x - q x|) μ := (hp.int.sub hq.int).abs
  have hk : Integrable (fun x => Real.sqrt (p x * q x)) μ := by
    refine (hi.div_const 2).mono' ?_ ?_
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable
        (hp.int.aestronglyMeasurable.mul hq.int.aestronglyMeasurable)
    · filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (bounds (hp.pos x) (hq.pos x)).2
  unfold tv affinity
  constructor
  · have h := integral_mono ((hi.sub hj).div_const 2) hk
      (fun x => (bounds (hp.pos x) (hq.pos x)).1)
    simp only [Pi.sub_apply, integral_div, integral_sub hi hj,
      integral_add hp.int hq.int, hp.mass, hq.mass] at h
    linarith
  · have h := integral_mono hk (hi.div_const 2)
      (fun x => (bounds (hp.pos x) (hq.pos x)).2)
    simp only [integral_div, integral_add hp.int hq.int, hp.mass, hq.mass] at h
    linarith

/-- Conditioning on the shared variable x leaves independent integration
over two regions. The weights may vanish on sets of positive measure. -/
def marginal (ν : Measure Y) (ξ : Measure Z)
    (w : X → ℝ) (l : X → Y → ℝ) (r : X → Z → ℝ) (x : X) :=
  ∫ y, w x * (l x y.1 * r x y.2) ∂ν.prod ξ

omit [MeasurableSpace X] in
theorem separator [SFinite ν] [SFinite ξ] (w : X → ℝ)
    (l₀ l₁ : X → Y → ℝ) (r₀ r₁ : X → Z → ℝ) (x : X) :
    marginal ν ξ w l₀ r₀ x * marginal ν ξ w l₁ r₁ x =
    marginal ν ξ w l₁ r₀ x * marginal ν ξ w l₀ r₁ x := by
  simp only [marginal, integral_const_mul, integral_prod_mul]
  ring

/-- a and b are the products of the masses along the two diagonals.
No lower bound for either integrand is required. -/
theorem identity (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, a * (p x * q x) = b * (r x * s x)) :
    Real.sqrt a * affinity μ p q = Real.sqrt b * affinity μ r s := by
  unfold affinity
  rw [← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [← Real.sqrt_mul ha, ← Real.sqrt_mul hb, hx]

theorem comparison (hp : Law μ p) (hq : Law μ q) (hr : Law μ r) (hs : Law μ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, a * (p x * q x) = b * (r x * s x)) :
    Real.sqrt a * (1 - tv μ p q) ≤ Real.sqrt b := by
  calc
    _ ≤ Real.sqrt a * affinity μ p q :=
      mul_le_mul_of_nonneg_left (affinity_bounds hp hq).1 (Real.sqrt_nonneg _)
    _ = Real.sqrt b * affinity μ r s := identity ha hb h
    _ ≤ Real.sqrt b := mul_le_of_le_one_right (Real.sqrt_nonneg _) (affinity_bounds hr hs).2

/-- In the case of normalized insertion moments put a = μ(FG), b = μF μG. -/
theorem relative (hp : Law μ p) (hq : Law μ q) (hr : Law μ r) (hs : Law μ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, a * (p x * q x) = b * (r x * s x))
    (hδ : δ < 1) (u : tv μ p q ≤ δ) (v : tv μ r s ≤ δ) :
    b * (1 - δ)^2 ≤ a ∧ a * (1 - δ)^2 ≤ b := by
  have aux {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
      (hz : z ≤ δ) (hsq : Real.sqrt x * (1 - z) ≤ Real.sqrt y) :
      x * (1 - δ)^2 ≤ y := by
    have hn : 0 ≤ 1 - δ := by linarith
    have he := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg x) hn)
      (Real.sqrt_nonneg y)).mpr
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left hz 1) (Real.sqrt_nonneg x)).trans hsq)
    rwa [mul_pow, Real.sq_sqrt hx, Real.sq_sqrt hy] at he
  exact ⟨aux hb ha v (comparison hr hs hp hq hb ha (h.mono fun _ e => e.symm)),
    aux ha hb u (comparison hp hq hr hs ha hb h)⟩

theorem relative_covariance (hp : Law μ p) (hq : Law μ q) (hr : Law μ r) (hs : Law μ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, a * (p x * q x) = b * (r x * s x))
    (hδ : δ < 1) (u : tv μ p q ≤ δ) (v : tv μ r s ≤ δ) :
    |a - b| ≤ (1 / (1 - δ)^2 - 1) * b := by
  obtain ⟨lo, hi⟩ := relative hp hq hr hs ha hb h hδ u v
  have hx : 0 < (1 - δ)^2 := by exact pow_pos (by linarith) _
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
    exact sub_le_sub ((le_div_iff₀ hx).mpr hi) le_rfl
  · rw [sub_mul, one_mul, one_div, inv_mul_eq_div]
    have hl : 2*b - a ≤ b / (1 - δ)^2 := by
      apply (le_div_iff₀ hx).mpr
      nlinarith [mul_le_mul_of_nonneg_right lo hx.le, mul_nonneg hb
        (sq_nonneg (1 - (1 - δ)^2))]
    linarith

theorem tv_triangle (hp : Law μ p) (hq : Law μ q) (hr : Law μ r) :
    tv μ p r ≤ tv μ p q + tv μ q r := by
  have f : Integrable (fun x => |p x - q x|) μ := (hp.int.sub hq.int).abs
  have g : Integrable (fun x => |q x - r x|) μ := (hq.int.sub hr.int).abs
  have h : (∫ x, |p x - r x| ∂μ) ≤ ∫ x, |p x - q x| + |q x - r x| ∂μ :=
    integral_mono (hp.int.sub hr.int).abs (f.add g) (fun x => abs_sub_le (p x) (q x) (r x))
  rw [integral_add f g] at h
  unfold tv
  linarith

def twin (p : X → ℝ) (x : X × X) := p x.1 * p x.2

theorem Law.twinLaw [SFinite μ] (hp : Law μ p) : Law (μ.prod μ) (twin p) := by
  refine ⟨fun x => mul_nonneg (hp.pos _) (hp.pos _), hp.int.mul_prod hp.int, ?_⟩
  rw [show twin p = fun x => p x.1 * p x.2 from rfl, integral_prod_mul, hp.mass, one_mul]

theorem tv_twin [SFinite μ] (hp : Law μ p) (hq : Law μ q) :
    tv (μ.prod μ) (twin p) (twin q) ≤ 2 * tv μ p q := by
  let k := fun x => |p x - q x|
  have hk : Integrable k μ := (hp.int.sub hq.int).abs
  have h : (∫ x, |twin p x - twin q x| ∂μ.prod μ) ≤
      ∫ x, k x.1 * p x.2 + q x.1 * k x.2 ∂μ.prod μ := by
    apply integral_mono (hp.twinLaw.int.sub hq.twinLaw.int).abs
      ((hk.mul_prod hp.int).add (hq.int.mul_prod hk))
    intro x
    change |p x.1 * p x.2 - q x.1 * q x.2| ≤
      |p x.1 - q x.1| * p x.2 + q x.1 * |p x.2 - q x.2|
    have hm := abs_sub_le (p x.1*p x.2) (q x.1*p x.2) (q x.1*q x.2)
    rwa [← sub_mul, ← mul_sub, abs_mul, abs_mul,
      abs_of_nonneg (hp.pos x.2), abs_of_nonneg (hq.pos x.1)] at hm
  rw [integral_add (hk.mul_prod hp.int) (hq.int.mul_prod hk), integral_prod_mul,
    integral_prod_mul, hp.mass, hq.mass, one_mul, mul_one] at h
  unfold tv
  dsimp only [k] at h
  linarith

theorem Law.relabel (hp : Law μ p) {σ : X ≃ᵐ X} (hσ : MeasurePreserving σ μ μ) :
    Law μ (p ∘ σ) :=
  ⟨fun _ => hp.pos _, hσ.integrable_comp_of_integrable hp.int,
    (hσ.integral_comp' p).trans hp.mass⟩

/-- If two replicas of a reference law are unchanged by relabeling the
sheets on one band, the relabeled density is close at four times the
one-copy distance. -/
theorem tv_relabel [SFinite μ] (hp : Law μ p) (hq : Law μ q)
    {σ : X × X ≃ᵐ X × X} (hσ : MeasurePreserving σ (μ.prod μ) (μ.prod μ))
    (he : twin q ∘ σ = twin q) :
    tv (μ.prod μ) (twin p) (twin p ∘ σ) ≤ 4 * tv μ p q := by
  have h := tv_triangle hp.twinLaw hq.twinLaw (hp.twinLaw.relabel hσ)
  have h' : tv (μ.prod μ) (twin q) (twin p ∘ σ) = tv (μ.prod μ) (twin p) (twin q) := by
    conv => lhs; rw [← he]
    unfold tv
    simp only [Function.comp_apply, abs_sub_comm (twin q _) (twin p _)]
    rw [hσ.integral_comp' (fun x => |twin p x - twin q x|)]
  rw [h'] at h
  linarith [tv_twin hp hq]

open MeasurableEquiv in
/-- Expose both copies of the first band next to each other. -/
def groupBands : (X × Y) × (X × Y) ≃ᵐ Y × ((X × X) × Y) :=
  ((prodComm.prodCongr (MeasurableEquiv.refl _)).trans prodAssoc).trans
    ((MeasurableEquiv.refl _).prodCongr prodAssoc.symm)

theorem preserve_groupBands [SFinite μ] [SFinite ν] :
    MeasurePreserving groupBands ((μ.prod ν).prod (μ.prod ν)) (ν.prod ((μ.prod μ).prod ν)) := by
  have c : MeasurePreserving Prod.swap (μ.prod ν) (ν.prod μ) := Measure.measurePreserving_swap
  have a := (measurePreserving_prodAssoc ν μ (μ.prod ν)).comp (c.prod (MeasurePreserving.id _))
  have b := MeasurePreserving.symm _ (measurePreserving_prodAssoc μ μ ν)
  exact ((MeasurePreserving.id ν).prod b).comp a

open MeasurableEquiv in
def swapBand : (X × Y) × (X × Y) ≃ᵐ (X × Y) × (X × Y) :=
  (groupBands.trans ((MeasurableEquiv.refl _).prodCongr (prodComm.prodCongr (MeasurableEquiv.refl _)))).trans groupBands.symm

theorem preserve_swapBand [SFinite μ] [SFinite ν] :
    MeasurePreserving swapBand ((μ.prod ν).prod (μ.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have a := preserve_groupBands (μ := μ) (ν := ν)
  have b : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  exact (MeasurePreserving.symm _ a).comp
    (((MeasurePreserving.id ν).prod (b.prod (MeasurePreserving.id ν))).comp a)

theorem fixed_product (f : X → ℝ) (g : Y → ℝ) :
    twin (fun x => f x.1 * g x.2) ∘ swapBand = twin (fun x => f x.1 * g x.2) := by
  funext x
  change f x.2.1 * g x.1.2 * (f x.1.1 * g x.2.2) = f x.1.1 * g x.1.2 * (f x.2.1 * g x.2.2)
  ring

/-- The two diagonal partition functions are a, those on the other
diagonal are b. The hypothesis is the pointwise separator identity.
Only the first two densities are required to be close. -/
theorem ratio (hp : Law μ p) (hq : Law μ q) (hr : Law μ r) (hs : Law μ s)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ᵐ x ∂μ, a^2 * (p x * q x) = b^2 * (r x * s x))
    (u : tv μ p q ≤ ε) : a * (1 - ε) ≤ b := by
  have he := comparison hp hq hr hs (sq_nonneg a) (sq_nonneg b) h
  rw [Real.sqrt_sq ha, Real.sqrt_sq hb] at he
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left u 1) ha).trans he

/-- An error of at most 1/250 on the short torus leaves a log budget of
3/250 for all truncation and scalar errors. -/
theorem log_budget (ha : 0 < a) (hb : 0 < b) (h : a * (1 - 4 * ε) ≤ b)
    (he : ε ≤ 1/250) (hd : d ≤ 3/250) :
    Real.log (a / b) + d < 3/100 := by
  have hu : a / b ≤ 125/123 := by
    apply (div_le_iff₀ hb).mpr
    nlinarith [mul_le_mul_of_nonneg_left he ha.le]
  linarith [Real.log_le_sub_one_of_pos (div_pos ha hb)]

variable [SFinite μ] [SFinite ν]

/-- A one-shape log bound using only a short-torus approximation to a
product on antipodal bands. r and s are the longer-torus densities. -/
theorem short_torus {P Q : X × Y → ℝ} {f : X → ℝ} {g : Y → ℝ}
    {R S : (X × Y) × (X × Y) → ℝ}
    (hP : Law (μ.prod ν) P) (hQ : Law (μ.prod ν) Q)
    (hf : Law μ f) (hg : Law ν g)
    (hR : Law ((μ.prod ν).prod (μ.prod ν)) R) (hS : Law ((μ.prod ν).prod (μ.prod ν)) S)
    (ha : 0 < a) (hb : 0 < b)
    (rank : ∀ᵐ x ∂(μ.prod ν).prod (μ.prod ν),
      a^2 * (twin P x * twin P (swapBand x)) = b^2 * (R x * S x))
    (htv : tv (μ.prod ν) P Q + tv (μ.prod ν) Q (fun x => f x.1 * g x.2) ≤ 1/250)
    (hd : d ≤ 3/250) :
    Real.log (a / b) + d < 3/100 := by
  have hG : Law (μ.prod ν) (fun x => f x.1 * g x.2) :=
    ⟨fun _ => mul_nonneg (hf.pos _) (hg.pos _), hf.int.mul_prod hg.int,
      by rw [integral_prod_mul, hf.mass, hg.mass, one_mul]⟩
  have hσ := preserve_swapBand (μ := μ) (ν := ν)
  have htv' := tv_relabel hP hG hσ (fixed_product f g)
  have h := ratio hP.twinLaw (hP.twinLaw.relabel hσ) hR hS ha.le hb.le rank htv'
  exact log_budget ha hb h ((tv_triangle hP hQ hG).trans htv) hd

end TruthMines.Core.MeasureTheory.GaugeTheory.MidbandAffinity
