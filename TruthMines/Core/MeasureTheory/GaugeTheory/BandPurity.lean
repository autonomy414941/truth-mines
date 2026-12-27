module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ConditionalPrediction

/-!
# The purity bound for a pair of separated bands

For any product law with density f ⊗ g, its affinity with the two-band
density P, raised to the fourth power, is at most the affinity of two
copies of P with their first bands exchanged. All spaces can be continuous.
The proof factors the two Cauchy inequalities through a reduced kernel.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity

open _root_.MeasureTheory
open MidbandAffinity ConditionalPrediction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {P : X × Y → ℝ} {f : X → ℝ} {g : Y → ℝ}

private theorem test_sq {u : X → ℝ} (hf : Law μ f)
    (hu : Integrable (fun x => u x ^ 2) μ)
    (hi : Integrable (fun x => u x * Real.sqrt (f x)) μ) :
    (∫ x, u x * Real.sqrt (f x) ∂μ)^2 ≤ ∫ x, u x ^ 2 ∂μ := by
  let c := ∫ x, u x * Real.sqrt (f x) ∂μ
  have ht : (∫ x, (2*c)*(u x * Real.sqrt (f x)) - c^2*f x ∂μ) ≤ ∫ x, u x^2 ∂μ := by
    apply integral_mono ((hi.const_mul _).sub (hf.int.const_mul _)) hu
    intro x
    change (2*c)*(u x * Real.sqrt (f x)) - c^2 * f x ≤ u x^2
    nlinarith [sq_nonneg (u x - c*Real.sqrt (f x)),
      show c^2 * Real.sqrt (f x)^2 = c^2 * f x by rw [Real.sq_sqrt (hf.pos x)]]
  rw [integral_sub (hi.const_mul _) (hf.int.const_mul _), integral_const_mul,
    integral_const_mul, hf.mass] at ht
  dsimp only [c] at ht
  linarith

variable [SFinite μ] [SFinite ν]

def product (f : X → ℝ) (g : Y → ℝ) (x : X × Y) := f x.1 * g x.2

theorem law_product (hf : Law μ f) (hg : Law ν g) : Law (μ.prod ν) (product f g) :=
  ⟨fun x => mul_nonneg (hf.pos x.1) (hg.pos x.2), hf.int.mul_prod hg.int,
    by unfold product; rw [integral_prod_mul, hf.mass, hg.mass, one_mul]⟩

/-- Apply the square-root kernel to a test on the first coordinate. -/
def vec (μ : Measure X) (P : X × Y → ℝ) (f : X → ℝ) (y : Y) :=
  ∫ x, Real.sqrt (P (x,y)) * Real.sqrt (f x) ∂μ

/-- Integrate out the second coordinate of two square-root kernels. -/
def reduced (ν : Measure Y) (P : X × Y → ℝ) (a : X × X) :=
  ∫ y, Real.sqrt (P (a.1,y)) * Real.sqrt (P (a.2,y)) ∂ν

private theorem vec_pair (hP : Law (μ.prod ν) P) (hf : Law μ f) (hg : Law ν g) :
    Integrable (fun y => vec μ P f y * Real.sqrt (g y)) ν ∧
    affinity (μ.prod ν) P (product f g) =
      ∫ y, vec μ P f y * Real.sqrt (g y) ∂ν := by
  have hi := root_int hP (law_product hf hg)
  have he : (fun y => ∫ x, Real.sqrt (P (x,y) * product f g (x,y)) ∂μ) =
      fun y => vec μ P f y * Real.sqrt (g y) := by
    funext y
    unfold vec product
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with x
    rw [Real.sqrt_mul (hP.pos _), Real.sqrt_mul (hf.pos _), mul_assoc]
  constructor
  · rw [← he]
    exact hi.integral_prod_right
  · unfold affinity
    rw [integral_prod_symm _ hi, ← he]

private theorem vec_sq (hP : Law (μ.prod ν) P) (hf : Law μ f) :
    Integrable (fun y => vec μ P f y ^ 2) ν ∧
    Integrable (fun x => reduced ν P x * Real.sqrt (twin f x)) (μ.prod μ) ∧
    (∫ y, vec μ P f y ^ 2 ∂ν) =
    ∫ x, reduced ν P x * Real.sqrt (twin f x) ∂μ.prod μ := by
  let A : (X × X) × Y → ℝ := fun t => f t.1.1 * P (t.1.2,t.2)
  let B : (X × X) × Y → ℝ := fun t => f t.1.2 * P (t.1.1,t.2)
  have hA : Law ((μ.prod μ).prod ν) A := by
    have ht := law_product hf hP
    have hm := measurePreserving_prodAssoc μ μ ν
    exact ⟨fun t => mul_nonneg (hf.pos _) (hP.pos _),
      hm.integrable_comp_of_integrable ht.int, (hm.integral_comp' _).trans ht.mass⟩
  have hs : MeasurePreserving (MeasurableEquiv.prodComm (α := X) (β := X))
      (μ.prod μ) (μ.prod μ) := Measure.measurePreserving_swap
  have hB : Law ((μ.prod μ).prod ν) B :=
    hA.relabel (σ := MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl _))
      (hs.prod (MeasurePreserving.id _))
  let k := fun t => Real.sqrt (A t * B t)
  have hi : Integrable k ((μ.prod μ).prod ν) := root_int hA hB
  have h₁ : (fun y => ∫ x, k (x,y) ∂μ.prod μ) = fun y => vec μ P f y ^ 2 := by
    funext y
    unfold vec
    rw [sq, ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with x
    dsimp only [k, A, B]
    rw [Real.sqrt_mul (mul_nonneg (hf.pos _) (hP.pos _)), Real.sqrt_mul (hf.pos _),
      Real.sqrt_mul (hf.pos _)]
    ring
  have h₂ : (fun x => ∫ y, k (x,y) ∂ν) =
      fun x => reduced ν P x * Real.sqrt (twin f x) := by
    funext x
    unfold reduced twin
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    dsimp only [k, A, B]
    rw [Real.sqrt_mul (mul_nonneg (hf.pos _) (hP.pos _)), Real.sqrt_mul (hf.pos _),
      Real.sqrt_mul (hf.pos _), Real.sqrt_mul (hf.pos _)]
    ring
  rw [← h₁, ← h₂]
  exact ⟨hi.integral_prod_right, hi.integral_prod_left,
    (integral_prod_symm _ hi).symm.trans (integral_prod _ hi)⟩

open MeasurableEquiv in
/-- Reassemble the two independent band pairs after grouping like coordinates. -/
def flatten : (X × X) × (Y × Y) ≃ᵐ (X × Y) × (X × Y) :=
  ((prodAssoc.symm.trans (prodComm.prodCongr (MeasurableEquiv.refl _))).trans
    prodAssoc).trans groupBands.symm

theorem preserve_flatten :
    MeasurePreserving flatten ((μ.prod μ).prod (ν.prod ν)) ((μ.prod ν).prod (μ.prod ν)) := by
  have a := MeasurePreserving.symm _ (measurePreserving_prodAssoc (μ.prod μ) ν ν)
  have b : MeasurePreserving Prod.swap ((μ.prod μ).prod ν) (ν.prod (μ.prod μ)) :=
    Measure.measurePreserving_swap
  exact (MeasurePreserving.symm _ preserve_groupBands).comp
    ((measurePreserving_prodAssoc ν (μ.prod μ) ν).comp ((b.prod (MeasurePreserving.id ν)).comp a))

private theorem reduced_sq (hP : Law (μ.prod ν) P) :
    Integrable (fun x => reduced ν P x ^ 2) (μ.prod μ) ∧
    affinity ((μ.prod ν).prod (μ.prod ν)) (twin P) (twin P ∘ swapBand) =
    ∫ x, reduced ν P x ^ 2 ∂μ.prod μ := by
  let k := fun t => Real.sqrt (twin P t * twin P (swapBand t))
  have hi : Integrable k ((μ.prod ν).prod (μ.prod ν)) :=
    root_int hP.twinLaw (hP.twinLaw.relabel preserve_swapBand)
  have hm := preserve_flatten (μ := μ) (ν := ν)
  have hj := hm.integrable_comp_of_integrable hi
  have he : (fun x => ∫ y, (k ∘ flatten) (x,y) ∂ν.prod ν) =
      fun x => reduced ν P x ^ 2 := by
    funext x
    unfold reduced
    rw [sq, ← integral_prod_mul]
    apply integral_congr_ae
    filter_upwards with y
    change Real.sqrt (P (x.1,y.1) * P (x.2,y.2) * (P (x.2,y.1) * P (x.1,y.2))) = _
    rw [Real.sqrt_mul (mul_nonneg (hP.pos _) (hP.pos _)), Real.sqrt_mul (hP.pos _),
      Real.sqrt_mul (hP.pos _)]
    ring
  rw [← he]
  exact ⟨hj.integral_prod_left, (hm.integral_comp' k).symm.trans (integral_prod _ hj)⟩

/-- The fourth power involves only a single pair of bands. -/
theorem purity (hP : Law (μ.prod ν) P) (hf : Law μ f) (hg : Law ν g) :
    affinity (μ.prod ν) P (product f g) ^ 4 ≤
    affinity ((μ.prod ν).prod (μ.prod ν)) (twin P) (twin P ∘ swapBand) := by
  obtain ⟨hv, hu, he⟩ := vec_sq hP hf
  obtain ⟨hi, hi'⟩ := vec_pair hP hf hg
  obtain ⟨hr, hr'⟩ := reduced_sq hP
  rw [hi', hr', show (4 : ℕ) = 2*2 by decide, pow_mul]
  have h := (test_sq hg hv hi).trans_eq he
  exact (pow_le_pow_left₀ (sq_nonneg _) h 2).trans (test_sq hf.twinLaw hr hu)

/-- One short torus suffices. The masses on the two diagonals are a and b.
The predictor predicts one band without using the other. -/
theorem predictor_seed {R S : (X × Y) × (X × Y) → ℝ} {a b d : ℝ}
    (hP : Law (μ.prod ν) P) (hf : Law μ f) (hg : Law ν g)
    (hR : Law ((μ.prod ν).prod (μ.prod ν)) R) (hS : Law ((μ.prod ν).prod (μ.prod ν)) S)
    (ha : 0 < a) (hb : 0 < b)
    (rank : ∀ᵐ x ∂(μ.prod ν).prod (μ.prod ν),
      a^2 * (twin P x * twin P (swapBand x)) = b^2 * (R x * S x))
    (n : ℕ) (H cost : ℕ → ℝ) (start : H 0 = 1)
    (stop : H n = overlap (μ.prod ν) P (product f g))
    (hs : ∀ i < n, H i - H (i+1) ≤ 4 * cost i)
    (budget : (∑ i ∈ Finset.range n, cost i) ≤ 1/900) (hd : d ≤ 3/250) :
    Real.log (a / b) + d < 3/100 := by
  have h := chain hP (law_product hf hg) n H cost start stop hs
  have hq : (224/225 : ℝ) ≤ affinity (μ.prod ν) P (product f g) := by linarith
  have hv := (pow_le_pow_left₀ (by norm_num) hq 4).trans (purity hP hf hg)
  have he := identity (p := twin P) (q := twin P ∘ swapBand) (r := R) (s := S)
    (sq_nonneg a) (sq_nonneg b) rank
  rw [Real.sqrt_sq ha.le, Real.sqrt_sq hb.le] at he
  have hl : a * (224 / 225)^4 ≤ b :=
    (mul_le_mul_of_nonneg_left hv ha.le).trans (he.trans_le
      (mul_le_of_le_one_right hb.le (affinity_bounds hR hS).2))
  have ht : a / b ≤ (225/224)^4 := by
    apply (div_le_iff₀ hb).mpr
    linarith
  linarith [Real.log_le_sub_one_of_pos (div_pos ha hb)]

end TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity
