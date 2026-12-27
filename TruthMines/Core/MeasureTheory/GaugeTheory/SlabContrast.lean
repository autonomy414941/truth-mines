module

public import TruthMines.Core.MeasureTheory.GaugeTheory.MidbandAffinity

/-!
# A bounded two-slab loss on a pair of short tori

After integrating two disjoint interiors, write the remaining density
as F times G on the product of the two separator spaces. The estimate
uses the independent product of two short laws. It does not require
reflection positivity, full support or conditional density floors.
The bound is exact for symmetric slabs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SlabContrast

open _root_.MeasureTheory MidbandAffinity

/-- Loss from one slab. The value at a double zero is one half. -/
def loss (a b : ℝ) : ℝ := 1/2 - a*b / (a^2+b^2)

theorem loss_swap (a b : ℝ) : loss b a = loss a b := by
  unfold loss
  rw [add_comm (b^2), mul_comm b]

theorem loss_bounds {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ loss a b ∧ loss a b ≤ 1/2 := by
  have h : 0 ≤ a^2+b^2 := by positivity
  refine ⟨?_, sub_le_self _ (div_nonneg (mul_nonneg ha hb) h)⟩
  rcases h.eq_or_lt with he | hp
  · simp [loss, ← he]
  rw [loss, sub_nonneg, div_le_iff₀ hp]
  nlinarith only [sq_nonneg (a-b)]

theorem loss_scale (a b : ℝ) {r : ℝ} (hr : 0 < r) :
    loss (r*a) (r*b) = loss a b := by
  rw [loss, loss, mul_pow, mul_pow, ← mul_add, show r*a*(r*b) = r^2*(a*b) by ring,
    mul_div_mul_left _ _ (pow_pos hr _).ne']

/-- Remainder in the average bound. No cancellation is required
between different pairs of boundary conditions. -/
theorem balance (a b c d : ℝ) :
    a*d+b*c - (a*c+b*d) * (1 - (loss a b + loss c d)) =
      (a*d+b*c) * (a*d-b*c)^2 / ((a^2+b^2)*(c^2+d^2)) := by
  by_cases h : a^2+b^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    simp [ha, hb]
  by_cases g : c^2+d^2 = 0
  · have hc : c = 0 := by nlinarith [sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg c]
    simp [hc, hd]
  unfold loss
  field_simp
  ring

theorem compare {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (a*c+b*d) * (1 - (loss a b + loss c d)) ≤ a*d+b*c := by
  rw [← sub_nonneg, balance]
  positivity

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {F G : X × Y → ℝ}

def short (F G : X × Y → ℝ) (x : X × Y) := F x * G x

def sewn (F G : X × Y → ℝ) (x : (X × Y) × (X × Y)) :=
  twin F x * twin G (swapBand x)

def cost (F G : X × Y → ℝ) (x : (X × Y) × (X × Y)) :=
  loss (twin F x) (twin F (swapBand x)) + loss (twin G x) (twin G (swapBand x))

def bill (F G : X × Y → ℝ) (x : (X × Y) × (X × Y)) :=
  twin (short F G) x * cost F G x

theorem swap_swap (x : (X × Y) × (X × Y)) : swapBand (swapBand x) = x := rfl

theorem cost_swap (F G : X × Y → ℝ) (x : (X × Y) × (X × Y)) :
    cost F G (swapBand x) = cost F G x := by
  rw [cost, cost, swap_swap, loss_swap (twin F x), loss_swap (twin G x)]

private theorem twin_m (h : Measurable F) : Measurable (twin F) :=
  (h.comp measurable_fst).mul (h.comp measurable_snd)

theorem cost_measurable (h : Measurable F) (g : Measurable G) : Measurable (cost F G) := by
  have aux {f : X × Y → ℝ} (hf : Measurable f) :
      Measurable (fun z => loss (twin f z) (twin f (swapBand z))) := by
    have ha := twin_m hf
    have hb := ha.comp swapBand.measurable
    exact measurable_const.sub ((ha.mul hb).div ((ha.pow_const 2).add (hb.pow_const 2)))
  exact (aux h).add (aux g)

theorem cost_bounds (hf : ∀ x, 0 ≤ F x) (hg : ∀ x, 0 ≤ G x)
    (z : (X × Y) × (X × Y)) : 0 ≤ cost F G z ∧ cost F G z ≤ 1 := by
  have ht (z) : 0 ≤ twin F z := mul_nonneg (hf _) (hf _)
  have hu (z) : 0 ≤ twin G z := mul_nonneg (hg _) (hg _)
  unfold cost
  obtain ⟨h₁,h₂⟩ := loss_bounds (ht z) (ht (swapBand z))
  obtain ⟨h₃,h₄⟩ := loss_bounds (hu z) (hu (swapBand z))
  exact ⟨add_nonneg h₁ h₃, by linarith only [h₂, h₄]⟩

omit [MeasurableSpace X] [MeasurableSpace Y] in
private theorem factor (F G : X × Y → ℝ) (x : (X × Y) × (X × Y)) :
    twin (short F G) x = twin F x * twin G x := by
  unfold short twin
  ring

/-- When the two assignments have the same odds the upper bound
has zero pointwise slack. -/
theorem pair_difference (F G : X × Y → ℝ) (x : (X × Y) × (X × Y)) :
    let k := fun z => twin (short F G) z - bill F G z
    let a := twin F x
    let b := twin F (swapBand x)
    let c := twin G x
    let d := twin G (swapBand x)
    sewn F G x + sewn F G (swapBand x) - (k x + k (swapBand x)) =
      (a*d+b*c) * (a*d-b*c)^2 / ((a^2+b^2)*(c^2+d^2)) := by
  dsimp only
  rw [bill, bill, cost_swap, factor, factor, sewn, sewn, swap_swap, cost, ← balance]
  ring

variable [SFinite μ] [SFinite ν]

/-- Integrate the pair identity on two independent short tori. The
last conclusion shows exactness under identical slab weights. -/
theorem two_slabs (hF : Measurable F) (hG : Measurable G)
    (hf : ∀ x, 0 ≤ F x) (hg : ∀ x, 0 ≤ G x)
    (hs : Integrable (short F G) (μ.prod ν))
    (hl : Integrable (sewn F G) ((μ.prod ν).prod (μ.prod ν))) :
    let A := (∫ x, short F G x ∂μ.prod ν)^2
    let B := ∫ z, sewn F G z ∂(μ.prod ν).prod (μ.prod ν)
    let C := ∫ z, bill F G z ∂(μ.prod ν).prod (μ.prod ν)
    Integrable (bill F G) ((μ.prod ν).prod (μ.prod ν)) ∧ A - C ≤ B ∧ (F = G → A - C = B) := by
  let m := (μ.prod ν).prod (μ.prod ν)
  have hm := preserve_swapBand (μ := μ) (ν := ν)
  have ht : Integrable (twin (short F G)) m := hs.mul_prod hs
  have hi : Integrable (bill F G) m := by
    refine ht.mono' (ht.aestronglyMeasurable.mul
      (cost_measurable hF hG).aestronglyMeasurable) ?_
    filter_upwards with z
    have hz : 0 ≤ twin (short F G) z :=
      mul_nonneg (mul_nonneg (hf _) (hg _)) (mul_nonneg (hf _) (hg _))
    rw [Real.norm_eq_abs, bill, abs_of_nonneg (mul_nonneg hz (cost_bounds hf hg z).1)]
    exact mul_le_of_le_one_right hz (cost_bounds hf hg z).2
  let k := fun z => twin (short F G) z - bill F G z
  have hk : Integrable k m := ht.sub hi
  have hks : Integrable (fun z => k (swapBand z)) m := hm.integrable_comp_of_integrable hk
  have hls : Integrable (fun z => sewn F G (swapBand z)) m := hm.integrable_comp_of_integrable hl
  have he : (∫ z, twin (short F G) z ∂m) = (∫ x, short F G x ∂μ.prod ν)^2 := by
    unfold twin m
    rw [integral_prod_mul, sq]
  have hv : (∫ z, k z ∂m) = (∫ x, short F G x ∂μ.prod ν)^2 - ∫ z, bill F G z ∂m := by
    unfold k
    rw [integral_sub ht hi, he]
  have hb : (∫ z, k z + k (swapBand z) ∂m) = 2 * ∫ z, k z ∂m := by
    rw [integral_add hk hks, two_mul]
    exact congrArg (_ + ·) (hm.integral_comp' k)
  have hd : (∫ z, sewn F G z + sewn F G (swapBand z) ∂m) = 2 * ∫ z, sewn F G z ∂m := by
    rw [integral_add hl hls, two_mul]
    exact congrArg (_ + ·) (hm.integral_comp' (sewn F G))
  refine ⟨hi, ?_, ?_⟩
  · have h : (∫ z, k z + k (swapBand z) ∂m) ≤
        ∫ z, sewn F G z + sewn F G (swapBand z) ∂m := by
      apply integral_mono (hk.add hks) (hl.add hls)
      intro z
      apply sub_nonneg.mp
      change 0 ≤ sewn F G z + sewn F G (swapBand z) - (k z + k (swapBand z))
      unfold k
      rw [pair_difference]
      have ha (w) : 0 ≤ twin F w := mul_nonneg (hf _) (hf _)
      have hc (w) : 0 ≤ twin G w := mul_nonneg (hg _) (hg _)
      exact div_nonneg (mul_nonneg (add_nonneg (mul_nonneg (ha _) (hc _))
        (mul_nonneg (ha _) (hc _))) (sq_nonneg _)) (by positivity)
    rw [hb, hd, hv] at h
    exact le_of_mul_le_mul_left h (by norm_num)
  intro h
  have hj : (∫ z, k z + k (swapBand z) ∂m) =
      ∫ z, sewn F G z + sewn F G (swapBand z) ∂m := by
    apply integral_congr_ae
    filter_upwards with z
    apply Eq.symm
    apply sub_eq_zero.mp
    unfold k
    rw [pair_difference, h]
    simp [mul_comm]
  rw [hb, hd, hv] at hj
  exact mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) hj

end TruthMines.Core.MeasureTheory.GaugeTheory.SlabContrast
