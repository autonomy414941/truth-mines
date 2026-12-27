module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BandStability
public import TruthMines.Core.MeasureTheory.GaugeTheory.SlabLogContrast

/-!
# Reweighting the two endpoint bands separately

The tilt can vanish. It suffices that its value on two copies is
unchanged on exchanging the first bands. The log odds and their two
moments in this criterion only involve the positive reference law.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity

open _root_.MeasureTheory MidbandAffinity ConditionalPrediction SlabContrast

private theorem log_cost {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2*(a+b-2*Real.sqrt (a*b)) ≤ (a+b)*odds (Real.sqrt a) (Real.sqrt b)^2 := by
  have h := majorant (odds (Real.sqrt a) (Real.sqrt b)) 0
  rw [← loss_defect (Real.sqrt_pos.mpr ha) (Real.sqrt_pos.mpr hb), loss,
    Real.sq_sqrt ha.le, Real.sq_sqrt hb.le] at h
  rw [Real.sqrt_mul ha.le]
  have g := mul_le_mul_of_nonneg_left h (add_pos ha hb).le
  have hx : 0 < a+b := by positivity
  field_simp at g
  linarith only [g]

private theorem quad {p w : ℝ} (hp : 0 ≤ p) (x h : ℝ) {c : ℝ} (hc : 0 < c) :
    p*w*x ≤ p*x + h*(p*w-p) + c*(p*w^2-2*(p*w)+p) + p*(x-h)^2/(4*c) := by
  rw [← sub_le_iff_le_add]
  field_simp
  linarith only [mul_nonneg hp (sq_nonneg (2*c*(w-1)-(x-h)))]

variable {Z X Y : Type*} [MeasurableSpace Z] [MeasurableSpace X] [MeasurableSpace Y]

private theorem sides {m : Measure Z} {σ : Z ≃ᵐ Z} (hσ : MeasurePreserving σ m m)
    {p q : Z → ℝ} (hp : Integrable p m) (hq : Integrable q m)
    (h : ∀ z, p z + p (σ z) ≤ q z + q (σ z)) :
    (∫ z, p z ∂m) ≤ ∫ z, q z ∂m := by
  have hi : Integrable (fun z => p (σ z)) m := hσ.integrable_comp_of_integrable hp
  have hj : Integrable (fun z => q (σ z)) m := hσ.integrable_comp_of_integrable hq
  have e : (∫ z, p z + p (σ z) ∂m) ≤ (∫ z, q z + q (σ z) ∂m) :=
    integral_mono (hp.add hi) (hq.add hj) h
  rw [integral_add hp hi, integral_add hq hj, hσ.integral_comp' p, hσ.integral_comp' q] at e
  linarith only [e]

/-- Squared log cross odds for a possibly asymmetric pair of bands. -/
def stat (P : X × Y → ℝ) (z : (X × Y) × (X × Y)) :=
  odds (Real.sqrt (twin P z)) (Real.sqrt (twin P (swapBand z))) ^ 2

theorem stat_swap (P : X × Y → ℝ) (z : (X × Y) × (X × Y)) :
    stat P (swapBand z) = stat P z := by
  unfold stat odds
  rw [swap_swap, ← inv_div, Real.log_inv, neg_sq]

variable {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
    {P Q w : X × Y → ℝ}

private def shifted (P Q w : X × Y → ℝ) (h c : ℝ) (z : (X × Y) × (X × Y)) :=
  twin P z * stat P z + h*(twin Q z - twin P z) +
    c*(twin (fun x => P x * (w x)^2) z - 2*twin Q z + twin P z) +
    twin P z * (stat P z - h)^2/(4*c)

private theorem shift_point (hp : ∀ x, 0 < P x) (hw : ∀ x, 0 ≤ w x)
    (hd : ∀ x, Q x = P x*w x) (he : twin w ∘ swapBand = twin w)
    (h : ℝ) {c : ℝ} (hc : 0 < c) (z : (X × Y) × (X × Y)) :
    let f := fun t => 2*(twin Q t - Real.sqrt (twin Q t*twin Q (swapBand t)))
    f z + f (swapBand z) ≤ shifted P Q w h c z + shifted P Q w h c (swapBand z) := by
  have hs : twin w (swapBand z) = twin w z := congrFun he z
  have ht (t) : 0 < twin P t := mul_pos (hp _) (hp _)
  have ht' : 0 ≤ twin w z := mul_nonneg (hw _) (hw _)
  have hf (t) : twin Q t = twin P t * twin w t := by simp only [twin, hd]; ring
  have h2 (t) : twin (fun x => P x * (w x)^2) t = twin P t * twin w t ^ 2 := by
    unfold twin
    ring
  have hg (t) : twin P t * twin w t * stat P t ≤ shifted P Q w h c t := by
    unfold shifted
    rw [hf, h2]
    exact quad (ht t).le _ _ hc
  apply le_trans _ (add_le_add (hg z) (hg (swapBand z)))
  dsimp only
  rw [swap_swap, mul_comm (twin Q (swapBand z)), hf, hf, hs,
    mul_mul_mul_comm, ← sq, Real.sqrt_mul (mul_pos (ht _) (ht _)).le,
    Real.sqrt_sq ht', stat_swap]
  unfold stat
  linarith only [mul_le_mul_of_nonneg_right (log_cost (ht z) (ht (swapBand z))) ht']

/-- The change of endpoint weights is charged by one second moment of
the density ratio and a centered fourth moment of log odds. -/
theorem endpoint (hP : Law (μ.prod ν) P) (hQ : Law (μ.prod ν) Q)
    (hp : ∀ x, 0 < P x) (hw : ∀ x, 0 ≤ w x)
    (hd : ∀ x, Q x = P x*w x) (he : twin w ∘ swapBand = twin w)
    (h : ℝ) {c : ℝ} (hc : 0 < c)
    (h₂ : Integrable (fun x => P x * (w x)^2) (μ.prod ν))
    (hv : Integrable (fun z => twin P z * stat P z) ((μ.prod ν).prod (μ.prod ν)))
    (hv' : Integrable (fun z => twin P z * (stat P z-h)^2) ((μ.prod ν).prod (μ.prod ν))) :
    2*gap μ ν Q ≤ (∫ z, twin P z * stat P z ∂(μ.prod ν).prod (μ.prod ν)) +
      c*((∫ x, P x * (w x)^2 ∂μ.prod ν)^2-1) +
      (∫ z, twin P z * (stat P z-h)^2 ∂(μ.prod ν).prod (μ.prod ν))/(4*c) := by
  let m := (μ.prod ν).prod (μ.prod ν)
  have hq := hQ.twinLaw
  have ht := hP.twinLaw
  have hu : Integrable (fun z => Real.sqrt (twin Q z*twin Q (swapBand z))) m :=
    root_int hq (hq.relabel preserve_swapBand)
  have hi : Integrable (fun z => 2*(twin Q z-Real.sqrt (twin Q z*twin Q (swapBand z)))) m :=
    (hq.int.sub hu).const_mul _
  have h3 : Integrable (twin (fun x => P x*(w x)^2)) m := h₂.mul_prod h₂
  have h4 : Integrable (fun z => twin Q z-twin P z) m := hq.int.sub ht.int
  have h5 : Integrable (fun z => twin (fun x => P x*(w x)^2) z-2*twin Q z) m :=
    h3.sub (hq.int.const_mul 2)
  have h6 : Integrable (fun z => twin (fun x => P x*(w x)^2) z-2*twin Q z+twin P z) m :=
    h5.add ht.int
  have h7 : Integrable (fun z => twin P z*stat P z+h*(twin Q z-twin P z)) m :=
    hv.add (h4.const_mul _)
  have h8 : Integrable (fun z => twin P z*stat P z+h*(twin Q z-twin P z)+
      c*(twin (fun x => P x*(w x)^2) z-2*twin Q z+twin P z)) m := h7.add (h6.const_mul _)
  have hj : Integrable (shifted P Q w h c) m := h8.add (hv'.div_const _)
  have hh := sides preserve_swapBand hi hj (shift_point hp hw hd he h hc)
  unfold shifted at hh
  have eq : (∫ z, twin (fun x => P x*(w x)^2) z ∂m) =
      (∫ x, P x*(w x)^2 ∂μ.prod ν)^2 := by
    unfold twin m
    conv => rhs; rw [sq, ← integral_prod_mul]
  rw [integral_const_mul, integral_sub hq.int hu, integral_add h8 (hv'.div_const _),
    integral_add h7 (h6.const_mul _), integral_add hv (h4.const_mul _), integral_div,
    integral_const_mul, integral_const_mul, integral_sub hq.int ht.int, integral_add h5 ht.int,
    integral_sub h3 (hq.int.const_mul _), integral_const_mul, eq, ht.mass, hq.mass] at hh
  simp only [gap, cross, affinity, Function.comp_apply, m] at *
  linarith only [hh]

end TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity
