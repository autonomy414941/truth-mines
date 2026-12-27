module

public import TruthMines.Core.MeasureTheory.GaugeTheory.BandMixed

/-!
# Stability of the swap loss under a change of short law

The estimate charges the squared Hellinger distance after reduction to
the two endpoint bands. A change of support is allowed. The one-sided
linear form allows interval arithmetic with a free rational parameter.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity

open _root_.MeasureTheory MidbandAffinity ConditionalPrediction

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

private def diff (a b : ℝ) := a+b-2*Real.sqrt (a*b)

private theorem dformula {p q : X → ℝ} (hp : Law μ p) (hq : Law μ q) :
    Integrable (fun z => diff (p z) (q z)) μ ∧
    (∫ z, diff (p z) (q z) ∂μ) = 2*(1-affinity μ p q) := by
  have g := (root_int hp hq).const_mul 2
  have h : Integrable (fun z => p z+q z) μ := hp.int.add hq.int
  refine ⟨h.sub g, ?_⟩
  unfold diff affinity
  rw [integral_sub h g, integral_const_mul, integral_add hp.int hq.int, hp.mass, hq.mass]
  ring

private theorem four {p q r s : X → ℝ} (hp : Law μ p) (hq : Law μ q)
    (hr : Law μ r) (hs : Law μ s) (t : ℝ) :
    t * (affinity μ p r + affinity μ q s - (affinity μ p s + affinity μ q r)) ≤
      1-affinity μ p q + t^2*(1-affinity μ r s) := by
  obtain ⟨h1,e1⟩ := dformula hp hq
  obtain ⟨h2,e2⟩ := dformula hr hs
  have h3 : Integrable (fun z => Real.sqrt (p z*r z)+Real.sqrt (q z*s z)) μ :=
    (root_int hp hr).add (root_int hq hs)
  have h4 : Integrable (fun z => Real.sqrt (p z*s z)+Real.sqrt (q z*r z)) μ :=
    (root_int hp hs).add (root_int hq hr)
  have h : (∫ z, 2*t*((Real.sqrt (p z*r z)+Real.sqrt (q z*s z))-
        (Real.sqrt (p z*s z)+Real.sqrt (q z*r z))) ∂μ) ≤
      ∫ z, diff (p z) (q z) + t^2*diff (r z) (s z) ∂μ := by
    apply integral_mono ((h3.sub h4).const_mul (2*t)) (h1.add (h2.const_mul _))
    intro z
    dsimp only [Pi.sub_apply, Pi.add_apply, diff]
    simp only [Real.sqrt_mul (hp.pos _), Real.sqrt_mul (hq.pos _), Real.sqrt_mul (hr.pos _)]
    linarith only [sq_nonneg (Real.sqrt (p z) - Real.sqrt (q z) -
      t*(Real.sqrt (r z)-Real.sqrt (s z))), Real.sq_sqrt (hp.pos z), Real.sq_sqrt (hq.pos z),
      congrArg (fun a : ℝ => t^2*a) (Real.sq_sqrt (hr.pos z)),
      congrArg (fun a : ℝ => t^2*a) (Real.sq_sqrt (hs.pos z))]
  rw [integral_const_mul, integral_sub h3 h4, integral_add (root_int hp hr) (root_int hq hs),
    integral_add (root_int hp hs) (root_int hq hr), integral_add h1 (h2.const_mul _),
    integral_const_mul, e1, e2] at h
  unfold affinity at *
  linarith only [h]

theorem affinity_twin [SFinite μ] {p q : X → ℝ} (hp : Law μ p) (hq : Law μ q) :
    affinity (μ.prod μ) (twin p) (twin q) = affinity μ p q ^ 2 := by
  unfold affinity
  rw [sq, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold twin
  rw [show p z.1*p z.2*(q z.1*q z.2) = p z.1*q z.1*(p z.2*q z.2) by ring,
    Real.sqrt_mul (mul_nonneg (hp.pos _) (hq.pos _))]

theorem affinity_move {p q : X → ℝ} {σ : X ≃ᵐ X} (hσ : MeasurePreserving σ μ μ) :
    affinity μ (p ∘ σ) (q ∘ σ) = affinity μ p q := by
  unfold affinity
  simpa only [Function.comp_apply] using
    hσ.integral_comp' (fun z => Real.sqrt (p z*q z))

variable [SFinite μ] [SFinite ν] {P Q : X × Y → ℝ}

/-- For a pair of bands, this is one minus the swap affinity. -/
def gap (μ : Measure X) (ν : Measure Y) (P : X × Y → ℝ) :=
  1-cross μ ν P P

theorem stability (hP : Law (μ.prod ν) P) (hQ : Law (μ.prod ν) Q)
    {t : ℝ} (ht : 0 ≤ t) :
    (t-t^2)*gap μ ν Q ≤
      (1-t)*gap μ ν P + 2*t*(1-affinity (μ.prod ν) P Q ^ 2) := by
  let m := (μ.prod ν).prod (μ.prod ν)
  have h := four hP.twinLaw (hP.twinLaw.relabel preserve_swapBand)
    hQ.twinLaw (hQ.twinLaw.relabel preserve_swapBand) t
  rw [affinity_move preserve_swapBand, affinity_twin hP hQ] at h
  have hi : affinity m (twin P ∘ swapBand) (twin Q) = cross μ ν P Q := by
    have eq : (twin Q ∘ swapBand) ∘ swapBand = twin Q := rfl
    exact (congrArg (affinity m (twin P ∘ swapBand)) eq.symm).trans
      (affinity_move preserve_swapBand)
  rw [hi] at h
  change t * (_+_ - (cross μ ν P Q + cross μ ν P Q)) ≤
    1-cross μ ν P P + t^2*(1-cross μ ν Q Q) at h
  unfold gap
  linarith only [h, mul_le_mul_of_nonneg_left (mixed hP hQ) ht]

theorem stable_gap (hP : Law (μ.prod ν) P) (hQ : Law (μ.prod ν) Q)
    {t a b c : ℝ} (ht : 0 < t) (h₁ : t < 1) (ha : gap μ ν P ≤ a)
    (hb : 1-affinity (μ.prod ν) P Q ^ 2 ≤ b)
    (hc : (1-t)*a + 2*t*b ≤ (t-t^2)*c) :
    gap μ ν Q ≤ c := by
  have hu : 0 < t-t^2 := by nlinarith
  apply le_of_mul_le_mul_left _ hu
  apply (stability hP hQ ht.le).trans
  exact (add_le_add (mul_le_mul_of_nonneg_left ha (by linarith only [h₁]))
    (mul_le_mul_of_nonneg_left hb (by positivity))).trans hc

end TruthMines.Core.MeasureTheory.GaugeTheory.BandPurity
