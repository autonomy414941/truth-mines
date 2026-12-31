module

public import TruthMines.Core.Probability.LogConcavity.Real
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Finite-dimensional Prékopa–Leindler

Induction by integrating a single coordinate (the genuine product Lebesgue
measure), followed by dominated convergence. The intermediate Gaussian
bound is only a proof device; the final theorem needs no such bound.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped Topology BigOperators

noncomputable section

namespace TruthMines.Core.Probability.LogConcavity

private def gaussianProduct {n : ℕ} (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ i, Real.exp (-c * x i ^ 2)

private theorem gaussianProduct_pos {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    0 < gaussianProduct c x :=
  Finset.prod_pos fun _ _ ↦ Real.exp_pos _

private theorem gaussianProduct_le_one {n : ℕ} {c : ℝ} (hc : 0 ≤ c) (x : Fin n → ℝ) :
    gaussianProduct c x ≤ 1 := by
  unfold gaussianProduct
  exact Finset.prod_le_one₀ (fun _ _ ↦ (Real.exp_pos _).le) (fun i _ ↦ Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc) (sq_nonneg (x i))))

private theorem gaussianProduct_continuous {n : ℕ} (c : ℝ) :
    Continuous (@gaussianProduct n c) := by
  unfold gaussianProduct
  fun_prop

private theorem gaussianProduct_integrable {n : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (@gaussianProduct n c) :=
  Integrable.fin_nat_prod (fun _ ↦ integrable_exp_neg_mul_sq hc)

private theorem gaussianProduct_cons {n : ℕ} (c a : ℝ) (x : Fin n → ℝ) :
    gaussianProduct c (Fin.cons a x) = Real.exp (-c * a ^ 2) * gaussianProduct c x := by
  simp [gaussianProduct, Fin.prod_univ_succ]

private theorem fin_cons_continuous {n : ℕ} :
    Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Fin.cons (α := fun _ : Fin (n + 1) ↦ ℝ) p.1 p.2) := by
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · simpa only [Fin.cons_zero] using continuous_fst
  · simpa only [Fin.cons_succ, Function.comp_def] using
      (continuous_apply j).comp (continuous_snd : Continuous (Prod.snd : ℝ × (Fin n → ℝ) → _))

private theorem integrable_of_gaussianProduct_le {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ x, f x ≤ C * gaussianProduct c x) : Integrable f :=
  ((gaussianProduct_integrable hc).const_mul C).mono'
    hf.aestronglyMeasurable (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hp x)]; exact hbound x)

private def marginal {n : ℕ} (f : (Fin (n + 1) → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ a, f (Fin.cons a x)

private theorem slice_continuous {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous f) (x : Fin n → ℝ) : Continuous (fun a ↦ f (Fin.cons a x)) :=
  hf.comp (fin_cons_continuous.comp (continuous_id.prodMk continuous_const))

private theorem slice_integrable {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ x, f x ≤ C * gaussianProduct c x) (x : Fin n → ℝ) :
    Integrable (fun a ↦ f (Fin.cons a x)) := by
  refine ((integrable_exp_neg_mul_sq hc).const_mul (C * gaussianProduct c x)).mono'
    (slice_continuous hf x).aestronglyMeasurable (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
  have hb := hbound (Fin.cons a x)
  rw [gaussianProduct_cons] at hb
  convert hb using 1; ring

private theorem marginal_nonneg {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hp : ∀ x, 0 ≤ f x) (x : Fin n → ℝ) : 0 ≤ marginal f x :=
  integral_nonneg fun _ ↦ hp _

private theorem marginal_pos {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 < f x) {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ x, f x ≤ C * gaussianProduct c x) (x : Fin n → ℝ) :
    0 < marginal f x :=
  integral_pos_of_integrable_nonneg_nonzero (slice_continuous hf x)
    (slice_integrable hf (fun x ↦ (hp x).le) hc hbound x)
    (fun _ ↦ (hp _).le) (hp (Fin.cons 0 x)).ne'

private theorem marginal_continuous {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) {C c : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hbound : ∀ x, f x ≤ C * gaussianProduct c x) : Continuous (marginal f) := by
  refine continuous_of_dominated
    (fun x ↦ (slice_continuous hf x).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun a ↦ ?_)
    ((integrable_exp_neg_mul_sq hc).const_mul C) (Eventually.of_forall fun a ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (hp _)]
    have hb := hbound (Fin.cons a x)
    rw [gaussianProduct_cons] at hb
    refine hb.trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (mul_nonneg hC (Real.exp_pos _).le) (gaussianProduct_le_one hc.le x)
  · exact hf.comp (fin_cons_continuous.comp (continuous_const.prodMk continuous_id))

private theorem marginal_bound {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) {C c : ℝ} (hc : 0 < c)
    (hbound : ∀ x, f x ≤ C * gaussianProduct c x) (x : Fin n → ℝ) :
    marginal f x ≤ (C * ∫ a : ℝ, Real.exp (-c * a ^ 2)) * gaussianProduct c x := by
  have h := integral_mono (slice_integrable hf hp hc hbound x)
    ((integrable_exp_neg_mul_sq hc).const_mul (C * gaussianProduct c x))
    (fun a ↦ by
      have h := hbound (Fin.cons a x)
      rw [gaussianProduct_cons] at h
      convert h using 1; ring)
  unfold marginal
  rw [integral_const_mul] at h
  convert h using 1; ring

private theorem integral_marginal {n : ℕ} {f : (Fin (n + 1) → ℝ) → ℝ}
    (hf : Integrable f) : ∫ x, marginal f x = ∫ x, f x := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0).symm
  have heq (p : ℝ × (Fin n → ℝ)) : e p = Fin.cons p.1 p.2 := by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have hi : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ f (Fin.cons p.1 p.2)) (volume.prod volume) := by
    have he' : Integrable (f ∘ e) (volume : Measure (ℝ × (Fin n → ℝ))) :=
      he.integrable_comp_of_integrable (g := f) hf
    rw [show f ∘ e = (fun p ↦ f (Fin.cons p.1 p.2)) by funext p; rw [Function.comp_apply, heq]] at he'
    exact he'
  calc
    _ = ∫ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2) ∂(volume.prod volume) :=
      (integral_prod_symm _ hi).symm
    _ = ∫ p : ℝ × (Fin n → ℝ), f (e p) := by simp only [heq]; rfl
    _ = ∫ x, f x := he.integral_comp' f

private theorem prekopaLeindler_fin_gaussian : ∀ (n : ℕ)
    (f g h : (Fin n → ℝ) → ℝ),
    Continuous f → Continuous g → Continuous h →
    (∀ x, 0 < f x) → (∀ x, 0 < g x) → (∀ x, 0 ≤ h x) →
    ∀ (C c : ℝ), 0 ≤ C → 0 < c →
    (∀ x, f x ≤ C * gaussianProduct c x) →
    (∀ x, g x ≤ C * gaussianProduct c x) →
    (∀ x, h x ≤ C * gaussianProduct c x) →
    ∀ (s t : ℝ), 0 < s → 0 < t → s + t = 1 →
    (∀ x y, f x ^ s * g y ^ t ≤ h (s • x + t • y)) →
    (∫ x, f x) ^ s * (∫ x, g x) ^ t ≤ ∫ x, h x := by
  intro n
  induction n with
  | zero =>
    intro f g h _ _ _ _ _ _ C c _ _ _ _ _ s t _ _ _ H
    have hvol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := Measure.pi_empty_univ (fun _ : Fin 0 ↦ (volume : Measure ℝ))
    have H0 := H (default : Fin 0 → ℝ) default
    rw [show s • (default : Fin 0 → ℝ) + t • default = default from Subsingleton.elim _ _] at H0
    simp only [integral_unique, measureReal_def, hvol, ENNReal.toReal_one, one_smul]
    convert H0 using 3 <;> congr 1 <;> exact Subsingleton.elim _ _
  | succ n ih =>
    intro f g h hf hg hh hp hq hr C c hC hc hfB hgB hhB s t hs ht hst H
    let A := C * ∫ a : ℝ, Real.exp (-c * a ^ 2)
    have hA : 0 ≤ A := mul_nonneg hC (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
    have hM (x y : Fin n → ℝ) :
        marginal f x ^ s * marginal g y ^ t ≤ marginal h (s • x + t • y) := by
      apply prekopaLeindler_real (slice_continuous hf x) (slice_continuous hg y)
        (slice_continuous hh (s • x + t • y))
        (slice_integrable hf (fun z ↦ (hp z).le) hc hfB x)
        (slice_integrable hg (fun z ↦ (hq z).le) hc hgB y)
        (slice_integrable hh hr hc hhB (s • x + t • y))
        (fun _ ↦ hp _) (fun _ ↦ hq _) (fun _ ↦ hr _) hs ht hst
      intro a b
      have heq : Fin.cons (s * a + t * b) (s • x + t • y) =
          s • Fin.cons a x + t • Fin.cons b y := by
        funext i
        refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [heq]
      exact H (Fin.cons a x) (Fin.cons b y)
    have hI := ih (marginal f) (marginal g) (marginal h)
      (marginal_continuous hf (fun x ↦ (hp x).le) hC hc hfB)
      (marginal_continuous hg (fun x ↦ (hq x).le) hC hc hgB)
      (marginal_continuous hh hr hC hc hhB)
      (marginal_pos hf hp hc hfB) (marginal_pos hg hq hc hgB) (marginal_nonneg hr)
      A c hA hc (marginal_bound hf (fun x ↦ (hp x).le) hc hfB)
      (marginal_bound hg (fun x ↦ (hq x).le) hc hgB)
      (marginal_bound hh hr hc hhB) s t hs ht hst hM
    rw [integral_marginal (integrable_of_gaussianProduct_le hf (fun x ↦ (hp x).le) hc hfB),
      integral_marginal (integrable_of_gaussianProduct_le hg (fun x ↦ (hq x).le) hc hgB),
      integral_marginal (integrable_of_gaussianProduct_le hh hr hc hhB)] at hI
    exact hI

private theorem gaussianProduct_eq_exp {n : ℕ} (c : ℝ) (x : Fin n → ℝ) :
    gaussianProduct c x = Real.exp (-c * ∑ i, x i ^ 2) := by
  rw [gaussianProduct, Finset.mul_sum, Real.exp_sum]

private theorem gaussianProduct_logConcave {n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) (x y : Fin n → ℝ) :
    gaussianProduct c x ^ s * gaussianProduct c y ^ t ≤ gaussianProduct c (s • x + t • y) := by
  simp only [gaussianProduct_eq_exp, ← Real.exp_mul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hb (i : Fin n) : ((s • x + t • y) i) ^ 2 ≤ s * x i ^ 2 + t * y i ^ 2 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have he : (s * x i + t * y i) ^ 2 + s * t * (x i - y i) ^ 2 =
        s * x i ^ 2 + t * y i ^ 2 := by
      calc
        _ = (s + t) * (s * x i ^ 2 + t * y i ^ 2) := by ring
        _ = _ := by rw [hst, one_mul]
    linarith [mul_nonneg (mul_nonneg hs ht) (sq_nonneg (x i - y i))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hb i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have := mul_le_mul_of_nonpos_left hsum (neg_nonpos.mpr hc)
  linarith

private def regularize {n : ℕ} (k : ℕ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  min (f x) ((k : ℝ) + 1) * gaussianProduct (((k : ℝ) + 1)⁻¹) x

private theorem regularize_continuous {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : Continuous f)
    (k : ℕ) : Continuous (regularize k f) :=
  (hf.min continuous_const).mul (gaussianProduct_continuous _)

private theorem regularize_nonneg {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (k : ℕ) (x : Fin n → ℝ) : 0 ≤ regularize k f x :=
  mul_nonneg (le_min (hf x) (by positivity)) (gaussianProduct_pos _ _).le

private theorem regularize_pos {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, 0 < f x)
    (k : ℕ) (x : Fin n → ℝ) : 0 < regularize k f x :=
  mul_pos (lt_min (hf x) (by positivity)) (gaussianProduct_pos _ _)

private theorem regularize_le {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    (k : ℕ) (x : Fin n → ℝ) : regularize k f x ≤ f x := by
  unfold regularize
  calc
    _ ≤ min (f x) ((k : ℝ) + 1) * 1 :=
      mul_le_mul_of_nonneg_left (gaussianProduct_le_one (by positivity) _) (le_min (hf x) (by positivity))
    _ ≤ _ := by rw [mul_one]; exact min_le_left _ _

private theorem regularize_gaussian_bound {n : ℕ} (f : (Fin n → ℝ) → ℝ)
    (k : ℕ) (x : Fin n → ℝ) :
    regularize k f x ≤ ((k : ℝ) + 1) * gaussianProduct (((k : ℝ) + 1)⁻¹) x :=
  mul_le_mul_of_nonneg_right (min_le_right _ _) (gaussianProduct_pos _ _).le

private theorem regularize_integrals_tendsto {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hp : ∀ x, 0 ≤ f x) (hi : Integrable f) :
    Tendsto (fun k : ℕ ↦ ∫ x, regularize k f x) atTop (𝓝 (∫ x, f x)) := by
  refine tendsto_integral_of_dominated_convergence f
    (fun k ↦ (regularize_continuous hf k).aestronglyMeasurable) hi
    (fun k ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
  · rw [Real.norm_eq_abs, abs_of_nonneg (regularize_nonneg hp k x)]
    exact regularize_le hp k x
  · have hcast : Tendsto (fun k : ℕ ↦ (k : ℝ) + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have hmin : Tendsto (fun k : ℕ ↦ min (f x) ((k : ℝ) + 1)) atTop (𝓝 (f x)) :=
      tendsto_const_nhds.congr' ((hcast.eventually_ge_atTop (f x)).mono fun k hk ↦ (min_eq_left hk).symm)
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hcast
    have hG : Tendsto (fun k : ℕ ↦ gaussianProduct (((k : ℝ) + 1)⁻¹) x) atTop (𝓝 1) := by
      simp only [gaussianProduct_eq_exp]
      have he : Tendsto (fun k : ℕ ↦ -((k : ℝ) + 1)⁻¹ * ∑ i, x i ^ 2) atTop (𝓝 0) := by
        simpa only [neg_zero, zero_mul] using hinv.neg.mul_const (∑ i, x i ^ 2)
      have h := (Real.continuous_exp.continuousAt (x := (0 : ℝ))).tendsto.comp he
      rw [Real.exp_zero] at h
      exact h.congr (fun k ↦ by rw [Function.comp_apply])
    simpa only [regularize, mul_one] using hmin.mul hG

/-- Prékopa–Leindler on every finite Cartesian power of the real line.
The one-dimensional transport and Fubini steps are proved for Gaussian
dominated functions, then the domination is removed by truncation and
dominated convergence. The final inputs are the ordinary Lebesgue integrals
of continuous integrable densities, not a restricted test family. -/
theorem prekopaLeindler_fin {n : ℕ} {f g h : (Fin n → ℝ) → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h)
    (hfi : Integrable f) (hgi : Integrable g) (hhi : Integrable h)
    (hp : ∀ x, 0 < f x) (hq : ∀ x, 0 < g x) (hr : ∀ x, 0 ≤ h x)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1)
    (H : ∀ x y, f x ^ s * g y ^ t ≤ h (s • x + t • y)) :
    (∫ x, f x) ^ s * (∫ x, g x) ^ t ≤ ∫ x, h x := by
  have Hk (k : ℕ) : (∫ x, regularize k f x) ^ s * (∫ x, regularize k g x) ^ t ≤
      ∫ x, regularize k h x := by
    apply prekopaLeindler_fin_gaussian n (regularize k f) (regularize k g) (regularize k h)
      (regularize_continuous hf k) (regularize_continuous hg k) (regularize_continuous hh k)
      (regularize_pos hp k) (regularize_pos hq k) (regularize_nonneg hr k)
      ((k : ℝ) + 1) (((k : ℝ) + 1)⁻¹) (by positivity) (by positivity)
      (regularize_gaussian_bound f k) (regularize_gaussian_bound g k) (regularize_gaussian_bound h k)
      s t hs ht hst
    intro x y
    let C : ℝ := (k : ℝ) + 1
    have hC : 0 < C := by dsimp [C]; positivity
    have hfp := le_min (hp x).le hC.le
    have hgp := le_min (hq y).le hC.le
    have hM : min (f x) C ^ s * min (g y) C ^ t ≤ min (h (s • x + t • y)) C := by
      apply le_min
      · exact (mul_le_mul (Real.rpow_le_rpow hfp (min_le_left _ _) hs.le)
          (Real.rpow_le_rpow hgp (min_le_left _ _) ht.le) (Real.rpow_nonneg hgp _)
          (Real.rpow_nonneg (hp x).le _)).trans (H x y)
      · calc
          _ ≤ C ^ s * C ^ t :=
            mul_le_mul (Real.rpow_le_rpow hfp (min_le_right _ _) hs.le)
              (Real.rpow_le_rpow hgp (min_le_right _ _) ht.le) (Real.rpow_nonneg hgp _)
              (Real.rpow_nonneg hC.le _)
          _ = C := by rw [← Real.rpow_add hC, hst, Real.rpow_one]
    change (min (f x) C * gaussianProduct C⁻¹ x) ^ s *
      (min (g y) C * gaussianProduct C⁻¹ y) ^ t ≤ _
    rw [Real.mul_rpow hfp (gaussianProduct_pos _ _).le, Real.mul_rpow hgp (gaussianProduct_pos _ _).le]
    calc
      _ = (min (f x) C ^ s * min (g y) C ^ t) *
          (gaussianProduct C⁻¹ x ^ s * gaussianProduct C⁻¹ y ^ t) := by ring
      _ ≤ _ := mul_le_mul hM (gaussianProduct_logConcave (inv_nonneg.mpr hC.le)
          hs.le ht.le hst x y)
          (mul_nonneg (Real.rpow_nonneg (gaussianProduct_pos _ _).le _)
            (Real.rpow_nonneg (gaussianProduct_pos _ _).le _))
          (le_min (hr _) hC.le)
  exact le_of_tendsto_of_tendsto'
    (((regularize_integrals_tendsto hf (fun x ↦ (hp x).le) hfi).rpow_const
      (Or.inr hs.le)).mul ((regularize_integrals_tendsto hg (fun x ↦ (hq x).le) hgi).rpow_const
      (Or.inr ht.le))) (regularize_integrals_tendsto hh hr hhi) Hk

end TruthMines.Core.Probability.LogConcavity
