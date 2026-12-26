module

public import TruthMines.Results.SphericalSlicing.Gap

/-!
# Finite differences of bounded scalar tests
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

def delta : ℕ → ℝ → (ℝ → ℝ) → ℝ → ℝ
  | 0, _, f => f
  | k+1, h, f => fun t => delta k h f t - delta k h f (t+h)

lemma delta_add (m k : ℕ) (h : ℝ) (f : ℝ → ℝ) :
    delta (m+k) h f = delta k h (delta m h f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [delta, ih]

variable {f : ℝ → ℝ} {B : ℝ}

lemma delta_bound (hb : ∀ t, |f t| ≤ B) (k : ℕ) (h t : ℝ) :
    |delta k h f t| ≤ 2^k * B := by
  induction k generalizing t with
  | zero => simpa [delta] using hb t
  | succ k ih =>
    rw [delta]
    exact (abs_sub ..).trans ((add_le_add (ih t) (ih (t+h))).trans (by rw [pow_succ]; linarith))

lemma delta_measurable (hm : Measurable f) (k : ℕ) (h : ℝ) : Measurable (delta k h f) := by
  induction k with
  | zero => exact hm
  | succ k ih => exact ih.sub (ih.comp (measurable_id.add_const h))

lemma delta_smul (k : ℕ) (a h t : ℝ) (f : ℝ → ℝ) :
    delta k h (fun u => f (u*a)) t = delta k (h*a) f (t*a) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => simp only [delta, ih, add_mul]

def blur (v : NNReal) (a : ℝ) (f : ℝ → ℝ) (t : ℝ) :=
  ∫ z, f (t+a*z) ∂gaussianReal 0 v

variable (v : NNReal) (a : ℝ)

lemma blur_bound (hb : ∀ t, |f t| ≤ B) (t : ℝ) : |blur v a f t| ≤ B :=
  abs_mean_le (fun _ => hb _)

lemma blur_measurable (hm : Measurable f) : Measurable (blur v a f) := by
  apply measurable_integral
  exact hm.comp (measurable_fst.add (measurable_const.mul measurable_snd))

lemma delta_blur (hm : Measurable f) (hb : ∀ t, |f t| ≤ B) (k : ℕ) (h : ℝ) :
    delta k h (blur v a f) = blur v a (delta k h f) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext t
    simp only [delta, ih]
    have hi (s : ℝ) : Integrable (fun z => delta k h f (s+a*z)) (gaussianReal 0 v) :=
      int_bounded ((delta_measurable hm k h).comp (by fun_prop)) (K := 2^k * B)
        fun _ => delta_bound hb _ _ _
    rw [blur, blur, ← integral_sub (hi t) (hi (t+h)), blur]
    simp only [add_right_comm t h]

lemma blur_succ (hm : Measurable f) (hb : ∀ t, |f t| ≤ B) :
    blur (1+v) a f = blur 1 a (blur v a f) := by
  funext t
  have he := gaussianReal_conv_gaussianReal (m₁ := 0) (m₂ := 0) (v₁ := 1) (v₂ := v)
  rw [zero_add] at he
  have hi : Integrable (fun z => f (t+a*z)) (gaussianReal 0 (1+v)) :=
    int_bounded (hm.comp (by fun_prop)) (K := B) (fun _ => hb _)
  rw [← he] at hi
  rw [blur, ← he, integral_conv hi]
  simp only [mul_add, ← add_assoc, blur]

lemma blur_scale (hm : Measurable f) (k : ℕ) (t : ℝ) :
    blur k a f t = blur 1 (a * √(k:ℝ)) f t := by
  have H := gaussianReal_map_const_mul (μ := 0) (v := 1) (√(k:ℝ))
  have hk : (NNReal.mk (√(k:ℝ)^2) (sq_nonneg _) : NNReal) = k := by
    ext; simp [sq_sqrt]
  rw [mul_zero, mul_one, hk] at H
  rw [blur, ← H, integral_map (f := fun z => f (t+a*z)) (by fun_prop) (hm.comp (by fun_prop)).aestronglyMeasurable]
  simp only [blur, mul_assoc]

end TruthMines.SphericalSlicing.Sharp
