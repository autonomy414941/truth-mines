module

public import TruthMines.CycleColoring.Series

/-!
# Solving identities degree by degree

Only constant-one inverses are needed. We use the same coefficient
recursion for these, for the scalar generating function of interval
weights, and for auxiliary series in the positivity argument.
-/

@[expose] public noncomputable section

namespace TruthMines.CycleColoring.Series

variable {α : Type}

def scale (t : ℝ) : Series α →+* Series α where
  toFun f := make fun w => t ^ w.length * cf f w
  map_zero' := by ext; simp
  map_one' := by ext w; cases w <;> simp
  map_add' f g := by ext; simp [mul_add]
  map_mul' f g := by
    ext w
    simp only [cf_make, cf_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have h : w.length = (w.take i).length + (w.drop i).length := by
      rw [← List.length_append, List.take_append_drop]
    rw [← mul_mul_mul_comm, ← pow_add, ← h]

@[simp] theorem cf_scale (t : ℝ) (f : Series α) (w) :
    cf (scale t f) w = t ^ w.length * cf f w := rfl

@[simp] theorem cf_scale_nil (t : ℝ) (f : Series α) :
    cf (scale t f) [] = cf f [] := by simp

theorem scale_scale (s t : ℝ) (f : Series α) :
    scale s (scale t f) = scale (s * t) f := by
  ext; simp [mul_pow, mul_assoc]

@[simp] theorem scale_one (f : Series α) : scale 1 f = f := by ext; simp

@[simp] theorem scale_smul (t x : ℝ) (f : Series α) :
    scale t (x • f) = x • scale t f := by ext; simp [mul_left_comm]

/-- Equality in degrees strictly less than n. -/
def Agree (n : ℕ) (f g : Series α) : Prop := ∀ w, w.length < n → cf f w = cf g w

variable {n : ℕ} {f g u v : Series α}

theorem Agree.symm (h : Agree n f g) : Agree n g f := fun w hw => (h w hw).symm

theorem Agree.scale (h : Agree n f g) (t : ℝ) : Agree n (scale t f) (scale t g) :=
  fun w hw => by rw [cf_scale, cf_scale, h w hw]

theorem Agree.mul (h : Agree n f g) (k : Agree n u v) : Agree n (f * u) (g * v) := by
  intro w hw
  rw [cf_mul, cf_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h _ (by simp; omega), k _ (by simp; omega)]

theorem Agree.diff_mul (h : Agree n f g) (u : Series α) (w : List α) (hw : w.length ≤ n) :
    cf ((f - g) * u) w = (cf f w - cf g w) * cf u [] := by
  rw [cf_mul, Finset.sum_range_succ, Finset.sum_eq_zero]
  · simp
  · intro i hi
    have := Finset.mem_range.mp hi
    simp [h (w.take i) (by simp; omega)]

theorem Agree.mul_diff (h : Agree n f g) (u : Series α) (w : List α) (hw : w.length ≤ n) :
    cf (u * (f - g)) w = cf u [] * (cf f w - cf g w) := by
  rw [cf_mul, Finset.sum_range_succ', Finset.sum_eq_zero]
  · simp
  · intro i hi
    have := Finset.mem_range.mp hi
    simp [h (w.drop (i+1)) (by simp; omega)]

theorem Agree.product_diff (h : Agree n f g) (k : Agree n u v)
    (w : List α) (hw : w.length ≤ n) :
    cf (f * u) w - cf (g * v) w =
      (cf f w - cf g w) * cf u [] + cf g [] * (cf u w - cf v w) := by
  rw [← h.diff_mul u w hw, ← k.mul_diff g w hw, sub_mul, mul_sub, cf_sub, cf_sub]
  ring

/-- The diagonal of the system in each positive degree is a nonzero scalar. -/
structure Triangular (R : Series α → Series α) (k : ℕ → ℝ) : Prop where
  base (f : Series α) : cf f [] = 1 → cf (R f) [] = 0
  regular (n : ℕ) : 0 < n → k n ≠ 0
  step (f g : Series α) : cf f [] = 1 → cf g [] = 1 → ∀ w, Agree w.length f g →
    cf (R f) w - cf (R g) w = k w.length * (cf f w - cf g w)

namespace Triangular

variable {R : Series α → Series α} {k : ℕ → ℝ} (h : Triangular R k)
include h

theorem approx (n : ℕ) :
    ∃ f, cf f [] = 1 ∧ ∀ w, w.length ≤ n → cf (R f) w = 0 := by
  induction n with
  | zero =>
    refine ⟨1, by simp, fun w hw => ?_⟩
    have : w = [] := by simpa using hw
    exact this ▸ h.base 1 (by simp)
  | succ n ih =>
    obtain ⟨f, hf, hr⟩ := ih
    let g := make fun w => if w.length = n + 1 then cf f w - cf (R f) w / k (n+1)
      else cf f w
    have hg : cf g [] = 1 := by simp [g, hf]
    refine ⟨g, hg, fun w hw => ?_⟩
    have e := h.step g f hg hf w (fun z hz => by simp [g, show z.length ≠ n + 1 by omega])
    by_cases hn : w.length = n + 1
    · simp only [g, cf_make, hn, ite_true] at e
      have hk := h.regular (n+1) (by omega)
      rw [sub_sub_cancel_left, mul_neg, mul_div_cancel₀ _ hk] at e
      linarith
    · simpa [g, hn, hr w (by omega)] using e

theorem determinate (hf : cf f [] = 1) (hg : cf g [] = 1)
    (fr : ∀ w, w.length ≤ n → cf (R f) w = 0)
    (gr : ∀ w, w.length ≤ n → cf (R g) w = 0) :
    ∀ w, w.length ≤ n → cf f w = cf g w := by
  intro w
  induction w using WellFounded.induction (measure (List.length (α := α))).wf with
  | h w ih =>
    intro hw
    by_cases h0 : w = []
    · simp [h0, hf, hg]
    have hn : 0 < w.length := List.length_pos_iff.mpr h0
    have e := h.step f g hf hg w (fun z hz => ih z hz (by omega))
    rw [fr w hw, gr w hw, sub_self] at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp e.symm).resolve_left (h.regular _ hn))

theorem solve : ∃ f, cf f [] = 1 ∧ R f = 0 := by
  choose F hF rF using h.approx
  let f := make fun w => cf (F w.length) w
  have hf : cf f [] = 1 := hF 0
  refine ⟨f, hf, ?_⟩
  ext w
  have hag : Agree w.length f (F w.length) := by
    intro z hz
    exact h.determinate (hF z.length) (hF w.length) (rF z.length)
      (fun u hu => rF _ u (by omega)) z le_rfl
  have e := h.step f _ hf (hF _) w hag
  simpa [f, rF _ w le_rfl] using e

theorem unique (hf : cf f [] = 1) (hg : cf g [] = 1) (fr : R f = 0) (gr : R g = 0) :
    f = g := by
  ext w
  exact h.determinate hf hg (fun _ _ => by simp [fr]) (fun _ _ => by simp [gr]) w le_rfl

end Triangular

theorem right_inverse (hf : cf f [] = 1) : ∃ u, cf u [] = 1 ∧ f * u = 1 := by
  have t : Triangular (fun u => f * u - 1) (fun _ => 1) := {
    base u hu := by simp [hf, hu]
    regular _ _ := one_ne_zero
    step u v _ _ w h := by
      have e := h.mul_diff f w le_rfl
      rw [mul_sub, cf_sub, hf] at e
      simp only [cf_sub, sub_sub_sub_cancel_right]
      exact e }
  simpa only [sub_eq_zero] using t.solve

/-- All the inverses in this construction have constant coefficient one. -/
instance : Inv (Series α) := by
  classical
  exact ⟨fun f => if h : cf f [] = 1 then (right_inverse h).choose else 0⟩

@[simp] theorem cf_inv_nil (hf : cf f [] = 1) : cf f⁻¹ [] = 1 := by
  classical
  change cf (if h : cf f [] = 1 then (right_inverse h).choose else 0) [] = 1
  simp only [hf, ↓reduceDIte]
  exact (right_inverse hf).choose_spec.1

@[simp] theorem mul_inv (hf : cf f [] = 1) : f * f⁻¹ = 1 := by
  classical
  change f * (if h : cf f [] = 1 then (right_inverse h).choose else 0) = 1
  simp only [hf, ↓reduceDIte]
  exact (right_inverse hf).choose_spec.2

@[simp] theorem inv_mul (hf : cf f [] = 1) : f⁻¹ * f = 1 := by
  have e : f = f⁻¹⁻¹ := by
    calc
      f = f * (f⁻¹ * f⁻¹⁻¹) := by rw [mul_inv (cf_inv_nil hf), mul_one]
      _ = _ := by rw [← mul_assoc, mul_inv hf, one_mul]
  conv_rhs => rw [← mul_inv (cf_inv_nil hf)]
  exact congrArg (f⁻¹ * ·) e

@[simp] theorem inv_mul_cancel (hf : cf f [] = 1) (u : Series α) : f⁻¹ * (f * u) = u := by
  rw [← mul_assoc, inv_mul hf, one_mul]

@[simp] theorem mul_inv_cancel (hf : cf f [] = 1) (u : Series α) : f * (f⁻¹ * u) = u := by
  rw [← mul_assoc, mul_inv hf, one_mul]

theorem inv_eq (hf : cf f [] = 1) (h : f * g = 1) : f⁻¹ = g := by
  rw [← inv_mul_cancel hf g, h, mul_one]

theorem inv_prod (hf : cf f [] = 1) (hg : cf g [] = 1) : (f * g)⁻¹ = g⁻¹ * f⁻¹ := by
  apply inv_eq (by simp [hf, hg])
  rw [mul_assoc, mul_inv_cancel hg, mul_inv hf]

@[simp] theorem scale_inv (t : ℝ) (hf : cf f [] = 1) :
    scale t f⁻¹ = (scale t f)⁻¹ := by
  symm
  apply inv_eq (by simp [hf])
  rw [← map_mul, mul_inv hf, map_one]

theorem Agree.inv_diff (h : Agree n f g) (hf : cf f [] = 1) (hg : cf g [] = 1)
    (w : List α) (hw : w.length ≤ n) :
    cf f⁻¹ w - cf g⁻¹ w = cf g w - cf f w := by
  have k : Agree n (g * g⁻¹) (f * g⁻¹) := h.symm.mul (fun _ _ => rfl)
  have e := k.mul_diff f⁻¹ w hw
  rw [cf_inv_nil hf, one_mul, ← cf_sub, ← sub_mul, h.symm.diff_mul _ _ hw, cf_inv_nil hg,
    mul_one] at e
  rwa [sub_mul, mul_sub, inv_mul_cancel hf, mul_inv hg, mul_one, cf_sub] at e

theorem Agree.inv (h : Agree n f g) (hf : cf f [] = 1) (hg : cf g [] = 1) :
    Agree n f⁻¹ g⁻¹ := fun w hw =>
  sub_eq_zero.mp ((h.inv_diff hf hg w hw.le).trans (sub_eq_zero.mpr (h w hw).symm))

end TruthMines.CycleColoring.Series
