module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import TruthMines.Results.OrientedSiteSurvival.Rows

/-!
# The oriented square lattice as a row process
-/

@[expose] public section

namespace TruthMines.Results.OrientedSiteSurvival

noncomputable section

variable {E F : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
variable {p : ℝ}

@[simp] lemma coin_dry (f : Bool → E) : coin p false f = f false := rfl

@[simp] lemma coin_const (b : Bool) (x : E) : coin p b (fun _ => x) = x := by
  cases b <;> simp [coin]
  module

lemma coin_add (b : Bool) (f g : Bool → E) :
    coin p b (fun t => f t + g t) = coin p b f + coin p b g := by
  cases b <;> simp [coin, smul_add, add_add_add_comm]

lemma coin_sub (b : Bool) (f g : Bool → E) :
    coin p b (fun t => f t - g t) = coin p b f - coin p b g := by
  cases b <;> simp [coin, smul_sub, sub_add_sub_comm]

lemma coin_scale (b : Bool) (f : Bool → E) (r : ℝ) :
    coin p b (fun t => r • f t) = r • coin p b f := by
  cases b <;> simp [coin]
  module

lemma map_coin (L : E →ₗ[ℝ] F) (b : Bool) (f : Bool → E) :
    L (coin p b f) = coin p b (fun t => L (f t)) := by
  simp [coin, apply_ite L]

lemma coin_cone (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) {f : Bool → Col}
    (h : ∀ t, Cone (f t)) : Cone (coin p b f) := by
  cases b with
  | false => exact h _
  | true => exact .add (.scale _ (sub_nonneg.mpr hp') (h _)) (.scale _ hp (h _))

lemma coin_le (hp : 0 ≤ p) (hp' : p ≤ 1) (b : Bool) {f g : Bool → ℝ}
    (h : ∀ t, f t ≤ g t) : coin p b f ≤ coin p b g := by
  cases b with
  | false => exact h _
  | true =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h false) (sub_nonneg.mpr hp'))
      (mul_le_mul_of_nonneg_left (h true) hp)

lemma map_scan (L : E →ₗ[ℝ] F) (a : Bool) (w : Row) (f : Row → E) :
    L (scan p a w f) = scan p a w (fun v => L (f v)) := by
  induction w generalizing a f with
  | nil => rfl
  | cons b w ih => simp only [scan, map_coin, ih]

lemma generation_le (hp : 0 ≤ p) (hp' : p ≤ 1) (w : Row) {f g : Row → ℝ}
    (h : ∀ v, f v ≤ g v) : generation p w f ≤ generation p w g := by
  unfold generation
  generalize w ++ [false] = u
  generalize false = a
  induction u generalizing a f g with
  | nil => exact h []
  | cons b u ih =>
    rw [scan, scan]
    apply coin_le hp hp'
    intro t
    apply ih
    intro v
    exact h (t :: v)

lemma generation_const (w : Row) (x : E) : generation p w (fun _ => x) = x := by
  unfold generation
  generalize w ++ [false] = u
  generalize false = a
  induction u generalizing a with
  | nil => rfl
  | cons b u ih => simp [scan, ih]

lemma generation_sub (w : Row) (f g : Row → E) :
    generation p w (fun v => f v - g v) = generation p w f - generation p w g := by
  unfold generation
  generalize w ++ [false] = u
  generalize false = a
  induction u generalizing a f g with
  | nil => rfl
  | cons b u ih => simp only [scan, ih, coin_sub]

end

end TruthMines.Results.OrientedSiteSurvival
