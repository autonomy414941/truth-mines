module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismSphereTilt
import Mathlib.Tactic

/-!
# Paying for the reduced horizontal radius

Here H is the horizontal length across both copies of the graph,
k the rung length, D the horizontal repeat count and d the rung
repeat count. Clearing the power y to the number of vertices avoids
any sign condition on k minus this number.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.PrismTilt

open Finset

variable {a y W v Q T : ℝ} {H k n e D d : ℕ}

theorem payment (ha : 1 ≤ a) (hy : 0 ≤ y) (hy' : y ≤ 1) (hw : 0 ≤ W)
    (hv : 0 ≤ v) (hr : 2*a*W ≤ 3) (hq : 0 ≤ Q) (ht : 0 < T)
    (hD : D ≤ e+d) (he : H+k ≤ e+2*d+n)
    (hs : Q*a^e ≤ T^2*y^e) (hl : T ≤ (2/3:ℝ)^d) :
    v^H * (Q*a^D/T) * (W*y^2)^d * y^n ≤ (v*y)^H * y^k := by
  have ha' : 0 ≤ a := zero_le_one.trans ha
  have hq' : Q*a^D/T ≤ (2/3*a)^d * y^e := by
    rw [div_le_iff₀ ht]
    calc
      _ ≤ Q*a^(e+d) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hD) hq
      _ = (Q*a^e)*a^d := by rw [pow_add, mul_assoc]
      _ ≤ T^2*y^e*a^d := mul_le_mul_of_nonneg_right hs (pow_nonneg ha' _)
      _ = T*(T*y^e*a^d) := by ring
      _ ≤ (2/3:ℝ)^d*(T*y^e*a^d) := mul_le_mul_of_nonneg_right hl (by positivity)
      _ = _ := by rw [mul_pow]; ring
  have hr' : (2/3*a*W)^d ≤ (1:ℝ) :=
    pow_le_one₀ (by positivity) (by linarith only [hr])
  calc
    _ ≤ v^H * ((2/3*a)^d*y^e) * (W*y^2)^d * y^n := by gcongr
    _ = (2/3*a*W)^d * (v^H*y^(e+2*d+n)) := by
      rw [pow_add, pow_add, pow_mul, mul_pow W, mul_pow _ W]
      ring
    _ ≤ 1 * (v^H*y^(H+k)) :=
      mul_le_mul hr' (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hy hy' he)
        (pow_nonneg hv _)) (by positivity) zero_le_one
    _ = _ := by rw [one_mul, pow_add, mul_pow, mul_assoc]

variable {I : Type*} [Fintype I]

structure Incidences (s l b : I → ℕ) : Prop where
  proper : ∀ i, l i ≤ s i
  length : ∀ i, l i + b i ≤ 2*s i
  other : ∀ i, 0 < l i → l i + b i + 1 ≤ 2*s i
  two : ∀ i, l i = 0 → 0 < s i → b i + 2 ≤ 2*s i

def extraSum (s l : I → ℕ) := ∑ i, extra (s i) (l i)
def repeats (l : I → ℕ) := ∑ i, (l i - 1)

variable {s t l b c : I → ℕ}

theorem Incidences.repeat_bound (h : Incidences s l b) :
    ∑ i, b i ≤ 2*extraSum s l + repeats l := by
  rw [extraSum, repeats, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h₁ := h.length i
  have h₂ := h.other i
  have h₃ := h.two i
  unfold extra
  omega

theorem count_bound (s l : I → ℕ) :
    ∑ i, s i ≤ extraSum s l + repeats l + Fintype.card I := by
  have h : ∑ _ : I, (1 : ℕ) = Fintype.card I := by simp
  rw [extraSum, repeats, ← h, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold extra
  omega

theorem two_sheets (hs : Incidences s l b) (ht : Incidences t l c)
    (hh : (∑ i, s i) + (∑ i, t i) = H + ∑ i, l i)
    (hd : (∑ i, b i) + (∑ i, c i) = 2*D)
    (ha : 1 ≤ a) (hy : 2*a ≤ 3*y) (hy' : y ≤ 1) (hw : 0 ≤ W)
    (hv : 0 ≤ v) (hr : 2*a*W ≤ 3) :
    v^H * ((∏ i, sphere (s i)) * (∏ i, sphere (t i)) * a^D / (∏ i, sphere (l i))) *
      (W*y^2)^(repeats l) * y^(2*Fintype.card I) ≤
      (v*y)^H * y^(∑ i, l i) := by
  have hp : 0 ≤ a := zero_le_one.trans ha
  have hz : 0 ≤ y := by linarith only [hp,hy]
  have hu (f : I → ℕ) : 0 < ∏ i, sphere (f i) := prod_pos (fun i _ => sphere_pos _)
  refine payment (e := extraSum s l + extraSum t l) ha hz hy' hw hv hr
    (mul_nonneg (hu _).le (hu _).le) (hu _) ?_ ?_ ?_ (rungs l)
  · have h₁ := hs.repeat_bound
    have h₂ := ht.repeat_bound
    omega
  · have h₁ := count_bound s l
    have h₂ := count_bound t l
    omega
  · have h₁ := sheet s l hs.proper hp hy
    have h₂ := sheet t l ht.proper hp hy
    unfold extraSum
    rw [pow_add, pow_add, sq]
    exact (mul_mul_mul_comm _ _ _ _).le.trans
      ((mul_le_mul h₁ h₂ (mul_nonneg (hu _).le (pow_nonneg hp _))
        (mul_nonneg (hu _).le (pow_nonneg hz _))).trans (mul_mul_mul_comm _ _ _ _).le)

end TruthMines.Core.MeasureTheory.GaugeTheory.PrismTilt
