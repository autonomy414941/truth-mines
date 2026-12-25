module

public import TruthMines.Results.RamseyMultiplicity.OptimalBias
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Bias quantization and lower bounds for the other quadratic signs

A negative bias doubles on cutting by a positive nonradical pivot. Iterating
until there is no such pivot shows that the initial bias is a negative
reciprocal power of two, even without any rank or nondegeneracy assumption.

For nonnegative bias the two counts together are at least the random
benchmark. In the balanced case the radical has equal mass of both signs.
Passing to the common orthogonal complement of a nonorthogonal pair
multiplies the radical mass by four. This controls the deficit in the
negative count by the excess contributed by positive radical pivots.
-/

@[expose] public section

namespace TruthMines.Results.RamseyMultiplicity

open Finset
variable {V : Type} [AddCommGroup V] [Fintype V]
variable {Q : Quadratic V} {w : V → ℚ} {g : ℚ}

omit [Fintype V] in
theorem marked_nonneg (hw : ∀ a, 0 ≤ w a) {h : ℚ} (hh : h = 1 ∨ h = -1) (a : V) :
    0 ≤ marked Q w h a := by
  apply mul_nonneg (hw a)
  rcases hh with rfl|rfl <;> rcases Q.sign a with hs|hs <;> norm_num [hs]

omit [Fintype V] in
theorem link_nonneg (hw : ∀ a, 0 ≤ w a) (a x : V) :
    0 ≤ link Q (-1) w a x := by
  apply mul_nonneg (hw x)
  rcases Q.sign (a+x) with hs|hs <;> norm_num [hs]

theorem negative_count_nonneg (n : ℕ) (hw : ∀ a, 0 ≤ w a) :
    0 ≤ count Q (-1) n w := by
  induction n generalizing w with
  | zero => simp [count]
  | succ n ih =>
    rw [count]
    exact sum_nonneg fun a _ => mul_nonneg (hw a) (ih (link_nonneg hw a))

omit [Fintype V] in
theorem cut_nonneg (hw : ∀ a, 0 ≤ w a) (a x : V) : 0 ≤ Q.cut w a x := by
  apply mul_nonneg (hw x)
  rcases Q.bsign a x with hs|hs <;> norm_num [hs]

def radicalMass (Q : Quadratic V) (w : V → ℚ) := ∑ a, w a * Q.coeff w a

namespace Law
variable (H : Law Q w g)
include H

theorem weight_nonneg (a : V) : 0 ≤ w a := by
  by_contra! h
  have hh : ∑ x, w x ≤ 0 := by
    apply sum_nonpos
    intro x _
    by_cases hx : w x = 0
    · exact hx.le
    have he := H.shift x hx 0
    have ha := H.shift a h.ne 0
    rw [add_zero] at he ha
    exact (he.trans ha.symm).trans_le h.le
  linarith [H.mass]

theorem negative_dyadic (hg : g < 0) : ∃ m : ℕ, 1 ≤ m ∧ g = -d m := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < -g by linarith)
    (show (1/2:ℚ) < 1 by norm_num)
  change d k < -g at hk
  induction k generalizing w g with
  | zero =>
    have hu := sum_nonneg (s := univ) (fun a _ => marked_nonneg (Q := Q) H.weight_nonneg
      (h := 1) (.inl rfl) a)
    rw [H.marked_mass] at hu
    norm_num [d] at hk
    linarith
  | succ k ih =>
    by_cases h : ∃ a, w a ≠ 0 ∧ Q.q a = 1 ∧ ¬ Q.rad w a
    · obtain ⟨a, ha, he, hr⟩ := h
      have hl := H.cut_law ha hr
      rw [he, show g * (1+1) = 2*g by ring] at hl
      rw [d_succ] at hk
      obtain ⟨m, hm, he⟩ := ih hl (by linarith) (by linarith)
      exact ⟨m+1, by omega, by rw [d_succ]; linarith⟩
    have he : 1 + 1*g = 2*(g*g) := by
      rw [← H.marked_mass, ← H.radical_mass hg.ne, mul_sum]
      apply sum_congr rfl
      intro a _
      by_cases ha : w a = 0
      · simp [marked, ha]
      by_cases hr : Q.rad w a
      · rw [H.coeff_rad hr]
        unfold marked
        rw [H.rad_sign hg.ne ha hr]; ring
      have hs := (Q.sign a).resolve_left (fun hs => h ⟨a, ha, hs, hr⟩)
      simp [marked, H.coeff_zero hr, hs]
    have hf : (g-1)*(2*g+1) = 0 := by linarith
    refine ⟨1, le_rfl, ?_⟩
    norm_num [d]
    linarith [(mul_eq_zero.mp hf).resolve_left (by linarith)]

theorem radical_nonneg (hw : ∀ a, 0 ≤ w a) : 0 ≤ radicalMass Q w := by
  apply sum_nonneg
  intro a _
  by_cases hr : Q.rad w a
  · simpa [H.coeff_rad hr] using hw a
  · simp [H.coeff_zero hr]

theorem marked_radical :
    ∑ a, marked Q w 1 a * Q.coeff w a = radicalMass Q w + g*g := by
  simp only [marked, one_mul, mul_add, mul_one, add_mul, sum_add_distrib, H.signed_radical_mass]
  rfl

/-- A positive pivot doubles either the total weight or the bias. -/
theorem positive_lower (n : ℕ) (hw : ∀ a, 0 ≤ w a) (hg : 0 ≤ g) :
    1 + (2^n-1)*g + (2^(n-1)-1)*radicalMass Q w ≤ count Q 1 n (marked Q w 1) := by
  induction n generalizing w g with
  | zero => simp [count]
  | succ n ih =>
    have hp : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
    have hbase {u : V → ℚ} {x : ℚ} (L : Law Q u x) (hu : ∀ a, 0 ≤ u a) (hx : 0 ≤ x) :
        1 + (2^n-1)*x ≤ count Q 1 n (marked Q u 1) := by
      exact le_trans (le_add_of_nonneg_right (mul_nonneg
        (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (L.radical_nonneg hu))) (ih L hu hx)
    rw [count, Nat.add_sub_cancel]
    calc
      _ ≤ ∑ a, marked Q w 1 a * (1+2*(2^n-1)*g + (2^n-1)*Q.coeff w a) := by
        simp only [mul_add (marked Q w 1 _) (1+_), mul_left_comm (marked Q w 1 _) (2^n-1),
          sum_add_distrib, ← sum_mul, ← mul_sum, H.marked_radical, H.marked_mass]
        rw [pow_succ]
        linarith [mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg g)]
      _ ≤ _ := by
        apply sum_le_sum
        intro a _
        by_cases ha : w a = 0
        · simp [marked, ha]
        rcases Q.sign a with hs|hs
        · apply mul_le_mul_of_nonneg_left _ (marked_nonneg hw (.inl rfl) a)
          by_cases hr : Q.rad w a
          · have he : link Q 1 (marked Q w 1) a = fun x => 2 * marked Q w 1 x := by
              funext x
              unfold link marked
              by_cases hx : w x = 0
              · simp [hx]
              rw [Q.polar, hs, hr x hx]
              rcases Q.sign x with h|h <;> rw [h] <;> ring
            rw [H.coeff_rad hr, he, count_scale]
            apply le_trans _ (mul_le_mul_of_nonneg_left (hbase H hw hg) (by positivity))
            by_cases hn : n = 0
            · subst n; norm_num
            have ht : (2:ℚ) ≤ 2^n := by
              simpa using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) (show 1 ≤ n by omega)
            linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hp)) hg]
          · have he : link Q 1 (marked Q w 1) a = marked Q (Q.cut w a) 1 := by
              funext x
              unfold link marked Quadratic.cut
              rw [Q.polar, hs]
              rcases Q.sign x with h|h <;> rw [h] <;> ring
            rw [H.coeff_zero hr, he]
            have hl := H.cut_law ha hr
            rw [hs] at hl
            linarith [hbase hl (cut_nonneg hw a) (by positivity)]
        · simp [marked, hs]

theorem pair_radical {a b : V} (ha : w a ≠ 0) (hb : w b ≠ 0) (hab : Q.b a b = -1) :
    radicalMass Q (Q.cut (Q.cut w a) b) = 4 * radicalMass Q w := by
  unfold radicalMass
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  by_cases hx : w x = 0
  · simp [Quadratic.cut, hx]
  have hax : Q.b a x = -1 → ¬ Q.rad w x := by
    intro he hr
    rw [Q.symm, hr a ha] at he
    norm_num at he
  have hbx : Q.b b x = -1 → ¬ Q.rad w x := by
    intro he hr
    rw [Q.symm, hr b hb] at he
    norm_num at he
  rcases Q.bsign a x with h|h
  · rcases Q.bsign b x with k|k
    · have hxa : ¬ Q.rad w (x+a) := by
        intro hr
        have := hr b hb
        rw [Q.add_left, Q.symm x, k, hab] at this
        norm_num at this
      have hxb : ¬ Q.rad w (x+b) := by
        intro hr
        have := hr a ha
        rw [Q.add_left, Q.symm x, h, Q.symm b, hab] at this
        norm_num at this
      have hxab : ¬ Q.rad w (x+a+b) := by
        intro hr
        have := hr b hb
        rw [Q.add_left, Q.add_left, Q.symm x, k, hab, Q.alt] at this
        norm_num at this
      have he : Q.coeff (Q.cut (Q.cut w a) b) x =
          Q.coeff w x + Q.coeff w (x+a) + Q.coeff w (x+b) + Q.coeff w (x+a+b) := by
        simp only [Quadratic.coeff, ← sum_add_distrib]
        apply sum_congr rfl
        intro y _
        simp only [Quadratic.cut, Q.add_left]
        ring
      rw [he, H.coeff_zero hxa, H.coeff_zero hxb, H.coeff_zero hxab]
      simp only [Quadratic.cut, h, k]
      ring
    · simp [Quadratic.cut, k, H.coeff_zero (hbx k)]
  · simp [Quadratic.cut, h, H.coeff_zero (hax h)]

theorem balanced_blue (n : ℕ) {h : ℚ} (hh : h = 1 ∨ h = -1) (hg : g = 0) :
    1 - (2^n-1)/3 * radicalMass Q w ≤ count Q (-1) n (marked Q w h) := by
  subst g
  have hr := H.radical_nonneg H.weight_nonneg
  induction n using Nat.twoStepInduction generalizing h w with
  | zero => simp [count]
  | one => simp only [count, mul_one, H.marked_mass]; linarith
  | more n ih _ =>
    let r := radicalMass Q w
    let u := 1 - (2^n-1)/3 * (4*r)
    have hw := marked_nonneg (Q := Q) H.weight_nonneg hh
    calc
      _ ≤ (1-r) * u := by
        have ht : (1:ℚ) ≤ 2^n := one_le_pow₀ (by norm_num)
        unfold u
        rw [pow_add]
        linarith [mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg r)]
      _ = (∑ a, marked Q w h a * ∑ b, link Q (-1) (marked Q w h) a b) * u := by
        rw [H.pair_mass_general hh]
        simp [r, radicalMass]
      _ ≤ _ := by
        rw [sum_mul, count]
        apply sum_le_sum
        intro a _
        by_cases hz : marked Q w h a = 0
        · simp [hz]
        rw [mul_assoc, count, sum_mul]
        apply mul_le_mul_of_nonneg_left _ (hw a)
        apply sum_le_sum
        intro b _
        by_cases hz' : link Q (-1) (marked Q w h) a b = 0
        · simp [hz']
        obtain ⟨ha,hb,hab,hl,he⟩ := H.blue_pivot n hh hz hz'
        rw [he]
        apply mul_le_mul_of_nonneg_left _ (link_nonneg hw a b)
        rw [mul_zero] at hl
        have hi := ih (h := -h) (by rcases hh with rfl|rfl <;> simp) hl
          (hl.radical_nonneg hl.weight_nonneg)
        rw [H.pair_radical ha hb hab] at hi
        exact hi

theorem nonnegative_bias (n : ℕ) (hn : 3 ≤ n) (hg : 0 ≤ g) :
    2 ≤ count Q 1 (n+1) w + count Q (-1) (n+1) w := by
  rw [H.root_count, H.root_count]
  have hr := H.positive_lower n H.weight_nonneg hg
  have hm := H.radical_nonneg H.weight_nonneg
  have he : (2:ℚ)^n = 2^(n-1)*2 := by
    conv => lhs; arg 2; rw [show n = n-1+1 by omega]
    rw [pow_succ]
  have hp : (2:ℚ) ≤ 2^(n-1) := by
    simpa using pow_le_pow_right₀ (show (1:ℚ) ≤ 2 by norm_num) (show 1 ≤ n-1 by omega)
  rcases hg.eq_or_lt with hg|hg
  · have hb := H.balanced_blue n (h := -1) (.inr rfl) hg.symm
    rw [he, ← hg] at hr
    rw [he] at hb
    linarith [mul_nonneg (sub_nonneg.mpr hp) hm]
  have hu : 1 + (2^n-1)*g ≤ count Q 1 n (marked Q w 1) :=
    (le_add_of_nonneg_right (mul_nonneg (by linarith) hm)).trans hr
  have hb : 1 - (2^n-1)*g ≤ count Q (-1) n (marked Q w (-1)) := by
    by_cases h : (2^n-1)*g < 1
    · have hc : cost n ≤ 2^n-1 := by
        by_cases he : n = 3
        · subst n; norm_num [cost]
        have ht : (2:ℚ)^(n/2+2) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_add] at ht
        unfold cost
        linarith
      have hcg := mul_le_mul_of_nonneg_right hc hg.le
      rw [H.blue_count n (.inr rfl) hg.ne']
      exact le_trans (by linarith : 1 - (2^n-1)*g ≤ 1 - cost n*g)
        (blue_lower n _ _ _ (.inl rfl) (.inr rfl) hg.le (by linarith))
    · exact (sub_nonpos.mpr (le_of_not_gt h)).trans
        (negative_count_nonneg _ (marked_nonneg H.weight_nonneg (.inr rfl)))
  linarith

end Law
end TruthMines.Results.RamseyMultiplicity
