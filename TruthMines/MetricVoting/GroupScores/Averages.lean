module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite averages for interpolation

Only finitely many rounding thresholds occur in any one application. We use a
finite distribution on shifts throughout. The covariance estimate permits a
different bound on the same range at every point of the support.
-/

@[expose] public section
noncomputable section

namespace TruthMines.MetricVoting.GroupScores

open Finset
open scoped Classical

abbrev Shift := Set.Ico (0 : ℝ) 1

structure Mean where
  support : Finset Shift
  w : Shift → ℝ
  nonneg : ∀ t ∈ support, 0 ≤ w t
  total : ∑ t ∈ support, w t = 1

namespace Mean

variable (E : Mean)

def avg (f : Shift → ℝ) : ℝ := ∑ t ∈ E.support, E.w t * f t

theorem const (a : ℝ) : E.avg (fun _ => a) = a := by
  rw [avg, ← sum_mul, E.total, one_mul]

theorem add (f g : Shift → ℝ) :
    E.avg (fun t => f t + g t) = E.avg f + E.avg g := by
  simp only [avg, mul_add, sum_add_distrib]

theorem sub (f g : Shift → ℝ) :
    E.avg (fun t => f t - g t) = E.avg f - E.avg g := by
  simp only [avg, mul_sub, sum_sub_distrib]

theorem neg (f : Shift → ℝ) : E.avg (fun t => -f t) = -E.avg f := by
  simpa only [zero_sub, E.const] using E.sub (fun _ => 0) f

theorem mulLeft (a : ℝ) (f : Shift → ℝ) :
    E.avg (fun t => a * f t) = a * E.avg f := by
  rw [avg, avg, mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem mulRight (f : Shift → ℝ) (a : ℝ) :
    E.avg (fun t => f t * a) = E.avg f * a := by
  simp only [avg, ← mul_assoc, sum_mul]

theorem div (f : Shift → ℝ) (a : ℝ) :
    E.avg (fun t => f t / a) = E.avg f / a := by
  rw [div_eq_mul_inv, ← E.mulRight]
  simp only [div_eq_mul_inv]

theorem sum {ι : Type} (I : Finset ι) (f : Shift → ι → ℝ) :
    E.avg (fun t => ∑ i ∈ I, f t i) = ∑ i ∈ I, E.avg (fun t => f t i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem swap (F : Shift → Shift → ℝ) :
    E.avg (fun u => E.avg (fun v => F u v)) = E.avg (fun v => E.avg (fun u => F u v)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem congr {f g : Shift → ℝ} (h : ∀ t, f t = g t) : E.avg f = E.avg g :=
  congrArg E.avg (funext h)

theorem mono {f g : Shift → ℝ} (h : ∀ t, f t ≤ g t) : E.avg f ≤ E.avg g :=
  sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (h t) (E.nonneg t ht)

theorem lt {f g : Shift → ℝ} (h : ∀ t, f t < g t) : E.avg f < E.avg g := by
  have hp : ∃ t ∈ E.support, 0 < E.w t := by
    by_contra! h0
    have H := sum_nonpos h0
    rw [E.total] at H
    exact one_pos.not_ge H
  obtain ⟨t, ht, ht'⟩ := hp
  exact sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left (h i).le (E.nonneg i hi))
    ⟨t, ht, mul_lt_mul_of_pos_left (h t) ht'⟩

theorem upper {f : Shift → ℝ} {a : ℝ} (h : ∀ t, f t ≤ a) : E.avg f ≤ a :=
  (E.mono h).trans_eq (E.const a)

theorem lower {f : Shift → ℝ} {a : ℝ} (h : ∀ t, a ≤ f t) : a ≤ E.avg f :=
  (E.const a).symm.trans_le (E.mono h)

private theorem variance (f : Shift → ℝ) (L : ℝ)
    (h : ∀ u v, f u - f v ≤ L) :
    E.avg (fun u => (f u - E.avg f)^2) ≤ L^2 / 4 := by
  have hn : E.support.Nonempty := by
    by_contra! h
    have := E.total
    simp [h] at this
  obtain ⟨i, _, hi⟩ := E.support.exists_min_image f hn
  let c := f i + L/2
  have hb : E.avg (fun u => (f u - c)^2) ≤ L^2 / 4 := by
    rw [← E.const (L^2 / 4)]
    refine sum_le_sum fun u hu => mul_le_mul_of_nonneg_left ?_ (E.nonneg u hu)
    dsimp [c]
    nlinarith [mul_nonneg (sub_nonneg.mpr (hi u hu)) (sub_nonneg.mpr (h u i))]
  have he := E.congr (f := fun u => (f u - E.avg f)^2)
    (g := fun u => (f u - c)^2 + (2*(c-E.avg f))*f u + (E.avg f^2 - c^2))
    (fun u => by ring)
  rw [E.add, E.add, E.mulLeft, E.const] at he
  nlinarith only [he, hb, sq_nonneg (E.avg f - c)]

/-- The Grüss bound with vertex-dependent error terms. Each `D t` bounds
the diameter of the whole range of `g`, so their average does as well. -/
theorem gruss (f g D : Shift → ℝ) (L : ℝ)
    (hf : ∀ u v, f u - f v ≤ L) (hg : ∀ t u v, g u - g v ≤ D t) :
    E.avg f * E.avg g ≤ E.avg (fun t => f t * g t) + L * E.avg D / 4 := by
  have hd (u v : Shift) : g u - g v ≤ E.avg D := E.lower fun t => hg t u v
  let o : Shift := ⟨0, le_rfl, zero_lt_one⟩
  by_cases hl : L ≤ 0
  · have eq : f = fun _ => f ⟨0, le_rfl, zero_lt_one⟩ := by
      ext t
      exact le_antisymm (sub_nonpos.mp ((hf _ _).trans hl))
        (sub_nonpos.mp ((hf _ _).trans hl))
    have hz : L = 0 := le_antisymm hl (by simpa using hf o o)
    rw [eq, E.const, E.mulLeft, hz]
    simp
  by_cases hb : E.avg D ≤ 0
  · have eq : g = fun _ => g ⟨0, le_rfl, zero_lt_one⟩ := by
      ext t
      exact le_antisymm (sub_nonpos.mp ((hd _ _).trans hb))
        (sub_nonpos.mp ((hd _ _).trans hb))
    have hz : E.avg D = 0 := le_antisymm hb (by simpa using hd o o)
    rw [eq, E.const, E.mulRight, hz]
    simp
  have hpos := mul_pos (lt_of_not_ge hl) (lt_of_not_ge hb)
  have st := E.lower (a := 0)
    (f := fun t => (E.avg D*(f t-E.avg f) + L*(g t-E.avg g))^2)
    (fun _ => sq_nonneg _)
  have he := E.congr
    (f := fun t => (E.avg D*(f t-E.avg f) + L*(g t-E.avg g))^2)
    (g := fun t => E.avg D ^ 2 * (f t-E.avg f)^2 + L^2 * (g t-E.avg g)^2 +
      (2*L*E.avg D)*(f t*g t - f t*E.avg g - E.avg f*g t + E.avg f*E.avg g))
    (fun t => by ring)
  rw [he] at st
  simp only [E.add, E.mulLeft, E.mulRight, E.sub, E.const] at st
  apply le_of_mul_le_mul_left _ hpos
  linarith only [mul_le_mul_of_nonneg_left (E.variance f L hf) (sq_nonneg (E.avg D)),
    mul_le_mul_of_nonneg_left (E.variance g _ hd) (sq_nonneg L), st]

end Mean
end TruthMines.MetricVoting.GroupScores
