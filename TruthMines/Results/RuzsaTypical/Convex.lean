module

public import TruthMines.Results.RuzsaTypical.Layers
import Mathlib.Combinatorics.Additive.AP.Three.Behrend
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Convex modular witnesses

On a common sphere a convex average is rigid. We use Mathlib's counting
lemma for Behrend spheres to keep the loss in the word length polynomial.
-/

open Filter Finset

@[expose] public section

namespace TruthMines.Results.RuzsaTypical

variable {m p D s a c u v t : ℕ}

private theorem rigid (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    {x y z w : Fin m → ℕ} {r : ℕ} (hx : ∑ i, x i ^ 2 = r) (hy : ∑ i, y i ^ 2 = r)
    (hz : ∑ i, z i ^ 2 = r) (hw : ∑ i, w i ^ 2 = r)
    (he : ∀ i, u * x i + v * y i + t * z i = (u + v + t) * w i) :
    x = y ∧ y = z ∧ z = w := by
  let f (i : Fin m) : ℤ := u * ((x i : ℤ) - w i) ^ 2 + v * ((y i : ℤ) - w i) ^ 2 +
    t * ((z i : ℤ) - w i) ^ 2
  have hsum : ∑ i, f i = 0 := by
    calc
      _ = ∑ i, ((u : ℤ) * (x i : ℤ) ^ 2 + v * (y i : ℤ) ^ 2 + t * (z i : ℤ) ^ 2 -
            ((u : ℤ) + v + t) * (w i : ℤ) ^ 2) := by
        apply sum_congr rfl
        intro i _
        have h : (u : ℤ) * x i + v * y i + t * z i = ((u : ℤ) + v + t) * w i :=
          by exact_mod_cast he i
        dsimp only [f]
        linear_combination -2 * (w i : ℤ) * h
      _ = 0 := by
        simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← Nat.cast_pow, ← Nat.cast_sum,
          hx, hy, hz, hw]
        ring
  have hd (i : Fin m) : x i = y i ∧ y i = z i ∧ z i = w i := by
    have hi := (sum_eq_zero_iff_of_nonneg (fun _ _ ↦ by dsimp [f]; positivity)).mp
      hsum i (mem_univ i)
    dsimp [f] at hi
    have hx' : 0 ≤ (u : ℤ) * ((x i : ℤ) - w i) ^ 2 := by positivity
    have hy' : 0 ≤ (v : ℤ) * ((y i : ℤ) - w i) ^ 2 := by positivity
    have hz' : 0 ≤ (t : ℤ) * ((z i : ℤ) - w i) ^ 2 := by positivity
    have hxw : (u : ℤ) * ((x i : ℤ) - w i) ^ 2 = 0 := by omega
    have hyw : (v : ℤ) * ((y i : ℤ) - w i) ^ 2 = 0 := by omega
    have hzw : (t : ℤ) * ((z i : ℤ) - w i) ^ 2 = 0 := by omega
    simp [hu.ne', hv.ne', ht.ne', sub_eq_zero] at hxw hyw hzw
    exact ⟨hxw.trans hyw.symm, hyw.trans hzw.symm, hzw⟩
  exact ⟨funext (fun i ↦ (hd i).1), funext (fun i ↦ (hd i).2.1),
    funext (fun i ↦ (hd i).2.2)⟩

private theorem sphere_rate (hp : 1 < p) (hD : p ^ 2 < D ^ 3) :
    ∃ (δ : ℝ) (m r : ℕ), 2 / 3 < δ ∧ 0 < m ∧
      ((p : ℝ) ^ δ) ^ m < (Behrend.sphere m D r).card := by
  have hpp : 1 < (p : ℝ) := by exact_mod_cast hp
  have hD' : (p : ℝ) ^ 2 < (D : ℝ) ^ 3 := by exact_mod_cast hD
  have hd : 0 < D := Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hD)
  have hlog := Real.log_lt_log (by positivity) hD'
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (show 2 / 3 < Real.log D / Real.log p by
    rw [lt_div_iff₀ (Real.log_pos hpp)]
    linarith)
  have hpr : 0 < (p : ℝ) ^ δ := by positivity
  have hratio : 1 < D / (p : ℝ) ^ δ := by
    rw [one_lt_div hpr, ← Real.log_lt_log_iff hpr (by positivity),
      Real.log_rpow (by positivity)]
    exact (lt_div_iff₀ (Real.log_pos hpp)).mp hδ'
  obtain ⟨m, hm, h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((tendsto_pow_const_div_const_pow_of_one_lt 1 hratio).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / (D : ℝ) ^ 2 by positivity)))).exists
  obtain ⟨r, hr⟩ := Behrend.exists_large_sphere m D
  refine ⟨δ, m, r, hδ, hm, lt_of_lt_of_le ?_ hr⟩
  push_cast
  change (m : ℝ) ^ 1 / (D / (p : ℝ) ^ δ) ^ m < 1 / (D : ℝ) ^ 2 at h
  rw [pow_one, div_pow] at h
  field_simp at h ⊢
  linarith

/-- It is enough for each modular solution on the digits below `D` to satisfy
an ordinary convex averaging identity. -/
theorem beats_of_convex (hs : 0 < s) (ha : a ≤ s) (hc : c ≤ s)
    (hp : 1 < p) (hDp : D ≤ p) (hD : p ^ 2 < D ^ 3)
    (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (lift : ∀ x y z w : ℕ, x < D → y < D → z < D → w < D →
      (a : ZMod p) * x + ((s - a : ℕ) : ZMod p) * y =
        (c : ZMod p) * z + ((s - c : ℕ) : ZMod p) * w →
      u * x + v * y + t * z = (u + v + t) * w) :
    BeatsTwoThirds s a c := by
  obtain ⟨δ, m, r, hδ, hm, hr⟩ := sphere_rate hp hD
  refine WordSet.beats ?_ hs ha hc hp hm hδ hr
  have digit (x) (hx : x ∈ Behrend.sphere m D r) := Behrend.mem_box.mp
    (Behrend.sphere_subset_box hx)
  refine ⟨fun x hx i ↦ (digit x hx i).trans_le hDp, ?_⟩
  intro x hx y hy z hz w hw h
  exact rigid hu hv ht (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2
    (mem_filter.mp hw).2 (fun i ↦ lift _ _ _ _ (digit x hx i) (digit y hy i)
      (digit z hz i) (digit w hw i) (h i))

end TruthMines.Results.RuzsaTypical
