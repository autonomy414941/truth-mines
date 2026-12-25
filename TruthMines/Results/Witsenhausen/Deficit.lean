module

public import TruthMines.Results.Witsenhausen.Overlap
public import TruthMines.Results.Witsenhausen.Grid

/-!
# Paying for small separations

For d ≤ D the loss of separation is d(D−d). The exponent saved in the
overlap estimate is d(D−d)/4 + (D−d)²/8. The first term pays for the
loss itself. The second pays for the prefactor D²/d² when the loss is
large enough to matter.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Finset
open scoped ENNReal

namespace TruthMines.Results.Witsenhausen

private lemma tangent {x : ℝ} (hx : 20 ≤ x) : 24 * (x - 20) ≤ exp (x/4) := by
  have h6 : 96 ≤ exp 6 := by
    have hl := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2 + 1)
      (add_one_le_exp (1/2)) 12
    rw [← exp_nat_mul] at hl
    norm_num at hl
    linarith
  calc
    _ = 96 * (x/4 - 6 + 1) := by ring
    _ ≤ exp 6 * exp (x/4 - 6) :=
      mul_le_mul h6 (add_one_le_exp _) (by linarith) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; ring

private lemma prefactor {d D : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D)
    (hx : 20 ≤ d * (D-d)) : D^2 ≤ d^2 * exp ((D-d)^2 / 8) := by
  have h1 : D ≤ d * exp ((D-d)^2 / 16) := by
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp ((D-d)^2 / 16)) hd
    linarith only [mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hdD), ht, hdD]
  have h2 := pow_le_pow_left₀ (hd.trans hdD) h1 2
  rw [mul_pow, ← exp_nat_mul] at h2
  convert h2 using 3
  push_cast
  ring

private lemma large_deficit {a D d : ℝ} (ha : a ≤ D * exp (-(D^2) / 8))
    (hD : 0 < D) (hd : 0 ≤ d) (hdD : d ≤ D) (hx : 20 ≤ d * (D-d)) :
    a * (d * (D-d) - 20) ≤ d^2 * exp (-(d^2) / 8) / (24 * D) := by
  apply (le_div_iff₀ (by positivity : 0 < 24 * D)).mpr
  calc
    _ ≤ (D * exp (-(D^2) / 8)) * (d * (D-d) - 20) * (24 * D) := by
      gcongr
    _ = 24 * (d * (D-d) - 20) * D^2 * exp (-(D^2) / 8) := by ring
    _ ≤ exp (d * (D-d) / 4) * (d^2 * exp ((D-d)^2 / 8)) * exp (-(D^2) / 8) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (tangent hx) (prefactor hd hdD hx) (sq_nonneg _) (exp_pos _).le)
        (exp_pos _).le
    _ = _ := by
      rw [mul_left_comm, mul_assoc, ← exp_add, ← exp_add]
      congr 2
      ring

lemma pair_deficit {a D : ℝ} (ha : 0 < a) (hD : 1 ≤ D)
    (hscale : a ≤ D * exp (-(D^2) / 8)) {g : ℝ → ℝ} (hg : Measurable g)
    {u v : ℝ} (hu : risk g u ≠ ∞) (hv : risk g v ≠ ∞) :
    D * |u-v| ≤ (u-v)^2 + (risk g u).toReal / a + (risk g v).toReal / a + 20 := by
  let d := |u-v|
  have hd : 0 ≤ d := abs_nonneg _
  have hD0 : 0 < D := by linarith
  have hr : d * (D-d) ≤ (risk g u).toReal / a + (risk g v).toReal / a + 20 := by
    by_cases hx : 20 ≤ d * (D-d)
    · have hdd : d ≤ D := by
        by_contra! h
        linarith [mul_nonpos_of_nonneg_of_nonpos hd (sub_nonpos.mpr h.le)]
      have h := (ENNReal.ofReal_le_iff_le_toReal (ENNReal.add_ne_top.mpr ⟨hu, hv⟩)).mp
        (overlap hg hD hdd)
      rw [ENNReal.toReal_add hu hv] at h
      rw [← add_div, ← sub_le_iff_le_add, le_div_iff₀ ha, mul_comm]
      exact (large_deficit hscale hD0 hd hdd hx).trans h
    · exact (le_of_not_ge hx).trans (le_add_of_nonneg_left (by positivity))
  unfold d at hr
  rw [mul_sub, ← sq, sq_abs] at hr
  linarith only [hr]

/-- Every arithmetic grid of possible source values obeys the same bound,
even if the policy has infinite cost on part of the grid. -/
lemma sum_loss_lower {a D h : ℝ} {n : ℕ} (hn : 0 < (n : ℝ)) (hD : 1 ≤ D)
    (ha : 0 < a) (hscale : a ≤ D * exp (-(D^2) / 8)) (heq : D = n * h)
    (x : ℝ) (f : ℝ → ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    ENNReal.ofReal (n * (a * ((D^2 - h^2) / 12 - 10))) ≤
      ∑ i ∈ range n, loss a f g (x + i*h) := by
  by_cases hs : (∑ i ∈ range n, loss a f g (x + i*h)) = ∞
  · rw [hs]; exact le_top
  rw [ENNReal.ofReal_le_iff_le_toReal hs, ENNReal.toReal_sum (ENNReal.sum_ne_top.mp hs)]
  let F := fun i : ℕ => f (x + i*h)
  have hr (i : ℕ) (hi : i < n) : risk g (F i) ≠ ∞ :=
    (ENNReal.add_ne_top.mp (ENNReal.sum_ne_top.mp hs i (mem_range.mpr hi))).2
  have hb := grid_lower hn (by linarith : 0 ≤ D) heq x F (fun i => (risk g (F i)).toReal / a)
    (fun i hi j hj => pair_deficit ha hD hscale hg (hr i hi) (hr j hj))
  rw [mul_left_comm]
  apply (mul_le_mul_of_nonneg_left hb ha.le).trans
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [loss, ENNReal.toReal_add ENNReal.ofReal_ne_top (hr i (mem_range.mp hi)),
    ENNReal.toReal_ofReal (by positivity)]
  unfold F
  exact le_of_eq (by field_simp)

end TruthMines.Results.Witsenhausen
