module

public import TruthMines.Results.PowerMoment.Decomposition
public import TruthMines.Results.PowerMoment.Spacing
public import Mathlib.Analysis.PSeries

/-! # Averaging the angular spacing factor -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

def tuple (n : ℕ) := (good n,squarePart n,cubePart n)
def major (δ : ℝ) (w : ℕ × ℕ × ℕ) :=
  (w.1:ℝ)^(-1-δ) * ((w.2.1:ℝ)^(-4/3-2*δ) * (w.2.2:ℝ)^(-2-3*δ))

lemma tuple_inj {s : Finset ℕ} (h : ∀ n ∈ s, 0 < n) :
    Set.InjOn tuple s := by
  intro x hx y hy he
  have hh := congrArg (fun w : ℕ × ℕ × ℕ => w.1 * w.2.1 ^ 2 * w.2.2 ^ 3) he
  simpa only [tuple,parts (h x hx),parts (h y hy)] using hh

lemma major_nn (δ : ℝ) (w) : 0 ≤ major δ w := by unfold major; positivity

lemma major_sum {δ : ℝ} (hd : 0 < δ) : Summable (major δ) :=
  (summable_nat_rpow.mpr (by linarith : -1-δ < -1)).mul_of_nonneg
    ((summable_nat_rpow.mpr (by linarith : -4/3-2*δ < -1)).mul_of_nonneg
      (summable_nat_rpow.mpr (by linarith : -2-3*δ < -1))
      (fun _ => by dsimp; positivity) (fun _ => by dsimp; positivity))
    (fun _ => by dsimp; positivity) (fun _ => by dsimp; positivity)

lemma expand_weight {n g d e : ℝ} (hn : 0 < n) (hg : 0 < g) (hd : 0 < d) (he : 0 < e)
    (h : g*d^2*e^3 = n) (δ : ℝ) :
    (√n * g)^(-(1/3:ℝ)) * n^(-(1/2+δ)) =
      g^(-1-δ) * (d^(-4/3-2*δ) * e^(-2-3*δ)) := by
  rw [sqrt_eq_rpow,mul_rpow (by positivity) hg.le,← rpow_mul hn.le,
    mul_right_comm,← rpow_add hn,← h,mul_rpow (by positivity) (by positivity),
    mul_rpow hg.le (by positivity),← rpow_natCast_mul hd.le,← rpow_natCast_mul he.le]
  rw [mul_right_comm _ _ (g^(-(1/3:ℝ))),mul_right_comm _ (d^(_ * _ : ℝ)) _,
    ← rpow_add hg]
  push_cast
  ring_nf

lemma weighted_eq {n : ℕ} (h : 0 < n) (δ : ℝ) :
    rate n * (n:ℝ)^(-(1/2+δ)) = major δ (tuple n) := by
  have hg := good_pos n
  have hd := squarePart_pos n
  have he := cubePart_pos n
  exact expand_weight (d := squarePart n) (e := cubePart n) (by positivity) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast parts h) δ

lemma rate_sum {δ : ℝ} (hd : 0 < δ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, rate n ≤ (∑' w, major δ w) * (N:ℝ)^(1/2+δ) := by
  have h (n) (hn : n ∈ Icc 1 N) : 0 < n := (mem_Icc.mp hn).1
  calc
    _ ≤ ∑ n ∈ Icc 1 N, major δ (tuple n) * (N:ℝ)^(1/2+δ) := by
      refine sum_le_sum fun n hn => ?_
      have hn' := h n hn
      calc
        _ = major δ (tuple n) * (n:ℝ)^(1/2+δ) := by
          rw [← weighted_eq hn',mul_assoc,← rpow_add (by positivity),neg_add_cancel,
            rpow_zero,mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity)
          (by exact_mod_cast (mem_Icc.mp hn).2) (by positivity)) (major_nn _ _)
    _ ≤ _ := by
      rw [← sum_mul,← sum_image (tuple_inj h)]
      exact mul_le_mul_of_nonneg_right ((major_sum hd).sum_le_tsum _ (fun w _ =>
        major_nn δ w)) (by positivity)

end PowerMoment
