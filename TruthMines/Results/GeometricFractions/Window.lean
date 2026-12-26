module

public import TruthMines.Results.GeometricFractions.Estimates
public import TruthMines.Results.GeometricFractions.Monomials

/-!
# Following a sequence of windows of increasing length

At every fixed offset the real parameters and scales eventually match
one infinite pattern. No uniformity in the offset is required.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open Asymptotics

variable {K I : Type} [Field K] {σ : K →+* ℝ} {b : Pattern I K}

structure Window (σ : K →+* ℝ) (b : Pattern I K) where
  z : ℕ → ℕ → K
  x : ℕ → I → ℕ → ℝ
  small : ∀ j, Tendsto (fun n => σ (z j n)) atTop (𝓝 0)
  bounded : ∀ j i n, |x j i n| ≤ 1
  next : ∀ j, ∀ᶠ n in atTop, z (j+1) n = z j n ^ b.q j
  recurrence : ∀ j i, ∀ᶠ n in atTop,
    let A := Frame.step (σ (b.t j i))
    A.low (x (j+1) i n) * x j i n = σ (z j n) * A.high (x (j+1) i n)

namespace Window

variable (w : Window σ b)

theorem bound (j : ℕ) (i : I) : w.x j i =O[atTop] fun _ => (1 : ℝ) :=
  isBigO_of_le _ fun n => by simpa using w.bounded j i n

theorem first (hd : ∀ j i, 0 ≤ σ (b.t j i)) (j : ℕ) (i : I) :
    w.x j i =O[atTop] fun n => σ (w.z j n) := by
  let t := σ (b.t j i)
  apply IsBigO.of_bound (|t|+|1-t|)
  filter_upwards [w.recurrence j i] with n he
  let y := w.x (j+1) i n
  have ht : 0 ≤ t := hd j i
  have hy : |y| ≤ 1 := w.bounded _ _ _
  have hl : 1 ≤ (Frame.step t).low y := by
    change 1 ≤ 1+t+t*y
    nlinarith [(abs_le.mp hy).1]
  have hh : |(Frame.step t).high y| ≤ |t|+|1-t| := by
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    change |-t| + |1-t| * |y| ≤ _
    rw [abs_neg]
    apply add_le_add_right
    exact mul_le_of_le_one_right (abs_nonneg _) hy
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ |(Frame.step t).low y| * |w.x j i n| :=
      le_mul_of_one_le_left (abs_nonneg _) (hl.trans (le_abs_self _))
    _ = |σ (w.z j n)| * |(Frame.step t).high y| := by rw [← abs_mul,← abs_mul,he]
    _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)

theorem next_scale (j k : ℕ) : scale σ (w.z (j+1)) k =O[atTop] scale σ (w.z j) k := by
  apply IsBigO.of_bound 1
  filter_upwards [w.next j, (w.small j).abs.eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by
    simp))] with n he hn
  simp only [scale,Real.norm_eq_abs,he,map_pow,← pow_mul,one_mul,abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg _) hn.le (Nat.le_mul_of_pos_left _ (b.pos j))

def h (k j : ℕ) (i : I) := sample σ (w.z j) (b.pair k j i).1
def g (k j : ℕ) (i : I) := sample σ (w.z j) (b.pair k j i).2

theorem sample_expand {n j : ℕ} (he : w.z (j+1) n = w.z j n ^ b.q j) (P : K[X]) :
    sample σ (w.z j) (Polynomial.expand K (b.q j) P) n = sample σ (w.z (j+1)) P n := by
  simp only [sample,Polynomial.expand_eq_comp_X_pow,Polynomial.eval_comp,Polynomial.eval_pow,
    Polynomial.eval_X,he]

theorem h_step {n j : ℕ} (he : w.z (j+1) n = w.z j n ^ b.q j) (k : ℕ) (i : I) :
    w.h (k+1) j i n = w.h k (j+1) i n + σ (slope (b.t j i)) * w.g k (j+1) i n := by
  rw [h,Pattern.pair,w.sample_expand he]
  simp [sample,h,g]

theorem g_step {n j : ℕ} (he : w.z (j+1) n = w.z j n ^ b.q j) (k : ℕ) (i : I) :
    w.g (k+1) j i n = σ (w.z j n) * (-σ (slope (b.t j i)) * w.h k (j+1) i n +
      σ (lower (b.t j i)) * w.g k (j+1) i n) := by
  have hex (P : K[X]) : sample σ (w.z j) (Polynomial.X * Polynomial.expand K (b.q j) P) n =
      σ (w.z j n) * sample σ (w.z (j+1)) P n := by
    rw [← w.sample_expand he]
    simp [sample]
  rw [g,Pattern.pair,hex]
  simp [sample,h,g]

end Window

end TruthMines.GeometricFractions
