module

public import TruthMines.Results.SidonNoise.Dilation
public import TruthMines.Core.InformationTheory.DyadicLog

/-!
# Natural-number checks for a finite law and an output weight
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.SidonNoise

open Finset hiding val
open Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.Grid

namespace Check

abbrev Rows := List (ℕ × ℕ)

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_cast (f : ℕ → ℕ) (n : ℕ) :
    (total f n : ℝ) = ∑ i ∈ range n, (f i : ℝ) := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, Nat.cast_add, ih, sum_range_succ]

theorem total_fin (f : ℕ → ℕ) (n : ℕ) :
    (total f n : ℝ) = ∑ i : Fin n, (f i.val : ℝ) := by
  rw [total_cast, Fin.sum_univ_eq_sum_range (fun i ↦ (f i : ℝ))]

def each (n : ℕ) (f : ℕ → Bool) : Bool := (List.range n).all f

theorem of_each {n : ℕ} {f : ℕ → Bool} (h : each n f = true) (i : ℕ) (hi : i < n) :
    f i = true := List.all_eq_true.mp h i (List.mem_range.mpr hi)

def weight (P : Rows) (i : ℕ) := (P.getD i (0,0)).1

def bits (P : Rows) (i : ℕ) := (P.getD i (0,0)).2

/-- Add ten to encode signed log scores by naturals. -/
def base : ℕ := 10 * scale

def coeff (d : ℕ) (V : Rows) (i : ℕ) := if i < d then weight V i else scale

def score (d : ℕ) (V : Rows) (i : ℕ) := if i < d then bits V i else base

def lowerShift (w b : ℕ) : Bool :=
  if base ≤ b then lower w scale (b-base) else upper scale w (base-b)

theorem base_val : val base = 10 := by norm_num [val, base, scale]

theorem score_bound {w b : ℕ} (h : lowerShift w b = true) :
    val b ≤ log (val w) + 10 := by
  unfold lowerShift at h
  split at h
  · rename_i he
    have hh := log_lower h
    have e : val (b-base) = val b - 10 := by
      rw [← base_val, val, val, val, Nat.cast_sub he, sub_div]
    rw [e] at hh
    exact sub_le_iff_le_add.mp hh
  · rename_i he
    have hh := log_upper h
    have e : val (base-b) = 10 - val b := by
      rw [← base_val, val, val, val, Nat.cast_sub (le_of_not_ge he), sub_div]
    rw [e, ← inv_div, log_inv] at hh
    unfold val at hh ⊢
    linarith

def lawTest (m : ℕ) (P : Rows) (D H : ℕ) : Bool :=
  (total (weight P) m == scale) && upper D scale H &&
    (scale*H).ble (total (fun i ↦ weight P i * bits P i) m) &&
    each m (fun i ↦ (1:ℕ).ble (weight P i) && (weight P (m-(i+1)) == weight P i) &&
      lower scale (weight P i) (bits P i))

def edgeTest (m d : ℕ) (P V : Rows) (K : ℕ) : Bool :=
  (m*scale + 2 * total (coeff d V) d).ble (K + 2*d*scale) &&
    each d (fun j ↦ (1:ℕ).ble (coeff d V j) && lowerShift (coeff d V j) (score d V j) &&
      (base*scale).ble (total (fun i ↦ weight P i * score d V (j+i)) m))

/-- The arithmetic tests are evaluated by kernel reduction. -/
def valid (m d : ℕ) (P V : Rows) (D K H : ℕ) : Bool :=
  lawTest m P D H && edgeTest m d P V K

theorem val_pos {w : ℕ} (h : 1 ≤ w) : 0 < val w :=
  div_pos (Nat.cast_pos.mpr h) scale_pos

theorem mean_bound {m : ℕ} {P : Rows} {X : ℕ} {f : ℕ → ℕ}
    (h : scale * X ≤ total (fun i ↦ weight P i * f i) m) :
    val X ≤ ∑ i : Fin m, val (weight P i) * val (f i) := by
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  rw [Nat.cast_mul, total_fin] at hc
  simp only [Nat.cast_mul] at hc
  unfold val
  simp only [div_mul_div_comm]
  simp only [div_eq_mul_inv, ← sum_mul]
  have hs := scale_pos
  convert mul_le_mul_of_nonneg_right hc (inv_nonneg.mpr (mul_nonneg hs.le hs.le)) using 1
  field_simp

end Check

end TruthMines.Results.SidonNoise
