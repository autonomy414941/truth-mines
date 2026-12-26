module

public import TruthMines.Results.WilsonSlabOverlap.Chords

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open scoped Quaternion

variable {n : ℕ}

def reach (x : Site n) (d : Fin 4) (k : ℕ) : Site n :=
  Function.update x d (x d + k)

@[simp] theorem reach_at (x : Site n) (d : Fin 4) (k : ℕ) :
    reach x d k d = x d + k := Function.update_self ..

theorem reach_other (x : Site n) {d a : Fin 4} (h : d ≠ a) (k : ℕ) :
    reach x d k a = x a := Function.update_of_ne h.symm _ _

@[simp] theorem reach_zero (x : Site n) (d : Fin 4) : reach x d 0 = x := by simp [reach]

theorem reach_succ (x : Site n) (d : Fin 4) (k : ℕ) :
    reach x d (k+1) = shiftSite (reach x d k) d := by
  simp [reach,shiftSite,add_assoc]

theorem reach_shift (x : Site n) (d a : Fin 4) (k : ℕ) :
    reach (shiftSite x a) d k = shiftSite (reach x d k) a := by
  induction k with
  | zero => simp
  | succ k ih => rw [reach_succ,reach_succ,ih,shiftSite_comm]

/-- Ordered product on a positive straight segment. -/
def line (U : Field n) (x : Site n) (d : Fin 4) : ℕ → G
  | 0 => 1
  | k+1 => line U x d k * U (reach x d k,d)

theorem line_congr {U V : Field n} {z : Site n} {d : Fin 4} {k : ℕ}
    (h : ∀ l < k, U (reach z d l,d) = V (reach z d l,d)) :
    line U z d k = line V z d k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [line,line,ih (fun l hl => h l (by omega)),h k (by omega)]

theorem continuous_line (z : Site n) (d : Fin 4) (k : ℕ) :
    Continuous (fun U : Field n => line U z d k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih => exact ih.mul (continuous_apply _)

theorem line_refresh (U W : Field n) (z : Site n) {d : Fin 4} (hd : 0 < d) (k : ℕ) :
    line (refresh U W) z d k = line U z d k :=
  line_congr fun _ _ => refresh_spatial _ _ _ hd

theorem line_transport (U : Field n) (z : Site n) (d : Fin 4) (k : ℕ) {r : ℝ}
    (h : ∀ l < k, chord (ribbon U (reach z d l) d) 1 ≤ r) :
    chord (line U (shiftSite z 0) d k * (timeLink U (reach z d k))⁻¹)
      ((timeLink U z)⁻¹ * line U z d k) ≤ k * r := by
  induction k with
  | zero => simp [line]
  | succ k ih =>
    let P := line U z d k
    let Q := line U (shiftSite z 0) d k
    let x := reach z d k
    let M := Q * (timeLink U x)⁻¹ * U (x,d)
    have he : chord (Q * U (upper x d) * (timeLink U (shiftSite x d))⁻¹) M ≤ r := by
      unfold M
      rw [mul_assoc,mul_assoc Q,chord_left,edge_transport]
      exact h k (by omega)
    have hf : chord M ((timeLink U z)⁻¹ * (P * U (x,d))) ≤ k * r := by
      rw [← mul_assoc]
      unfold M
      rw [chord_right]
      exact ih (fun l hl => h l (by omega))
    rw [line,line,reach_succ,reach_shift]
    exact (chord_tri _ M _).trans ((add_le_add he hf).trans_eq (by push_cast; ring))

end TruthMines.Results.WilsonSlabOverlap
