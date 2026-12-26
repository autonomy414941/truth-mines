module

public import TruthMines.Results.MahlerExponent.Determinant

/-!
# The cost of disclosing a coefficient residue
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


def weight {d : ℕ} (a : Fin d → ℕ) : ℝ := ∑ i, (i.val+1:ℝ) * (a i : ℝ)

def width (T L : ℝ) (u : Series) (k : ℕ) :=
  ⌊48 * T^4 * charge L k u / (k+1:ℝ)⌋₊

def residue (w : ℕ) (x : ℤ) := (x % ((w:ℤ)+1)).toNat

theorem residue_le (w : ℕ) (x : ℤ) : residue w x ≤ w := by
  have := Int.emod_lt_of_pos x (by omega : (0:ℤ)<w+1)
  unfold residue
  omega

theorem separated {w : ℕ} {x y : ℤ} (hne : x ≠ y) (he : residue w x = residue w y) :
    (w:ℝ)+1 ≤ |((x-y:ℤ):ℝ)|^2 := by
  have hx := Int.emod_nonneg x (by omega : (w:ℤ)+1 ≠ 0)
  have hy := Int.emod_nonneg y (by omega : (w:ℤ)+1 ≠ 0)
  have hh : y ≡ x [ZMOD (w:ℤ)+1] := by
    unfold Int.ModEq
    unfold residue at he
    omega
  have hl := Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne)) (show (w:ℤ)+1 ∣ |x-y| by
    rcases abs_choice (x-y) with h | h <;> rw [h]
    · exact hh.dvd
    · exact dvd_neg.mpr hh.dvd)
  have hr : (w:ℝ)+1 ≤ |((x-y:ℤ):ℝ)| := by exact_mod_cast hl
  nlinarith

variable {T L : ℝ} {d : ℕ} {u : Series}

theorem weight_mono {a b : Fin d → ℕ} (h : ∀ i, a i ≤ b i) : weight a ≤ weight b := by
  unfold weight
  gcongr with i
  exact h i

theorem weight_bound (hT : 1 ≤ T) (hL : 1 ≤ L) (hd : (d:ℝ) ≤ L)
    (hu : best L d u ≤ 2*T^2*L) :
    weight (fun i : Fin d => width T L u i) ≤ 144*T^6*L := by
  have hl := zero_le_one.trans hL
  have ht := zero_lt_one.trans_le hT
  calc
    _ ≤ ∑ i : Fin d, 48 * T^4 * charge L i u := by
      refine sum_le_sum fun i _ => ?_
      have := charge_pos hl i u
      rw [mul_comm, ← le_div_iff₀ (by positivity)]
      exact Nat.floor_le (by positivity)
    _ = 48 * T^4 * ∑ k ∈ range d, charge L k u := by
      rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun k => charge L k u)]
    _ ≤ 48 * T^4 * (3*T^2*L) := by
      have hh := le_mul_of_one_le_left hl (one_le_pow₀ hT (n := 2))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith only [sum_charge hl d u, hu, hd, hh]
    _ = _ := by ring

theorem width_lt (T L : ℝ) (u : Series) (k : ℕ) :
    48 * T^4 * charge L k u < ((width T L u k:ℝ)+1)*(k+1:ℝ) :=
  (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)

end TruthMines.Results.MahlerExponent
