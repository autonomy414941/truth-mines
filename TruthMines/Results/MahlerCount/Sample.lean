module

public import TruthMines.Results.MahlerCount.Grid

/-!
# A short description of the power sums after reflection
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


def slots (d S : ℕ) := d/S + 1
abbrev Word (d S : ℕ) := Fin (slots d S) → Digit

variable {d S : ℕ}

def predictor (d S : ℕ) (w : Word d S) : Series :=
  averageWord d (fun j => moment (point d (w j)))

def residual (z : Fin d → ℂ) (S : ℕ) (w : Word d S) : Series :=
  mask z S * (powers z - predictor d S w)

def IsSample (z : Fin d → ℂ) (S : ℕ) (w : Word d S) : Prop :=
  (∀ j, w j ∈ alphabet d) ∧ energy d (residual z S w) ≤ (10*(d:ℝ)*S^2)^2

private theorem euler_le {B : Series} (hb : Contractive B) (d : ℕ) :
    energy d (euler B) ≤ (d : ℝ) ^ 2 := by
  calc
    _ ≤ energy d B * (d : ℝ) ^ 2 := by
      unfold energy
      rw [sum_mul]
      apply sum_le_sum
      intro k hk
      rw [coeff_euler, norm_mul, mul_pow, Complex.norm_natCast]
      gcongr
      exact Nat.le_of_lt_succ (mem_range.mp hk)
    _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (hb.energy_le _)

private theorem residual_energy (z : Fin d → ℂ) (hS : 1 ≤ S) (W : Series) (M : ℝ)
    (hw : energy d (powers (folded z S) - W) ≤ M) :
    energy d (mask z S * (powers z - W)) ≤ 2 * M + 2 * (d : ℝ) ^ 2 := by
  have hb := mask_contractive z hS
  rw [show mask z S * (powers z - W) =
        mask z S * (powers (folded z S) - W) - euler (mask z S) by
        linear_combination mask_log z hS]
  exact (energy_sub ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left ((hb _ _).trans hw) (by norm_num))
    (mul_le_mul_of_nonneg_left (euler_le hb _) (by norm_num)))

private theorem residual_budget {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    2*(2*((x+1)*2^2) + 2*(8*x^2*y^3)) + 2*x^2 ≤ (10*x*y^2)^2 := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : x ≤ x^2 := by nlinarith
  have h2 : x^2 ≤ x^2*y^4 := le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hy)
  have h3 : x^2*y^3 ≤ x^2*y^4 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by decide)) (sq_nonneg _)
  nlinarith only [hx0, hx, h1, h2, h3]

theorem sample_exists (z : Fin d → ℂ) (hS : 1 ≤ S) (hs : S ≤ d) :
    ∃ w : Word d S, IsSample z S w := by
  have hd : 0 < d := hS.trans hs
  have hm : 0 < slots d S := Nat.succ_pos _
  have hsize : d ≤ slots d S*S := by
    rw [slots, Nat.add_mul, one_mul, Nat.mul_comm (d/S)]
    exact (Nat.div_add_mod d S).symm.le.trans (Nat.add_le_add_left (Nat.mod_lt d hS).le _)
  let u := folded z S
  let c (i : Fin d) := digit d (u i)
  let f (i : Fin d) := moment (point d (c i))
  have h : ∀ i k, k ≤ d → ‖u i‖ ^ k ≤ S := folded_bound z hS
  have hf : ∀ i k, k ≤ d → ‖coeff k (f i)‖ ≤ S := by
    intro i k hk
    simp only [f, coeff_moment]
    split_ifs
    · simp
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (point_bounds hd (u i)).1 k).trans (h i k hk)
  obtain ⟨a, ha⟩ := choose_average hd hm hsize f hf
  let w : Word d S := fun j => c (a j)
  refine ⟨w, fun j => digit_mem hd ?_, ?_⟩
  · have hh := h (a j) 1 hd
    rw [pow_one] at hh
    exact hh.trans (by exact_mod_cast hs)
  have hw : energy d (powers u - predictor d S w) ≤
      2*(((d:ℝ)+1)*2^2) + 2*(8*(d:ℝ)^2*S^3) := by
    let V := ∑ i, f i
    have hg : energy d (powers u - V) ≤ ((d:ℝ)+1)*2^2 := grid_error hd hs u h
    have hr : energy d (predictor d S w - V) ≤ 8*(d:ℝ)^2*S^3 := by
      rw [← neg_sub V, show energy d (-(V - predictor d S w)) =
        energy d (V - predictor d S w) by simp only [energy, map_neg, norm_neg]]
      exact ha
    rw [show powers u - predictor d S w = (powers u - V) - (predictor d S w - V) by ring]
    exact (energy_sub ..).trans (add_le_add (by gcongr) (by gcongr))
  exact (residual_energy z hS _ _ hw).trans
    (residual_budget (by exact_mod_cast hd) (by exact_mod_cast hS))

end TruthMines.Results.MahlerCount
