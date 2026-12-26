module

public import TruthMines.Results.MahlerExponent.Weight

/-!
# Least-squares fits on nested prefixes
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerExponent
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


/-- The first coordinate is a filter, the second is its response. -/
def loss (L : ℝ) (n : ℕ) (b c : Series) := L * energy n b + mass n c

def values (L : ℝ) (n : ℕ) (u : Series) : Set ℝ :=
  {x | ∃ b : Series, constantCoeff b = 1 ∧ loss L n b (b*u) = x}

def best (L : ℝ) (n : ℕ) (u : Series) := sInf (values L n u)

/-- One unit of slack per step avoids needing exact minimizers. -/
def charge (L : ℝ) (k : ℕ) (u : Series) := best L (k+1) u - best L k u + 1

variable {L : ℝ} {n d : ℕ} {u v b c : Series}

theorem loss_nonneg (hL : 0 ≤ L) (n : ℕ) (b c : Series) : 0 ≤ loss L n b c :=
  add_nonneg (mul_nonneg hL (energy_nonneg ..)) (mass_nonneg ..)

theorem loss_mono (hL : 0 ≤ L) (h : n ≤ d) (b c : Series) :
    loss L n b c ≤ loss L d b c :=
  add_le_add (mul_le_mul_of_nonneg_left (energy_mono h b) hL) (mass_mono h c)

theorem values_nonempty (L : ℝ) (n : ℕ) (u : Series) : (values L n u).Nonempty :=
  ⟨_, 1, map_one _, rfl⟩

theorem best_nonneg (hL : 0 ≤ L) (n : ℕ) (u : Series) : 0 ≤ best L n u := by
  apply le_csInf (values_nonempty ..)
  rintro _ ⟨b,_,rfl⟩
  exact loss_nonneg hL _ _ _

theorem best_le (hL : 0 ≤ L) (n : ℕ) (u : Series) (hb : constantCoeff b = 1) :
    best L n u ≤ loss L n b (b*u) := by
  apply csInf_le _ (show loss L n b (b*u) ∈ values L n u from ⟨b,hb,rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨a,_,rfl⟩
  exact loss_nonneg hL _ _ _

theorem best_mono (hL : 0 ≤ L) (h : n ≤ d) (u : Series) : best L n u ≤ best L d u := by
  apply le_csInf (values_nonempty ..)
  rintro _ ⟨b,hb,rfl⟩
  exact (best_le hL _ _ hb).trans (loss_mono hL h _ _)

theorem near_best (L : ℝ) (n : ℕ) (u : Series) :
    ∃ b : Series, constantCoeff b = 1 ∧ loss L n b (b*u) ≤ best L n u + 1 := by
  obtain ⟨_,⟨b,hb,rfl⟩,h⟩ := exists_lt_of_csInf_lt (values_nonempty L n u)
    (lt_add_one (best L n u))
  exact ⟨b, hb, h.le⟩

theorem charge_pos (hL : 0 ≤ L) (k : ℕ) (u : Series) : 0 < charge L k u :=
  add_pos_of_nonneg_of_pos (sub_nonneg.mpr (best_mono hL (Nat.le_succ k) u)) zero_lt_one

theorem sum_charge (hL : 0 ≤ L) (d : ℕ) (u : Series) :
    ∑ k ∈ range d, charge L k u ≤ best L d u + d := by
  simp only [charge, sum_add_distrib, sum_range_sub (fun k => best L k u),
    sum_const, card_range, nsmul_eq_mul, mul_one]
  linarith [best_nonneg hL 0 u]

theorem prefix_mul (h : ZeroBelow (n+1) (u-v)) (b : Series) (k : ℕ) (hk : k ≤ n) :
    coeff k (b*u) = coeff k (b*v) := by
  rw [← sub_eq_zero, ← map_sub, ← mul_sub, mul_comm,
    (show ZeroBelow k (u-v) from fun j hj => h j (by omega)).nth b,
    h k (by omega), zero_mul]

theorem best_eq (h : ZeroBelow (n+1) (u-v)) (L : ℝ) : best L n u = best L n v := by
  have he (b : Series) : loss L n b (b*u) = loss L n b (b*v) := by
    refine congrArg (L * energy n b + ·) (sum_congr rfl fun k hk => ?_)
    rw [prefix_mul h b k (Nat.le_of_lt_succ (mem_range.mp hk))]
  simp only [best, values, he]

end TruthMines.Results.MahlerExponent
