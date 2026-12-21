module

public import TruthMines.AngularLehmer.Schur

/-!
# The integral exponents and the reciprocal dilation matrix
-/

@[expose] public noncomputable section

namespace TruthMines.AngularLehmer

open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

def sample (U : Series) (n : ℕ) := ‖coeff n U / (n : ℂ)‖

theorem sample_nonneg (U : Series) (n : ℕ) : 0 ≤ sample U n := norm_nonneg _

def digits (e : ℕ → ℤ) (n : ℕ) : ℝ := |(e n : ℝ)|

def sums (e : ℕ → ℤ) (n : ℕ) : ℂ := ∑ d ∈ n.divisors, (d : ℂ) * (e d : ℂ)

def fits (U : Series) (e : ℕ → ℤ) (N : ℕ) :=
  ∀ n ∈ Icc 1 N, coeff n U = sums e n

def active (e : ℕ → ℤ) (N : ℕ) := (Icc 1 N).filter (fun n => e n ≠ 0)

def cost (e : ℕ → ℤ) (N : ℕ) := mass (Icc 1 N) (digits e)

theorem cost_active (e : ℕ → ℤ) (N : ℕ) : mass (active e N) (digits e) = cost e N := by
  apply sum_subset (filter_subset _ _)
  intro j hj he
  have hz : e j = 0 := by_contra fun h => he (mem_filter.mpr ⟨hj,h⟩)
  simp [digits,hz]

theorem card_active (e : ℕ → ℤ) (N : ℕ) : ((active e N).card : ℝ) ≤ cost e N := by
  rw [← cost_active]
  calc
    _ = ∑ _ ∈ active e N, (1 : ℝ) := by simp
    _ ≤ _ := sum_le_sum fun i hi => one_le_pow₀ (show 1 ≤ digits e i by
      unfold digits; exact_mod_cast Int.one_le_abs (mem_filter.mp hi).2)

theorem last_card {N : ℕ} (hN : 0 < N) (e : ℕ → ℤ) :
    ((active e N).card : ℝ) ≤ cost e (N-1) + 1 := by
  have sub : active e N ⊆ insert N (active e (N-1)) := by
    intro i hi
    simp only [active,mem_filter,mem_Icc,mem_insert] at hi ⊢
    grind
  have le := (card_le_card sub).trans (card_insert_le _ _)
  exact (show ((active e N).card : ℝ) ≤ (active e (N-1)).card + (1:ℝ) by exact_mod_cast le).trans
    (by gcongr; exact card_active ..)

variable {U : Series} {e : ℕ → ℤ} {N n : ℕ}

private theorem sub (h : n ∈ Icc 1 N) : n.divisors ⊆ Icc 1 N := by
  intro i hi
  exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hi,
    (Nat.le_of_dvd (mem_Icc.mp h).1 (Nat.mem_divisors.mp hi).1).trans (mem_Icc.mp h).2⟩

private theorem scale (h : n ∈ Icc 1 N) {d : ℕ} (hd : d ∈ n.divisors) :
    (d : ℝ) / n = (ratio n d : ℝ)⁻¹ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp h).1
  have hc : (ratio n d : ℝ) * d = n := by
    rw [ratio,ite_eq_left (Nat.mem_divisors.mp hd).1]
    exact_mod_cast Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
  have hr : (ratio n d : ℝ) ≠ 0 := by rintro hz; rw [hz,zero_mul] at hc; linarith
  field_simp
  nlinarith only [hc]

private theorem pad (h : n ∈ Icc 1 N) (v : ℕ → ℝ) :
    (∑ d ∈ n.divisors, (ratio n d : ℝ)⁻¹ * v d) =
      ∑ d ∈ Icc 1 N, (ratio n d : ℝ)⁻¹ * v d := by
  refine sum_subset (sub h) ?_
  intro d _ hd
  have hnd : ¬d ∣ n := fun he => hd (Nat.mem_divisors.mpr ⟨he,ne_of_gt (mem_Icc.mp h).1⟩)
  simp [ratio,hnd]

theorem forward (hf : fits U e N) (h : n ∈ Icc 1 N) :
    sample U n ≤ ∑ d ∈ active e N, (ratio n d : ℝ)⁻¹ * digits e d := by
  have trim : (∑ d ∈ active e N, (ratio n d : ℝ)⁻¹ * digits e d) =
      ∑ d ∈ Icc 1 N, (ratio n d : ℝ)⁻¹ * digits e d := by
    refine sum_subset (filter_subset _ _) ?_
    intro d hd hn
    have hz : e d = 0 := by_contra fun he => hn (mem_filter.mpr ⟨hd,he⟩)
    simp [digits,hz]
  rw [trim,← pad h,sample,hf n h,sums,Finset.sum_div]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun d hd => ?_))
  rw [norm_div,norm_mul,Complex.norm_natCast,Complex.norm_natCast,Complex.norm_intCast,
    ← scale h hd,digits]
  ring

theorem backward (hf : fits U e N) (h : n ∈ Icc 1 N) :
    digits e n ≤ ∑ d ∈ Icc 1 N, (ratio n d : ℝ)⁻¹ * sample U d := by
  have hn : 0 < n := (mem_Icc.mp h).1
  have he := (sum_eq_iff_sum_mul_moebius_eq
    (f := fun i => (i : ℂ) * (e i : ℂ)) (g := sums e)).mp (fun _ _ => rfl) n hn
  rw [Nat.sum_divisorsAntidiagonal' (fun i j => (μ i : ℂ) * sums e j)] at he
  have hc : digits e n = ‖((n : ℂ) * (e n : ℂ)) / n‖ := by
    rw [mul_div_cancel_left₀ _ (by exact_mod_cast hn.ne'),Complex.norm_intCast]; rfl
  rw [← pad h,hc,← he,Finset.sum_div]
  refine (norm_sum_le _ _).trans (sum_le_sum fun d hd => ?_)
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
  rw [norm_div,norm_mul,Complex.norm_intCast,Complex.norm_natCast,
    ← scale h hd,sample,hf d (sub h hd),norm_div,Complex.norm_natCast]
  have hu : |(μ (n/d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
  calc
    _ ≤ 1 * ‖sums e d‖ / n := by gcongr
    _ = _ := by field_simp

end TruthMines.AngularLehmer
