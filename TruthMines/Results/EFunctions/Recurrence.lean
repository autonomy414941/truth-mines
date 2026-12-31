module

public import TruthMines.Results.EFunctions.Euler

/-! # Integral recurrences with polynomially bounded coefficients -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Filter Finset
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers clear_den)

lemma polynomial_coefficients {d : ℕ} (p : Fin d → Poly) :
    ∃ (e : ℕ) (H : ℝ), 0 < e ∧ 0 ≤ H ∧ ∀ i m,
      e * (p i).coeff m ∈ integers ∧ ‖(e : ℚ) * (p i).coeff m‖ ≤ H := by
  obtain ⟨B,hB⟩ := Finite.exists_le fun i => (p i).natDegree
  let c (a : Fin d × Fin (B+1)) := (p a.1).coeff a.2.val
  obtain ⟨e,he,h⟩ := clear_den c
  obtain ⟨H,hH⟩ := Finite.exists_le fun a => ‖(e : ℚ) * c a‖
  refine ⟨e,max 0 H,he,le_max_left _ _,fun i m => ?_⟩
  by_cases hm : m ≤ B
  · let j : Fin (B+1) := ⟨m,by omega⟩
    exact ⟨h (i,j),(hH (i,j)).trans (le_max_right _ _)⟩
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hB i).trans_lt (by omega)),mul_zero,norm_zero]
    exact ⟨integers.zero_mem,le_max_left _ _⟩

lemma recurrence_bounds {d : ℕ} (p : Fin d → Poly) :
    ∃ e : ℕ, 0 < e ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≤ n, e * recurrence p n m ∈ integers ∧
      ‖(e : ℚ) * recurrence p n m‖ ≤ (n : ℝ)^(d+1) := by
  obtain ⟨e,H,he,hH,h⟩ := polynomial_coefficients p
  refine ⟨e,he,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop (d*H))]
    with n hn hn'
  intro m hm
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [recurrence, mul_sum]
  constructor
  · exact integers.sum_mem fun i _ => by
      rw [← mul_assoc]
      exact integers.mul_mem (h i _).1 (integers.pow_mem (natCast_mem _ _) _)
  calc
    _ ≤ ∑ _i : Fin d, H * (n : ℝ)^d := by
      apply norm_sum_le_of_le
      intro i _
      rw [← mul_assoc,norm_mul,norm_pow,norm_nat]
      exact mul_le_mul (h i _).2
        ((pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm : (m:ℝ) ≤ n) _).trans
          (pow_le_pow_right₀ hn1 i.isLt.le)) (by positivity) hH
    _ ≤ _ := by
      rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,pow_succ']
      exact mul_le_mul_of_nonneg_right hn' (by positivity)

/-- At each sufficiently large index the new coefficient satisfies a
linear equation with integral coefficients of at most polynomial size. -/
def Recurs (u : ℕ → ℚ) (d : ℕ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ a : ℕ → ℚ, a n ≠ 0 ∧
    (∀ m ≤ n, a m ∈ integers ∧ ‖a m‖ ≤ (n : ℝ)^d) ∧
    (∑ m ∈ range (n+1), a m * u m) = 0

theorem EulerEquation.integral {x : Series} (h : EulerEquation x) :
    ∃ d, Recurs (fun n => coeff n x) d := by
  obtain ⟨d,p,B,hp,h⟩ := h.recurs
  obtain ⟨e,he,hb⟩ := recurrence_bounds p
  refine ⟨d+1,?_⟩
  filter_upwards [hb, eventually_gt_atTop B] with n hn hn'
  refine ⟨fun m => e * recurrence p n m, mul_ne_zero (by positivity) (hp n hn'), hn,?_⟩
  simp only [mul_assoc, ← mul_sum,h,mul_zero]

end TruthMines.EFunctions
