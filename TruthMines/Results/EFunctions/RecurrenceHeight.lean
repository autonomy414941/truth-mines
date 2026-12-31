module

public import TruthMines.Results.EFunctions.Recurrence

/-!
# Common denominators and heights at a possibly singular point

The denominator is updated by multiplying by the leading coefficient
of the recurrence. This avoids separate denominators for individual
coefficients of the truncated series.
-/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open PowerSeries Filter Finset
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers (integers clear_den)
open scoped Nat

def BoundedDen (u : ℕ → ℚ) (n : ℕ) (H : ℝ) : Prop :=
  ∃ q : ℚ, q ≠ 0 ∧ q ∈ integers ∧ ‖q‖ ≤ H ∧
    ∀ m ≤ n, q * u m ∈ integers ∧ ‖q * u m‖ ≤ H

variable {u : ℕ → ℚ} {n d : ℕ} {H G : ℝ}

lemma BoundedDen.mono (h : BoundedDen u n H) (hle : H ≤ G) : BoundedDen u n G := by
  obtain ⟨q,hq,hi,hb,h⟩ := h
  exact ⟨q,hq,hi,hb.trans hle,fun m hm => ⟨(h m hm).1,(h m hm).2.trans hle⟩⟩

lemma BoundedDen.step (h : BoundedDen u n H) (a : ℕ → ℚ)
    (ha : a (n+1) ≠ 0) (hb : ∀ m ≤ n+1, a m ∈ integers ∧ ‖a m‖ ≤ G)
    (he : ∑ m ∈ range (n+1+1), a m * u m = 0) :
    BoundedDen u (n+1) ((↑(n+1) : ℝ) * (G * H)) := by
  obtain ⟨q,hq,hi,hq',hu⟩ := h
  have hh := (norm_nonneg _).trans hq'
  have hg := (norm_nonneg _).trans (hb _ le_rfl).2
  have hl : G * H ≤ (↑(n+1) : ℝ) * (G * H) :=
    le_mul_of_one_le_left (by positivity) (by simp)
  have hc := hb (n+1) le_rfl
  refine ⟨a (n+1) * q,mul_ne_zero ha hq,integers.mul_mem hc.1 hi,?_,fun m hm => ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hc.2 hq' (norm_nonneg _) hg).trans hl
  rcases hm.eq_or_lt with rfl | hm'
  · rw [sum_range_succ] at he
    have he' : a (n+1) * q * u (n+1) = -∑ i ∈ range (n+1), a i * (q * u i) := by
      rw [mul_right_comm,eq_neg_of_add_eq_zero_right he,neg_mul,sum_mul]
      simp only [mul_assoc,mul_comm q]
    rw [he',norm_neg]
    refine ⟨integers.neg_mem (integers.sum_mem fun i hi => integers.mul_mem
      (hb _ (mem_range.mp hi).le).1 (hu i (Nat.le_of_lt_succ (mem_range.mp hi))).1),?_⟩
    conv => rhs; rw [← nsmul_eq_mul, ← card_range (n+1), ← sum_const]
    apply norm_sum_le_of_le
    intro i hi
    rw [norm_mul]
    exact mul_le_mul (hb _ (mem_range.mp hi).le).2 (hu i (Nat.le_of_lt_succ (mem_range.mp hi))).2
      (norm_nonneg _) hg
  · have hc' := hu _ (Nat.le_of_lt_succ hm')
    rw [mul_assoc,norm_mul]
    exact ⟨integers.mul_mem hc.1 hc'.1,(mul_le_mul hc.2 hc'.2 (norm_nonneg _) hg).trans hl⟩

lemma Recurs.bound (hr : Recurs u d) :
    ∀ᶠ n : ℕ in atTop, BoundedDen u n ((n:ℝ)^((d+2)*n)) := by
  obtain ⟨B,hB⟩ := eventually_atTop.mp hr
  obtain ⟨e,he,he'⟩ := clear_den (fun i : Fin (B+1) => u i.val)
  obtain ⟨C,hC⟩ := Finite.exists_le fun i : Fin (B+1) => ‖(e:ℚ) * u i.val‖
  filter_upwards [eventually_ge_atTop B, eventually_ge_atTop e,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop C)]
    with N hn hn' hN
  have hp : 1 ≤ (N:ℝ) := by exact_mod_cast he.trans_le hn'
  have h (m : ℕ) (hm : B ≤ m) (hm' : m ≤ N) :
      BoundedDen u m ((N:ℝ)^((d+1)*m+1)) := by
    induction m, hm using Nat.le_induction with
    | base =>
      have hl := le_self_pow₀ (n := (d+1)*B+1) hp (by omega)
      refine ⟨e,by positivity,natCast_mem _ _,?_,fun i hi => ?_⟩
      · rw [norm_nat]; exact (by exact_mod_cast hn' : (e:ℝ) ≤ N).trans hl
      · exact ⟨he' ⟨i,by omega⟩,(hC ⟨i,by omega⟩).trans (hN.trans hl)⟩
    | succ m hm ih =>
      obtain ⟨a,ha,hb,hc⟩ := hB (m+1) (by omega)
      refine ((ih (by omega)).step a ha hb hc).mono ?_
      conv => rhs; rw [show (d+1)*(m+1)+1 = 1 + (d + ((d+1)*m+1)) by ring,pow_add,pow_one,pow_add]
      have hmn : (↑(m+1) : ℝ) ≤ N := by exact_mod_cast hm'
      gcongr
  exact (h N hn le_rfl).mono (pow_le_pow_right₀ hp (by nlinarith))

theorem EulerEquation.height {x : Series} (hx : EulerEquation x) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, BoundedDen (fun i => jet i x) n ((n : ℝ)^(d*n)) := by
  obtain ⟨d,h⟩ := hx.integral
  refine ⟨d+3,?_⟩
  filter_upwards [h.bound,eventually_gt_atTop 0] with n hn hn'
  obtain ⟨q,hq,hi,hq',hc⟩ := hn
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  refine ⟨q,hq,hi,hq'.trans (pow_le_pow_right₀ hp (by nlinarith)),fun i hi => ?_⟩
  dsimp only
  rw [jet_apply,mul_left_comm,norm_mul,norm_nat]
  refine ⟨integers.mul_mem (natCast_mem _ _) (hc i hi).1,?_⟩
  rw [show (d+3)*n = n + (d+2)*n by ring,pow_add]
  exact mul_le_mul (by exact_mod_cast (Nat.factorial_le hi).trans (Nat.factorial_le_pow n))
    (hc i hi).2 (norm_nonneg _) (by positivity)

end TruthMines.EFunctions
