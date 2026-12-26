module

public import TruthMines.Results.TwistDisks.Remove
public import TruthMines.Results.HybridDensity.Energy

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Two subpower costs

The inverse coefficients on divisors of the cube need only the
ordinary Dirichlet second moment. No uniform bound on Satake parameters
is needed here.
-/

open TruthMines.Core.NumberTheory.Sieve

variable {F : Family 3} {ε : ℝ}

theorem harmonic (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ N : ℕ, (N:ℝ) ≤ Q →
      (∑ r ∈ Icc 1 N, 1/(r:ℝ)) ≤ C * Q^ε := by
  let g (n : ℕ) := 1/(n:ℝ)^(1+ε)
  have hg : Summable g := Real.summable_one_div_nat_rpow.mpr (by linarith)
  have h₀ : 0 ≤ ∑' n, g n := tsum_nonneg fun n => by unfold g; positivity
  refine ⟨(∑' n, g n)+1,by positivity,fun Q hQ N hN => ?_⟩
  have hp : 0 < Q := by linarith
  have hb := (hg.sum_le_tsum (Icc 1 N) (fun _ _ => by unfold g; positivity)).trans
    (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hle := (Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hN
  unfold g
  rw [Real.rpow_add hn',Real.rpow_one,one_div,one_div,mul_inv_rev, mul_right_comm]
  calc
    _ = ((n:ℝ)^ε)⁻¹ * (n:ℝ)^ε * (n:ℝ)⁻¹ := by
          rw [inv_mul_cancel₀ (by positivity),one_mul]
    _ ≤ _ := by gcongr

private theorem coeff (hf : F.Admissible) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ e : ℕ, 0 < e →
      ‖F.b e‖ / (e:ℝ)^(1/2:ℝ) ≤ B * (e:ℝ)^ε := by
  let g (e : ℕ) := ‖F.b e‖^2 / (e:ℝ)^(1+2*ε)
  have hg : Summable g := hf.invMean (2*ε) (by positivity)
  let C := (∑' n, g n) + 1
  have hC : 0 < C := by
    have : 0 ≤ ∑' n, g n := tsum_nonneg fun n => by unfold g; positivity
    unfold C
    positivity
  refine ⟨Real.sqrt C,by positivity,fun e he => ?_⟩
  have hp : 0 < (e:ℝ) := by exact_mod_cast he
  have hu : g e ≤ C := by
    have h := hg.sum_le_tsum {e} (fun n _ => by unfold g; positivity)
    rw [sum_singleton] at h
    exact h.trans (le_add_of_nonneg_right zero_le_one)
  unfold g at hu
  rw [div_le_iff₀ (by positivity),Real.rpow_add hp,Real.rpow_one] at hu
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt hC.le,← Real.rpow_mul_natCast hp.le,
    ← Real.rpow_mul_natCast hp.le]
  norm_num
  rw [div_le_iff₀ hp]
  refine hu.trans (le_of_eq ?_)
  rw [mul_comm (2:ℝ) ε]
  ring

theorem cost (hf : F.Admissible) (hε : 0 < ε) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℝ, 1 ≤ Q → ∀ r : ℕ, 0 < r → (r:ℝ) ≤ Q →
      (∑ e ∈ (r^3).divisors, ‖F.b e‖ / (e:ℝ)^(1/2:ℝ)) ≤ B * Q^ε := by
  obtain ⟨D,hD,hd⟩ := card_divisors_le_rpow (by positivity : 0 < ε/6)
  obtain ⟨B,hB,hb⟩ := coeff hf (by positivity : 0 < ε/6)
  have hd' : 0 < D := by linarith
  refine ⟨D*B,by positivity,fun Q hQ r hr hrQ => ?_⟩
  have hp : 0 < Q := by linarith
  have hr' : 0 < r^3 := pow_pos hr _
  have h₁ : ((r^3:ℕ):ℝ) ≤ Q^3 := by push_cast; gcongr
  have h₂ : ((r^3:ℕ):ℝ)^(ε/6) ≤ Q^(ε/2) := by
    refine (Real.rpow_le_rpow (by positivity) h₁ (by positivity : 0 ≤ ε/6)).trans ?_
    rw [← Real.rpow_natCast_mul hp.le]
    norm_num
    exact le_of_eq (by ring_nf)
  have h₃ : (↑((r^3).divisors.card):ℝ) ≤ D*Q^(ε/2) :=
    (hd _ hr').trans (mul_le_mul_of_nonneg_left h₂ hd'.le)
  refine (sum_le_card_nsmul _ _ (B * Q^(ε/2)) ?_).trans ?_
  · intro e he
    exact (hb e (Nat.pos_of_mem_divisors he)).trans
      (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (by positivity)
        (Nat.cast_le.mpr (Nat.le_of_dvd hr' (Nat.dvd_of_mem_divisors he)))
        (by positivity : 0 ≤ ε/6)).trans h₂) hB.le)
  rw [nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ B*Q^(ε/2))).trans (le_of_eq ?_)
  rw [mul_mul_mul_comm,← Real.rpow_add hp,add_halves]

end TruthMines.Results.TwistDisks
