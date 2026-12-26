module

public import TruthMines.Results.TwistDisks.Circle

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Mean-square control of the inverse on a microscopic circle -/

open TwistClusters HybridDensity.LogFree Metric

variable {F : Family 3} {P : Cutoff} {S : Finset Twist} {Q t : ℝ}

theorem energy_pos (F : Family 3) (Q : ℝ) : 0 < inverseEnergy F Q := by
  unfold inverseEnergy
  positivity

private theorem factor {z : ℂ} (hQ : 1 < Q) (hz : z ∈ sphere (center t) (1/Real.log Q))
    {n : ℕ} (hn : 1 ≤ n) (hnQ : (n:ℝ) ≤ Q) :
    ‖(n:ℂ)^(-z)‖^2 ≤ Real.exp 2 / (n:ℝ) := by
  have hl := Real.log_pos hQ
  have he : ‖z-center t‖ = 1/Real.log Q := by rw [← dist_eq_norm];exact mem_sphere.mp hz
  have ht := (abs_re_le_norm _).trans he.le
  rw [sub_re,re_center,abs_le] at ht
  have hn₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  rw [← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hp,neg_re,sq,← Real.rpow_add hp,
    le_div_iff₀ hp,← Real.rpow_add_one hp.ne',Real.rpow_def_of_pos hp]
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_le_log hp hnQ
  calc
    _ ≤ Real.log n * (2/Real.log Q) := by
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg hn₁)
      rw [show 2/Real.log Q = 2*(1/Real.log Q) by ring]
      linarith [ht.1]
    _ ≤ Real.log Q * (2/Real.log Q) := by gcongr
    _ = 2 := by field_simp

private theorem polynomial (hQ : 1 < Q) (hp : P.b ≤ 1) (hb : Budget F S Q)
    (z : ℂ) (hz : z ∈ sphere (center t) (1/Real.log Q)) :
    ‖vec S (fun x => M F P Q 0 x z)‖ ≤
      (2 * Real.exp 1) * Q * Real.sqrt (inverseEnergy F Q) := by
  let a (n : ℕ) := TwistClusters.inverse F P (Real.log Q) 0 n * (n:ℂ)^(-z)
  let N := ⌊Q^P.b⌋₊
  have h₀ : 0 < Q := by linarith
  have hN : (N:ℝ) ≤ Q := (Nat.floor_le (by positivity : 0 ≤ Q^P.b)).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hQ.le hp)
  have hN' := (Nat.le_floor_iff h₀.le).mpr hN
  have hm : (∑ n ∈ Icc 1 N, ‖a n‖^2) ≤ Real.exp 2 * inverseEnergy F Q := by
    unfold inverseEnergy
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
      (Real.exp_pos 2).le)
    rw [mul_sum]
    refine le_trans (b := ∑ n ∈ Icc 1 N, Real.exp 2 * (‖F.b n‖^2/(n:ℝ))) ?_
      (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hN') (fun _ _ _ => by positivity))
    refine sum_le_sum fun n hn => ?_
    have h₁ := factor hQ hz (mem_Icc.mp hn).1 ((Nat.cast_le.mpr (mem_Icc.mp hn).2).trans hN)
    unfold a
    rw [norm_mul,mul_pow]
    refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (inverse_le _ _ _ _ _) 2) h₁
      (sq_nonneg _) (sq_nonneg _)).trans (le_of_eq ?_)
    ring
  have he : vec S (fun x => M F P Q 0 x z) =
      vec S (fun x => ∑ n ∈ Icc 1 N, a n * x.χ n) := by
    refine congrArg (vec S) (funext fun x => ?_)
    rw [M,moll]
    refine sum_congr rfl fun n _ => ?_
    simp only [a,twist]
    ring
  rw [he]
  apply le_of_sq_le_sq _ (by positivity)
  have hE := energy_pos F Q
  have hl : (N:ℝ) - 1 + Q^2 ≤ 4 * Q^2 := by nlinarith
  refine (sieve h₀.le hb N a).trans ((mul_le_mul hl hm (by positivity) (by positivity)).trans
    (le_of_eq ?_))
  rw [mul_pow,mul_pow,Real.sq_sqrt hE.le,show (2:ℝ) = 1+1 by norm_num,Real.exp_add]
  ring

theorem simultaneous (hQ : 1 < Q) (hp : P.b ≤ 1) (hb : Budget F S Q)
    {w : Twist → ℂ} (hw : ∀ i ∈ S, ‖w i - center t‖ ≤ (1/2)*(1/Real.log Q)) :
    ‖vec S (fun i => M F P Q 0 i (w i))‖ ≤
      4 * Real.exp 1 * Q * Real.sqrt (inverseEnergy F Q) := by
  have hl := Real.log_pos hQ
  have he : 2*((1/2)*(1/Real.log Q)) = 1/Real.log Q := by ring
  refine le_trans (vec_disk (f := M F P Q 0) (R := (1/2)*(1/Real.log Q)) (S := S)
    (fun _ _ => differentiable_moll _ _ _) (by positivity) (c := center t) (w := w)
    (fun i hi => by rw [dist_eq_norm];exact hw _ hi)
    (fun z hz => polynomial (t := t) hQ hp hb z (by rwa [he] at hz))) (le_of_eq ?_)
  ring

end TruthMines.Results.TwistDisks
