module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Results.TwistDensity.Block

/-! # The two coefficient sequences in the detector -/

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (band cutoff_vanish band_nonneg band_le_one poly)

open HybridDensity Finset Complex

variable {d k : ℕ} {F : Family d} {X Y Z : ℝ}

def weighted (a : ℕ → ℂ) (k : ℕ) (X Y : ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else a n * band k X Y n,by simp⟩

theorem weighted_apply (a : ℕ → ℂ) (k : ℕ) (X Y : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    weighted a k X Y n = a n * band k X Y n := ite_eq_right (by omega : n ≠ 0)

theorem weighted_le (a : ℕ → ℂ) (k : ℕ) (hx : 1 ≤ X) (hy : X ≤ Y) (n : ℕ) :
    ‖weighted a k X Y n‖ ≤ ‖a n‖ := by
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  rw [weighted_apply _ _ _ _ h,norm_mul,norm_real,Real.norm_of_nonneg
    (band_nonneg _ (by linarith) hy _)]
  exact mul_le_of_le_one_right (norm_nonneg _) (band_le_one _ _ (by linarith) _)

theorem weighted_range (a : ℕ → ℂ) (hk : 1 ≤ k) (hx : 1 ≤ X) (hy : X ≤ Y)
    (n : ℕ) (hn : weighted a k X Y n ≠ 0) : 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ Y := by
  have h : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (by rintro rfl; simp at hn)
  refine ⟨by exact_mod_cast h,?_⟩
  by_contra! he
  rw [weighted_apply _ _ _ _ h,band,cutoff_vanish hk (by linarith) he.le,
    cutoff_vanish hk (by linarith) (hy.trans he.le)] at hn
  simp at hn

theorem weighted_poly (a : ℕ → ℂ) (hk : 1 ≤ k) (hx : 1 ≤ X) (hy : X ≤ Y)
    (x : Twist) (s : ℂ) :
    poly (twist x a) ⌈Y⌉₊ (band k X Y) s = moll (weighted a k X Y) x Y s := by
  have hY : 0 ≤ Y := by linarith
  unfold poly moll
  symm
  calc
    _ = ∑ n ∈ Icc 1 ⌈Y⌉₊, twist x (weighted a k X Y) n * (n : ℂ) ^ (-s) := by
      refine sum_subset (Icc_subset_Icc_right (Nat.floor_le_ceil Y)) fun n hn hn' => ?_
      have hz : weighted a k X Y n = 0 := by
        by_contra he
        exact hn' (mem_Icc.mpr ⟨(mem_Icc.mp hn).1,
          (Nat.le_floor_iff hY).mpr (weighted_range a hk hx hy n he).2⟩)
      simp [twist,hz]
    _ = _ := by
      refine sum_congr rfl fun n hn => ?_
      rw [twist,weighted_apply _ _ _ _ (mem_Icc.mp hn).1,twist]
      ring

theorem ordinary_block (F : Family d) (hk : 1 ≤ k) (hy : 1 ≤ Y) :
    Block (absolute F.a) 1 Y (weighted F.a k 1 Y) :=
  ⟨weighted_le _ _ le_rfl hy,weighted_range _ hk le_rfl hy⟩

theorem detector_block (hf : F.Admissible) (hk : 1 ≤ k) (hz : 1 ≤ Z) (hy : Z ≤ Y) :
    Block (absolute F.a ^ (d + 1)) Z Y (weighted (remainderCoeff F.a F.b Z) k Z Y) := by
  refine ⟨fun n => (weighted_le _ _ hz hy n).trans ?_, ?_⟩
  · rw [remainderCoeff]
    split
    · rw [norm_zero]; exact absolute_pow_nonneg _ _ _
    · exact norm_product_trunc hf.mult hf.invMult hf.inverse hf.localDegree Z n
  intro n hn
  obtain ⟨h1,h2⟩ := weighted_range _ hk hz hy n hn
  refine ⟨?_,h2⟩
  by_contra! he
  rw [weighted_apply _ _ _ _ (by exact_mod_cast h1 : 1 ≤ n),
    remainder_small hf.inverse he.le,zero_mul] at hn
  exact hn rfl

theorem short_bound {a : ArithmeticFunction ℂ} (ha : Block (absolute F.a) 1 Y a)
    (hf : F.Admissible) (x : Twist)
    {s : ℂ} (hs : 0 ≤ s.re) :
    ‖moll (trunc a Z) x Y s‖ ≤ weightTwo F.a * Z ^ 2 := by
  have h := (summable_weight_two hf.mean).sum_le_tsum (Icc 1 ⌊Y⌋₊) (fun _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sq_nonneg Z))
  rw [sum_mul]
  refine norm_sum_le_of_le _ fun n hn => ?_
  by_cases he : trunc a Z n = 0
  · rw [twist,he,zero_mul,zero_mul,norm_zero]; positivity
  have hle := ((ha.low Z).range n he).2
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
  have hn0 : 0 < (n : ℝ) := by linarith
  rw [norm_mul,← ofReal_natCast,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
  have hpow : (n : ℝ) ^ (-s.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr hs)
  refine (mul_le_of_le_one_right (norm_nonneg _) hpow).trans
    (((norm_twist_le _ _ _).trans ((ha.low Z).bound n)).trans ?_)
  rw [absolute_apply]
  calc
    _ = ‖F.a n‖ / (n : ℝ) ^ 2 * (n : ℝ) ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
    _ ≤ _ := by gcongr

end TruthMines.Results.TwistDensity
