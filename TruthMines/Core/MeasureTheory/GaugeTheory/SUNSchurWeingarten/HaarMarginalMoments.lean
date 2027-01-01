/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten.HaarConjugationConvergence
public import Mathlib.Algebra.Star.Subalgebra

/-! # Centering and separate deterministic marginal moments

The sequence algebra uses the actual complex matrices at every positive
rank. Convergence of the separate tracial *-moments gives the requisite
normalized Frobenius bounds even without an operator-norm hypothesis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators Matrix Topology ENNReal Matrix.Norms.Frobenius
open Matrix Finset Equiv MeasureTheory Filter Set
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten

open TruthMines.Core.LinearAlgebra

abbrev RankMatrix (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℂ
abbrev MatrixSequence := ∀ n : ℕ, RankMatrix n

/-- Native normalized matrix trace (index n means rank n+1). -/
def matrixMean {n : ℕ} (A : RankMatrix n) : ℂ :=
  (((n+1:ℕ):ℂ))⁻¹*A.trace

theorem matrixMean_one (n : ℕ) : matrixMean (1 : RankMatrix n)=1 := by
  rw [matrixMean,Matrix.trace_one,Fintype.card_fin]
  exact inv_mul_cancel₀ (by exact_mod_cast Nat.succ_ne_zero n)

theorem matrixMean_add {n : ℕ} (A B : RankMatrix n) :
    matrixMean (A+B)=matrixMean A+matrixMean B := by
  simp [matrixMean,Matrix.trace_add,mul_add]

theorem matrixMean_smul {n : ℕ} (c : ℂ) (A : RankMatrix n) :
    matrixMean (c • A)=c*matrixMean A := by
  rw [matrixMean,matrixMean,Matrix.trace_smul,smul_eq_mul]
  ring

theorem matrixMean_mul_comm {n : ℕ} (A B : RankMatrix n) :
    matrixMean (A*B)=matrixMean (B*A) := by
  rw [matrixMean,matrixMean,Matrix.trace_mul_comm]

def centerMatrix {n : ℕ} (A : RankMatrix n) : RankMatrix n :=
  A-matrixMean A • 1

theorem centerMatrix_trace {n : ℕ} (A : RankMatrix n) : (centerMatrix A).trace=0 := by
  rw [centerMatrix,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one,
    Fintype.card_fin,matrixMean]
  have hn : ((n+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  <;> ring

theorem frobenius_sq_eq_trace_re {n : ℕ} (A : RankMatrix n) :
    ‖A‖^2=(Aᴴ*A).trace.re := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  rw [Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)))]
  unfold Matrix.trace
  simp_rw [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    complex_star_mul_eq_norm_sq,Complex.re_sum,Complex.ofReal_re]
  rw [Finset.sum_comm]

private theorem frobenius_one_sq (n : ℕ) : ‖(1:RankMatrix n)‖^2=(n+1:ℕ) := by
  rw [frobenius_sq_eq_trace_re,Matrix.conjTranspose_one,one_mul,Matrix.trace_one,
    Fintype.card_fin,Complex.natCast_re]

theorem matrixMean_star_mul_re {n : ℕ} (A : RankMatrix n) :
    (matrixMean (Aᴴ*A)).re=‖A‖^2/(n+1:ℕ) := by
  rw [matrixMean,← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    ← frobenius_sq_eq_trace_re,div_eq_mul_inv,mul_comm]

/-- A separate limiting *-distribution on a deterministic sequence
star-subalgebra: every element has a limiting normalized trace. -/
def HasMarginalMoments (S : StarSubalgebra ℂ MatrixSequence) : Prop :=
  ∀ x : S, ∃ l : ℂ, Tendsto (fun n : ℕ => matrixMean (x.val n)) atTop (𝓝 l)

theorem eventually_centerMatrix_sq_bound (S : StarSubalgebra ℂ MatrixSequence)
    (hS : HasMarginalMoments S) (x : S) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop, ‖centerMatrix (x.val n)‖^2≤C*(n+1:ℕ) := by
  obtain ⟨l,hl⟩ := hS x
  obtain ⟨l2,hl2⟩ := hS (star x*x)
  let C1 := ‖l‖+1
  let C2 := |l2.re|+1
  let C := 2*C2+2*C1^2
  have hC1 : 0<C1 := by dsimp [C1]; positivity
  have hC2 : 0<C2 := by dsimp [C2]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hnorm := hl.norm
  have hreal := (Complex.continuous_re.tendsto l2).comp hl2
  have hreal' : Tendsto (fun n : ℕ => (matrixMean ((x.val n)ᴴ*(x.val n))).re)
      atTop (𝓝 l2.re) := hreal
  filter_upwards [hnorm.eventually (Iio_mem_nhds (show ‖l‖<C1 by dsimp [C1]; linarith)),
    hreal'.eventually (Iio_mem_nhds (show l2.re<C2 by dsimp [C2]; linarith [le_abs_self l2.re]))]
    with n hn h2
  rw [matrixMean_star_mul_re] at h2
  have hNp : (0:ℝ)<(n+1:ℕ) := by positivity
  have hF : ‖x.val n‖^2≤C2*(n+1:ℕ) := (div_le_iff₀ hNp).1 h2.le
  have hτ : ‖matrixMean (x.val n)‖^2≤C1^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hn.le _
  have hcent : ‖centerMatrix (x.val n)‖≤‖x.val n‖+‖matrixMean (x.val n)‖*‖(1:RankMatrix n)‖ := by
    unfold centerMatrix
    exact (norm_sub_le _ _).trans_eq (by rw [norm_smul])
  have hsq : ‖centerMatrix (x.val n)‖^2≤(‖x.val n‖+‖matrixMean (x.val n)‖*‖(1:RankMatrix n)‖)^2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcent _
  have hsum : (‖x.val n‖+‖matrixMean (x.val n)‖*‖(1:RankMatrix n)‖)^2≤
      2*‖x.val n‖^2+2*(‖matrixMean (x.val n)‖*‖(1:RankMatrix n)‖)^2 := by
    nlinarith [sq_nonneg (‖x.val n‖-‖matrixMean (x.val n)‖*‖(1:RankMatrix n)‖)]
  have hmat : (‖matrixMean (x.val n)‖*‖(1:RankMatrix n)‖)^2≤C1^2*(n+1:ℕ) := by
    rw [mul_pow,frobenius_one_sq]
    exact mul_le_mul_of_nonneg_right hτ hNp.le
  exact (hsq.trans hsum).trans ((add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num))
    (mul_le_mul_of_nonneg_left hmat (by norm_num))).trans_eq (by dsimp [C]; ring))

/-- Finite collections of centered blocks share one uniform eventual
bound in the normalized Frobenius norm. -/
theorem eventually_centerMatrix_family_bound {S T : StarSubalgebra ℂ MatrixSequence}
    (hS : HasMarginalMoments S) (hT : HasMarginalMoments T) {k : ℕ}
    (A : Fin k→S) (B : Fin k→T) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ n : ℕ in atTop,
      (∀ t, ‖centerMatrix ((A t).val n)‖^2≤C*(n+1:ℕ)) ∧
      (∀ t, ‖centerMatrix ((B t).val n)‖^2≤C*(n+1:ℕ)) := by
  choose a ha hA using fun t => eventually_centerMatrix_sq_bound S hS (A t)
  choose b hb hB using fun t => eventually_centerMatrix_sq_bound T hT (B t)
  let C := (∑ t,a t)+(∑ t,b t)
  have hnonA : 0≤∑ t,a t := Finset.sum_nonneg (fun t _ => ha t)
  have hnonB : 0≤∑ t,b t := Finset.sum_nonneg (fun t _ => hb t)
  have haC (t : Fin k) : a t≤C := (Finset.single_le_sum (fun t _ => ha t) (mem_univ t)).trans
    (le_add_of_nonneg_right hnonB)
  have hbC (t : Fin k) : b t≤C := (Finset.single_le_sum (fun t _ => hb t) (mem_univ t)).trans
    (le_add_of_nonneg_left hnonA)
  refine ⟨C,add_nonneg hnonA hnonB,?_⟩
  filter_upwards [eventually_all.2 hA,eventually_all.2 hB] with n hnA hnB
  exact ⟨fun t => (hnA t).trans (mul_le_mul_of_nonneg_right (haC t) (by positivity)),
    fun t => (hnB t).trans (mul_le_mul_of_nonneg_right (hbC t) (by positivity))⟩

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNSchurWeingarten
