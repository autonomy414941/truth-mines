module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.Quotient
public import TruthMines.Results.HybridDensity.FirstMoment
public import TruthMines.Results.HybridDensity.BandBound
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# A Gram matrix for shifted character samples

A common imaginary translation cancels exactly, even when it is much
larger than the height budget. The row sum from the pole involves only
samples belonging to the same primitive character.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (band band_nonneg band_le_one poly)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line)

open Complex Finset DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open scoped Classical ComplexConjugate

def twist (x : Twist) (a : ℕ → ℂ) (n : ℕ) : ℂ := a n * x.χ n

def energy (a : ℕ → ℂ) (δ : ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 N, ‖a n‖ ^ 2 / (n : ℝ) ^ (1 + δ)

def col (a : ℕ → ℂ) (r : ℝ) (n : ℕ) : ℂ := a n * (n : ℂ) ^ (-(r : ℂ))

def row (x : Twist) (s : ℂ) (r : ℝ) (n : ℕ) : ℂ :=
  x.χ n * (n : ℂ) ^ ((r : ℂ) - s)

theorem eval_poly (x : Twist) (a : ℕ → ℂ) (s : ℂ) (N : ℕ) (w : ℕ → ℝ) (r : ℝ) :
    poly (twist x a) N w s =
      ∑ n ∈ Icc 1 N, col a r n * row x s r n * w n := by
  apply sum_congr rfl
  intro n hn
  have h := (mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  unfold twist col row
  rw [mul_mul_mul_comm (a n), ← cpow_add _ _ hn0, sub_eq_add_neg, neg_add_cancel_left]

private theorem eval_energy (a : ℕ → ℂ) (δ : ℝ) (N : ℕ) {w : ℕ → ℝ}
    (hw : ∀ n, w n ≤ 1) :
    (∑ n ∈ Icc 1 N, ‖col a ((1 + δ) / 2) n‖ ^ 2 * w n) ≤ energy a δ N := by
  refine sum_le_sum fun n hn => ?_
  have h := (mem_Icc.mp hn).1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  refine (mul_le_of_le_one_right (sq_nonneg _) (hw n)).trans (le_of_eq ?_)
  rw [col, norm_mul, mul_pow, ← Complex.ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hn0,
    neg_re, ofReal_re, ← Real.rpow_mul_natCast hn0.le]
  rw [show -((1 + δ) / 2) * (↑(2:ℕ) : ℝ) = -(1 + δ) by push_cast; ring, Real.rpow_neg hn0.le]
  exact (div_eq_mul_inv _ _).symm

theorem pair_identity (x y : Twist) (s u : ℂ) (N : ℕ) (w : ℕ → ℝ) (r : ℝ) :
    (∑ n ∈ Icc 1 N, row x s r n * conj (row y u r n) * w n) =
      poly (fun n => quotient x y n) N w (s + conj u - 2 * (r : ℂ)) := by
  apply sum_congr rfl
  intro n hn
  have h := (mem_Icc.mp hn).1
  have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hconj (z : ℂ) : conj ((n : ℂ) ^ z) = (n : ℂ) ^ conj z := by
    rw [cpow_conj _ _ (by simp [Real.pi_ne_zero.symm]), map_natCast]
  dsimp only
  rw [row, row, map_mul, hconj, map_sub, conj_ofReal, mul_mul_mul_comm, quotient_apply,
    ← cpow_add _ _ hn0]
  rw [show (r : ℂ) - s + ((r : ℂ) - conj u) = -(s + conj u - 2 * (r : ℂ)) by ring]

variable {ι : Type*}

def crowd (J : Finset ι) (x : ι → Twist) (t : ι → ℝ) (j : ι) : ℝ :=
  ∑ l ∈ J, if x j = x l then 1 / (1 + |t j - t l|) ^ 2 else 0

private theorem gram_basic (J : Finset ι) (x : ι → Twist) (s : ι → ℂ)
    (a : ℕ → ℂ) (N k : ℕ) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) (δ : ℝ) :
    (∑ j ∈ J, ‖poly (twist (x j) a) N (band k X Y) (s j)‖) ^ 2 ≤
      energy a δ N * ∑ j ∈ J, ∑ l ∈ J,
        ‖poly (fun n => quotient (x j) (x l) n) N (band k X Y)
          (s j + conj (s l) - 2 * (((1 + δ) / 2 : ℝ) : ℂ))‖ := by
  let r := (1 + δ) / 2
  have hg := gram_firstMoment (Icc 1 N) J (col a r) (fun j => row (x j) (s j) r)
    (w := band k X Y) (fun n _ => band_nonneg _ (by linarith) hXY n)
  simp_rw [pair_identity] at hg
  simp_rw [eval_poly _ _ _ _ _ r]
  refine hg.trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _))
  exact eval_energy _ _ _ (band_le_one k X (by linarith : 0 ≤ Y))

/-- The full first moment estimate, with the common shift outside the height budget. -/
theorem gram_bound {δ ε : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε' : ε ≤ 1) {k : ℕ} (hk : 5 ≤ k)
    (hfree : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (w : ℂ),
      1 / 2 < w.re → poleFreeLFunction χ w ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ (J : Finset ι) (x : ι → Twist) (t b : ι → ℝ)
      (T M σ : ℝ), 2 ≤ T → 3 / 4 + 2 * δ ≤ σ →
      (∀ j ∈ J, (x j).q ≤ T) → (∀ j ∈ J, |t j| ≤ T) →
      (∀ j ∈ J, σ ≤ b j ∧ b j ≤ 1) →
      (∀ j ∈ J, crowd J x t j ≤ M) →
      ∀ (v : ℝ) (a : ℕ → ℂ) (N : ℕ) (X Y : ℝ), 1 ≤ X → X ≤ Y → Y ≤ N →
        (∑ j ∈ J, ‖poly (twist (x j) a) N (band k X Y) (line (b j) (t j + v))‖) ^ 2 ≤
        energy a δ N * (J.card * (D * (J.card * (X ^ (-δ) * T ^ ε) +
          Y ^ (2 + δ - 2 * σ) * M))) := by
  obtain ⟨D, hD, hd⟩ := character_band_bound hδ hδ' hε hε' hk
  refine ⟨D, hD, ?_⟩
  intro J x t b T M σ hT hσ hq ht hb hm v a N X Y hX hXY hY
  have hY1 := hX.trans hXY
  let s (j : ι) := line (b j) (t j + v)
  let u (j l : ι) := s j + conj (s l) - 2 * (((1 + δ) / 2 : ℝ) : ℂ)
  have hre (j l : ι) : (u j l).re = b j + b l - (1 + δ) := by simp [u, s]; ring
  have him (j l : ι) : (u j l).im = t j - t l := by simp [u, s]; ring
  refine (gram_basic J x s a N k hX hXY δ).trans ?_
  apply mul_le_mul_of_nonneg_left _ (sum_nonneg fun _ _ => by positivity)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hm j hj) (by positivity))) hD.le)
  rw [crowd, ← nsmul_eq_mul, ← sum_const, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun l hl => ?_
  have hmod : (((x j).q * (x l).q : ℕ) : ℝ) ≤ T ^ 2 := by
    rw [Nat.cast_mul, sq]
    exact mul_le_mul (hq j hj) (hq l hl) (by positivity) (by linarith)
  have hrl : 1 / 2 + 2 * δ ≤ (u j l).re := by
    rw [hre]; linarith [(hb j hj).1, (hb l hl).1]
  have hru : (u j l).re ≤ 1 - δ := by
    rw [hre]; linarith [(hb j hj).2, (hb l hl).2]
  have hti : |(u j l).im| ≤ 2 * T := by
    rw [him]
    linarith [abs_sub (t j) (t l), ht j hj, ht l hl]
  refine (hd _ (quotient (x j) (x l)) (hfree _ _) N T X Y hT hmod hX hXY hY
    (u j l) hrl hru hti).trans ?_
  apply mul_le_mul_of_nonneg_left _ hD.le
  apply add_le_add le_rfl
  rw [quotient_one_iff, him]
  split
  · rw [← mul_div_assoc, mul_one]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply Real.rpow_le_rpow_of_exponent_le hY1
    rw [hre]
    linarith [(hb j hj).1, (hb l hl).1]
  · simp

end TruthMines.Results.HybridDensity
