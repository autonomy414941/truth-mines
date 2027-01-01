module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszBand
public import TruthMines.Results.HybridDensity.CharacterDisc
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# A contour shift for the character correlation

The divided difference removes the kernel pole even when another pole,
at a nonreal point, lies in the strip. This is important when the two
samples have different ordinates but the same primitive character.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial

open Complex MeasureTheory Filter Set Topology DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped Classical

def regularL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (w : ℂ) : ℂ :=
  if χ = 1 then poleFreeLFunction χ w else (w - 1) * poleFreeLFunction χ w

theorem differentiable_regularL {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    Differentiable ℂ (regularL χ) := by
  unfold regularL
  by_cases hχ : χ = 1
  · simpa only [ite_eq_left hχ] using (differentiable_poleFreeLFunction χ)
  · simp only [ite_eq_right hχ]
    exact (differentiable_id.sub_const _).mul (differentiable_poleFreeLFunction χ)

theorem regularL_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {w : ℂ} (hw : w ≠ 1) : regularL χ w = (w - 1) * LFunction χ w := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [regularL, poleFreeLFunction, ite_true, LFunctionTrivChar₁,
      Function.update_of_ne hw, LFunctionTrivChar]
  · simp only [regularL, poleFreeLFunction, ite_eq_right hχ]

theorem regularL_residue {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) :
    ‖regularL χ 1‖ ≤ if χ = 1 then (1:ℝ) else 0 := by
  by_cases hχ : χ = 1
  · subst χ
    simp only [regularL, poleFreeLFunction, ite_true, LFunctionTrivChar₁,
      Function.update_self, norm_prod]
    refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
    intro p hp
    have h : 1 ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ h))]
    exact sub_le_self _ (by positivity)
  · simp [regularL, hχ]

theorem regularL_coarse {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {w : ℂ}
    (hw : 1 / 2 ≤ w.re) :
    ‖regularL χ w‖ ≤ (4 * (N : ℝ) + 2) * (‖w‖ + 1) ^ 3 := by
  have hm := norm_poleFreeLFunction_le_of_re χ (s := w) (A := 4 * N + 2)
    (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
  have h : ‖regularL χ w‖ ≤ (‖w‖ + 1) * ‖poleFreeLFunction χ w‖ := by
    unfold regularL
    split
    · exact le_mul_of_one_le_left (norm_nonneg _) (by simp)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans (by simp)) (norm_nonneg _)
  exact h.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans (le_of_eq (by ring)))

def correlationNumerator {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ)
    (X Y : ℝ) (s z : ℂ) : ℂ :=
  bandNumerator (regularL χ) k X Y s z

def correlationIntegrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ)
    (X Y : ℝ) (s z : ℂ) : ℂ :=
  bandPoleIntegrand (regularL χ) k X Y s z

theorem correlation_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ)
    (X Y : ℝ) (s : ℂ) {z : ℂ} (hs : s + z ≠ 1) :
    correlationIntegrand χ k X Y s z = diffPower X Y z * LFunction χ (s + z) *
      rieszNumerator k z := by
  rw [correlationIntegrand, bandPoleIntegrand_eq, regularL_eq χ hs]
  field_simp [sub_ne_zero.mpr hs]

theorem correlation_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {k N : ℕ} (hk : 2 ≤ k) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y)
    (hN : Y ≤ N) {s : ℂ} (hs : 0 ≤ s.re) :
    verticalIntegral (correlationIntegrand χ k X Y s) 2 =
      poly (fun n => χ n) N (band k X Y) s := by
  let a := fun n : ℕ => if n = 0 then (0 : ℂ) else χ n
  have ha : a 0 = 0 := by simp [a]
  have hf (w : ℂ) (hw : 1 < w.re) : LSeriesHasSum a w (LFunction χ w) := by
    rw [LFunction_eq_LSeries χ hw, LSeriesHasSum_congr (g := fun n : ℕ => χ n)
      w _ (fun {n} hn => by simp [a, hn])]
    exact (χ.LSeriesSummable_of_one_lt_re hw).LSeriesHasSum
  have hχ : poly (fun n => χ n) N (band k X Y) s = poly a N (band k X Y) s := by
    apply Finset.sum_congr rfl
    intro n hn
    have hn' := (Finset.mem_Icc.mp hn).1
    simp [a, show n ≠ 0 by omega]
  rw [hχ]
  refine band_right ha hf hk hX hXY hN hs ?_
  intro t
  have ht : s + (2 + (t : ℂ) * I) ≠ 1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  rw [correlation_eq χ k X Y s ht, bandNumerator]

private theorem correlation_holomorphic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (s : ℂ) {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    DifferentiableOn ℂ (correlationNumerator χ k X Y s)
      {z : ℂ | -δ ≤ z.re ∧ z.re ≤ 2} := by
  exact bandNumerator_differentiableOn hX hY
    ((differentiable_regularL χ).comp
      (differentiable_const s |>.add differentiable_id)).differentiableOn
    (fun z hz => by linarith [hz.1])

theorem band_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N k : ℕ} (hk : 5 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) (hN : Y ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {s : ℂ} (hs : 1 / 2 + δ ≤ s.re) (hs' : s.re < 1) :
    poly (fun n => χ n) N (band k X Y) s =
      verticalIntegral (correlationIntegrand χ k X Y s) (-δ) +
        correlationNumerator χ k X Y s (1 - s) := by
  have hX0 : 0 < X := by linarith
  rw [← correlation_right χ (by omega : 2 ≤ k) hX0 hXY hN (by linarith : 0 ≤ s.re)]
  refine band_shift (G := regularL χ) hX hXY (K := 16) (m := 3) (by norm_num)
    (by linarith) hk (A := (4 * (q : ℝ) + 2) * (‖s‖ + 3) ^ 3) (by positivity)
    (by simp; linarith) (by simp; linarith) (by simp; linarith)
    (correlation_holomorphic χ k hX0 (hX0.trans_le hXY) s hδ') ?_
  intro z hz hz' _
  have hr := norm_band_argument s z (abs_le.mpr ⟨by linarith, hz'⟩)
  refine (regularL_coarse χ (w := s + z) (by rw [add_re]; linarith)).trans ?_
  rw [mul_assoc, ← mul_pow]
  gcongr

end TruthMines.Results.HybridDensity
