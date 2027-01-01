module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszBand
public import TruthMines.Results.CuspidalDensity.Kernel
public import TruthMines.Results.CuspidalDensity.PairShift

/-! # The correlation bound with the ordinate kernel -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (line line_re line_im intBound intBound_nonneg)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

variable {G : ℂ → ℂ} {q : Scale} {a : Mode → ℂ} {k M : ℕ} {X Y δ L A : ℝ} {s : ℂ}

def pairError (δ : ℝ) (k : ℕ) : ℝ := intBound * (2 / δ * 3 * decay δ k)

def pairPole (δ : ℝ) (k : ℕ) : ℝ := 2 / δ * decay δ k

theorem pairError_nonneg (hδ : 0 < δ) (k : ℕ) : 0 ≤ pairError δ k := by
  have := decay_pos hδ k
  exact mul_nonneg intBound_nonneg (by positivity)

theorem pairPole_nonneg (hδ : 0 < δ) (k : ℕ) : 0 ≤ pairPole δ k := by
  have := decay_pos hδ k
  unfold pairPole
  positivity

theorem pair_line (hb : PairStrip G s δ L M) (hL : 0 ≤ L)
    (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hA : 2 * δ ≤ A) (hs : A ≤ s.re) (hs' : s.re ≤ 1) :
    ‖verticalIntegral (bandPoleIntegrand G k X Y s) (δ - s.re)‖ ≤
      pairError δ k * X ^ (δ - A) * L := by
  have hK : (2 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have he : (2 : ℝ) / (2 / δ) = δ := by field_simp [hδ.ne']
  have hF (t : ℝ) : ‖G (s + line (δ - s.re) t) / (s + line (δ - s.re) t - 1)‖ ≤
      3 * L * (1 + |t|) ^ M := by
    let z := line (δ - s.re) t
    have hr : z.re = δ - s.re := line_re _ _
    have hi : z.im = t := line_im _ _
    have hp : 1 / 2 ≤ ‖s + z - 1‖ := by
      have h := (abs_le.mp (abs_re_le_norm (s+z-1))).1
      rw [sub_re, add_re, one_re] at h
      linarith
    change ‖G (s + z) / (s + z - 1)‖ ≤ _
    rw [← hi, norm_div, div_le_iff₀ (by linarith : 0 < ‖s+z-1‖)]
    refine (hb z hr.ge (by linarith)).trans ?_
    rw [mul_right_comm _ _ ‖s+z-1‖, mul_right_comm (3:ℝ) L]
    gcongr
    linarith
  have hv := norm_vertical_band_le (a := δ - s.re) (e := δ)
    (F := fun w => G w / (w - 1)) (m := M) hδ (by linarith) hK
    (by rw [he]; linarith) (by omega : M + 2 ≤ k) hX hXY (by positivity : 0 ≤ 3 * L)
    (fun t => bandPoleIntegrand_eq G k X Y s _) hF
  refine hv.trans ?_
  change intBound * (2 / δ * decay δ k * (X ^ (δ - s.re) * (3 * L))) ≤ _
  have hI := intBound_nonneg
  have hD := decay_pos hδ k
  rw [show pairError δ k * X ^ (δ - A) * L =
      intBound * (2 / δ * decay δ k * (X ^ (δ - A) * (3 * L))) by unfold pairError; ring]
  gcongr

theorem pair_residue (G : ℂ → ℂ) (hk : 2 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hs : A ≤ s.re) (hs' : s.re ≤ 1 - δ) :
    ‖bandNumerator G k X Y s (1-s)‖ ≤
      pairPole δ k * Y ^ (1 - A) * ‖G 1‖ / (1 + |s.im|) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hY := hX.trans hXY
  have hr : (1-s).re = 1 - s.re := by simp
  have hn : δ ≤ ‖1-s‖ := by linarith [re_le_norm (1-s)]
  have hy : Y ^ (1-s).re ≤ Y ^ (1-A) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hx : X ^ (1-s).re ≤ Y ^ (1-A) :=
    (Real.rpow_le_rpow hX0.le hXY (by linarith : 0 ≤ (1-s).re)).trans hy
  have hw := norm_diffPower_le hX0 (hX0.trans_le hXY) hδ hn hy hx
  have hd := kernel_decay hδ (by linarith) hk (show δ - 1 ≤ (1-s).re by linarith)
  rw [sub_im, one_im, zero_sub, abs_neg] at hd
  rw [bandNumerator, add_sub_cancel, norm_mul, norm_mul]
  apply (mul_le_mul (mul_le_mul_of_nonneg_right hw (norm_nonneg (G 1))) hd
    (norm_nonneg _) (by positivity)).trans
  exact le_of_eq (by unfold pairPole; ring)

theorem pair_bound (hg : Differentiable ℂ G)
    (ha : ∀ w : ℂ, 1 < w.re → HasSum (fun b => a b * (q.size b : ℂ) ^ (-w)) (G w / (w - 1)))
    (hb : PairStrip G s δ L M) (hL : 0 ≤ L) (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y)
    (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (hA : 2 * δ ≤ A) (hs : A ≤ s.re)
    (hs' : s.re ≤ 1 - δ) :
    ‖mpoly q a Y (band k X Y) s‖ ≤ pairError δ k * X ^ (δ - A) * L +
      pairPole δ k * Y ^ (1 - A) * ‖G 1‖ / (1 + |s.im|) ^ 2 := by
  have hp : 0 ≤ s.re := by linarith
  have hq : s.re ≤ 1 := by linarith
  rw [← pair_right ha (by omega : 2 ≤ k) (by linarith : 0 < X) hXY hp,
    pair_shift hg hb hL hk hX hXY hδ hδ' hp hq]
  exact (norm_add_le _ _).trans (add_le_add (pair_line hb hL hk hX hXY hδ hδ' hA hs hq)
    (pair_residue G (by omega) hX hXY hδ hδ' hs hs'))

end TruthMines.Results.CuspidalDensity
