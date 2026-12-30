module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.CuspidalDensity.Series
public import TruthMines.Results.CuspidalDensity.Kernel
import Mathlib.Analysis.Complex.RemovableSingularity

/-! # Pair correlations with just the diagonal pole -/

@[expose] public noncomputable section

namespace TruthMines.Results.CuspidalDensity

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (band smoothIntegrand)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (vertical_pole)

open Finset Complex
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open MeasureTheory

/-- Divided difference joining two Riesz cutoffs. It is entire even at zero. -/
def window (X Y : ℝ) : ℂ → ℂ :=
  dslope (fun z : ℂ => (Y : ℂ) ^ z - (X : ℂ) ^ z) 0

theorem window_eq (X Y : ℝ) {z : ℂ} (hz : z ≠ 0) :
    window X Y z = ((Y : ℂ) ^ z - (X : ℂ) ^ z) / z := by
  rw [window, dslope_of_ne _ hz, slope_def_field]
  simp

theorem window_entire {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Differentiable ℂ (window X Y) := by
  rw [← differentiableOn_univ, window, Complex.differentiableOn_dslope (by simp)]
  exact ((differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hY.ne'))).sub
    (differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hX.ne')))).differentiableOn

theorem window_norm {X Y e b : ℝ} {z : ℂ} (hX : 0 < X) (hY : 0 < Y)
    (he : 0 < e) (hz : e ≤ ‖z‖) (hYb : Y ^ z.re ≤ b) (hXb : X ^ z.re ≤ b) :
    ‖window X Y z‖ ≤ 2 * b / e := by
  have hn := norm_pos_iff.mp (he.trans_le hz)
  rw [window_eq X Y hn, norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) he hz).trans ?_
  apply div_le_div_of_nonneg_right _ he.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_cpow_eq_rpow_re_of_pos hX, norm_cpow_eq_rpow_re_of_pos hY]
  linarith

def pairTop (G : ℂ → ℂ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  window X Y z * G (s + z) * rieszNumerator k z

def pairIntegrand (G : ℂ → ℂ) (k : ℕ) (X Y : ℝ) (s z : ℂ) : ℂ :=
  pairTop G k X Y s z / (z - (1 - s))

theorem pairIntegrand_eq (G : ℂ → ℂ) (k : ℕ) (X Y : ℝ) (s z : ℂ) :
    pairIntegrand G k X Y s z =
      window X Y z * (G (s + z) / (s + z - 1)) * rieszNumerator k z := by
  rw [pairIntegrand, pairTop, show z - (1 - s) = s + z - 1 by ring]
  ring

variable {G : ℂ → ℂ} {q : Scale} {a : Mode → ℂ} {k M : ℕ} {X Y δ L : ℝ} {s : ℂ}

theorem pair_right
    (hg : ∀ w : ℂ, 1 < w.re → HasSum (fun b => a b * (q.size b : ℂ) ^ (-w)) (G w / (w - 1)))
    (hk : 2 ≤ k) (hX : 0 < X) (hXY : X ≤ Y) (hs : 0 ≤ s.re) :
    verticalIntegral (pairIntegrand G k X Y s) 2 = mpoly q a Y (band k X Y) s := by
  let F := fun w => G w / (w - 1)
  obtain ⟨iX, eX⟩ := mpoly_right (F := F) hg hk hX hXY hs
  obtain ⟨iY, eY⟩ := mpoly_right (F := F) hg hk (hX.trans_le hXY) le_rfl hs
  have he (t : ℝ) : pairIntegrand G k X Y s (2 + (t : ℂ) * I) =
      smoothIntegrand F k s Y (2 + (t : ℂ) * I) -
        smoothIntegrand F k s X (2 + (t : ℂ) * I) := by
    have ht : (2 : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    rw [pairIntegrand_eq, window_eq _ _ ht, smoothIntegrand,
      smoothIntegrand, rieszMellinKernel_eq]
    unfold F
    ring
  rw [mpoly_band, ← eX, ← eY]
  unfold verticalIntegral
  norm_num
  simp_rw [he]
  rw [integral_sub iY iX, mul_sub]

def PairStrip (G : ℂ → ℂ) (s : ℂ) (δ L : ℝ) (M : ℕ) : Prop :=
  ∀ z : ℂ, δ - s.re ≤ z.re → z.re ≤ 2 →
    ‖G (s+z)‖ ≤ (1 + ‖s+z-1‖) * L * (1 + |z.im|) ^ M

theorem pair_shift (hg : Differentiable ℂ G) (hb : PairStrip G s δ L M) (hL : 0 ≤ L)
    (hk : M + 3 ≤ k) (hX : 1 ≤ X) (hXY : X ≤ Y) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (hs : 0 ≤ s.re) (hs' : s.re ≤ 1) :
    verticalIntegral (pairIntegrand G k X Y s) 2 =
      verticalIntegral (pairIntegrand G k X Y s) (δ - s.re) + pairTop G k X Y s (1-s) := by
  have hX0 : 0 < X := by linarith
  have hY := hX.trans hXY
  have hd : DifferentiableOn ℂ (pairTop G k X Y s)
      {z : ℂ | δ - s.re ≤ z.re ∧ z.re ≤ 2} := by
    exact ((window_entire hX0 (hX0.trans_le hXY)).mul
      (hg.comp ((differentiable_const s).add differentiable_id))).differentiableOn.mul
        ((differentiableOn_rieszNumerator _).mono fun z hz => show -1 < z.re by linarith [hz.1])
  let B := 2 * Y ^ 2 * ((‖s‖ + 4) * L)
  have hB : 0 ≤ B := by unfold B; positivity
  have hD := decay_pos hδ k
  have hi : ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, δ - s.re ≤ z.re → z.re ≤ 2 →
      ‖pairTop G k X Y s z‖ ≤ D / (1 + |z.im|) ^ 2 := by
    refine strip_decay_of_tail (T := 1) (mul_nonneg hB hD.le) hd.continuousOn ?_
    intro z hz hz' ht
    have hdp : ‖window X Y z‖ ≤ 2 * Y ^ 2 := by
      have hc {U : ℝ} (hU : 1 ≤ U) (hu : U ≤ Y) : U ^ z.re ≤ Y ^ 2 := by
        have h := Real.rpow_le_rpow_of_exponent_le hU hz'
        rw [Real.rpow_ofNat] at h
        exact h.trans (by gcongr)
      simpa using window_norm hX0 (hX0.trans_le hXY) one_pos
        (ht.trans (abs_im_le_norm z)) (hc hY le_rfl) (hc hX hXY)
    have hr : 1 + ‖s + z - 1‖ ≤ (‖s‖ + 4) * (1 + |z.im|) := by
      have ha : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz'⟩
      have hn := norm_sub_le (s+z) 1
      rw [norm_one] at hn
      nlinarith [norm_add_le s z, norm_le_abs_re_add_abs_im z,
        mul_nonneg (norm_nonneg s) (abs_nonneg z.im)]
    apply kernel_mul hδ (by linarith) (show M + 1 + 2 ≤ k by omega) (by linarith) hB
    rw [norm_mul]
    refine (mul_le_mul hdp (hb z hz hz') (norm_nonneg _) (by positivity)).trans ?_
    calc
      _ ≤ 2 * Y ^ 2 * (((‖s‖ + 4) * (1 + |z.im|)) * L * (1 + |z.im|) ^ M) := by gcongr
      _ = _ := by unfold B; rw [pow_succ]; ring
  obtain ⟨D, hD', hd'⟩ := hi
  exact vertical_pole (p := 1 - s) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) hd hD' hd'

end TruthMines.Results.CuspidalDensity
