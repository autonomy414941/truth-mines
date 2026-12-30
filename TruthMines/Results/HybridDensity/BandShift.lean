module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.Ingham.RieszPolynomials
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContourBounds
public import TruthMines.Results.HybridDensity.CharacterDisc
import Mathlib.Analysis.Complex.RemovableSingularity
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

open TruthMines.Core.NumberTheory.Analytic.RieszPolynomial (band poly poly_band smoothIntegrand smooth_right)
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE.Contour (vertical_pole)

open Complex MeasureTheory Filter Set Topology DirichletCharacter
open TruthMines.Core.NumberTheory.Analytic
open TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped Classical

def diffPower (X Y : ℝ) : ℂ → ℂ :=
  dslope (fun z : ℂ => (Y : ℂ) ^ z - (X : ℂ) ^ z) 0

theorem diffPower_eq (X Y : ℝ) {z : ℂ} (hz : z ≠ 0) :
    diffPower X Y z = ((Y : ℂ) ^ z - (X : ℂ) ^ z) / z := by
  rw [diffPower, dslope_of_ne _ hz, slope_def_field]
  simp

theorem differentiable_diffPower {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    Differentiable ℂ (diffPower X Y) := by
  rw [← differentiableOn_univ, diffPower, Complex.differentiableOn_dslope (by simp)]
  exact ((differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hY.ne'))).sub
    (differentiable_id.const_cpow (.inl (ofReal_ne_zero.mpr hX.ne')))).differentiableOn

theorem norm_diffPower_le {X Y e b : ℝ} {z : ℂ} (hX : 0 < X) (hY : 0 < Y)
    (he : 0 < e) (hz : e ≤ ‖z‖) (hYb : Y ^ z.re ≤ b) (hXb : X ^ z.re ≤ b) :
    ‖diffPower X Y z‖ ≤ 2 * b / e := by
  have hn := norm_pos_iff.mp (he.trans_le hz)
  rw [diffPower_eq X Y hn, norm_div]
  refine (div_le_div_of_nonneg_left (norm_nonneg _) he hz).trans ?_
  apply div_le_div_of_nonneg_right _ he.le
  refine (norm_sub_le _ _).trans ?_
  rw [norm_cpow_eq_rpow_re_of_pos hX, norm_cpow_eq_rpow_re_of_pos hY]
  linarith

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
  diffPower X Y z * regularL χ (s + z) * rieszNumerator k z

def correlationIntegrand {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ)
    (X Y : ℝ) (s z : ℂ) : ℂ :=
  correlationNumerator χ k X Y s z / (z - (1 - s))

theorem correlation_eq {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (k : ℕ)
    (X Y : ℝ) (s : ℂ) {z : ℂ} (hs : s + z ≠ 1) :
    correlationIntegrand χ k X Y s z = diffPower X Y z * LFunction χ (s + z) *
      rieszNumerator k z := by
  unfold correlationIntegrand correlationNumerator
  rw [regularL_eq χ hs, show z - (1 - s) = s + z - 1 by ring]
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
  obtain ⟨iX, eX⟩ := smooth_right ha hf hk hX (hXY.trans hN) hs
  obtain ⟨iY, eY⟩ := smooth_right ha hf hk (hX.trans_le hXY) hN hs
  have he (t : ℝ) : correlationIntegrand χ k X Y s (2 + (t : ℂ) * I) =
      smoothIntegrand (LFunction χ) k s Y (2 + (t : ℂ) * I) -
        smoothIntegrand (LFunction χ) k s X (2 + (t : ℂ) * I) := by
    have ht : (2 : ℂ) + (t : ℂ) * I ≠ 0 := by
      intro h; have := congrArg Complex.re h; norm_num at this
    have ht' : s + (2 + (t : ℂ) * I) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this; linarith
    rw [correlation_eq χ k X Y s ht', diffPower_eq _ _ ht, smoothIntegrand,
      smoothIntegrand, rieszMellinKernel_eq]
    ring
  rw [hχ, poly_band, ← eX, ← eY]
  unfold verticalIntegral
  norm_num
  simp_rw [he]
  rw [integral_sub iY iX, mul_sub]

private theorem correlation_holomorphic {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (k : ℕ) {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) (s : ℂ) {δ : ℝ} (hδ : δ ≤ 1 / 2) :
    DifferentiableOn ℂ (correlationNumerator χ k X Y s)
      {z : ℂ | -δ ≤ z.re ∧ z.re ≤ 2} := by
  exact ((differentiable_diffPower hX hY).mul
    ((differentiable_regularL χ).comp (differentiable_const s |>.add differentiable_id))).differentiableOn.mul
      ((differentiableOn_rieszNumerator _).mono fun z hz => show -1 < z.re by linarith [hz.1])

private theorem correlation_decay {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {k : ℕ} (hk : 5 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y)
    {s : ℂ} {δ : ℝ} (hδ : δ ≤ 1 / 2) (hs : 1 / 2 + δ ≤ s.re) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 2 →
      ‖correlationNumerator χ k X Y s z‖ ≤ D / (1 + |z.im|) ^ 2 := by
  have hX0 : 0 < X := by linarith
  have hY := hX.trans hXY
  let B := 2 * Y ^ 2 * ((4 * (q : ℝ) + 2) * (‖s‖ + 3) ^ 3)
  have hB : 0 ≤ B := by unfold B; positivity
  refine strip_decay_of_tail (T := 1) (mul_nonneg hB (rieszBound_pos k).le)
    (correlation_holomorphic χ k hX0 (hX0.trans_le hXY) s hδ).continuousOn ?_
  intro z hz hz' ht
  have hdp : ‖diffPower X Y z‖ ≤ 2 * Y ^ 2 := by
    have hb {U : ℝ} (hU : 1 ≤ U) (hu : U ≤ Y) : U ^ z.re ≤ Y ^ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le hU hz'
      rw [Real.rpow_ofNat] at h
      exact h.trans (by gcongr)
    simpa using norm_diffPower_le hX0 (hX0.trans_le hXY) one_pos
      (ht.trans (abs_im_le_norm z)) (hb hY le_rfl) (hb hX hXY)
  have hr : ‖s + z‖ + 1 ≤ (‖s‖ + 3) * (1 + |z.im|) := by
    have ha : |z.re| ≤ 2 := abs_le.mpr ⟨by linarith, hz'⟩
    nlinarith [norm_add_le s z, norm_le_abs_re_add_abs_im z, abs_nonneg z.im,
      mul_nonneg (norm_nonneg s) (abs_nonneg z.im)]
  apply norm_kernel_product (m := 3) hk (by linarith) hB
  rw [norm_mul]
  refine (mul_le_mul hdp (regularL_coarse χ (w := s + z) (by rw [add_re]; linarith))
    (norm_nonneg _) (by positivity)).trans ?_
  unfold B
  calc
    _ ≤ 2 * Y ^ 2 * ((4 * (q : ℝ) + 2) * ((‖s‖ + 3) * (1 + |z.im|)) ^ 3) := by gcongr
    _ = _ := by ring

theorem band_formula {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {N k : ℕ} (hk : 5 ≤ k) {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) (hN : Y ≤ N)
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    {s : ℂ} (hs : 1 / 2 + δ ≤ s.re) (hs' : s.re < 1) :
    poly (fun n => χ n) N (band k X Y) s =
      verticalIntegral (correlationIntegrand χ k X Y s) (-δ) +
        correlationNumerator χ k X Y s (1 - s) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨D, hD, hb⟩ := correlation_decay χ hk hX hXY hδ' hs
  rw [← correlation_right χ (by omega : 2 ≤ k) hX0 hXY hN (by linarith : 0 ≤ s.re)]
  exact vertical_pole (p := 1 - s) (by simp; linarith) (by simp; linarith)
    (by simp; linarith) (correlation_holomorphic χ k hX0 (hX0.trans_le hXY) s hδ') hD hb

end TruthMines.Results.HybridDensity
