import TruthMines.InhomogeneousLandauCoulomb.LpProduction
import TruthMines.InhomogeneousLandauCoulomb.SelfSimilar
import TruthMines.InhomogeneousLandauCoulomb.SimilarityFlow

/-!
# Self-similar blow-up needs a large amplitude

Let `f(t,x,v) = (-t)⁻¹ g(x/(-t)^{1+b}, v/(-t)^b)` solve the inhomogeneous Landau--Coulomb equation
for `t < 0`, with `g > 0`. If `g ≤ C` and `g^p` is integrable on phase space for some
`p ≥ 3`, `p > 3 + 6b`, then
`(p - 3 - 6b) (p + 1)² ≤ (p - 1)³ C`.
For `b < 1/3` this forces `C > 1`; for `b = 0` it gives `C ≥ 32/27`.
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

/-- The equation satisfied by the profile of an exact self-similar solution. -/
lemma selfSimilar_profile_eqn {b : ℝ} {g : V → V → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hf : IsClassicalSolutionOn (Iio 0) (selfSimilar b g)) (z : V × V) :
    fderiv ℝ (Function.uncurry g) z (simGen b z) = collision (g z.1) z.2 - g z.1 z.2 := by
  obtain ⟨x, v⟩ := z
  have hd := hg.differentiable (by norm_num)
  have h1 := hf.eqn (-1) (by simp) x v
  have hself : ∀ x v, selfSimilar b g (-1) x v = g x v := fun x v => by simp [selfSimilar]
  have hpow : ∀ c : ℝ, HasDerivAt (fun s : ℝ => ((-s) ^ c)⁻¹) c (-1) := by
    intro c
    have h2 : HasDerivAt (fun s : ℝ => (-s) ^ c) (-c) (-1) := by
      have h3 := ((hasDerivAt_id (-1 : ℝ)).neg).rpow_const (p := c) (Or.inl (by simp))
      simpa using h3
    exact (h2.fun_inv (by simp)).congr_deriv (by simp)
  have hinv : HasDerivAt (fun s : ℝ => (-s)⁻¹) 1 (-1) := by simpa using hpow 1
  have hcurve : HasDerivAt (fun s : ℝ => (((-s) ^ (1 + b))⁻¹ • x, ((-s) ^ b)⁻¹ • v))
      ((1 + b) • x, b • v) (-1) := ((hpow (1 + b)).smul_const x).prodMk ((hpow b).smul_const v)
  have hcomp : HasDerivAt (fun s : ℝ => g (((-s) ^ (1 + b))⁻¹ • x) (((-s) ^ b)⁻¹ • v))
      (fderiv ℝ (Function.uncurry g) (x, v) ((1 + b) • x, b • v)) (-1) := by
    have e1 : ((-(-1 : ℝ)) ^ (1 + b))⁻¹ • x = x := by simp
    have e2 : ((-(-1 : ℝ)) ^ b)⁻¹ • v = v := by simp
    have h4 := (hd (((-(-1 : ℝ)) ^ (1 + b))⁻¹ • x, ((-(-1 : ℝ)) ^ b)⁻¹ • v)).hasFDerivAt.comp_hasDerivAt
      (-1) hcurve
    rw [e1, e2] at h4
    exact h4
  have ht : deriv (fun s => selfSimilar b g s x v) (-1)
      = g x v + fderiv ℝ (Function.uncurry g) (x, v) ((1 + b) • x, b • v) := by
    have h5 := (hinv.mul hcomp).deriv
    simp only [selfSimilar]
    refine h5.trans ?_
    simp
  have hx : fderiv ℝ (fun y => selfSimilar b g (-1) y v) x v
      = fderiv ℝ (Function.uncurry g) (x, v) (v, 0) := by
    simp only [hself]
    have h6 : HasFDerivAt (fun y => g y v)
        ((fderiv ℝ (Function.uncurry g) (x, v)).comp (ContinuousLinearMap.inl ℝ V V)) x :=
      HasFDerivAt.comp (g := Function.uncurry g) (f := fun y : V => (y, v)) x
        (hd (x, v)).hasFDerivAt (hasFDerivAt_prodMk_left x v)
    rw [h6.fderiv]; simp
  have hc : collision (selfSimilar b g (-1) x) v = collision (g x) v := by
    rw [show selfSimilar b g (-1) x = g x from funext fun v => hself x v]
  rw [ht, hx, hc] at h1
  have h7 : simGen b (x, v) = ((1 + b) • x, b • v) + (v, 0) := by simp [simGen]
  rw [h7, map_add]
  linarith

/-- **Amplitude of a self-similar profile.** -/
theorem selfSimilar_amplitude {b : ℝ} {g : V → V → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hpos : ∀ y w, 0 < g y w) (hf : IsClassicalSolutionOn (Iio 0) (selfSimilar b g))
    {k : ℝ} (hk : 3 < k) (hdec : ∀ y, Decays k (g y)) {C : ℝ} (hC : ∀ y w, g y w ≤ C)
    {p : ℝ} (hp : 3 ≤ p)
    (hint : Integrable (fun z : V × V => g z.1 z.2 ^ p) ((volume : Measure V).prod volume))
    (hintQ : Integrable (fun z : V × V => collision (g z.1) z.2 * g z.1 z.2 ^ (p - 1))
      ((volume : Measure V).prod volume)) :
    (p - (3 + 6 * b)) * (p + 1) ^ 2 ≤ (p - 1) ^ 3 * C := by
  set π2 := (volume : Measure V).prod (volume : Measure V) with hπ
  have hp0 : 0 < p := by linarith
  have hgc : Continuous fun z : V × V => g z.1 z.2 := hg.continuous
  -- the derivative of `g^p` along the similarity flow
  have hG : ContDiff ℝ 1 fun z : V × V => g z.1 z.2 ^ p :=
    hg.rpow_const_of_ne fun z => (hpos z.1 z.2).ne'
  have hder : ∀ z : V × V, fderiv ℝ (fun z : V × V => g z.1 z.2 ^ p) z (simGen b z)
      = p * (collision (g z.1) z.2 * g z.1 z.2 ^ (p - 1)) - p * g z.1 z.2 ^ p := by
    intro z
    have h1 := ((hg.differentiable (by norm_num) z).hasFDerivAt.rpow_const
      (p := p) (Or.inl (hpos z.1 z.2).ne')).fderiv
    have h2 : fderiv ℝ (fun z : V × V => g z.1 z.2 ^ p) z
        = (p * g z.1 z.2 ^ (p - 1)) • fderiv ℝ (Function.uncurry g) z := h1
    rw [h2]
    have h3 : g z.1 z.2 ^ p = g z.1 z.2 ^ (p - 1) * g z.1 z.2 := by
      rw [← Real.rpow_add_one (hpos z.1 z.2).ne']; congr 1; ring
    simp only [smul_apply, smul_eq_mul, selfSimilar_profile_eqn hg hf z]
    rw [h3]; ring
  have hflow := integral_simGen (b := b) hG hint (by
    simp only [hder]; exact (hintQ.const_mul p).sub (hint.const_mul p))
  simp only [hder] at hflow
  rw [integral_sub (hintQ.const_mul p) (hint.const_mul p), integral_const_mul,
    integral_const_mul] at hflow
  set E := ∫ z : V × V, g z.1 z.2 ^ p ∂π2 with hE
  set R := ∫ z : V × V, collision (g z.1) z.2 * g z.1 z.2 ^ (p - 1) ∂π2 with hR
  -- positivity of `E`
  have hEpos : 0 < E := by
    rw [hE, integral_pos_iff_support_of_nonneg
      (fun z : V × V => Real.rpow_nonneg (hpos z.1 z.2).le p) hint]
    have : Function.support (fun z : V × V => g z.1 z.2 ^ p) = univ :=
      eq_univ_of_forall fun z => (Real.rpow_pos_of_pos (hpos z.1 z.2) p).ne'
    rw [this]
    exact Measure.measure_univ_pos.mpr (NeZero.ne _)
  -- the next power is integrable as well
  have hle : ∀ y w, g y w ^ (p + 1) ≤ C * g y w ^ p := by
    intro y w
    rw [Real.rpow_add_one (hpos y w).ne', mul_comm]
    exact mul_le_mul_of_nonneg_right (hC y w) (Real.rpow_nonneg (hpos y w).le p)
  have hint1 : Integrable (fun z : V × V => g z.1 z.2 ^ (p + 1)) π2 := by
    refine (hint.const_mul C).mono' (hgc.rpow_const fun z =>
      Or.inl (hpos z.1 z.2).ne').aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hpos z.1 z.2).le _)]
    exact hle z.1 z.2
  -- the collision inequality in every fibre
  set c := (p - 1) ^ 3 / (p * (p + 1) ^ 2) with hc
  have hc0 : 0 ≤ c := by
    have : 0 ≤ p - 1 := by linarith
    positivity
  have hRle : R ≤ c * (C * E) := by
    calc R = ∫ y, ∫ w, collision (g y) w * g y w ^ (p - 1) := integral_prod _ hintQ
      _ ≤ ∫ y, c * ∫ w, g y w ^ (p + 1) :=
          integral_mono hintQ.integral_prod_left (hint1.integral_prod_left.const_mul c)
            fun y => integral_collision_rpow_le hk (hdec y) (hpos y) hp
      _ = c * ∫ z : V × V, g z.1 z.2 ^ (p + 1) ∂π2 := by
          rw [integral_const_mul, integral_prod _ hint1]
      _ ≤ c * ∫ z : V × V, C * g z.1 z.2 ^ p ∂π2 := by
          refine mul_le_mul_of_nonneg_left ?_ hc0
          exact integral_mono hint1 (hint.const_mul C) fun z => hle z.1 z.2
      _ = _ := by rw [integral_const_mul]
  have h1 : (p - (3 + 6 * b)) * E ≤ p * c * C * E := by nlinarith
  have h2 : p - (3 + 6 * b) ≤ p * c * C := le_of_mul_le_mul_right h1 hEpos
  have h3 : p * c * C * (p + 1) ^ 2 = (p - 1) ^ 3 * C := by rw [hc]; field_simp
  calc _ ≤ p * c * C * (p + 1) ^ 2 := by gcongr
    _ = _ := h3

/-- For `b = 0` the amplitude is at least `32/27`. -/
theorem selfSimilar_amplitude_zero {g : V → V → ℝ} (hg : ContDiff ℝ 1 (Function.uncurry g))
    (hpos : ∀ y w, 0 < g y w) (hf : IsClassicalSolutionOn (Iio 0) (selfSimilar 0 g))
    {k : ℝ} (hk : 3 < k) (hdec : ∀ y, Decays k (g y)) {C : ℝ} (hC : ∀ y w, g y w ≤ C)
    (hint : Integrable (fun z : V × V => g z.1 z.2 ^ (7 : ℝ)) ((volume : Measure V).prod volume))
    (hintQ : Integrable (fun z : V × V => collision (g z.1) z.2 * g z.1 z.2 ^ ((7 : ℝ) - 1))
      ((volume : Measure V).prod volume)) : 32 / 27 ≤ C := by
  have h := selfSimilar_amplitude hg hpos hf hk hdec hC (p := 7) (by norm_num) hint hintQ
  norm_num at h
  linarith

/-- For `b < 1/3` the amplitude is larger than the trivial bound `1`. -/
theorem one_lt_selfSimilar_amplitude {b : ℝ} (hb : b < 1 / 3) {g : V → V → ℝ}
    (hg : ContDiff ℝ 1 (Function.uncurry g)) (hpos : ∀ y w, 0 < g y w)
    (hf : IsClassicalSolutionOn (Iio 0) (selfSimilar b g))
    {k : ℝ} (hk : 3 < k) (hdec : ∀ y, Decays k (g y)) {C : ℝ} (hC : ∀ y w, g y w ≤ C)
    (hint : ∀ p : ℝ, 3 ≤ p → 3 + 6 * b < p →
      Integrable (fun z : V × V => g z.1 z.2 ^ p) ((volume : Measure V).prod volume) ∧
      Integrable (fun z : V × V => collision (g z.1) z.2 * g z.1 z.2 ^ (p - 1))
        ((volume : Measure V).prod volume)) : 1 < C := by
  set m := 3 + 6 * b with hm
  have hm5 : 0 < 5 - m := by linarith
  set N := 2 + 2 * |m| + |1 - m| with hN
  have hN0 : 0 < N := by positivity
  set p := 5 + N / (5 - m) with hpdef
  have hq : 0 < N / (5 - m) := by positivity
  obtain ⟨h1, h2⟩ := hint p (by linarith) (by linarith)
  have h := selfSimilar_amplitude hg hpos hf hk hdec hC (p := p) (by linarith) h1 h2
  have hpN : (5 - m) * p = 5 * (5 - m) + N := by rw [hpdef]; field_simp
  have hkey : (p - 1) ^ 3 < (p - m) * (p + 1) ^ 2 := by
    have e : (p - m) * (p + 1) ^ 2 - (p - 1) ^ 3 = ((5 - m) * p - (2 + 2 * m)) * p + (1 - m) := by
      ring
    have h3 : |1 - m| < (5 - m) * p - (2 + 2 * m) := by
      rw [hpN, hN]; linarith [le_abs_self m, abs_nonneg m]
    have h4 : |1 - m| ≤ ((5 - m) * p - (2 + 2 * m)) * p := by
      nlinarith [abs_nonneg (1 - m)]
    have h5 : |1 - m| * p < ((5 - m) * p - (2 + 2 * m)) * p := by
      gcongr
    have h6 : |1 - m| ≤ |1 - m| * p := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    linarith [neg_abs_le (1 - m)]
  have hp3 : 0 < (p - 1) ^ 3 := by
    have : 0 < p - 1 := by linarith
    positivity
  by_contra hcon
  push Not at hcon
  nlinarith

end TruthMines.LandauCoulomb
