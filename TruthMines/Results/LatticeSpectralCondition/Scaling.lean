module

public import TruthMines.Results.LatticeSpectralCondition.Dimensions
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Relativistic dispersion in physical units
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open Filter Topology

variable {a b : ℕ → ℝ} {c : ℝ}

private theorem tendsto_energy (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ n, 0 < a n)
    (hb : Tendsto b atTop (𝓝 c)) (d : ℕ) :
    Tendsto (fun n => (1 + latticeEnergySq (Real.exp (-(a n * b n))) / 8)^d *
      latticeEnergySq (Real.exp (-(a n * b n))) / (a n)^2) atTop (𝓝 (c^2)) := by
  have ht : Tendsto (fun n => -(a n * b n)) atTop (𝓝 0) := by
    simpa using (ha.mul hb).neg
  have he : Tendsto (fun n => Real.exp (-(a n * b n))) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp ht
  have hs : Tendsto (fun n => dslope Real.exp 0 (-(a n * b n))) atTop (𝓝 1) := by
    have hd := Real.hasDerivAt_exp 0
    simpa [dslope_same, hd.deriv, Function.comp_def] using
      (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp ht
  have hD : Tendsto (fun n => latticeEnergySq (Real.exp (-(a n * b n)))) atTop (𝓝 0) := by
    simpa [latticeEnergySq] using! (((tendsto_const_nhds (x := (1:ℝ))).sub he).pow 2).div he
      one_ne_zero
  have hR : Tendsto (fun n => (1 + latticeEnergySq (Real.exp (-(a n * b n))) / 8)^d *
      ((b n * dslope Real.exp 0 (-(a n * b n)))^2 / Real.exp (-(a n * b n))))
      atTop (𝓝 (c^2)) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).add (hD.div_const 8)).pow d).mul
      (((hb.mul hs).pow 2).div he one_ne_zero)
  apply hR.congr
  intro n
  have eq := sub_smul_dslope Real.exp 0 (-(a n * b n))
  rw [Real.exp_zero, sub_zero, smul_eq_mul] at eq
  have hu : 1 - Real.exp (-(a n * b n)) = a n * b n * dslope Real.exp 0 (-(a n * b n)) := by
    linarith
  rw [latticeEnergySq, hu]
  have hne := (hp n).ne'
  field_simp

private theorem tendsto_chord (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ n, 0 < a n)
    (hb : Tendsto b atTop (𝓝 c)) :
    Tendsto (fun n => ‖1 - Complex.exp ((a n * b n : ℝ) * Complex.I)‖^2 / a n ^ 2)
      atTop (𝓝 (c^2)) := by
  let u (n : ℕ) : ℂ := (a n * b n : ℝ) * Complex.I
  have ht : Tendsto u atTop (𝓝 0) := by
    simpa [u] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (ha.mul hb)).mul_const Complex.I
  have hs : Tendsto (fun n => dslope Complex.exp 0 (u n)) atTop (𝓝 1) := by
    have hd := Complex.hasDerivAt_exp 0
    simpa [dslope_same, hd.deriv, Function.comp_def] using
      (continuousAt_dslope_same.mpr hd.differentiableAt).tendsto.comp ht
  have hR : Tendsto (fun n => (b n)^2 * ‖dslope Complex.exp 0 (u n)‖^2)
      atTop (𝓝 (c^2)) := by simpa using (hb.pow 2).mul (hs.norm.pow 2)
  apply hR.congr
  intro n
  have eq := sub_smul_dslope Complex.exp 0 (u n)
  rw [Complex.exp_zero, sub_zero, smul_eq_mul] at eq
  change _ = ‖1 - Complex.exp (u n)‖^2 / _
  rw [norm_sub_rev, ← eq, norm_mul]
  dsimp only [u]
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs, mul_pow]
  have hne := (hp n).ne'
  field_simp

/-- The fixed-spacing bound gives the Lorentz cone in every convergent
physical scaling of spectral points. We need no convergence assumption
on the fields, correlations or spectral measures. -/
theorem scaling_bound {d : ℕ} {E m : ℕ → ℝ} {k : Fin d → ℕ → ℝ}
    {energy mass : ℝ} {momentum : Fin d → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hp : ∀ n, 0 < a n)
    (he : Tendsto E atTop (𝓝 energy)) (hm : Tendsto m atTop (𝓝 mass))
    (hk : ∀ i, Tendsto (k i) atTop (𝓝 (momentum i)))
    (h : ∀ n, (a n * m n)^2 +
        ∑ i, ‖1 - Complex.exp ((a n * k i n : ℝ) * Complex.I)‖^2 ≤
      (1 + latticeEnergySq (Real.exp (-(a n * E n))) / 8)^d *
        latticeEnergySq (Real.exp (-(a n * E n)))) :
    mass^2 + ∑ i, momentum i ^ 2 ≤ energy^2 := by
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => tendsto_chord ha hp (hk i))
  refine le_of_tendsto_of_tendsto' ((hm.pow 2).add hsum) (tendsto_energy ha hp he d) (fun n => ?_)
  have hn := div_le_div_of_nonneg_right (h n) (sq_nonneg (a n))
  rwa [add_div, Finset.sum_div, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ (hp n).ne')] at hn

open MeasureTheory

/-- Sokal's limiting spectral condition directly from the lattice matrices.
For each lattice the measure is chosen once, for all sequences of points
on its support. Neither convergence of measures nor a Fourier density is
required. -/
theorem scaled_two_point_spectral_condition {d : ℕ} (hd : d ≤ 3)
    (G : ℕ → ℤ × (Fin d → ℤ) → ℂ)
    (ht : ∀ j, Reflected (fun n b => G j (n,b)))
    (hr : ∀ j (i : Fin d), Reflected (fun n b => G j (tilt i n b))) :
    ∃ ν : ℕ → FiniteMeasure (Box d),
      (∀ j n b, (∫ p, mode n b p ∂(ν j : Measure (Box d))) = G j (n,b)) ∧
      ∀ (a E : ℕ → ℝ) (k : Fin d → ℕ → ℝ) (p : ℕ → Box d)
        (energy : ℝ) (momentum : Fin d → ℝ),
        Tendsto a atTop (𝓝 0) → (∀ j, 0 < a j) →
        Tendsto E atTop (𝓝 energy) → (∀ i, Tendsto (k i) atTop (𝓝 (momentum i))) →
        (∀ j, p j ∈ (ν j : Measure (Box d)).support) →
        (∀ j, (p j).1.val = Real.exp (-(a j * E j))) →
        (∀ j i, ((p j).2 i : ℂ) = Complex.exp ((a j * k i j : ℝ) * Complex.I)) →
        Real.sqrt (∑ i, momentum i ^ 2) ≤ energy := by
  choose ν hm hs using fun j => spectral_condition_le_three hd (G j) (ht j) (hr j)
  refine ⟨ν, hm, ?_⟩
  intro a E k p energy momentum ha hp he hk hsu hE hk'
  have hpos : 0 ≤ energy := by
    apply ge_of_tendsto' he
    intro j
    have hu := (p j).1.property.2
    rw [hE, Real.exp_le_one_iff, neg_nonpos] at hu
    exact nonneg_of_mul_nonneg_right hu (hp j)
  apply Real.sqrt_le_iff.mpr
  refine ⟨hpos, ?_⟩
  suffices h : (0 : ℝ)^2 + ∑ i, momentum i ^ 2 ≤ energy^2 by simpa using h
  refine scaling_bound (m := fun _ => 0) ha hp he tendsto_const_nhds hk (fun j => ?_)
  have h0 : 0 < (p j).1.val := by rw [hE j]; exact Real.exp_pos _
  have hn := (hs j _ (hsu j)).2 h0
  simp only [hE j, hk' j] at hn
  simpa using hn

end TruthMines.LatticeSpectralCondition
