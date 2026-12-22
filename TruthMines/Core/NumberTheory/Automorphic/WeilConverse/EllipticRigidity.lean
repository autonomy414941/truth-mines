module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-! # The fixed-point argument in Weil's converse theorem

A nontrivial analytic germ which transforms by a multiplier has its first
nonzero coefficient in a resonant degree. For a positive-weight slash
invariant at an infinite-order elliptic element, such a degree cannot occur.
-/

@[expose] public section
noncomputable section
open Complex Filter Set UpperHalfPlane
open scoped Topology MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.WeilConverse

/-- If the multiplier at a fixed point is not an integral nonnegative power
of the derivative, an analytic germ satisfying the covariance law is zero. -/
theorem analytic_germ_zero_of_nonresonance {F T j : ℂ → ℂ} {p d : ℂ}
    (hF : AnalyticAt ℂ F p) (hT : HasDerivAt T d p) (hfix : T p = p)
    (hj : ContinuousAt j p) (htrans : ∀ᶠ z in 𝓝 p, F (T z) = j z * F z)
    (hnr : ∀ m : ℕ, d ^ m ≠ j p) : ∀ᶠ z in 𝓝 p, F z = 0 := by
  by_contra h
  obtain ⟨m, g, hg, hg0, hfac⟩ := hF.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h
  have hlimT₀ : Tendsto T (𝓝[≠] p) (𝓝 (T p)) :=
    hT.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlimT : Tendsto T (𝓝[≠] p) (𝓝 p) := by simpa only [hfix] using hlimT₀
  have heq : (fun z => slope T p z ^ m * g (T z)) =ᶠ[𝓝[≠] p] (fun z => j z * g z) := by
    filter_upwards [htrans.filter_mono nhdsWithin_le_nhds, hfac.filter_mono nhdsWithin_le_nhds,
      hlimT.eventually hfac, self_mem_nhdsWithin (s := ({p} : Set ℂ)ᶜ)] with z hz hz' ht hzp
    have hz0 : z - p ≠ 0 := sub_ne_zero.mpr hzp
    rw [ht, hz', smul_eq_mul, smul_eq_mul] at hz
    rw [slope_def_field, hfix, div_pow]
    field_simp [hz0]
    linear_combination hz
  have hleft := (hT.tendsto_slope.pow m).mul (hg.continuousAt.tendsto.comp hlimT)
  have hright := (hj.mul hg.continuousAt).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[≠] p ≤ 𝓝 p)
  have e : d ^ m * g p = j p * g p := tendsto_nhds_unique (hleft.congr' heq) hright
  exact hnr m (mul_right_cancel₀ hg0 e)

/-- Positive-weight holomorphic automorphy under a determinant-one elliptic element
with non-torsion denominator at a fixed point forces the whole function to vanish. -/
theorem slash_zero_of_nontorsion_fixed_point {M : GL (Fin 2) ℝ} (hdet : M.val.det = 1)
    {p : ℍ} (hfix : M • p = p) (hnont : ∀ n : ℕ, 0 < n → denom M p ^ n ≠ 1)
    {k : ℕ} (hk : 0 < k) {f : ℍ → ℂ} (hf : MDiff f) (hinv : f ∣[(k : ℤ)] M = f) :
    f = 0 := by
  let F := f ∘ UpperHalfPlane.ofComplex
  let T (z : ℂ) := ((M • UpperHalfPlane.ofComplex z : ℍ) : ℂ)
  let J (z : ℂ) := denom M z ^ k
  have hpos : 0 < M.val.det := hdet ▸ zero_lt_one
  have hfA : AnalyticAt ℂ F (p : ℂ) :=
    (UpperHalfPlane.mdifferentiable_iff.mp hf).analyticOnNhd isOpen_upperHalfPlaneSet _ p.im_pos
  have hT := (UpperHalfPlane.hasStrictDerivAt_smul hpos p).hasDerivAt
  have hfix' : T p = p := by simp [T, hfix]
  have hJ : ContinuousAt J (p : ℂ) := by dsimp [J, denom]; fun_prop
  have hcov (τ : ℍ) : f (M • τ) = denom M τ ^ k * f τ := by
    have h := congrFun hinv τ
    rw [ModularForm.slash_apply] at h
    have hdet' : M.det.val = 1 := hdet
    simp [UpperHalfPlane.σ, hdet', zpow_neg, zpow_natCast] at h
    have hne := pow_ne_zero k (UpperHalfPlane.denom_ne_zero M τ)
    field_simp [hne] at h
    linear_combination h
  have htr : ∀ᶠ z in 𝓝 (p : ℂ), F (T z) = J z * F z := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds p.im_pos] with z hz
    simp only [F, T, J, Function.comp_apply, UpperHalfPlane.ofComplex_apply,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    exact hcov ⟨z, hz⟩
  have hnr (m : ℕ) : ((M.val.det : ℂ) / denom M p ^ 2) ^ m ≠ J p := by
    intro he
    have hne := pow_ne_zero (2 * m) (UpperHalfPlane.denom_ne_zero M p)
    apply hnont (k + 2 * m) (by omega)
    change ((M.val.det : ℂ) / denom M p ^ 2) ^ m = denom M p ^ k at he
    rw [hdet, Complex.ofReal_one, one_div, inv_pow, ← pow_mul] at he
    rw [pow_add, ← he, inv_mul_cancel₀ hne]
  have H := analytic_germ_zero_of_nonresonance hfA hT hfix' hJ htr hnr
  have hc : Tendsto ((↑) : ℍ → ℂ) (𝓝 p) (𝓝 (p : ℂ)) := UpperHalfPlane.continuous_coe.continuousAt
  have Hz : ∀ᶠ τ in 𝓝 p, f τ = 0 := by
    simpa [F, Function.comp_def] using hc.eventually H
  exact UpperHalfPlane.eq_zero_of_frequently hf ((Hz.filter_mono nhdsWithin_le_nhds).frequently)

/-- The denominator eigenvalue at the fixed point has characteristic polynomial
X² − trace(M) X + 1. -/
theorem trace_eq_denom_add_inv {M : GL (Fin 2) ℝ} (hd : M.val.det = 1)
    {p : ℍ} (hfix : M • p = p) : (M.val.trace : ℂ) = denom M p + (denom M p)⁻¹ := by
  have hpos : 0 < M.val.det := hd ▸ zero_lt_one
  have hq := (UpperHalfPlane.gl_smul_eq_self_iff_quadratic hpos).mp hfix
  have hdet' : (M 0 0 : ℂ) * (M 1 1 : ℂ) - (M 0 1 : ℂ) * (M 1 0 : ℂ) = 1 := by
    exact_mod_cast (by simpa [Matrix.det_fin_two] using hd :
      (M 0 0 : ℝ) * M 1 1 - M 0 1 * M 1 0 = 1)
  field_simp [UpperHalfPlane.denom_ne_zero M p]
  simp only [denom, Matrix.trace_fin_two, Complex.ofReal_add]
  linear_combination -(M 1 0 : ℂ) * hq + hdet'

/-- Weil's elliptic (irrational-rotation) lemma for the rational nonintegral traces
occurring in the primitive-twist converse argument. It applies to the actual
Mathlib upper-half-plane slash action, in every positive integral weight. -/
theorem weil_elliptic_lemma {M : GL (Fin 2) ℝ} (hd : M.val.det = 1)
    (hell : M.IsElliptic) (r : ℚ) (htrace : M.val.trace = (r : ℝ))
    (hnotint : ∀ n : ℤ, (n : ℚ) ≠ r) {k : ℕ} (hk : 0 < k)
    {f : ℍ → ℂ} (hf : MDiff f) (hinv : f ∣[(k : ℤ)] M = f) : f = 0 := by
  let p := UpperHalfPlane.fixedPt M hell
  have hpos : 0 < M.val.det := hd ▸ zero_lt_one
  have hfix : M • p = p := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos hell).mpr rfl
  apply slash_zero_of_nontorsion_fixed_point hd hfix _ hk hf hinv
  intro n hn hn1
  have hi : IsIntegral ℤ (denom M p) :=
    IsIntegral.of_pow hn (by rw [hn1]; exact isIntegral_one)
  have hi' : IsIntegral ℤ (denom M p)⁻¹ :=
    IsIntegral.of_pow hn (by rw [inv_pow, hn1, inv_one]; exact isIntegral_one)
  have he : (r : ℂ) = denom M p + (denom M p)⁻¹ := by
    simpa [htrace] using trace_eq_denom_add_inv hd hfix
  have hrat : IsIntegral ℤ (r : ℂ) := he ▸ hi.add hi'
  obtain ⟨y, hy⟩ := hrat.mem_range_ratCast_iff.mp ⟨r, rfl⟩
  exact hnotint y (by exact_mod_cast hy)

end TruthMines.Core.NumberTheory.Automorphic.WeilConverse
