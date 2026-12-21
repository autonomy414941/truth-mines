module

public import TruthMines.Core.NumberTheory.Automorphic.HeckeConverse.MellinLaw

/-! # Hecke's holomorphic cuspidal converse theorem for the full modular group -/

@[expose] public section
noncomputable section
open Complex UpperHalfPlane Filter Set ModularGroup
open scoped Topology Real MatrixGroups ModularForm Manifold
namespace TruthMines.Core.NumberTheory.Automorphic.HeckeConverse

/-- The positive imaginary axis is a uniqueness set inside the upper half-plane. -/
private theorem eq_of_axis {f g : ℍ → ℂ} (hf : MDiff f) (hg : MDiff g)
    (he : ∀ (v : ℝ) (hv : 0 < v), f (imaginaryPoint v hv) = g (imaginaryPoint v hv)) :
    f = g := by
  let p (t : ℝ) := UpperHalfPlane.ofComplex ((t : ℂ) * Complex.I)
  have hp {t : ℝ} (ht : 0 < t) : p t = imaginaryPoint t ht :=
    UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using ht)
  have hc : ContinuousAt p 1 := by
    apply (UpperHalfPlane.mdifferentiableAt_ofComplex _).continuousAt.comp
    · fun_prop
    · simp
  have hpath : Tendsto p (𝓝[>] (1 : ℝ)) (𝓝[≠] p 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hc.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ))] with t ht
    have ht' : 1 < t := ht
    change p t ≠ p 1
    rw [hp (zero_lt_one.trans ht'), hp zero_lt_one]
    intro h
    have e := congrArg UpperHalfPlane.im h
    have e' : t = 1 := by simpa [imaginaryPoint, UpperHalfPlane.im] using e
    exact ht'.ne' e'
  apply sub_eq_zero.mp
  apply UpperHalfPlane.eq_zero_of_frequently (hf.sub hg) (τ := p 1)
  apply hpath.frequently
  apply Filter.Eventually.frequently
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (1 : ℝ))] with t ht
  have ht' : 0 < t := zero_lt_one.trans ht
  simpa only [Pi.sub_apply, hp ht', sub_eq_zero] using he t ht'

private theorem modularS_imaginary {v : ℝ} (hv : 0 < v) :
    ModularGroup.S • imaginaryPoint v hv = imaginaryPoint v⁻¹ (inv_pos.mpr hv) := by
  rw [UpperHalfPlane.modular_S_smul]
  apply UpperHalfPlane.ext
  change (-(v * Complex.I : ℂ))⁻¹ = ((v⁻¹ : ℝ) : ℂ) * Complex.I
  simp [mul_comm]

set_option backward.isDefEq.respectTransparency.types false in
private theorem slashS_of_axis {f : ℍ → ℂ} (hf : MDiff f) {k : ℕ}
    (he : ∀ (v : ℝ) (hv : 0 < v), f (imaginaryPoint v⁻¹ (inv_pos.mpr hv)) =
      ((v : ℂ) * Complex.I) ^ k * f (imaginaryPoint v hv)) :
    f ∣[(k : ℤ)] ModularGroup.S = f := by
  apply eq_of_axis (hf.slash _ _) hf
  intro v hv
  change (f ∣[(k : ℤ)] (ModularGroup.S : SL(2, ℤ))) (imaginaryPoint v hv) = _
  rw [ModularForm.SL_slash_apply, modularS_imaginary hv, he v hv]
  have hd : UpperHalfPlane.denom ModularGroup.S (imaginaryPoint v hv) = (v : ℂ) * Complex.I := by
    simp [UpperHalfPlane.denom, ModularGroup.S, imaginaryPoint]
  rw [hd, zpow_neg, zpow_natCast]
  have hne := pow_ne_zero k (mul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne') Complex.I_ne_zero)
  field_simp

/-- Ordinary convergence of the naturally ordered Dirichlet partial sums at a single
point already forces polynomial growth. This does not assume absolute convergence. -/
theorem growth_of_dirichlet_convergence {a : ℕ → ℂ} (ha0 : a 0 = 0) {s S : ℂ}
    (hs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, LSeries.term a s n) atTop (𝓝 S)) :
    PolynomialGrowth a := by
  have h' := (hs.comp (tendsto_add_atTop_nat 1)).sub hs
  have ht : Tendsto (fun n => LSeries.term a s n) atTop (𝓝 0) := by
    simpa [Function.comp_def, Finset.sum_range_succ] using h'
  obtain ⟨C, hC⟩ := ht.norm.bddAbove_range
  obtain ⟨d, hd⟩ := exists_nat_ge s.re
  refine ⟨d, |C| + 1, by positivity, fun n => ?_⟩
  by_cases hn : n = 0
  · simp [hn, ha0]
    positivity
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hbound := hC (Set.mem_range_self n)
  change ‖LSeries.term a s n‖ ≤ C at hbound
  rw [LSeries.norm_term_eq, ite_eq_right hn, div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
    at hbound
  have hd' : (n : ℝ) ^ s.re ≤ ((n : ℝ) + 1) ^ d := by
    calc _ ≤ (n : ℝ) ^ (d : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' hd
         _ = (n : ℝ) ^ d := Real.rpow_natCast _ _
         _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc ‖a n‖ ≤ C * (n : ℝ) ^ s.re := hbound
       _ ≤ (|C| + 1) * (n : ℝ) ^ s.re :=
         mul_le_mul_of_nonneg_right (by linarith [le_abs_self C]) (by positivity)
       _ ≤ _ := mul_le_mul_of_nonneg_left hd' (by positivity)

/-- **Hecke's converse theorem** (level one, positive even integral weight, entire cuspidal
case). A polynomial-growth Dirichlet series whose standard completion has the classical
analytic continuation, strip bounds and functional equation is the L-series of an
actual holomorphic cusp form, with the original coefficients in its Fourier expansion. -/
theorem hecke_level_one_converse (k : ℕ) (_hk : 0 < k) (_heven : Even k) (a : ℕ → ℂ)
    (ha0 : a 0 = 0) (ha : PolynomialGrowth a) (L : ℂ → ℂ) (hL : Differentiable ℂ L)
    (hB : BoundedVerticalStrips L)
    (hagree : ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → L s = dirichletCompletion a s)
    (hFE : ∀ s, L s = Complex.I ^ k * L ((k : ℂ) - s)) :
    ∃ f : CuspForm 𝒮ℒ (k : ℤ), ∀ τ : ℍ, HasSum (fourierTerm a τ) (f τ) := by
  have hmd := mdiff_fourier ha
  have hs := slashS_of_axis hmd (fun _ hy => fourier_axis ha0 ha hL hB hagree hFE hy)
  obtain ⟨f, hf⟩ := cuspForm_of_generators k (fourier a) hmd hs (fourier_T a k)
    (fourier_zeroAt ha ha0)
  exact ⟨f, fun τ => hf τ ▸ hasSum_fourier ha τ⟩

/-- Classical convergence formulation: ordinary convergence at just one point suffices;
the Fourier coefficients need not be supplied with a separate growth estimate. -/
theorem hecke_converse_of_dirichlet_convergence (k : ℕ) (hk : 0 < k) (heven : Even k) (a : ℕ → ℂ)
    (ha0 : a 0 = 0) {s S : ℂ}
    (hs : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, LSeries.term a s n) atTop (𝓝 S))
    (L : ℂ → ℂ) (hL : Differentiable ℂ L) (hB : BoundedVerticalStrips L)
    (hagree : ∃ σ : ℝ, ∀ z : ℂ, σ < z.re → L z = dirichletCompletion a z)
    (hFE : ∀ z, L z = Complex.I ^ k * L ((k : ℂ) - z)) :
    ∃ f : CuspForm 𝒮ℒ (k : ℤ), ∀ τ : ℍ, HasSum (fourierTerm a τ) (f τ) :=
  hecke_level_one_converse k hk heven a ha0 (growth_of_dirichlet_convergence ha0 hs) L hL hB hagree hFE

/-- The exact initial target, with no unresolved assumptions in the proof. -/
theorem levelOneConverse : LevelOneConverse := hecke_level_one_converse

end TruthMines.Core.NumberTheory.Automorphic.HeckeConverse
