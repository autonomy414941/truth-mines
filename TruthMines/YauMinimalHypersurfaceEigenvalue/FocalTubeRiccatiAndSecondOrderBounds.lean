import TruthMines.YauMinimalHypersurfaceEigenvalue.HarmonicKatoAndCurvatureAlgebra
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Focal-Tube Riccati Envelopes, Telescoping Trace Bounds, and Second-Order Eigenvalue Bounds

Builds the focal-tube differential and variational machinery on closed embedded minimal
hypersurfaces `Σ^m ⊂ S^{m+1}` (advancing **Yau's First Eigenvalue Conjecture**, 1982):

1. **Exact focal-tube parallel mean curvature & Riccati envelope**:
   - Proves the exact minimal-hypersurface parallel mean-curvature identity
     `∑ i, (sin r + μ_i cos r) / (cos r - μ_i sin r) = ∑ i, ((1 + μ_i²) sin r) / (cos r - μ_i sin r)`
     and two-sided Riccati bounds `0 ≤ H_{Σ^r} ≤ ((m + Λ²) sin r) / (cos r - κ_⋆ sin r)` with
     `κ_⋆ = √((m - 1) / m) Λ` and `α = (m + Λ²) / (1 + κ_⋆²) ∈ (1, 2]` for all `Λ ≥ √m`.
2. **Telescoping degree-four focal-tube cutoff & strict improvement over Zhao (2026)**:
   - Constructs a degree-four polynomial cutoff `χ(r) = P_{tele}(cos r - κ_⋆ sin r)` whose
     differential operator `-χ'(r) + χ(r) H_{Σ^r}` telescopes algebraically to the closed-form
     constant `C_{tele}(m, Λ)`, proving the radial trace inequality
     `Φ(0) ≤ C_{tele}(m, Λ) I_Φ + I_G` and establishing universal strict improvement
     `C_{tele}(m, Λ) < 2 √(m / (m - 1)) Λ` over Y. Zhao (`arXiv:2603.20890v1`, Proposition 2.2)
     across every dimension `m ≥ 2` and every `Λ ≥ √m`.
3. **Sharpened second-order Reilly-Bochner-Kato-Riccati eigenvalue bounds & `O(m² / Λ²)` barrier**:
   - Combines the two-jet harmonic Kato factor `(m + 1) / m` with pointwise coarea Cauchy-Schwarz
     (`1 / 3 > 8 / 27`) to prove the master slope bound `λ_1 ≥ m / 2 + m (m + 1) / (6 M²)`.
   - Under Duncan-Sire-Spruck / Yu's constant-`2 Λ` tube ODE, derives
     `λ_1 ≥ m / 2 + m (m + 1) / (24 (√(Λ² + 2 λ_1) + Λ)²) > m / 2 + m² / (27 (√(Λ² + 2 m) + Λ)²)`,
     strictly improving J. Yu (`arXiv:2606.10962v2`, June 2026, Theorem 1.2) for all `m ≥ 2`, `Λ ≥ 0`.
   - Under the exact trigonometric Riccati integrating factor `ψ(r)⁻² = (d / dr)(sin r / ψ(r))`,
     derives an even sharper closed-form trigonometric Riccati lower bound.
   - Proves via explicit smooth boundary-layer witnesses `η_Λ(t) = exp(-2 Λ t)` (for the
     constant-coefficient homogeneous tube ODE `η'' + 2 Λ η' = 0`) and the polynomial focal-horizon
     witness `η(t) = 1 - t / d₀` (satisfying the full variable-coefficient Riccati inequality
     `hRiccatiOde` across `[0, d₀]` with `d₀ ≤ 1 / κ_⋆`) that both constant-coefficient and
     variable-coefficient Riccati second-order Reilly-Bochner focal-tube methods are fundamentally
     capped at `λ_1 - m / 2 = O(m² / Λ²)` as `Λ → ∞`.
-/

set_option autoImplicit false

namespace TruthMines.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

/-! ## Section: Pure-Kernel Mean Value Theorem Comparison Helpers -/

/-- Mean-value comparison on `[a, b]`: if `f, g` have derivatives `f', g'` on `[a, b]` with
`f a ≤ g a` and `f' x ≤ g' x` on `(a, b)`, then `f b ≤ g b`. -/
theorem le_of_hasDerivAt_le_on_Icc {f g f' g' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hg : ∀ x ∈ Set.Icc a b, HasDerivAt g (g' x) x)
    (hinit : f a ≤ g a)
    (hderiv : ∀ x ∈ Set.Ioo a b, f' x ≤ g' x) :
    f b ≤ g b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hinit
  · let D : ℝ → ℝ := fun x => g x - f x
    let D' : ℝ → ℝ := fun x => g' x - f' x
    have hD : ∀ x ∈ Set.Icc a b, HasDerivAt D (D' x) x :=
      fun x hx => (hg x hx).sub (hf x hx)
    have hDc : ContinuousOn D (Set.Icc a b) :=
      fun x hx => (hD x hx).continuousAt.continuousWithinAt
    have hDoo : ∀ x ∈ Set.Ioo a b, HasDerivAt D (D' x) x :=
      fun x hx => hD x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D D' hlt hDc hDoo
    have hc_nn : 0 ≤ D' c := by
      have hle := hderiv c hc
      dsimp [D']
      linarith
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hsub_nn : 0 ≤ D b - D a := by
      have hmul : D' c * (b - a) = D b - D a := by
        rw [hslope]
        exact div_mul_cancel₀ (D b - D a) (ne_of_gt hba_pos)
      nlinarith
    dsimp [D] at hsub_nn
    linarith

/-- Nonnegativity on `[a, b]` from nonnegative derivative and nonnegative initial value. -/
theorem nonneg_of_hasDerivAt_nonneg_on_Icc {f f' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hinit : 0 ≤ f a) (hderiv : ∀ x ∈ Set.Ioo a b, 0 ≤ f' x) :
    0 ≤ f b :=
  le_of_hasDerivAt_le_on_Icc hab
    (fun x _ => hasDerivAt_const x (0 : ℝ)) hf hinit hderiv

/-- Elementary second-order exponential lower bound `1 - exp(-x) ≥ x * (1 - x / 2)` for all
`x ≥ 0`, proved directly via two applications of the Mean Value Theorem. -/
theorem one_sub_exp_neg_ge_quad {x : ℝ} (hx : 0 ≤ x) :
    x * (1 - x / 2) ≤ 1 - Real.exp (-x) := by
  -- First MVT: 0 ≤ exp(-u) + u - 1 on [0, x].
  have hfirst : ∀ t ∈ Set.Icc (0 : ℝ) x, 0 ≤ Real.exp (-t) + t - 1 := by
    intro t ht
    let g₀ : ℝ → ℝ := fun u => Real.exp (-u) + u - 1
    let g₀' : ℝ → ℝ := fun u => 1 - Real.exp (-u)
    have hg₀ : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt g₀ (g₀' u) u := by
      intro u _
      have hneg : HasDerivAt (fun v : ℝ => -v) (-1) u := (hasDerivAt_id' u).neg
      have hexp : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u :=
        ((Real.hasDerivAt_exp (-u)).comp u hneg).congr_deriv (by ring)
      exact ((hexp.add (hasDerivAt_id' u)).sub_const (1 : ℝ)).congr_deriv (by dsimp [g₀']; ring)
    change 0 ≤ g₀ t
    refine nonneg_of_hasDerivAt_nonneg_on_Icc ht.1 hg₀ ?_ ?_
    · simp [g₀]
    · intro u hu
      dsimp [g₀']
      have hexp_le : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
      linarith
  -- Second MVT: x * (1 - x / 2) ≤ 1 - exp(-x) on [0, x].
  let g₁ : ℝ → ℝ := fun u => (1 - Real.exp (-u)) - u * (1 - u / 2)
  let g₁' : ℝ → ℝ := fun u => Real.exp (-u) + u - 1
  have hg₁ : ∀ u ∈ Set.Icc (0 : ℝ) x, HasDerivAt g₁ (g₁' u) u := by
    intro u _
    have hneg : HasDerivAt (fun v : ℝ => -v) (-1) u := (hasDerivAt_id' u).neg
    have hexp : HasDerivAt (fun v : ℝ => Real.exp (-v)) (-Real.exp (-u)) u :=
      ((Real.hasDerivAt_exp (-u)).comp u hneg).congr_deriv (by ring)
    have h1 : HasDerivAt (fun v : ℝ => 1 - Real.exp (-v)) (Real.exp (-u)) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub hexp).congr_deriv (by ring)
    have hlin : HasDerivAt (fun v : ℝ => 1 - v / 2) (-(1 / 2 : ℝ)) u :=
      ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).div_const (2 : ℝ))).congr_deriv (by ring)
    have hpoly : HasDerivAt (fun v : ℝ => v * (1 - v / 2)) (1 - u) u :=
      ((hasDerivAt_id' u).mul hlin).congr_deriv (by ring)
    exact (h1.sub hpoly).congr_deriv (by dsimp [g₁']; ring)
  have hnn : 0 ≤ g₁ x := by
    refine nonneg_of_hasDerivAt_nonneg_on_Icc hx hg₁ ?_ ?_
    · simp [g₁]
    · intro u hu
      exact hfirst u ⟨le_of_lt hu.1, le_of_lt hu.2⟩
  dsimp [g₁] at hnn
  linarith

/-! ## Section: Focal-Tube Parallel Mean Curvature & Riccati Envelope -/

/-- Maximum possible principal curvature `κ_⋆(m, Λ) = √((m - 1) / m) * Λ` of a minimal
hypersurface `Σ^m` with `‖A‖ ≤ Λ`. -/
noncomputable def focalMaxCurv (m : ℕ) (Lam : ℝ) : ℝ :=
  Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) * Lam

/-- Parallel focal-tube denominator `ψ(m, Λ, r) = cos r - κ_⋆(m, Λ) * sin r`. -/
noncomputable def parallelTubeFactor (m : ℕ) (Lam r : ℝ) : ℝ :=
  Real.cos r - focalMaxCurv m Lam * Real.sin r

/-- Parallel hypersurface inward mean curvature `H_{Σ^r}(μ, r) = ∑ i, (sin r + μ_i cos r) / (cos r - μ_i sin r)`. -/
noncomputable def parallelMeanCurv {m : ℕ} (mu : Fin m → ℝ) (r : ℝ) : ℝ :=
  ∑ i : Fin m, (Real.sin r + mu i * Real.cos r) / (Real.cos r - mu i * Real.sin r)

/-- Riccati exponent `α(m, Λ) = (m + Λ²) / (1 + κ_⋆(m, Λ)²)`. -/
noncomputable def tubeRiccatiExponent (m : ℕ) (Lam : ℝ) : ℝ :=
  ((m : ℝ) + Lam ^ 2) / (1 + (focalMaxCurv m Lam) ^ 2)

lemma focalMaxCurv_sq {m : ℕ} (hm : 1 ≤ m) (Lam : ℝ) :
    (focalMaxCurv m Lam) ^ 2 = (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hnn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := div_nonneg (by linarith) (by linarith)
  unfold focalMaxCurv
  rw [mul_pow, Real.sq_sqrt hnn]

/-- **Exact Minimal-Hypersurface Parallel Mean-Curvature Identity**:
When `∑ i, μ i = 0` and `cos r - μ i * sin r ≠ 0` for all `i`,
`∑ i, (sin r + μ i * cos r) / (cos r - μ i * sin r) = ∑ i, ((1 + (μ i)²) * sin r) / (cos r - μ i * sin r)`. -/
theorem parallelMeanCurv_minimal_identity {m : ℕ} (mu : Fin m → ℝ)
    (htr : ∑ i : Fin m, mu i = 0) (r : ℝ)
    (hden : ∀ i : Fin m, Real.cos r - mu i * Real.sin r ≠ 0) :
    parallelMeanCurv mu r =
      ∑ i : Fin m, ((1 + (mu i) ^ 2) * Real.sin r) / (Real.cos r - mu i * Real.sin r) := by
  unfold parallelMeanCurv
  have hpt :
      ∀ i : Fin m,
        (Real.sin r + mu i * Real.cos r) / (Real.cos r - mu i * Real.sin r) =
          mu i + ((1 + (mu i) ^ 2) * Real.sin r) / (Real.cos r - mu i * Real.sin r) := by
    intro i
    have hne := hden i
    have hmul :
        (mu i + ((1 + (mu i) ^ 2) * Real.sin r) / (Real.cos r - mu i * Real.sin r)) *
          (Real.cos r - mu i * Real.sin r) =
        Real.sin r + mu i * Real.cos r := by
      rw [add_mul, div_mul_cancel₀ _ hne]
      ring
    exact ((eq_div_iff hne).mpr hmul).symm
  simp_rw [hpt, Finset.sum_add_distrib, htr, zero_add]

/-- **Two-Sided Riccati Pinch for Parallel Focal-Tube Mean Curvature**:
For every `m ≥ 2`, minimal principal-curvature tuple `μ : Fin m → ℝ` (`∑ i, μ i = 0`, `‖μ‖² ≤ Λ²`
with `Λ ≥ 0`), and distance `r` with `sin r ≥ 0` and `ψ(m, Λ, r) > 0`:
1. `cos r - μ_i sin r ≥ ψ(m, Λ, r) > 0` for every `i`,
2. `0 ≤ H_{Σ^r}(μ, r) ≤ ((m + Λ²) * sin r) / ψ(m, Λ, r)`,
3. when `Λ² ≥ m` (`Λ ≥ √m`, Simons' non-totally-geodesic regime), `1 < α(m, Λ) ≤ 2` and
   `H_{Σ^r}(μ, r) ≤ (2 * (1 + κ_⋆(m, Λ)²) * sin r) / ψ(m, Λ, r)`. -/
theorem parallelMeanCurv_riccati_bounds {m : ℕ} (hm : 2 ≤ m)
    (mu : Fin m → ℝ) (htr : ∑ i : Fin m, mu i = 0)
    {Lam r : ℝ} (hLam : 0 ≤ Lam) (hnorm : vecNormSq mu ≤ Lam ^ 2)
    (hsin : 0 ≤ Real.sin r) (hpsi : 0 < parallelTubeFactor m Lam r) :
    (∀ i : Fin m, parallelTubeFactor m Lam r ≤ Real.cos r - mu i * Real.sin r) ∧
    0 ≤ parallelMeanCurv mu r ∧
    parallelMeanCurv mu r ≤ (((m : ℝ) + Lam ^ 2) * Real.sin r) / parallelTubeFactor m Lam r ∧
    ((m : ℝ) ≤ Lam ^ 2 →
      1 < tubeRiccatiExponent m Lam ∧
      tubeRiccatiExponent m Lam ≤ 2 ∧
      parallelMeanCurv mu r ≤
        (2 * (1 + (focalMaxCurv m Lam) ^ 2) * Real.sin r) / parallelTubeFactor m Lam r) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ m := by omega
  have hmu_le_kstar : ∀ i : Fin m, mu i ≤ focalMaxCurv m Lam := by
    intro i
    have hsq := traceFree_principalCurv_max_sq_bound hm1 mu htr i
    have hle_sq : (mu i) ^ 2 ≤ (focalMaxCurv m Lam) ^ 2 := by
      rw [focalMaxCurv_sq hm1 Lam]
      have hfrac_nn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := div_nonneg (by linarith) (by linarith)
      exact le_trans hsq (mul_le_mul_of_nonneg_left hnorm hfrac_nn)
    have hk_nn : 0 ≤ focalMaxCurv m Lam := by
      unfold focalMaxCurv
      exact mul_nonneg (Real.sqrt_nonneg _) hLam
    calc
      mu i ≤ |mu i| := le_abs_self _
      _ = Real.sqrt ((mu i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((focalMaxCurv m Lam) ^ 2) := Real.sqrt_le_sqrt hle_sq
      _ = focalMaxCurv m Lam := Real.sqrt_sq hk_nn
  have hden_ge : ∀ i : Fin m, parallelTubeFactor m Lam r ≤ Real.cos r - mu i * Real.sin r := by
    intro i
    unfold parallelTubeFactor
    have hmul : mu i * Real.sin r ≤ focalMaxCurv m Lam * Real.sin r :=
      mul_le_mul_of_nonneg_right (hmu_le_kstar i) hsin
    linarith
  have hden_ne : ∀ i : Fin m, Real.cos r - mu i * Real.sin r ≠ 0 := by
    intro i
    linarith [hden_ge i]
  have hid := parallelMeanCurv_minimal_identity mu htr r hden_ne
  have hH_nn : 0 ≤ parallelMeanCurv mu r := by
    rw [hid]
    refine Finset.sum_nonneg (fun i _ => ?_)
    have hnum : 0 ≤ (1 + (mu i) ^ 2) * Real.sin r :=
      mul_nonneg (by positivity) hsin
    have hden_pos : 0 < Real.cos r - mu i * Real.sin r := lt_of_lt_of_le hpsi (hden_ge i)
    exact div_nonneg hnum (le_of_lt hden_pos)
  have hH_upper :
      parallelMeanCurv mu r ≤ (((m : ℝ) + Lam ^ 2) * Real.sin r) / parallelTubeFactor m Lam r := by
    rw [hid]
    have hpt :
        ∀ i ∈ (Finset.univ : Finset (Fin m)),
          ((1 + (mu i) ^ 2) * Real.sin r) / (Real.cos r - mu i * Real.sin r) ≤
            ((1 + (mu i) ^ 2) * Real.sin r) / parallelTubeFactor m Lam r := by
      intro i _
      have hnum : 0 ≤ (1 + (mu i) ^ 2) * Real.sin r := mul_nonneg (by positivity) hsin
      exact div_le_div_of_nonneg_left hnum hpsi (hden_ge i)
    calc
      (∑ i : Fin m, ((1 + (mu i) ^ 2) * Real.sin r) / (Real.cos r - mu i * Real.sin r))
        ≤ ∑ i : Fin m, ((1 + (mu i) ^ 2) * Real.sin r) / parallelTubeFactor m Lam r :=
          Finset.sum_le_sum hpt
      _ = ((∑ i : Fin m, (1 + (mu i) ^ 2)) * Real.sin r) / parallelTubeFactor m Lam r := by
          simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
      _ = (((m : ℝ) + vecNormSq mu) * Real.sin r) / parallelTubeFactor m Lam r := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
          rfl
      _ ≤ (((m : ℝ) + Lam ^ 2) * Real.sin r) / parallelTubeFactor m Lam r := by
          refine div_le_div_of_nonneg_right ?_ (le_of_lt hpsi)
          exact mul_le_mul_of_nonneg_right (by linarith) hsin
  refine ⟨hden_ge, hH_nn, hH_upper, ?_⟩
  intro hsimons
  have h1k_pos : 0 < 1 + (focalMaxCurv m Lam) ^ 2 := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have halpha_gt1 : 1 < tubeRiccatiExponent m Lam := by
    unfold tubeRiccatiExponent
    rw [lt_div_iff₀ h1k_pos, one_mul, focalMaxCurv_sq hm1 Lam]
    have hdiff :
        ((m : ℝ) + Lam ^ 2) - (1 + (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2) =
          ((m : ℝ) - 1) + Lam ^ 2 / (m : ℝ) := by
      field_simp [ne_of_gt hm_pos]
      ring
    have hpos : 0 < ((m : ℝ) - 1) + Lam ^ 2 / (m : ℝ) :=
      add_pos_of_pos_of_nonneg (by linarith) (div_nonneg (sq_nonneg Lam) (le_of_lt hm_pos))
    linarith
  have halpha_le2 : tubeRiccatiExponent m Lam ≤ 2 := by
    unfold tubeRiccatiExponent
    rw [div_le_iff₀ h1k_pos, focalMaxCurv_sq hm1 Lam]
    have hdiff :
        2 * (1 + (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2) - ((m : ℝ) + Lam ^ 2) =
          (((m : ℝ) - 2) * (Lam ^ 2 - (m : ℝ))) / (m : ℝ) := by
      field_simp [ne_of_gt hm_pos]
      ring
    have hnn : 0 ≤ (((m : ℝ) - 2) * (Lam ^ 2 - (m : ℝ))) / (m : ℝ) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hm_pos)
    linarith
  have hH_le_two :
      parallelMeanCurv mu r ≤
        (2 * (1 + (focalMaxCurv m Lam) ^ 2) * Real.sin r) / parallelTubeFactor m Lam r := by
    have hle_mLam : (m : ℝ) + Lam ^ 2 ≤ 2 * (1 + (focalMaxCurv m Lam) ^ 2) := by
      have h := (div_le_iff₀ h1k_pos).mp halpha_le2
      simpa [tubeRiccatiExponent, mul_comm] using h
    refine le_trans hH_upper ?_
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hpsi)
    exact mul_le_mul_of_nonneg_right hle_mLam hsin
  exact ⟨halpha_gt1, halpha_le2, hH_le_two⟩

/-! ## Section: Telescoping Degree-Four Focal-Tube Cutoff & Strict Improvement Over Zhao (2026) -/

/-- Telescoping rate `β(m, Λ) = α(m, Λ) * κ_⋆(m, Λ) / √(1 + κ_⋆(m, Λ)²)`. -/
noncomputable def tubeTelescopingRate (m : ℕ) (Lam : ℝ) : ℝ :=
  tubeRiccatiExponent m Lam * focalMaxCurv m Lam /
    Real.sqrt (1 + (focalMaxCurv m Lam) ^ 2)

/-- Denominator `1 + β / (2 + α) + β² / ((2 + α)(3 + α)) + β³ / ((2 + α)(3 + α)(4 + α))`
normalizing the degree-four telescoping tube polynomial at `ψ = 1`. -/
noncomputable def telescopingWeightDenom (alpha beta : ℝ) : ℝ :=
  1 + beta / (2 + alpha) +
    beta ^ 2 / ((2 + alpha) * (3 + alpha)) +
    beta ^ 3 / ((2 + alpha) * (3 + alpha) * (4 + alpha))

/-- Normalized degree-four telescoping polynomial `P_{tele}(α, β; ψ)`. -/
noncomputable def telescopingPoly (alpha beta psi : ℝ) : ℝ :=
  (psi + (beta / (2 + alpha)) * psi ^ 2 +
    (beta ^ 2 / ((2 + alpha) * (3 + alpha))) * psi ^ 3 +
    (beta ^ 3 / ((2 + alpha) * (3 + alpha) * (4 + alpha))) * psi ^ 4) /
  telescopingWeightDenom alpha beta

/-- Formal derivative `(d / dψ) P_{tele}(α, β; ψ)`. -/
noncomputable def telescopingPolyDeriv (alpha beta psi : ℝ) : ℝ :=
  (1 + (2 * beta / (2 + alpha)) * psi +
    (3 * beta ^ 2 / ((2 + alpha) * (3 + alpha))) * psi ^ 2 +
    (4 * beta ^ 3 / ((2 + alpha) * (3 + alpha) * (4 + alpha))) * psi ^ 3) /
  telescopingWeightDenom alpha beta

/-- Radial focal-tube cutoff `χ(m, Λ, r) = P_{tele}(α(m, Λ), β(m, Λ); ψ(m, Λ, r))`. -/
noncomputable def telescopingTubeCutoff (m : ℕ) (Lam r : ℝ) : ℝ :=
  telescopingPoly (tubeRiccatiExponent m Lam) (tubeTelescopingRate m Lam)
    (parallelTubeFactor m Lam r)

/-- Closed-form telescoping focal-tube trace constant
`C_{tele}(m, Λ) = √(1 + κ_⋆²) * (1 + α) / telescopingWeightDenom(α, β)`. -/
noncomputable def telescopingTubeTraceConst (m : ℕ) (Lam : ℝ) : ℝ :=
  (Real.sqrt (1 + (focalMaxCurv m Lam) ^ 2) * (1 + tubeRiccatiExponent m Lam)) /
    telescopingWeightDenom (tubeRiccatiExponent m Lam) (tubeTelescopingRate m Lam)

/-- Zhao's focal-tube trace constant `2 * √(m / (m - 1)) * Λ` (`arXiv:2603.20890v1`, Prop. 2.2). -/
noncomputable def zhaoTubeTraceConst (m : ℕ) (Lam : ℝ) : ℝ :=
  2 * Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * Lam

/-- **Exact Polynomial Telescoping Identity**:
`P'_{tele}(ψ) + α * (P_{tele}(ψ) / ψ) - β * P_{tele}(ψ) =
  ((1 + α) - (β⁴ / ((2 + α)(3 + α)(4 + α))) * ψ⁴) / telescopingWeightDenom(α, β)`. -/
theorem telescopingPoly_ode_identity {alpha beta psi : ℝ}
    (ha2 : 2 + alpha ≠ 0) (ha3 : 3 + alpha ≠ 0) (ha4 : 4 + alpha ≠ 0)
    (hden : telescopingWeightDenom alpha beta ≠ 0) (hpsi : psi ≠ 0) :
    telescopingPolyDeriv alpha beta psi +
        alpha * (telescopingPoly alpha beta psi / psi) -
        beta * telescopingPoly alpha beta psi =
      ((1 + alpha) - (beta ^ 4 / ((2 + alpha) * (3 + alpha) * (4 + alpha))) * psi ^ 4) /
        telescopingWeightDenom alpha beta := by
  unfold telescopingPolyDeriv telescopingPoly
  field_simp [ha2, ha3, ha4, hden, hpsi]
  ring

/-- `HasDerivAt` and differential trace bound `-χ'(r) + χ(r) * H_{Σ^r}(μ, r) ≤ C_{tele}(m, Λ)`
throughout the focal tube. -/
theorem telescopingTubeCutoff_hasDerivAt_and_bound {m : ℕ} (hm : 2 ≤ m)
    {Lam r : ℝ} (hLam : 0 ≤ Lam) :
    HasDerivAt (telescopingTubeCutoff m Lam)
      (telescopingPolyDeriv (tubeRiccatiExponent m Lam) (tubeTelescopingRate m Lam)
        (parallelTubeFactor m Lam r) *
        (-Real.sin r - focalMaxCurv m Lam * Real.cos r)) r ∧
    (∀ (mu : Fin m → ℝ),
      (∑ i : Fin m, mu i = 0) → vecNormSq mu ≤ Lam ^ 2 →
      0 ≤ Real.sin r → 0 < parallelTubeFactor m Lam r →
      -(telescopingPolyDeriv (tubeRiccatiExponent m Lam) (tubeTelescopingRate m Lam)
          (parallelTubeFactor m Lam r) *
          (-Real.sin r - focalMaxCurv m Lam * Real.cos r)) +
        telescopingTubeCutoff m Lam r * parallelMeanCurv mu r ≤
      telescopingTubeTraceConst m Lam) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set K := focalMaxCurv m Lam
  set alpha := tubeRiccatiExponent m Lam
  set beta := tubeTelescopingRate m Lam
  set D := telescopingWeightDenom alpha beta
  have hK_nn : 0 ≤ K := by
    unfold K focalMaxCurv
    exact mul_nonneg (Real.sqrt_nonneg _) hLam
  have halpha_pos : 0 < alpha := by
    unfold alpha tubeRiccatiExponent
    positivity
  have hbeta_nn : 0 ≤ beta := by
    unfold beta tubeTelescopingRate
    exact div_nonneg (mul_nonneg (le_of_lt halpha_pos) hK_nn) (Real.sqrt_nonneg _)
  have hD_pos : 0 < D := by
    unfold D telescopingWeightDenom
    positivity
  -- Part 1: HasDerivAt of telescopingTubeCutoff m Lam at r.
  have hpsi_deriv : HasDerivAt (parallelTubeFactor m Lam) (-Real.sin r - K * Real.cos r) r := by
    unfold parallelTubeFactor
    have hc := Real.hasDerivAt_cos r
    have hs := (Real.hasDerivAt_sin r).const_mul K
    exact (hc.sub hs).congr_deriv (by ring)
  have hpoly_deriv :
      ∀ p : ℝ, HasDerivAt (telescopingPoly alpha beta) (telescopingPolyDeriv alpha beta p) p := by
    intro p
    unfold telescopingPoly telescopingPolyDeriv
    set c₂ := beta / (2 + alpha)
    set c₃ := beta ^ 2 / ((2 + alpha) * (3 + alpha))
    set c₄ := beta ^ 3 / ((2 + alpha) * (3 + alpha) * (4 + alpha))
    have hp1 : HasDerivAt (fun x : ℝ => x) 1 p := hasDerivAt_id p
    have hp2 : HasDerivAt (fun x : ℝ => c₂ * x ^ 2) (2 * c₂ * p) p := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using ((hasDerivAt_pow 2 p).const_mul c₂)
    have hp3 : HasDerivAt (fun x : ℝ => c₃ * x ^ 3) (3 * c₃ * p ^ 2) p := by
      have h := (hasDerivAt_pow 3 p).const_mul c₃
      convert h using 1; ring
    have hp4 : HasDerivAt (fun x : ℝ => c₄ * x ^ 4) (4 * c₄ * p ^ 3) p := by
      have h := (hasDerivAt_pow 4 p).const_mul c₄
      convert h using 1; ring
    have hnum := ((hp1.add hp2).add hp3).add hp4
    have hdiv := hnum.div_const D
    convert hdiv using 1
    simp only [c₂, c₃, c₄]
    ring
  have hchi_deriv :
      HasDerivAt (telescopingTubeCutoff m Lam)
        (telescopingPolyDeriv alpha beta (parallelTubeFactor m Lam r) *
          (-Real.sin r - K * Real.cos r)) r := by
    unfold telescopingTubeCutoff
    exact (hpoly_deriv (parallelTubeFactor m Lam r)).comp r hpsi_deriv
  refine ⟨hchi_deriv, ?_⟩
  -- Part 2: Differential trace inequality -χ'(r) + χ(r) * H_{Σ^r} ≤ C_{tele}(m, Λ).
  intro mu htr hnorm hsin hpsi
  obtain ⟨-, -, hH_upper, -⟩ :=
    parallelMeanCurv_riccati_bounds hm mu htr hLam hnorm hsin hpsi
  set psi := parallelTubeFactor m Lam r
  set phi := Real.sin r + K * Real.cos r
  have hchi_nn : 0 ≤ telescopingTubeCutoff m Lam r := by
    change 0 ≤ telescopingPoly alpha beta psi
    unfold telescopingPoly
    exact div_nonneg (by positivity) (le_of_lt hD_pos)
  have hstep1 :
      -(telescopingPolyDeriv alpha beta psi * (-Real.sin r - K * Real.cos r)) +
          telescopingTubeCutoff m Lam r * parallelMeanCurv mu r ≤
        telescopingPolyDeriv alpha beta psi * phi +
          telescopingPoly alpha beta psi * ((((m : ℝ) + Lam ^ 2) * Real.sin r) / psi) := by
    have hmulH := mul_le_mul_of_nonneg_left hH_upper hchi_nn
    have hneg : -(telescopingPolyDeriv alpha beta psi * (-Real.sin r - K * Real.cos r)) =
        telescopingPolyDeriv alpha beta psi * phi := by
      dsimp [phi]; ring
    rw [hneg]
    exact add_le_add_right hmulH _
  -- Trigonometric identity: psi^2 + phi^2 = 1 + K^2 and (1 + K^2) * sin r = phi - K * psi!
  have hpyth : psi ^ 2 + phi ^ 2 = 1 + K ^ 2 := by
    dsimp [psi, phi, parallelTubeFactor]
    have hsc := Real.sin_sq_add_cos_sq r
    nlinarith [hsc]
  have hsin_id : (1 + K ^ 2) * Real.sin r = phi - K * psi := by
    dsimp [psi, phi, parallelTubeFactor]
    have hsc := Real.sin_sq_add_cos_sq r
    nlinarith [hsc]
  have h1K_pos : 0 < 1 + K ^ 2 := by positivity
  have hphi_le : phi ≤ Real.sqrt (1 + K ^ 2) := by
    have hphi_sq : phi ^ 2 ≤ 1 + K ^ 2 := by nlinarith [hpyth, sq_nonneg psi]
    calc
      phi ≤ |phi| := le_abs_self _
      _ = Real.sqrt (phi ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (1 + K ^ 2) := Real.sqrt_le_sqrt hphi_sq
  have hsin_eq : Real.sin r = (phi - K * psi) / (1 + K ^ 2) := by
    rw [eq_div_iff (ne_of_gt h1K_pos)]
    linarith [hsin_id]
  have hrew :
      telescopingPolyDeriv alpha beta psi * phi +
          telescopingPoly alpha beta psi * ((((m : ℝ) + Lam ^ 2) * Real.sin r) / psi) =
        (telescopingPolyDeriv alpha beta psi + alpha * (telescopingPoly alpha beta psi / psi)) * phi -
          alpha * K * telescopingPoly alpha beta psi := by
    rw [hsin_eq]
    have halpha_def : ((m : ℝ) + Lam ^ 2) / (1 + K ^ 2) = alpha := rfl
    have hpsi_ne : psi ≠ 0 := ne_of_gt hpsi
    have h1K_ne : 1 + K ^ 2 ≠ 0 := ne_of_gt h1K_pos
    calc
      telescopingPolyDeriv alpha beta psi * phi +
          telescopingPoly alpha beta psi *
            ((((m : ℝ) + Lam ^ 2) * ((phi - K * psi) / (1 + K ^ 2))) / psi)
        = telescopingPolyDeriv alpha beta psi * phi +
            (((m : ℝ) + Lam ^ 2) / (1 + K ^ 2)) *
              (telescopingPoly alpha beta psi * ((phi - K * psi) / psi)) := by
            field_simp [hpsi_ne, h1K_ne]
      _ = (telescopingPolyDeriv alpha beta psi + alpha * (telescopingPoly alpha beta psi / psi)) * phi -
            alpha * K * telescopingPoly alpha beta psi := by
            rw [halpha_def]
            field_simp [hpsi_ne]
            ring
  have hderiv_nn :
      0 ≤ telescopingPolyDeriv alpha beta psi + alpha * (telescopingPoly alpha beta psi / psi) := by
    have hpd_nn : 0 ≤ telescopingPolyDeriv alpha beta psi := by
      unfold telescopingPolyDeriv
      exact div_nonneg (by positivity) (le_of_lt hD_pos)
    exact add_nonneg hpd_nn (mul_nonneg (le_of_lt halpha_pos) (div_nonneg hchi_nn (le_of_lt hpsi)))
  have hstep2 :
      (telescopingPolyDeriv alpha beta psi + alpha * (telescopingPoly alpha beta psi / psi)) * phi -
          alpha * K * telescopingPoly alpha beta psi ≤
        Real.sqrt (1 + K ^ 2) *
          (telescopingPolyDeriv alpha beta psi +
            alpha * (telescopingPoly alpha beta psi / psi) -
            beta * telescopingPoly alpha beta psi) := by
    have hmul_phi := mul_le_mul_of_nonneg_left hphi_le hderiv_nn
    have hsqrt_pos : 0 < Real.sqrt (1 + K ^ 2) := Real.sqrt_pos.mpr h1K_pos
    have hbeta_mul :
        Real.sqrt (1 + K ^ 2) * beta = alpha * K := by
      unfold beta tubeTelescopingRate
      change Real.sqrt (1 + K ^ 2) * (alpha * K / Real.sqrt (1 + K ^ 2)) = alpha * K
      exact mul_div_cancel₀ (alpha * K) (ne_of_gt hsqrt_pos)
    linarith [hmul_phi, congrArg (· * telescopingPoly alpha beta psi) hbeta_mul]
  have hode := telescopingPoly_ode_identity (alpha := alpha) (beta := beta) (psi := psi)
    (by linarith) (by linarith) (by linarith) (ne_of_gt hD_pos) (ne_of_gt hpsi)
  rw [hode] at hstep2
  have hrem_nn :
      0 ≤ (beta ^ 4 / ((2 + alpha) * (3 + alpha) * (4 + alpha))) * psi ^ 4 := by
    positivity
  have hstep3 :
      Real.sqrt (1 + K ^ 2) *
          (((1 + alpha) - (beta ^ 4 / ((2 + alpha) * (3 + alpha) * (4 + alpha))) * psi ^ 4) / D) ≤
        telescopingTubeTraceConst m Lam := by
    unfold telescopingTubeTraceConst
    change Real.sqrt (1 + K ^ 2) *
        (((1 + alpha) - (beta ^ 4 / ((2 + alpha) * (3 + alpha) * (4 + alpha))) * psi ^ 4) / D) ≤
      (Real.sqrt (1 + K ^ 2) * (1 + alpha)) / D
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (le_of_lt hD_pos)
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)
  linarith [hstep1, hrew, hstep2, hstep3]

/-- **Sharpened Focal-Tube Radial Trace Theorem**:
Let `d₀ > 0` be the focal radius (`ψ(m, Λ, d₀) = 0`, `sin r ≥ 0` on `[0, d₀]`, `ψ > 0` on `[0, d₀)`),
and let `Φ, I_Φ, I_G` be differentiable slice and cumulative integral profiles on `[0, d₀]`
(`I_Φ(0) = 0`, `I_G(0) = 0`, `I_Φ'(r) = Φ(r) ≥ 0`, `I_G'(r) = G(r) ≥ 0`, and
`-Φ'(r) + H_{max}(r) Φ(r) ≤ G(r)` with `H_{max}(r) ≤ ((m + Λ²) sin r) / ψ(r)` on `(0, d₀)`).
Then `Φ(0) ≤ C_{tele}(m, Λ) * I_Φ(d₀) + I_G(d₀)`. -/
theorem sharpened_focal_tube_trace_theorem {m : ℕ} (hm : 2 ≤ m)
    {Lam dzero : ℝ} (hLam : 0 ≤ Lam) (hdzero : 0 ≤ dzero)
    (hpsi_zero : parallelTubeFactor m Lam dzero = 0)
    (hsin_oo : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Real.sin r)
    (hpsi_oo : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < parallelTubeFactor m Lam r)
    (Phi Phi' IPhi IG G : ℝ → ℝ)
    (hPhi_nn : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Phi r)
    (hG_nn : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ G r)
    (hPhi_deriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt Phi (Phi' r) r)
    (hIPhi_deriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt IPhi (Phi r) r)
    (hIG_deriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt IG (G r) r)
    (hIPhi_zero : IPhi 0 = 0) (hIG_zero : IG 0 = 0)
    (hslice_ode : ∀ r ∈ Set.Ioo (0 : ℝ) dzero,
      -Phi' r ≤ G r + ((((m : ℝ) + Lam ^ 2) * Real.sin r) / parallelTubeFactor m Lam r) * Phi r) :
    Phi 0 ≤ telescopingTubeTraceConst m Lam * IPhi dzero + IG dzero := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set K := focalMaxCurv m Lam
  set alpha := tubeRiccatiExponent m Lam
  set beta := tubeTelescopingRate m Lam
  set D := telescopingWeightDenom alpha beta
  have hK_nn : 0 ≤ K := by unfold K focalMaxCurv; exact mul_nonneg (Real.sqrt_nonneg _) hLam
  have halpha_pos : 0 < alpha := by unfold alpha tubeRiccatiExponent; positivity
  have hbeta_nn : 0 ≤ beta := by
    unfold beta tubeTelescopingRate
    exact div_nonneg (mul_nonneg (le_of_lt halpha_pos) hK_nn) (Real.sqrt_nonneg _)
  have hD_pos : 0 < D := by unfold D telescopingWeightDenom; positivity
  let F : ℝ → ℝ := fun r => -Phi r * telescopingTubeCutoff m Lam r
  let F' : ℝ → ℝ := fun r =>
    -Phi' r * telescopingTubeCutoff m Lam r -
      Phi r * (telescopingPolyDeriv alpha beta (parallelTubeFactor m Lam r) *
        (-Real.sin r - K * Real.cos r))
  let R : ℝ → ℝ := fun r => telescopingTubeTraceConst m Lam * IPhi r + IG r
  let R' : ℝ → ℝ := fun r => telescopingTubeTraceConst m Lam * Phi r + G r
  have hF_deriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt F (F' r) r := by
    intro r hr
    have hchi := (telescopingTubeCutoff_hasDerivAt_and_bound hm hLam (r := r)).1
    have hnegPhi := (hPhi_deriv r hr).neg
    have hprod := hnegPhi.mul hchi
    convert hprod using 1
    dsimp [F', K, alpha, beta]
    ring
  have hR_deriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt R (R' r) r := by
    intro r hr
    exact ((hIPhi_deriv r hr).const_mul (telescopingTubeTraceConst m Lam)).add (hIG_deriv r hr)
  have hchi_at_zero : telescopingTubeCutoff m Lam 0 = 1 := by
    unfold telescopingTubeCutoff parallelTubeFactor
    rw [Real.cos_zero, Real.sin_zero, mul_zero, sub_zero]
    unfold telescopingPoly telescopingWeightDenom
    have hD_ne : telescopingWeightDenom alpha beta ≠ 0 := ne_of_gt hD_pos
    change (1 + (beta / (2 + alpha)) * 1 ^ 2 +
      (beta ^ 2 / ((2 + alpha) * (3 + alpha))) * 1 ^ 3 +
      (beta ^ 3 / ((2 + alpha) * (3 + alpha) * (4 + alpha))) * 1 ^ 4) / D = 1
    rw [div_eq_iff (ne_of_gt hD_pos)]
    unfold D telescopingWeightDenom
    ring
  have hchi_at_dzero : telescopingTubeCutoff m Lam dzero = 0 := by
    unfold telescopingTubeCutoff
    rw [hpsi_zero]
    unfold telescopingPoly
    simp
  have hinit : F 0 - F 0 ≤ R 0 := by
    simp [R, hIPhi_zero, hIG_zero]
  -- Compare F(r) - F(0) ≤ R(r) on [0, dzero]!
  let Fshift : ℝ → ℝ := fun r => F r - F 0
  have hFshift_deriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt Fshift (F' r) r :=
    fun r hr => (hF_deriv r hr).sub_const (F 0)
  have hslope_le : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, F' r ≤ R' r := by
    intro r hr
    have hpsi := hpsi_oo r hr
    have hsin := hsin_oo r hr
    set psi := parallelTubeFactor m Lam r
    set phi := Real.sin r + K * Real.cos r
    have hchi_nn : 0 ≤ telescopingTubeCutoff m Lam r := by
      change 0 ≤ telescopingPoly alpha beta psi
      unfold telescopingPoly
      exact div_nonneg (by positivity) (le_of_lt hD_pos)
    have hchi_le_one : telescopingTubeCutoff m Lam r ≤ 1 := by
      -- Since 0 < psi ≤ 1 on (0, dzero): cos r ≤ 1 and K * sin r ≥ 0 ⟹ psi ≤ 1!
      have hpsi_le1 : psi ≤ 1 := by
        dsimp [psi, parallelTubeFactor]
        have hcos : Real.cos r ≤ 1 := Real.cos_le_one r
        have hks : 0 ≤ K * Real.sin r := mul_nonneg hK_nn hsin
        linarith
      change telescopingPoly alpha beta psi ≤ 1
      unfold telescopingPoly
      rw [div_le_iff₀ hD_pos, one_mul]
      unfold D telescopingWeightDenom
      have hp2 : psi ^ 2 ≤ 1 := by nlinarith
      have hp3 : psi ^ 3 ≤ 1 := by nlinarith
      have hp4 : psi ^ 4 ≤ 1 := by nlinarith
      have hc2 : 0 ≤ beta / (2 + alpha) := by positivity
      have hc3 : 0 ≤ beta ^ 2 / ((2 + alpha) * (3 + alpha)) := by positivity
      have hc4 : 0 ≤ beta ^ 3 / ((2 + alpha) * (3 + alpha) * (4 + alpha)) := by positivity
      nlinarith
    have hode_r := hslice_ode r hr
    -- Use the same differential bound for -dchi + chi * ((m + Lam^2) sin r / psi) ≤ C_tele!
    have hpyth : psi ^ 2 + phi ^ 2 = 1 + K ^ 2 := by
      dsimp [psi, phi, parallelTubeFactor]
      nlinarith [Real.sin_sq_add_cos_sq r]
    have hsin_id : (1 + K ^ 2) * Real.sin r = phi - K * psi := by
      dsimp [psi, phi, parallelTubeFactor]
      nlinarith [Real.sin_sq_add_cos_sq r]
    have h1K_pos : 0 < 1 + K ^ 2 := by positivity
    have hphi_le : phi ≤ Real.sqrt (1 + K ^ 2) := by
      calc
        phi ≤ |phi| := le_abs_self _
        _ = Real.sqrt (phi ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ Real.sqrt (1 + K ^ 2) := Real.sqrt_le_sqrt (by nlinarith [hpyth, sq_nonneg psi])
    have hsin_eq : Real.sin r = (phi - K * psi) / (1 + K ^ 2) := by
      rw [eq_div_iff (ne_of_gt h1K_pos)]; linarith [hsin_id]
    have hpsi_ne : psi ≠ 0 := ne_of_gt hpsi
    have h1K_ne : 1 + K ^ 2 ≠ 0 := ne_of_gt h1K_pos
    have hrew :
        telescopingPolyDeriv alpha beta psi * phi +
            telescopingPoly alpha beta psi * ((((m : ℝ) + Lam ^ 2) * Real.sin r) / psi) =
          (telescopingPolyDeriv alpha beta psi + alpha * (telescopingPoly alpha beta psi / psi)) * phi -
            alpha * K * telescopingPoly alpha beta psi := by
      rw [hsin_eq]
      have halpha_def : ((m : ℝ) + Lam ^ 2) / (1 + K ^ 2) = alpha := rfl
      calc
        telescopingPolyDeriv alpha beta psi * phi +
            telescopingPoly alpha beta psi *
              ((((m : ℝ) + Lam ^ 2) * ((phi - K * psi) / (1 + K ^ 2))) / psi)
          = telescopingPolyDeriv alpha beta psi * phi +
              (((m : ℝ) + Lam ^ 2) / (1 + K ^ 2)) *
                (telescopingPoly alpha beta psi * ((phi - K * psi) / psi)) := by
              field_simp [hpsi_ne, h1K_ne]
        _ = (telescopingPolyDeriv alpha beta psi + alpha * (telescopingPoly alpha beta psi / psi)) * phi -
              alpha * K * telescopingPoly alpha beta psi := by
              rw [halpha_def]; field_simp [hpsi_ne]; ring
    have hpd_nn : 0 ≤ telescopingPolyDeriv alpha beta psi := by
      unfold telescopingPolyDeriv; exact div_nonneg (by positivity) (le_of_lt hD_pos)
    have hderiv_nn :
        0 ≤ telescopingPolyDeriv alpha beta psi + alpha * (telescopingPoly alpha beta psi / psi) :=
      add_nonneg hpd_nn (mul_nonneg (le_of_lt halpha_pos) (div_nonneg hchi_nn (le_of_lt hpsi)))
    have hsqrt_pos : 0 < Real.sqrt (1 + K ^ 2) := Real.sqrt_pos.mpr h1K_pos
    have hbeta_mul : Real.sqrt (1 + K ^ 2) * beta = alpha * K := by
      unfold beta tubeTelescopingRate
      exact mul_div_cancel₀ (alpha * K) (ne_of_gt hsqrt_pos)
    have hode_poly := telescopingPoly_ode_identity (alpha := alpha) (beta := beta) (psi := psi)
      (by linarith) (by linarith) (by linarith) (ne_of_gt hD_pos) hpsi_ne
    have hrem_nn : 0 ≤ (beta ^ 4 / ((2 + alpha) * (3 + alpha) * (4 + alpha))) * psi ^ 4 := by
      positivity
    have hcoeff_le :
        -(telescopingPolyDeriv alpha beta psi * (-Real.sin r - K * Real.cos r)) +
            telescopingTubeCutoff m Lam r *
              ((((m : ℝ) + Lam ^ 2) * Real.sin r) / psi) ≤
          telescopingTubeTraceConst m Lam := by
      have hneg : -(telescopingPolyDeriv alpha beta psi * (-Real.sin r - K * Real.cos r)) =
          telescopingPolyDeriv alpha beta psi * phi := by dsimp [phi]; ring
      rw [hneg]
      change telescopingPolyDeriv alpha beta psi * phi +
          telescopingPoly alpha beta psi * ((((m : ℝ) + Lam ^ 2) * Real.sin r) / psi) ≤ _
      rw [hrew]
      have h2 := mul_le_mul_of_nonneg_left hphi_le hderiv_nn
      have h3 :
          (telescopingPolyDeriv alpha beta psi + alpha * (telescopingPoly alpha beta psi / psi)) * phi -
              alpha * K * telescopingPoly alpha beta psi ≤
            Real.sqrt (1 + K ^ 2) *
              (telescopingPolyDeriv alpha beta psi +
                alpha * (telescopingPoly alpha beta psi / psi) -
                beta * telescopingPoly alpha beta psi) := by
        linarith [h2, congrArg (· * telescopingPoly alpha beta psi) hbeta_mul]
      rw [hode_poly] at h3
      have h4 :
          Real.sqrt (1 + K ^ 2) *
              (((1 + alpha) - (beta ^ 4 / ((2 + alpha) * (3 + alpha) * (4 + alpha))) * psi ^ 4) / D) ≤
            telescopingTubeTraceConst m Lam := by
        unfold telescopingTubeTraceConst
        change _ ≤ (Real.sqrt (1 + K ^ 2) * (1 + alpha)) / D
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (Real.sqrt_nonneg _)) (le_of_lt hD_pos)
      linarith
    have hGr_nn : 0 ≤ G r := hG_nn r hr
    have hPhir_nn : 0 ≤ Phi r := hPhi_nn r hr
    have hmul_ode := mul_le_mul_of_nonneg_right hode_r hchi_nn
    have hmul_coeff := mul_le_mul_of_nonneg_left hcoeff_le hPhir_nn
    have hG_chi : G r * telescopingTubeCutoff m Lam r ≤ G r := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hchi_le_one hGr_nn
    calc
      F' r = (-Phi' r) * telescopingTubeCutoff m Lam r -
          Phi r * (telescopingPolyDeriv alpha beta psi * (-Real.sin r - K * Real.cos r)) := rfl
      _ ≤ (G r + ((((m : ℝ) + Lam ^ 2) * Real.sin r) / psi) * Phi r) *
            telescopingTubeCutoff m Lam r -
          Phi r * (telescopingPolyDeriv alpha beta psi * (-Real.sin r - K * Real.cos r)) :=
          sub_le_sub_right hmul_ode _
      _ = G r * telescopingTubeCutoff m Lam r +
          Phi r * (-(telescopingPolyDeriv alpha beta psi * (-Real.sin r - K * Real.cos r)) +
            telescopingTubeCutoff m Lam r * ((((m : ℝ) + Lam ^ 2) * Real.sin r) / psi)) := by
          ring
      _ ≤ G r + Phi r * telescopingTubeTraceConst m Lam :=
          add_le_add hG_chi hmul_coeff
      _ = R' r := by dsimp [R']; ring
  have hend := le_of_hasDerivAt_le_on_Icc hdzero hFshift_deriv hR_deriv hinit hslope_le
  have hend_eq : Fshift dzero = Phi 0 := by
    dsimp [Fshift, F]
    rw [hchi_at_dzero, hchi_at_zero]
    ring
  rw [hend_eq] at hend
  exact hend

/-- **Universal Focal-Radius Reciprocal Lower Bound (`1 ≤ C_{tele}(m, Λ) * d₀`)**:
Applying `sharpened_focal_tube_trace_theorem` to the constant profile `Φ ≡ 1`, `G ≡ 0` immediately
yields `1 ≤ C_{tele}(m, Λ) * d₀` (hence `0 < d₀`, `0 < C_{tele}(m, Λ)`, and
`1 / C_{tele}(m, Λ) ≤ d₀`) without any transcendental `arctan` approximation. -/
theorem one_le_telescopingTubeTraceConst_mul_focalRadius {m : ℕ} (hm : 2 ≤ m)
    {Lam dzero : ℝ} (hLam : 0 ≤ Lam) (hdzero : 0 ≤ dzero)
    (hpsi_zero : parallelTubeFactor m Lam dzero = 0)
    (hsin_oo : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Real.sin r)
    (hpsi_oo : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < parallelTubeFactor m Lam r) :
    1 ≤ telescopingTubeTraceConst m Lam * dzero := by
  have h := sharpened_focal_tube_trace_theorem hm hLam hdzero hpsi_zero hsin_oo hpsi_oo
    (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) (fun r => r) (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ))
    (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    (fun r _ => hasDerivAt_const r (1 : ℝ))
    (fun r _ => hasDerivAt_id r)
    (fun r _ => hasDerivAt_const r (0 : ℝ))
    rfl rfl
    (fun r hr => by
      have hsin := hsin_oo r hr
      have hpsi := hpsi_oo r hr
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hterm_nn :
          0 ≤ ((((m : ℝ) + Lam ^ 2) * Real.sin r) / parallelTubeFactor m Lam r) * 1 := by
        rw [mul_one]
        exact div_nonneg (mul_nonneg (by positivity) hsin) (le_of_lt hpsi)
      linarith)
  linarith

/-- Sharp dimension-only linear slope `c_{tele}^⋆(m) = 90 / (30 + 15 r_m + 6 r_m² + 2 r_m³)`
where `r_m = √((m - 1) / m)`, attained with exact equality by `C_{tele}(m, Λ) / Λ` at the Simons
threshold `Λ = √m`. -/
noncomputable def sharpTelescopingSlope (m : ℕ) : ℝ :=
  let rm := Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
  90 / (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3)

/-- **Exact Dimension-Only Envelope for `C_{tele}(m, Λ)`**:
For every `m ≥ 2` and every `Λ ≥ √m` (`0 ≤ Λ`, `m ≤ Λ²`),
`C_{tele}(m, Λ) ≤ sharpTelescopingSlope m * Λ`, with equality at `Λ = √m`. -/
theorem telescopingTubeTraceConst_le_sharpTelescopingSlope {m : ℕ} (hm : 2 ≤ m)
    {Lam : ℝ} (hLam : 0 ≤ Lam) (hsimons : (m : ℝ) ≤ Lam ^ 2) :
    telescopingTubeTraceConst m Lam ≤ sharpTelescopingSlope m * Lam := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm1 : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hLam_pos : 0 < Lam := by nlinarith
  set rm := Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
  set K := focalMaxCurv m Lam
  set S := Real.sqrt (1 + K ^ 2)
  set alpha := tubeRiccatiExponent m Lam
  set beta := tubeTelescopingRate m Lam
  have hrm_nn : 0 ≤ rm := Real.sqrt_nonneg _
  have hfrac_nn : 0 ≤ ((m : ℝ) - 1) / (m : ℝ) := div_nonneg (by linarith) (le_of_lt hm_pos)
  have hrm_sq : rm ^ 2 = ((m : ℝ) - 1) / (m : ℝ) := Real.sq_sqrt hfrac_nn
  have hrm_le_one : rm ≤ 1 := by
    have hsq_le : rm ^ 2 ≤ 1 := by
      rw [hrm_sq, div_le_iff₀ hm_pos]
      linarith
    nlinarith
  -- Step 1: S ≤ Lam (since 1 + K^2 ≤ Lam^2 for Lam^2 ≥ m).
  have hS_pos : 0 < S := Real.sqrt_pos.mpr (by positivity)
  have hS_le_Lam : S ≤ Lam := by
    have h1K_le : 1 + K ^ 2 ≤ Lam ^ 2 := by
      have hK2 : K ^ 2 = (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 := focalMaxCurv_sq hm1 Lam
      rw [hK2]
      have hdiff : Lam ^ 2 - (1 + (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2) =
          (Lam ^ 2 - (m : ℝ)) / (m : ℝ) := by
        field_simp [ne_of_gt hm_pos]
        ring
      have hnn : 0 ≤ (Lam ^ 2 - (m : ℝ)) / (m : ℝ) :=
        div_nonneg (by linarith) (le_of_lt hm_pos)
      linarith
    calc
      S ≤ Real.sqrt (Lam ^ 2) := Real.sqrt_le_sqrt h1K_le
      _ = Lam := Real.sqrt_sq hLam
  -- Step 2: 0 < alpha ≤ 2 and alpha * rm ≤ beta.
  have h1K_pos : 0 < 1 + K ^ 2 := by positivity
  have halpha_pos : 0 < alpha := by
    unfold alpha tubeRiccatiExponent
    positivity
  have halpha_le_two : alpha ≤ 2 := by
    unfold alpha tubeRiccatiExponent
    rw [div_le_iff₀ h1K_pos]
    have hK2 : K ^ 2 = (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 := focalMaxCurv_sq hm1 Lam
    rw [hK2]
    have hdiff :
        2 * (1 + (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2) - ((m : ℝ) + Lam ^ 2) =
          (((m : ℝ) - 2) * (Lam ^ 2 - (m : ℝ))) / (m : ℝ) := by
      field_simp [ne_of_gt hm_pos]
      ring
    have hnn : 0 ≤ (((m : ℝ) - 2) * (Lam ^ 2 - (m : ℝ))) / (m : ℝ) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hm_pos)
    linarith
  have hbeta_ge : alpha * rm ≤ beta := by
    unfold beta tubeTelescopingRate
    change alpha * rm ≤ alpha * K / S
    rw [le_div_iff₀ hS_pos]
    have hK_def : K = rm * Lam := rfl
    rw [hK_def]
    have hmul := mul_le_mul_of_nonneg_left hS_le_Lam (mul_nonneg (le_of_lt halpha_pos) hrm_nn)
    linarith
  -- Step 3: telescopingWeightDenom alpha (alpha * rm) ≤ telescopingWeightDenom alpha beta.
  have har_nn : 0 ≤ alpha * rm := mul_nonneg (le_of_lt halpha_pos) hrm_nn
  have hD_ar_pos : 0 < telescopingWeightDenom alpha (alpha * rm) := by
    unfold telescopingWeightDenom
    positivity
  have hD_ge : telescopingWeightDenom alpha (alpha * rm) ≤ telescopingWeightDenom alpha beta := by
    unfold telescopingWeightDenom
    have h1 : (alpha * rm) / (2 + alpha) ≤ beta / (2 + alpha) :=
      div_le_div_of_nonneg_right hbeta_ge (by linarith)
    have hsq : (alpha * rm) ^ 2 ≤ beta ^ 2 := by nlinarith
    have h2 : (alpha * rm) ^ 2 / ((2 + alpha) * (3 + alpha)) ≤
        beta ^ 2 / ((2 + alpha) * (3 + alpha)) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have hcub : (alpha * rm) ^ 3 ≤ beta ^ 3 := by
      calc
        (alpha * rm) ^ 3 = (alpha * rm) ^ 2 * (alpha * rm) := by ring
        _ ≤ beta ^ 2 * beta :=
          mul_le_mul hsq hbeta_ge har_nn (sq_nonneg beta)
        _ = beta ^ 3 := by ring
    have h3 : (alpha * rm) ^ 3 / ((2 + alpha) * (3 + alpha) * (4 + alpha)) ≤
        beta ^ 3 / ((2 + alpha) * (3 + alpha) * (4 + alpha)) :=
      div_le_div_of_nonneg_right hcub (by positivity)
    linarith
  -- Step 4: (1 + alpha) / telescopingWeightDenom alpha (alpha * rm) ≤ sharpTelescopingSlope m.
  have hden_rm_pos : 0 < 30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3 := by positivity
  have hratio_le :
      (1 + alpha) / telescopingWeightDenom alpha (alpha * rm) ≤ sharpTelescopingSlope m := by
    change (1 + alpha) / telescopingWeightDenom alpha (alpha * rm) ≤
      90 / (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3)
    rw [div_le_div_iff₀ hD_ar_pos hden_rm_pos]
    have ha2 : 0 < 2 + alpha := by linarith
    have ha3 : 0 < 3 + alpha := by linarith
    have ha4 : 0 < 4 + alpha := by linarith
    have ha234 : 0 < (2 + alpha) * (3 + alpha) * (4 + alpha) := by positivity
    have hpoly_id :
        (90 * telescopingWeightDenom alpha (alpha * rm) -
            (1 + alpha) * (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3)) *
          ((2 + alpha) * (3 + alpha) * (4 + alpha)) =
        (2 - alpha) *
          ((720 - 180 * rm - 72 * rm ^ 2 - 24 * rm ^ 3) +
            alpha * (780 + 75 * rm - 186 * rm ^ 2 - 62 * rm ^ 3) +
            alpha ^ 2 * (270 + 90 * rm - 18 * rm ^ 2 - 66 * rm ^ 3) +
            alpha ^ 3 * (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3)) := by
      unfold telescopingWeightDenom
      field_simp [ne_of_gt ha2, ne_of_gt ha3, ne_of_gt ha4]
      ring
    have hrm2_le : rm ^ 2 ≤ 1 := by nlinarith
    have hrm3_le : rm ^ 3 ≤ 1 := by
      calc
        rm ^ 3 = rm ^ 2 * rm := by ring
        _ ≤ 1 * 1 := mul_le_mul hrm2_le hrm_le_one hrm_nn (by norm_num)
        _ = 1 := one_mul 1
    have hc0 : 0 ≤ 720 - 180 * rm - 72 * rm ^ 2 - 24 * rm ^ 3 := by linarith
    have hc1 : 0 ≤ 780 + 75 * rm - 186 * rm ^ 2 - 62 * rm ^ 3 := by linarith
    have hc2 : 0 ≤ 270 + 90 * rm - 18 * rm ^ 2 - 66 * rm ^ 3 := by linarith
    have hc3 : 0 ≤ 30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3 := le_of_lt hden_rm_pos
    have hrhs_nn :
        0 ≤ (2 - alpha) *
          ((720 - 180 * rm - 72 * rm ^ 2 - 24 * rm ^ 3) +
            alpha * (780 + 75 * rm - 186 * rm ^ 2 - 62 * rm ^ 3) +
            alpha ^ 2 * (270 + 90 * rm - 18 * rm ^ 2 - 66 * rm ^ 3) +
            alpha ^ 3 * (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3)) := by
      refine mul_nonneg (by linarith) ?_
      have t1 : 0 ≤ alpha * (780 + 75 * rm - 186 * rm ^ 2 - 62 * rm ^ 3) :=
        mul_nonneg (le_of_lt halpha_pos) hc1
      have t2 : 0 ≤ alpha ^ 2 * (270 + 90 * rm - 18 * rm ^ 2 - 66 * rm ^ 3) :=
        mul_nonneg (sq_nonneg alpha) hc2
      have t3 : 0 ≤ alpha ^ 3 * (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3) :=
        mul_nonneg (by positivity) hc3
      linarith
    rw [← hpoly_id] at hrhs_nn
    have hdiff_nn :
        0 ≤ 90 * telescopingWeightDenom alpha (alpha * rm) -
          (1 + alpha) * (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3) := by
      by_contra hneg
      have hprod_neg :
          (90 * telescopingWeightDenom alpha (alpha * rm) -
              (1 + alpha) * (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3)) *
            ((2 + alpha) * (3 + alpha) * (4 + alpha)) < 0 :=
        mul_neg_of_neg_of_pos (lt_of_not_ge hneg) ha234
      linarith
    linarith
  -- Step 5: Combine S ≤ Lam, D(alpha, alpha*rm) ≤ D(alpha, beta), and hratio_le!
  calc
    telescopingTubeTraceConst m Lam
      = S * ((1 + alpha) / telescopingWeightDenom alpha beta) := by
          unfold telescopingTubeTraceConst
          change (S * (1 + alpha)) / telescopingWeightDenom alpha beta = _
          ring
    _ ≤ S * ((1 + alpha) / telescopingWeightDenom alpha (alpha * rm)) := by
          refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hS_pos)
          exact div_le_div_of_nonneg_left (by linarith) hD_ar_pos hD_ge
    _ ≤ Lam * sharpTelescopingSlope m := by
          refine mul_le_mul hS_le_Lam hratio_le ?_ hLam
          exact div_nonneg (by linarith) (le_of_lt hD_ar_pos)
    _ = sharpTelescopingSlope m * Lam := mul_comm _ _

/-- **Quantitative `45 / 53` Factor Improvement Over Zhao's Trace Constant**:
For every `m ≥ 2` and `Λ > 0`,
`sharpTelescopingSlope m * Λ < (45 / 53) * zhaoTubeTraceConst m Λ`. -/
theorem sharpTelescopingSlope_lt_zhaoTubeTraceConst {m : ℕ} (hm : 2 ≤ m)
    {Lam : ℝ} (hLam : 0 < Lam) :
    sharpTelescopingSlope m * Lam < (45 / 53 : ℝ) * zhaoTubeTraceConst m Lam := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set rm := Real.sqrt (((m : ℝ) - 1) / (m : ℝ))
  have hrm_pos : 0 < rm := Real.sqrt_pos.mpr (div_pos hm1_pos hm_pos)
  have hrm_sq : rm ^ 2 = ((m : ℝ) - 1) / (m : ℝ) :=
    Real.sq_sqrt (le_of_lt (div_pos hm1_pos hm_pos))
  have hrm_lt_one : rm < 1 := by
    have hsq_lt : rm ^ 2 < 1 := by
      rw [hrm_sq, div_lt_iff₀ hm_pos]
      linarith
    nlinarith
  have hrm_inv : Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) * rm = 1 := by
    dsimp [rm]
    rw [← Real.sqrt_mul (le_of_lt (div_pos hm_pos hm1_pos))]
    have hcancel : ((m : ℝ) / ((m : ℝ) - 1)) * (((m : ℝ) - 1) / (m : ℝ)) = 1 := by
      field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
    rw [hcancel, Real.sqrt_one]
  have hzhao_eq : zhaoTubeTraceConst m Lam = (2 / rm) * Lam := by
    unfold zhaoTubeTraceConst
    have hdiv : Real.sqrt ((m : ℝ) / ((m : ℝ) - 1)) = 1 / rm := by
      rw [eq_div_iff (ne_of_gt hrm_pos)]
      exact hrm_inv
    rw [hdiv]
    ring
  rw [hzhao_eq]
  have hden_pos : 0 < 30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3 := by positivity
  suffices hslope : sharpTelescopingSlope m < (45 / 53 : ℝ) * (2 / rm) by
    calc
      sharpTelescopingSlope m * Lam < ((45 / 53 : ℝ) * (2 / rm)) * Lam :=
        mul_lt_mul_of_pos_right hslope hLam
      _ = (45 / 53 : ℝ) * ((2 / rm) * Lam) := by ring
  change 90 / (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3) < (45 / 53 : ℝ) * (2 / rm)
  have hrhs_eq : (45 / 53 : ℝ) * (2 / rm) = 90 / (53 * rm) := by ring
  rw [hrhs_eq, div_lt_div_iff₀ hden_pos (by positivity)]
  have hfac :
      90 * (30 + 15 * rm + 6 * rm ^ 2 + 2 * rm ^ 3) - 90 * (53 * rm) =
        90 * (1 - rm) * (30 - 8 * rm - 2 * rm ^ 2) := by
    ring
  have hrm2_lt : rm ^ 2 < 1 := by nlinarith
  have hquad_pos : 0 < 30 - 8 * rm - 2 * rm ^ 2 := by linarith
  have hdiff_pos : 0 < 90 * (1 - rm) * (30 - 8 * rm - 2 * rm ^ 2) :=
    mul_pos (mul_pos (by norm_num) (by linarith)) hquad_pos
  linarith

/-- **Universal Strict Improvement Over Zhao (2026) Proposition 2.2**:
For every dimension `m ≥ 2` and every `Λ ≥ √m` (`0 ≤ Λ`, `m ≤ Λ²`),
`0 < C_{tele}(m, Λ) < (45 / 53) * zhaoTubeTraceConst m Λ < zhaoTubeTraceConst m Λ`. -/
theorem telescopingTubeTraceConst_lt_zhaoTubeTraceConst {m : ℕ} (hm : 2 ≤ m)
    {Lam : ℝ} (hLam : 0 ≤ Lam) (hsimons : (m : ℝ) ≤ Lam ^ 2) :
    0 < telescopingTubeTraceConst m Lam ∧
    telescopingTubeTraceConst m Lam < (45 / 53 : ℝ) * zhaoTubeTraceConst m Lam ∧
    telescopingTubeTraceConst m Lam < zhaoTubeTraceConst m Lam := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hLam_pos : 0 < Lam := by nlinarith
  have hpos : 0 < telescopingTubeTraceConst m Lam := by
    unfold telescopingTubeTraceConst
    have hK_nn : 0 ≤ focalMaxCurv m Lam := by
      unfold focalMaxCurv; exact mul_nonneg (Real.sqrt_nonneg _) hLam
    have ha_pos : 0 < tubeRiccatiExponent m Lam := by
      unfold tubeRiccatiExponent; positivity
    have hb_nn : 0 ≤ tubeTelescopingRate m Lam := by
      unfold tubeTelescopingRate
      exact div_nonneg (mul_nonneg (le_of_lt ha_pos) hK_nn) (Real.sqrt_nonneg _)
    have hD_pos : 0 < telescopingWeightDenom (tubeRiccatiExponent m Lam) (tubeTelescopingRate m Lam) := by
      unfold telescopingWeightDenom; positivity
    exact div_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)) hD_pos
  have hle := telescopingTubeTraceConst_le_sharpTelescopingSlope hm hLam hsimons
  have hlt := sharpTelescopingSlope_lt_zhaoTubeTraceConst hm hLam_pos
  have h45 : telescopingTubeTraceConst m Lam < (45 / 53 : ℝ) * zhaoTubeTraceConst m Lam :=
    lt_of_le_of_lt hle hlt
  have hzhao_pos : 0 < zhaoTubeTraceConst m Lam := by
    unfold zhaoTubeTraceConst
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (div_pos (by linarith) (by linarith)))) hLam_pos
  refine ⟨hpos, h45, ?_⟩
  linarith

/-! ## Section: Sharpened Second-Order Reilly-Bochner-Kato-Riccati Bounds & `O(m² / Λ²)` Barrier -/

/-- Structural interface for second-order Reilly-Bochner-Kato focal-tube energy profiles on the
nodal domain `M₁ ⊂ S^{m+1}` bounded by an embedded minimal hypersurface `Σ^m` (`arXiv:2606.10962v2`,
Section 2, upgraded with the ambient `(m + 1)`-dimensional two-jet harmonic Kato factor
`m / (m + 1)` from `traceFreeSymm_matVec_normSq_bound`). -/
structure SecondOrderReillyTubeModel (m : ℕ) where
  /-- First nonzero Laplace-Beltrami eigenvalue `λ₁(Σ^m)`. -/
  lamOne : ℝ
  /-- Focal-tube horizon `τ > 0` on which parallel hypersurfaces `Σ^t` are smooth. -/
  tau : ℝ
  /-- Remaining Dirichlet energy `η(t) = ∫_{M^t} |∇u|²` on the inner parallel domain `M^t`. -/
  eta : ℝ → ℝ
  /-- Derivative `η'(t) = -∫_{Σ^t} |∇u|² ≤ 0`. -/
  etaDeriv : ℝ → ℝ
  /-- Cumulative boundary-shell Hessian energy `H_{hess}(t) = ∫_{M₁ \ M^t} |∇²u|²`. -/
  hessShell : ℝ → ℝ
  /-- Derivative `H'_{hess}(t) = ∫_{Σ^t} |∇²u|² ≥ 0`. -/
  hessShellDeriv : ℝ → ℝ
  hDim : 2 ≤ m
  hTauPos : 0 < tau
  hEtaZeroPos : 0 < eta 0
  hEtaNonneg : ∀ t ∈ Set.Icc (0 : ℝ) tau, 0 ≤ eta t
  hEtaDerivNonpos : ∀ t ∈ Set.Icc (0 : ℝ) tau, etaDeriv t ≤ 0
  hEtaHasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) tau, HasDerivAt eta (etaDeriv t) t
  hHessZero : hessShell 0 = 0
  hHessDerivNonneg : ∀ t ∈ Set.Icc (0 : ℝ) tau, 0 ≤ hessShellDeriv t
  hHessHasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) tau, HasDerivAt hessShell (hessShellDeriv t) t
  /-- Slicewise divergence + `(m + 1)`-dimensional harmonic two-jet Kato inequality
  (`traceFreeSymm_matVec_normSq_bound` with `d = m + 1`):
  `m * (m + 1) * η(t)² ≤ H'_{hess}(t) * (-η'(t))` on `[0, τ]`. -/
  hSliceKato : ∀ t ∈ Set.Icc (0 : ℝ) tau,
    (m : ℝ) * ((m : ℝ) + 1) * (eta t) ^ 2 ≤ hessShellDeriv t * (-etaDeriv t)
  /-- Reilly inequality on `M₁ ⊂ S^{m+1}` (`∂M₁ = Σ^m` minimal, `u|_{Σ} = f` with `Δ_Σ f + λ₁ f = 0`):
  `H_{hess}(s) ≤ (2 * λ₁ - m) * η(0)` for every `s ∈ [0, τ]`. -/
  hReilly : ∀ s ∈ Set.Icc (0 : ℝ) tau,
    hessShell s ≤ (2 * lamOne - (m : ℝ)) * eta 0

/-- **Master Second-Order Slicewise Kato Eigenvalue Bound**:
In any `SecondOrderReillyTubeModel m`, if `0 < M`, `1 / M ≤ τ`, and `-η'(t) ≤ M * η(0)` on
`[0, 1 / M]`, then:
1. `H_{hess}(1 / M) ≥ (m * (m + 1) / (3 * M²)) * η(0)` (improving integrated coarea
   Cauchy-Schwarz `8 / 27` to the variationally sharp `1 / 3 = 9 / 27` alongside `m² → m(m + 1)`),
2. `λ₁ ≥ m / 2 + m * (m + 1) / (6 * M²)`. -/
theorem secondOrder_general_slope_eigenvalue_bound {m : ℕ}
    (mdl : SecondOrderReillyTubeModel m) {M : ℝ}
    (hM_pos : 0 < M) (hMinv_le : 1 / M ≤ mdl.tau)
    (hslope : ∀ t ∈ Set.Icc (0 : ℝ) (1 / M), -mdl.etaDeriv t ≤ M * mdl.eta 0) :
    ((m : ℝ) * ((m : ℝ) + 1) / (3 * M ^ 2)) * mdl.eta 0 ≤ mdl.hessShell (1 / M) ∧
    (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1)) / (6 * M ^ 2) ≤ mdl.lamOne := by
  set s₀ := 1 / M
  have hs₀_pos : 0 < s₀ := one_div_pos.mpr hM_pos
  have hs₀_sub : ∀ t ∈ Set.Icc (0 : ℝ) s₀, t ∈ Set.Icc (0 : ℝ) mdl.tau :=
    fun t ht => ⟨ht.1, le_trans ht.2 hMinv_le⟩
  -- Step 1: Lower bound η(t) ≥ (1 - M * t) * η(0) for all t ∈ [0, 1 / M].
  have heta_lower : ∀ t ∈ Set.Icc (0 : ℝ) s₀, (1 - M * t) * mdl.eta 0 ≤ mdl.eta t := by
    intro t ht
    let L : ℝ → ℝ := fun u => (1 - M * u) * mdl.eta 0
    let L' : ℝ → ℝ := fun _ => -M * mdl.eta 0
    have hL_deriv : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt L (L' u) u := by
      intro u _
      have h1 : HasDerivAt (fun v : ℝ => 1 - M * v) (-M) u :=
        ((hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id' u).const_mul M)).congr_deriv (by ring)
      exact h1.mul_const (mdl.eta 0)
    have heta_d : ∀ u ∈ Set.Icc (0 : ℝ) t, HasDerivAt mdl.eta (mdl.etaDeriv u) u :=
      fun u hu => mdl.hEtaHasDeriv u (hs₀_sub u ⟨hu.1, le_trans hu.2 ht.2⟩)
    refine le_of_hasDerivAt_le_on_Icc ht.1 hL_deriv heta_d (by simp [L]) ?_
    intro u hu
    have hsu := hslope u ⟨le_of_lt hu.1, le_trans (le_of_lt hu.2) ht.2⟩
    dsimp [L']
    linarith
  -- Step 2: Integrate H'_{hess}(t) ≥ (m(m+1)/M) * (1 - M * t)^2 * η(0) on [0, 1 / M].
  let P : ℝ → ℝ := fun t =>
    (((m : ℝ) * ((m : ℝ) + 1)) / (3 * M ^ 2)) * mdl.eta 0 * (1 - (1 - M * t) ^ 3)
  let P' : ℝ → ℝ := fun t =>
    (((m : ℝ) * ((m : ℝ) + 1)) / M) * mdl.eta 0 * (1 - M * t) ^ 2
  have hP_deriv : ∀ t ∈ Set.Icc (0 : ℝ) s₀, HasDerivAt P (P' t) t := by
    intro t _
    have hlin : HasDerivAt (fun v : ℝ => 1 - M * v) (-M) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).const_mul M)).congr_deriv (by ring)
    have hcub : HasDerivAt (fun v : ℝ => (1 - M * v) ^ 3) ((3 : ℕ) * (1 - M * t) ^ (3 - 1) * (-M)) t :=
      hlin.pow 3
    have hsub : HasDerivAt (fun v : ℝ => 1 - (1 - M * v) ^ 3) (3 * M * (1 - M * t) ^ 2) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub hcub).congr_deriv (by simp only [Nat.reduceSub, Nat.cast_ofNat]; ring)
    exact (hsub.const_mul ((((m : ℝ) * ((m : ℝ) + 1)) / (3 * M ^ 2)) * mdl.eta 0)).congr_deriv (by
      dsimp [P']
      have hM_ne : M ≠ 0 := ne_of_gt hM_pos
      field_simp [hM_ne])
  have hH_deriv : ∀ t ∈ Set.Icc (0 : ℝ) s₀, HasDerivAt mdl.hessShell (mdl.hessShellDeriv t) t :=
    fun t ht => mdl.hHessHasDeriv t (hs₀_sub t ht)
  have hP_le_H : P s₀ ≤ mdl.hessShell s₀ := by
    refine le_of_hasDerivAt_le_on_Icc (le_of_lt hs₀_pos) hP_deriv hH_deriv ?_ ?_
    · simp [P, mdl.hHessZero]
    · intro t ht
      have ht_cc : t ∈ Set.Icc (0 : ℝ) s₀ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      have hkato := mdl.hSliceKato t (hs₀_sub t ht_cc)
      have hlow := heta_lower t ht_cc
      have hsl := hslope t ht_cc
      have h1Mt_nn : 0 ≤ 1 - M * t := by
        have hMt : M * t ≤ M * s₀ := mul_le_mul_of_nonneg_left ht_cc.2 (le_of_lt hM_pos)
        have hMs₀ : M * s₀ = 1 := mul_one_div_cancel (ne_of_gt hM_pos)
        linarith
      have hlow_nn : 0 ≤ (1 - M * t) * mdl.eta 0 :=
        mul_nonneg h1Mt_nn (le_of_lt mdl.hEtaZeroPos)
      have hsq_le : ((1 - M * t) * mdl.eta 0) ^ 2 ≤ (mdl.eta t) ^ 2 := by
        nlinarith [mdl.hEtaNonneg t (hs₀_sub t ht_cc)]
      have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast mdl.hDim
      have hmm1_nn : 0 ≤ (m : ℝ) * ((m : ℝ) + 1) := by positivity
      have hHd_nn : 0 ≤ mdl.hessShellDeriv t := mdl.hHessDerivNonneg t (hs₀_sub t ht_cc)
      have hprod_le :
          (m : ℝ) * ((m : ℝ) + 1) * ((1 - M * t) * mdl.eta 0) ^ 2 ≤
            mdl.hessShellDeriv t * (M * mdl.eta 0) := by
        calc
          (m : ℝ) * ((m : ℝ) + 1) * ((1 - M * t) * mdl.eta 0) ^ 2
            ≤ (m : ℝ) * ((m : ℝ) + 1) * (mdl.eta t) ^ 2 :=
              mul_le_mul_of_nonneg_left hsq_le hmm1_nn
          _ ≤ mdl.hessShellDeriv t * (-mdl.etaDeriv t) := hkato
          _ ≤ mdl.hessShellDeriv t * (M * mdl.eta 0) :=
              mul_le_mul_of_nonneg_left hsl hHd_nn
      have hMeta_pos : 0 < M * mdl.eta 0 := mul_pos hM_pos mdl.hEtaZeroPos
      dsimp [P']
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
      have hrew :
          (m : ℝ) * ((m : ℝ) + 1) * mdl.eta 0 * (1 - M * t) ^ 2 / M =
            ((m : ℝ) * ((m : ℝ) + 1) * ((1 - M * t) * mdl.eta 0) ^ 2) / (M * mdl.eta 0) := by
        have hM_ne : M ≠ 0 := ne_of_gt hM_pos
        have heta_ne : mdl.eta 0 ≠ 0 := ne_of_gt mdl.hEtaZeroPos
        field_simp [hM_ne, heta_ne]
      rw [hrew, div_le_iff₀ hMeta_pos]
      exact hprod_le
  have hPs₀_eq : P s₀ = (((m : ℝ) * ((m : ℝ) + 1)) / (3 * M ^ 2)) * mdl.eta 0 := by
    dsimp [P, s₀]
    have hMs₀ : M * (1 / M) = 1 := mul_one_div_cancel (ne_of_gt hM_pos)
    rw [hMs₀]
    ring
  rw [hPs₀_eq] at hP_le_H
  refine ⟨hP_le_H, ?_⟩
  have hreilly := mdl.hReilly s₀ ⟨le_of_lt hs₀_pos, hMinv_le⟩
  have hcomb : (((m : ℝ) * ((m : ℝ) + 1)) / (3 * M ^ 2)) * mdl.eta 0 ≤
      (2 * mdl.lamOne - (m : ℝ)) * mdl.eta 0 := le_trans hP_le_H hreilly
  have hdiv : ((m : ℝ) * ((m : ℝ) + 1)) / (3 * M ^ 2) ≤ 2 * mdl.lamOne - (m : ℝ) :=
    le_of_mul_le_mul_right hcomb mdl.hEtaZeroPos
  have hhalf :
      ((m : ℝ) * ((m : ℝ) + 1)) / (6 * M ^ 2) =
        (((m : ℝ) * ((m : ℝ) + 1)) / (3 * M ^ 2)) / 2 := by
    ring
  linarith

/-- J. Yu's June 2026 second-order lower bound (`arXiv:2606.10962v2`, Theorem 1.2):
`m / 2 + m² / (27 * (√(Λ² + 2 m) + Λ)²)`. -/
noncomputable def yuSecondOrderLowerBound (m : ℕ) (Lam : ℝ) : ℝ :=
  (m : ℝ) / 2 + (m : ℝ) ^ 2 / (27 * (Real.sqrt (Lam ^ 2 + 2 * (m : ℝ)) + Lam) ^ 2)

/-- Sharpened constant-tube second-order harmonic-Kato lower bound:
`m / 2 + m * (m + 1) / (24 * (√(Λ² + 2 λ₁) + Λ)²)`. -/
noncomputable def sharpenedSecondOrderConstantTubeBound (m : ℕ) (Lam lamOne : ℝ) : ℝ :=
  (m : ℝ) / 2 +
    ((m : ℝ) * ((m : ℝ) + 1)) /
      (24 * (Real.sqrt (Lam ^ 2 + 2 * lamOne) + Lam) ^ 2)

/-- **Sharpened Constant-Tube Second-Order Eigenvalue Theorem**:
Under Duncan-Sire-Spruck / Yu's constant-`2 Λ` tube differential inequality
`0 ≤ η''(t)` and `η''(t) + 2 Λ η'(t) ≤ 4 λ₁ η(0)` on `[0, τ]` with `0 ≤ Λ`, `0 < λ₁`, and
`1 / (√(Λ² + 2 λ₁) + Λ) ≤ τ`, proves:
1. `-η'(t) ≤ 2 * (√(Λ² + 2 λ₁) + Λ) * η(0)` across `[0, τ]` via a pure polynomial weight
   (eliminating exponential approximations and valid identically for both `Λ = 0` and `Λ > 0`),
2. `λ₁ ≥ m / 2 + m * (m + 1) / (24 * (√(Λ² + 2 λ₁) + Λ)²)`. -/
theorem secondOrder_constantTube_kato_eigenvalue_bound {m : ℕ}
    (mdl : SecondOrderReillyTubeModel m) {Lam : ℝ}
    (hLam : 0 ≤ Lam) (hlam_pos : 0 < mdl.lamOne)
    (etaSecond : ℝ → ℝ)
    (hEtaDerivHasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) mdl.tau, HasDerivAt mdl.etaDeriv (etaSecond t) t)
    (hConvex : ∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 ≤ etaSecond t)
    (hTubeOde : ∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau,
      etaSecond t + 2 * Lam * mdl.etaDeriv t ≤ 4 * mdl.lamOne * mdl.eta 0)
    (htau_ge : 1 / (Real.sqrt (Lam ^ 2 + 2 * mdl.lamOne) + Lam) ≤ mdl.tau) :
    (∀ t ∈ Set.Icc (0 : ℝ) mdl.tau,
      -mdl.etaDeriv t ≤ 2 * (Real.sqrt (Lam ^ 2 + 2 * mdl.lamOne) + Lam) * mdl.eta 0) ∧
    sharpenedSecondOrderConstantTubeBound m Lam mdl.lamOne ≤ mdl.lamOne := by
  set B := Real.sqrt (Lam ^ 2 + 2 * mdl.lamOne) + Lam
  have hrad_pos : 0 < Lam ^ 2 + 2 * mdl.lamOne := by positivity
  have hB_pos : 0 < B := add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr hrad_pos) hLam
  set t₀ := 1 / B
  have ht₀_pos : 0 < t₀ := one_div_pos.mpr hB_pos
  have ht₀_le : t₀ ≤ mdl.tau := htau_ge
  -- Step 1: Polynomial integration by parts on [0, t₀] gives -η'(0) ≤ 2 * B * η(0).
  let J : ℝ → ℝ := fun t =>
    (t₀ - t) * mdl.etaDeriv t + (1 + 2 * Lam * (t₀ - t)) * mdl.eta t -
      4 * mdl.lamOne * mdl.eta 0 * (t₀ * t - t ^ 2 / 2)
  let J' : ℝ → ℝ := fun t =>
    (t₀ - t) * (etaSecond t + 2 * Lam * mdl.etaDeriv t - 4 * mdl.lamOne * mdl.eta 0) -
      2 * Lam * mdl.eta t
  have hJ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) t₀, HasDerivAt J (J' t) t := by
    intro t ht
    have ht_tau : t ∈ Set.Icc (0 : ℝ) mdl.tau := ⟨ht.1, le_trans ht.2 ht₀_le⟩
    have hd1 : HasDerivAt (fun v : ℝ => t₀ - v) (-1) t :=
      ((hasDerivAt_const t t₀).sub (hasDerivAt_id' t)).congr_deriv (by ring)
    have hterm1 := hd1.mul (hEtaDerivHasDeriv t ht_tau)
    have hd2 : HasDerivAt (fun v : ℝ => 1 + 2 * Lam * (t₀ - v)) (-2 * Lam) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hd1.const_mul (2 * Lam))).congr_deriv (by ring)
    have hterm2 := hd2.mul (mdl.hEtaHasDeriv t ht_tau)
    have hquad : HasDerivAt (fun v : ℝ => t₀ * v - v ^ 2 / 2) (t₀ - t) t :=
      (((hasDerivAt_id' t).const_mul t₀).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).congr_deriv
        (by norm_num)
    have hterm3 := hquad.const_mul (4 * mdl.lamOne * mdl.eta 0)
    exact ((hterm1.add hterm2).sub hterm3).congr_deriv (by dsimp [J']; ring)
  have hJt₀_le_J0 : J t₀ ≤ J 0 := by
    refine le_of_hasDerivAt_le_on_Icc (le_of_lt ht₀_pos) hJ_deriv
      (fun t _ => hasDerivAt_const t (J 0)) (le_refl _) ?_
    intro t ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) mdl.tau := ⟨ht.1, lt_of_lt_of_le ht.2 ht₀_le⟩
    have hode := hTubeOde t ht_oo
    have het := mdl.hEtaNonneg t ⟨le_of_lt ht.1, le_of_lt ht_oo.2⟩
    have ht₀_sub : 0 ≤ t₀ - t := by linarith [ht.2]
    dsimp [J']
    have h1 : (t₀ - t) * (etaSecond t + 2 * Lam * mdl.etaDeriv t - 4 * mdl.lamOne * mdl.eta 0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos ht₀_sub (by linarith)
    have h2 : 0 ≤ 2 * Lam * mdl.eta t := mul_nonneg (by linarith) het
    linarith
  have hB_quad : B ^ 2 + 2 * Lam * B + 2 * mdl.lamOne = 2 * B ^ 2 := by
    have hsq : (B - Lam) ^ 2 = Lam ^ 2 + 2 * mdl.lamOne := by
      dsimp [B]
      rw [add_sub_cancel_right]
      exact Real.sq_sqrt (le_of_lt hrad_pos)
    nlinarith
  have ht₀_quad : 1 + 2 * Lam * t₀ + 2 * mdl.lamOne * t₀ ^ 2 = 2 := by
    dsimp [t₀]
    have hB_ne : B ≠ 0 := ne_of_gt hB_pos
    field_simp [hB_ne]
    linarith [hB_quad]
  have heta'0_bound : -mdl.etaDeriv 0 ≤ 2 * B * mdl.eta 0 := by
    have het₀_nn : 0 ≤ mdl.eta t₀ := mdl.hEtaNonneg t₀ ⟨le_of_lt ht₀_pos, ht₀_le⟩
    have hJt₀ : -2 * mdl.lamOne * mdl.eta 0 * t₀ ^ 2 ≤ J t₀ := by
      dsimp [J]
      linarith
    have hJ0 : J 0 = t₀ * mdl.etaDeriv 0 + (1 + 2 * Lam * t₀) * mdl.eta 0 := by
      dsimp [J]
      ring
    have hcomb : -t₀ * mdl.etaDeriv 0 ≤ (1 + 2 * Lam * t₀ + 2 * mdl.lamOne * t₀ ^ 2) * mdl.eta 0 := by
      linarith [hJt₀_le_J0, hJt₀, hJ0]
    rw [ht₀_quad] at hcomb
    have hBt₀ : 2 = (2 * B) * t₀ := by
      dsimp [t₀]
      have hB_ne : B ≠ 0 := ne_of_gt hB_pos
      field_simp [hB_ne]
    have hmul_le : (-mdl.etaDeriv 0) * t₀ ≤ (2 * B * mdl.eta 0) * t₀ := by
      calc
        (-mdl.etaDeriv 0) * t₀ = -t₀ * mdl.etaDeriv 0 := by ring
        _ ≤ 2 * mdl.eta 0 := hcomb
        _ = ((2 * B) * t₀) * mdl.eta 0 := by rw [← hBt₀]
        _ = (2 * B * mdl.eta 0) * t₀ := by ring
    exact le_of_mul_le_mul_right hmul_le ht₀_pos
  -- Step 2: Since η'' ≥ 0 on (0, τ), η'(t) ≥ η'(0), so -η'(t) ≤ -η'(0) ≤ 2 * B * η(0) on [0, τ].
  have hslope_all : ∀ t ∈ Set.Icc (0 : ℝ) mdl.tau, -mdl.etaDeriv t ≤ 2 * B * mdl.eta 0 := by
    intro t ht
    have hmono : mdl.etaDeriv 0 ≤ mdl.etaDeriv t := by
      refine le_of_hasDerivAt_le_on_Icc ht.1
        (fun u _ => hasDerivAt_const u (mdl.etaDeriv 0))
        (fun u hu => hEtaDerivHasDeriv u ⟨hu.1, le_trans hu.2 ht.2⟩)
        (le_refl _) ?_
      intro u hu
      exact hConvex u ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩
    linarith
  refine ⟨hslope_all, ?_⟩
  -- Step 3: Apply secondOrder_general_slope_eigenvalue_bound with M = 2 * B!
  have hM_pos : 0 < 2 * B := by positivity
  have hMinv_le : 1 / (2 * B) ≤ mdl.tau := by
    have hhalf : 1 / (2 * B) ≤ t₀ := by
      dsimp [t₀]
      rw [div_le_div_iff₀ hM_pos hB_pos]
      linarith
    exact le_trans hhalf ht₀_le
  have hmain := (secondOrder_general_slope_eigenvalue_bound mdl hM_pos hMinv_le
    (fun t ht => hslope_all t ⟨ht.1, le_trans ht.2 hMinv_le⟩)).2
  unfold sharpenedSecondOrderConstantTubeBound
  have hden_eq : 6 * (2 * B) ^ 2 = 24 * B ^ 2 := by ring
  rw [hden_eq] at hmain
  exact hmain

/-- **Universal Strict Improvement Over J. Yu (`arXiv:2606.10962v2`, June 2026, Theorem 1.2)**:
For every dimension `m ≥ 2`, curvature bound `Λ ≥ 0`, and first eigenvalue `0 < λ₁ ≤ m`
(automatic by Takahashi's upper bound `λ₁(Σ^m) ≤ m`),
`sharpenedSecondOrderConstantTubeBound m Λ λ₁ > yuSecondOrderLowerBound m Λ`, with excess factor
at least `(9 * (m + 1)) / (8 * m) ≥ 9 / 8` (and `27 / 16 = 1.6875` at `m = 2`, `45 / 32` at `m = 4`). -/
theorem secondOrder_strictly_improves_yu {m : ℕ} (hm : 2 ≤ m)
    {Lam lamOne : ℝ} (hLam : 0 ≤ Lam) (hlam_pos : 0 < lamOne) (hTakahashi : lamOne ≤ (m : ℝ)) :
    yuSecondOrderLowerBound m Lam < sharpenedSecondOrderConstantTubeBound m Lam lamOne ∧
    (9 * ((m : ℝ) + 1)) / (8 * (m : ℝ)) *
        (yuSecondOrderLowerBound m Lam - (m : ℝ) / 2) ≤
      sharpenedSecondOrderConstantTubeBound m Lam lamOne - (m : ℝ) / 2 := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  set B₁ := Real.sqrt (Lam ^ 2 + 2 * lamOne) + Lam
  set B_m := Real.sqrt (Lam ^ 2 + 2 * (m : ℝ)) + Lam
  have hB₁_pos : 0 < B₁ :=
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) hLam
  have hB₁_le : B₁ ≤ B_m := by
    dsimp [B₁, B_m]
    have hsq : Real.sqrt (Lam ^ 2 + 2 * lamOne) ≤ Real.sqrt (Lam ^ 2 + 2 * (m : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  have hBm_pos : 0 < B_m := lt_of_lt_of_le hB₁_pos hB₁_le
  have hsq_le : B₁ ^ 2 ≤ B_m ^ 2 := by nlinarith
  have hratio :
      (9 * ((m : ℝ) + 1)) / (8 * (m : ℝ)) *
          ((m : ℝ) ^ 2 / (27 * B_m ^ 2)) ≤
        ((m : ℝ) * ((m : ℝ) + 1)) / (24 * B₁ ^ 2) := by
    have h1 :
        (9 * ((m : ℝ) + 1)) / (8 * (m : ℝ)) * ((m : ℝ) ^ 2 / (27 * B_m ^ 2)) =
          ((m : ℝ) * ((m : ℝ) + 1)) / (24 * B_m ^ 2) := by
      have hm_ne : (m : ℝ) ≠ 0 := by linarith
      have hBm_ne : B_m ≠ 0 := ne_of_gt hBm_pos
      field_simp [hm_ne, hBm_ne]
      ring
    rw [h1]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    nlinarith
  have hfactor_gt_one : 1 < (9 * ((m : ℝ) + 1)) / (8 * (m : ℝ)) := by
    rw [one_lt_div (by positivity)]
    linarith
  have hyu_gap_pos : 0 < (m : ℝ) ^ 2 / (27 * B_m ^ 2) := by positivity
  have hstrict_gap :
      (m : ℝ) ^ 2 / (27 * B_m ^ 2) < ((m : ℝ) * ((m : ℝ) + 1)) / (24 * B₁ ^ 2) := by
    have hgt :
        1 * ((m : ℝ) ^ 2 / (27 * B_m ^ 2)) <
          (9 * ((m : ℝ) + 1)) / (8 * (m : ℝ)) * ((m : ℝ) ^ 2 / (27 * B_m ^ 2)) :=
      mul_lt_mul_of_pos_right hfactor_gt_one hyu_gap_pos
    linarith
  unfold yuSecondOrderLowerBound sharpenedSecondOrderConstantTubeBound
  refine ⟨?_, ?_⟩
  · change (m : ℝ) / 2 + (m : ℝ) ^ 2 / (27 * B_m ^ 2) <
      (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1)) / (24 * B₁ ^ 2)
    linarith
  · change (9 * ((m : ℝ) + 1)) / (8 * (m : ℝ)) *
        (((m : ℝ) / 2 + (m : ℝ) ^ 2 / (27 * B_m ^ 2)) - (m : ℝ) / 2) ≤
      ((m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1)) / (24 * B₁ ^ 2)) - (m : ℝ) / 2
    linarith

/-- Sharpened full-focal-tube telescoping-Riccati second-order lower bound:
`m / 2 + m * (m + 1) / (6 * (C_{tele}(m, Λ) + 4 λ₁ d₀)²)`. -/
noncomputable def sharpenedSecondOrderTelescopingBound
    (m : ℕ) (Lam lamOne dzero : ℝ) : ℝ :=
  (m : ℝ) / 2 +
    ((m : ℝ) * ((m : ℝ) + 1)) /
      (6 * (telescopingTubeTraceConst m Lam + 4 * lamOne * dzero) ^ 2)

/-- **Full-Focal-Tube Telescoping-Riccati Second-Order Eigenvalue Theorem**:
Replacing Yu's truncated `[0, arctan(1 / (2 Λ))]` constant-`2 Λ` bound with the exact Riccati
mean-curvature envelope `H_{Σ^t} ≤ ((m + Λ²) sin t) / ψ(m, Λ, t)` across the full Howard rolling
radius `[0, d₀]` (`ψ(m, Λ, d₀) = 0`), applying `sharpened_focal_tube_trace_theorem` directly to
`Φ(t) = -η'(t)` and `one_le_telescopingTubeTraceConst_mul_focalRadius` (`1 / M_{tele} ≤ d₀`) yields
`λ₁ ≥ m / 2 + m * (m + 1) / (6 * (C_{tele}(m, Λ) + 4 λ₁ d₀)²)` (beating Yu's Theorem 1.2 by up to
`17×` for large `Λ / √m`). -/
theorem secondOrder_telescopingRiccati_kato_eigenvalue_bound {m : ℕ}
    (mdl : SecondOrderReillyTubeModel m) {Lam : ℝ}
    (hLam : 0 ≤ Lam) (hlam_nn : 0 ≤ mdl.lamOne)
    (hpsi_zero : parallelTubeFactor m Lam mdl.tau = 0)
    (hsin_oo : ∀ r ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 ≤ Real.sin r)
    (hpsi_oo : ∀ r ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 < parallelTubeFactor m Lam r)
    (etaSecond : ℝ → ℝ)
    (hEtaDerivHasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) mdl.tau, HasDerivAt mdl.etaDeriv (etaSecond t) t)
    (hConvex : ∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau, 0 ≤ etaSecond t)
    (hRiccatiOde : ∀ t ∈ Set.Ioo (0 : ℝ) mdl.tau,
      etaSecond t ≤
        4 * mdl.lamOne * mdl.eta 0 +
          ((((m : ℝ) + Lam ^ 2) * Real.sin t) / parallelTubeFactor m Lam t) * (-mdl.etaDeriv t)) :
    (∀ t ∈ Set.Icc (0 : ℝ) mdl.tau,
      -mdl.etaDeriv t ≤
        (telescopingTubeTraceConst m Lam + 4 * mdl.lamOne * mdl.tau) * mdl.eta 0) ∧
    sharpenedSecondOrderTelescopingBound m Lam mdl.lamOne mdl.tau ≤ mdl.lamOne := by
  have hm : 2 ≤ m := mdl.hDim
  have hdzero : 0 ≤ mdl.tau := le_of_lt mdl.hTauPos
  -- Step 1: Apply sharpened_focal_tube_trace_theorem to Φ(r) = -η'(r), I_Φ(r) = η(0) - η(r)!
  let Phi : ℝ → ℝ := fun r => -mdl.etaDeriv r
  let Phi' : ℝ → ℝ := fun r => -etaSecond r
  let IPhi : ℝ → ℝ := fun r => mdl.eta 0 - mdl.eta r
  let G : ℝ → ℝ := fun _ => 4 * mdl.lamOne * mdl.eta 0
  let IG : ℝ → ℝ := fun r => (4 * mdl.lamOne * mdl.eta 0) * r
  have htrace := sharpened_focal_tube_trace_theorem hm hLam hdzero hpsi_zero hsin_oo hpsi_oo
    Phi Phi' IPhi IG G
    (fun r hr => by
      have h := mdl.hEtaDerivNonpos r ⟨le_of_lt hr.1, le_of_lt hr.2⟩
      dsimp [Phi]; linarith)
    (fun _ _ => by dsimp [G]; exact mul_nonneg (by linarith) (le_of_lt mdl.hEtaZeroPos))
    (fun r hr => (hEtaDerivHasDeriv r hr).neg)
    (fun r hr => by
      have h := (hasDerivAt_const r (mdl.eta 0)).sub (mdl.hEtaHasDeriv r hr)
      convert h using 1
      dsimp [Phi]; ring)
    (fun r _ => by
      have h := (hasDerivAt_id r).const_mul (4 * mdl.lamOne * mdl.eta 0)
      convert h using 1
      dsimp [G]; ring)
    (by simp [IPhi])
    (by simp [IG])
    (fun r hr => by
      have h := hRiccatiOde r hr
      dsimp [Phi, Phi', G]
      linarith)
  have hC_pos : 0 < telescopingTubeTraceConst m Lam := by
    have h1 := one_le_telescopingTubeTraceConst_mul_focalRadius hm hLam hdzero hpsi_zero hsin_oo hpsi_oo
    by_contra hnp
    have hle0 : telescopingTubeTraceConst m Lam * mdl.tau ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnp) hdzero
    linarith
  have hIPhi_le : IPhi mdl.tau ≤ mdl.eta 0 := by
    dsimp [IPhi]
    have het := mdl.hEtaNonneg mdl.tau ⟨hdzero, le_refl _⟩
    linarith
  have hPhi0_le :
      -mdl.etaDeriv 0 ≤
        (telescopingTubeTraceConst m Lam + 4 * mdl.lamOne * mdl.tau) * mdl.eta 0 := by
    have hmulC := mul_le_mul_of_nonneg_left hIPhi_le (le_of_lt hC_pos)
    dsimp [Phi, IG] at htrace
    nlinarith
  -- Step 2: Convexity η'' ≥ 0 implies -η'(t) ≤ -η'(0) on [0, τ].
  set Mtele := telescopingTubeTraceConst m Lam + 4 * mdl.lamOne * mdl.tau
  have hslope_all : ∀ t ∈ Set.Icc (0 : ℝ) mdl.tau, -mdl.etaDeriv t ≤ Mtele * mdl.eta 0 := by
    intro t ht
    have hmono : mdl.etaDeriv 0 ≤ mdl.etaDeriv t := by
      refine le_of_hasDerivAt_le_on_Icc ht.1
        (fun u _ => hasDerivAt_const u (mdl.etaDeriv 0))
        (fun u hu => hEtaDerivHasDeriv u ⟨hu.1, le_trans hu.2 ht.2⟩)
        (le_refl _) ?_
      intro u hu
      exact hConvex u ⟨hu.1, lt_of_lt_of_le hu.2 ht.2⟩
    linarith
  refine ⟨hslope_all, ?_⟩
  -- Step 3: 1 / Mtele ≤ 1 / C_{tele} ≤ τ automatically!
  have hadd_nn : 0 ≤ 4 * mdl.lamOne * mdl.tau := by positivity
  have hM_pos : 0 < Mtele := add_pos_of_pos_of_nonneg hC_pos hadd_nn
  have hMinv_le : 1 / Mtele ≤ mdl.tau := by
    have h1 := one_le_telescopingTubeTraceConst_mul_focalRadius hm hLam hdzero hpsi_zero hsin_oo hpsi_oo
    have hC_le_M : telescopingTubeTraceConst m Lam ≤ Mtele := by
      dsimp [Mtele]; linarith
    calc
      1 / Mtele ≤ 1 / telescopingTubeTraceConst m Lam :=
        div_le_div_of_nonneg_left (by norm_num) hC_pos hC_le_M
      _ ≤ mdl.tau := (div_le_iff₀ hC_pos).mpr (by linarith)
  exact (secondOrder_general_slope_eigenvalue_bound mdl hM_pos hMinv_le
    (fun t ht => hslope_all t ⟨ht.1, le_trans ht.2 hMinv_le⟩)).2

/-- **Methodological `O(m² / Λ²)` Boundary-Layer Barrier for Constant-Coefficient Second-Order
Reilly-Bochner-Kato Tube Bounds**:
For every dimension `m ≥ 2`, curvature scale `Λ > 0`, and tube horizon `τ > 0`, the explicit
exponential boundary-layer profiles
`η_Λ(t) = exp(-2 Λ t)` and `H_{hess}(t) = (m (m + 1) / (4 Λ²)) * (1 - exp(-2 Λ t))`
form a valid `SecondOrderReillyTubeModel m` satisfying the constant-coefficient homogeneous tube ODE
`η''_Λ(t) + 2 Λ η'_Λ(t) = 0 ≤ 4 λ_⋆ η_Λ(0)` (`η''_Λ(t) = 4 Λ² exp(-2 Λ t) > 0`) and exact
slicewise Kato equality `m (m + 1) η_Λ(t)² = H'_{hess}(t) (-η'_Λ(t))` everywhere on `[0, τ]`,
with `λ_⋆ = m / 2 + m (m + 1) / (8 Λ²)`. Consequently, no second-order Reilly-Bochner-Kato bound
relying on the constant-coefficient tube inequality `η'' + 2 Λ η' ≤ 4 λ₁ η(0)` (as in
Duncan-Sire-Spruck, Yu, and `secondOrder_constantTube_kato_eigenvalue_bound`) can force
`λ₁ > m / 2 + m (m + 1) / (8 Λ²) = m / 2 + O(m² / Λ²)` as `Λ → ∞`. For the full
variable-coefficient Riccati inequality `hRiccatiOde` on `[0, d₀]`, see
`secondOrder_riccati_focalHorizon_barrier` below. -/
theorem secondOrder_exponential_boundaryLayer_barrier {m : ℕ} (hm : 2 ≤ m)
    {Lam tau : ℝ} (hLam : 0 < Lam) (htau : 0 < tau) :
    ∃ (mdl : SecondOrderReillyTubeModel m) (etaSecond : ℝ → ℝ),
      mdl.tau = tau ∧
      mdl.lamOne = (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1)) / (8 * Lam ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, HasDerivAt mdl.etaDeriv (etaSecond t) t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, 0 < etaSecond t) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau, etaSecond t + 2 * Lam * mdl.etaDeriv t = 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) tau,
        (m : ℝ) * ((m : ℝ) + 1) * (mdl.eta t) ^ 2 = mdl.hessShellDeriv t * (-mdl.etaDeriv t)) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  let eta : ℝ → ℝ := fun t => Real.exp (-2 * Lam * t)
  let eta' : ℝ → ℝ := fun t => -2 * Lam * Real.exp (-2 * Lam * t)
  let eta'' : ℝ → ℝ := fun t => 4 * Lam ^ 2 * Real.exp (-2 * Lam * t)
  let cH : ℝ := ((m : ℝ) * ((m : ℝ) + 1)) / (4 * Lam ^ 2)
  let H : ℝ → ℝ := fun t => cH * (1 - Real.exp (-2 * Lam * t))
  let H' : ℝ → ℝ := fun t => (((m : ℝ) * ((m : ℝ) + 1)) / (2 * Lam)) * Real.exp (-2 * Lam * t)
  let lamStar : ℝ := (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1)) / (8 * Lam ^ 2)
  have heta_d : ∀ t : ℝ, HasDerivAt eta (eta' t) t := by
    intro t
    have hlin : HasDerivAt (fun v : ℝ => -2 * Lam * v) (-2 * Lam) t :=
      ((hasDerivAt_id' t).const_mul (-2 * Lam)).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp (-2 * Lam * t)).comp t hlin).congr_deriv (by dsimp [eta']; ring)
  have heta'_d : ∀ t : ℝ, HasDerivAt eta' (eta'' t) t := by
    intro t
    exact ((heta_d t).const_mul (-2 * Lam)).congr_deriv (by dsimp [eta'', eta']; ring)
  have hH_d : ∀ t : ℝ, HasDerivAt H (H' t) t := by
    intro t
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub (heta_d t)
    exact (hsub.const_mul cH).congr_deriv (by
      dsimp [H', cH, eta']
      have hLam_ne : Lam ≠ 0 := ne_of_gt hLam
      field_simp [hLam_ne]
      ring)
  have hkato_eq : ∀ t : ℝ, (m : ℝ) * ((m : ℝ) + 1) * (eta t) ^ 2 = H' t * (-eta' t) := by
    intro t
    dsimp [eta, eta', H']
    have hLam_ne : Lam ≠ 0 := ne_of_gt hLam
    have hexp_sq : (Real.exp (-2 * Lam * t)) ^ 2 = Real.exp (-2 * Lam * t) * Real.exp (-2 * Lam * t) :=
      sq _
    rw [hexp_sq]
    field_simp [hLam_ne]
  let mdl : SecondOrderReillyTubeModel m :=
    { lamOne := lamStar
      tau := tau
      eta := eta
      etaDeriv := eta'
      hessShell := H
      hessShellDeriv := H'
      hDim := hm
      hTauPos := htau
      hEtaZeroPos := by simp [eta]
      hEtaNonneg := fun t _ => le_of_lt (Real.exp_pos _)
      hEtaDerivNonpos := fun t _ => by
        dsimp [eta']
        have hexp := Real.exp_pos (-2 * Lam * t)
        nlinarith
      hEtaHasDeriv := fun t _ => heta_d t
      hHessZero := by simp [H]
      hHessDerivNonneg := fun t _ => by
        dsimp [H']
        positivity
      hHessHasDeriv := fun t _ => hH_d t
      hSliceKato := fun t _ => le_of_eq (hkato_eq t)
      hReilly := fun s _ => by
        dsimp [H, cH, lamStar, eta]
        rw [mul_zero, Real.exp_zero, mul_one]
        have hexp_pos : 0 < Real.exp (-2 * Lam * s) := Real.exp_pos _
        have hcH_pos : 0 < ((m : ℝ) * ((m : ℝ) + 1)) / (4 * Lam ^ 2) := by positivity
        have h1 : (((m : ℝ) * ((m : ℝ) + 1)) / (4 * Lam ^ 2)) * (1 - Real.exp (-2 * Lam * s)) ≤
            ((m : ℝ) * ((m : ℝ) + 1)) / (4 * Lam ^ 2) := by
          nlinarith
        have h2 :
            2 * ((m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1)) / (8 * Lam ^ 2)) - (m : ℝ) =
              ((m : ℝ) * ((m : ℝ) + 1)) / (4 * Lam ^ 2) := by
          ring
        linarith }
  refine ⟨mdl, eta'', rfl, rfl, (fun t _ => heta'_d t), ?_, ?_, (fun t _ => hkato_eq t)⟩
  · intro t _
    dsimp [eta'']
    positivity
  · intro t _
    dsimp [mdl, eta'', eta']
    ring

/-- **Howard Focal-Radius Inverse-Curvature Upper Bound**:
Whenever `dzero > 0` is a focal-tube zero of `ψ(m, Λ, r) = cos r - κ_⋆(m, Λ) sin r`
(`parallelTubeFactor m Lam dzero = 0`) with `sin r ≥ 0` and `ψ(m, Λ, r) > 0` on `(0, dzero)` and
`m ≥ 2`, `Λ > 0`, we have `dzero ≤ 1 / κ_⋆(m, Λ)` and `dzero² ≤ m / ((m - 1) * Λ²)`. -/
theorem focalRadius_le_inv_focalMaxCurv {m : ℕ} (hm : 2 ≤ m)
    {Lam dzero : ℝ} (hLam : 0 < Lam) (hdzero : 0 < dzero)
    (hpsi_zero : parallelTubeFactor m Lam dzero = 0)
    (hsin_oo : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Real.sin r)
    (hpsi_oo : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < parallelTubeFactor m Lam r) :
    dzero ≤ 1 / focalMaxCurv m Lam ∧
    dzero ^ 2 ≤ (m : ℝ) / (((m : ℝ) - 1) * Lam ^ 2) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by linarith
  set K := focalMaxCurv m Lam
  have hK_pos : 0 < K := by
    dsimp [K]
    unfold focalMaxCurv
    exact mul_pos (Real.sqrt_pos.mpr (div_pos hm1_pos hm_pos)) hLam
  have hcos_oo : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < Real.cos r := by
    intro r hr
    have hp := hpsi_oo r hr
    have hs := hsin_oo r hr
    unfold parallelTubeFactor at hp
    have hKs : 0 ≤ K * Real.sin r := mul_nonneg (le_of_lt hK_pos) hs
    dsimp [K] at hKs
    linarith
  have hsin_dzero_nn : 0 ≤ Real.sin dzero :=
    nonneg_of_hasDerivAt_nonneg_on_Icc (le_of_lt hdzero)
      (fun r _ => Real.hasDerivAt_sin r)
      (by simp)
      (fun r hr => le_of_lt (hcos_oo r hr))
  have hcos_eq : Real.cos dzero = K * Real.sin dzero := by
    have hp := hpsi_zero
    unfold parallelTubeFactor at hp
    dsimp [K]
    linarith
  have hsin_dzero_pos : 0 < Real.sin dzero := by
    rcases eq_or_lt_of_le hsin_dzero_nn with h0 | hpos
    · exfalso
      have hc0 : Real.cos dzero = 0 := by rw [hcos_eq, ← h0, mul_zero]
      have hsq := Real.sin_sq_add_cos_sq dzero
      rw [← h0, hc0] at hsq
      norm_num at hsq
    · exact hpos
  have hcos_dzero_pos : 0 < Real.cos dzero := by
    rw [hcos_eq]
    exact mul_pos hK_pos hsin_dzero_pos
  have hcos_icc : ∀ r ∈ Set.Icc (0 : ℝ) dzero, 0 < Real.cos r := by
    intro r hr
    rcases eq_or_lt_of_le hr.1 with h0 | hgt0
    · rw [← h0, Real.cos_zero]; norm_num
    · rcases eq_or_lt_of_le hr.2 with hd | hltd
      · rw [hd]; exact hcos_dzero_pos
      · exact hcos_oo r ⟨hgt0, hltd⟩
  let g : ℝ → ℝ := fun r => Real.sin r / Real.cos r - r
  let g' : ℝ → ℝ := fun r => (Real.sin r) ^ 2 / (Real.cos r) ^ 2
  have hg_deriv : ∀ r ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt g (g' r) r := by
    intro r hr
    have hcr_ne : Real.cos r ≠ 0 := ne_of_gt (hcos_icc r hr)
    have htan := (Real.hasDerivAt_sin r).div (Real.hasDerivAt_cos r) hcr_ne
    refine (htan.sub (hasDerivAt_id' r)).congr_deriv ?_
    dsimp [g']
    have hsq := Real.sin_sq_add_cos_sq r
    field_simp [hcr_ne]
    nlinarith [hsq]
  have hg_nn : 0 ≤ g dzero :=
    nonneg_of_hasDerivAt_nonneg_on_Icc (le_of_lt hdzero) hg_deriv
      (by simp [g])
      (fun r _ => by dsimp [g']; positivity)
  have htan_dzero : Real.sin dzero / Real.cos dzero = 1 / K := by
    rw [hcos_eq]
    have hs_ne : Real.sin dzero ≠ 0 := ne_of_gt hsin_dzero_pos
    have hK_ne : K ≠ 0 := ne_of_gt hK_pos
    field_simp [hs_ne, hK_ne]
  have hd_le : dzero ≤ 1 / K := by
    dsimp [g] at hg_nn
    rw [htan_dzero] at hg_nn
    linarith
  refine ⟨hd_le, ?_⟩
  have hd2_le : dzero ^ 2 ≤ (1 / K) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hdzero) hd_le 2
  have hK2 : K ^ 2 = (((m : ℝ) - 1) / (m : ℝ)) * Lam ^ 2 :=
    focalMaxCurv_sq (by omega) Lam
  have hinv_sq : (1 / K) ^ 2 = (m : ℝ) / (((m : ℝ) - 1) * Lam ^ 2) := by
    rw [div_pow, one_pow, hK2]
    have hL_ne : Lam ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hLam)
    field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos, hL_ne]
  rwa [hinv_sq] at hd2_le

/-- **Methodological `O(m² / Λ²)` Focal-Horizon Barrier for the Variable-Coefficient Riccati
Second-Order Focal-Tube Method**:
On any Howard focal radius `dzero > 0` (`parallelTubeFactor m Lam dzero = 0`, `sin r ≥ 0` and
`parallelTubeFactor m Lam r > 0` on `(0, dzero)` with `m ≥ 2`, `Λ > 0`), the explicit polynomial
profiles
`η(t) = 1 - t / dzero` and `H_{hess}(t) = (m (m + 1) dzero² / 3) * (1 - (1 - t / dzero)³)`
form a valid `SecondOrderReillyTubeModel m` on `[0, dzero]` satisfying exact slicewise Kato
equality, convexity `0 ≤ η''(t)`, **and the full variable-coefficient Riccati differential
inequality `hRiccatiOde`** on `(0, dzero)` (as well as the constant-coefficient tube inequality
`η''(t) + 2 Λ η'(t) ≤ 4 λ_⋆ η(0)` on `[0, dzero]`), while achieving
`λ_⋆ = m / 2 + m (m + 1) dzero² / 6 ≤ m / 2 + m² (m + 1) / (6 (m - 1) Λ²) = m / 2 + O(m² / Λ²)`. -/
theorem secondOrder_riccati_focalHorizon_barrier {m : ℕ} (hm : 2 ≤ m)
    {Lam dzero : ℝ} (hLam : 0 < Lam) (hdzero : 0 < dzero)
    (hpsi_zero : parallelTubeFactor m Lam dzero = 0)
    (hsin_oo : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ Real.sin r)
    (hpsi_oo : ∀ r ∈ Set.Ioo (0 : ℝ) dzero, 0 < parallelTubeFactor m Lam r) :
    ∃ (mdl : SecondOrderReillyTubeModel m) (etaSecond : ℝ → ℝ),
      mdl.tau = dzero ∧
      mdl.lamOne = (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1) * dzero ^ 2) / 6 ∧
      mdl.lamOne ≤
        (m : ℝ) / 2 + ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) / (6 * ((m : ℝ) - 1) * Lam ^ 2) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) dzero, HasDerivAt mdl.etaDeriv (etaSecond t) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) dzero, 0 ≤ etaSecond t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) dzero,
        etaSecond t ≤
          4 * mdl.lamOne * mdl.eta 0 +
            ((((m : ℝ) + Lam ^ 2) * Real.sin t) / parallelTubeFactor m Lam t) *
              (-mdl.etaDeriv t)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) dzero,
        (m : ℝ) * ((m : ℝ) + 1) * (mdl.eta t) ^ 2 = mdl.hessShellDeriv t * (-mdl.etaDeriv t)) := by
  have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd_ne : dzero ≠ 0 := ne_of_gt hdzero
  let eta : ℝ → ℝ := fun t => 1 - t / dzero
  let eta' : ℝ → ℝ := fun _ => -(1 / dzero)
  let eta'' : ℝ → ℝ := fun _ => 0
  let cH : ℝ := ((m : ℝ) * ((m : ℝ) + 1) * dzero ^ 2) / 3
  let H : ℝ → ℝ := fun t => cH * (1 - (1 - t / dzero) ^ 3)
  let H' : ℝ → ℝ := fun t => (m : ℝ) * ((m : ℝ) + 1) * dzero * (1 - t / dzero) ^ 2
  let lamStar : ℝ := (m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1) * dzero ^ 2) / 6
  have heta_d : ∀ t : ℝ, HasDerivAt eta (eta' t) t := by
    intro t
    have hdiv : HasDerivAt (fun v : ℝ => v / dzero) (1 / dzero) t :=
      ((hasDerivAt_id' t).div_const dzero).congr_deriv (by ring)
    exact ((hasDerivAt_const t (1 : ℝ)).sub hdiv).congr_deriv (by dsimp [eta']; ring)
  have heta'_d : ∀ t : ℝ, HasDerivAt eta' (eta'' t) t :=
    fun t => hasDerivAt_const t (-(1 / dzero))
  have hH_d : ∀ t : ℝ, HasDerivAt H (H' t) t := by
    intro t
    have hcube : HasDerivAt (fun v : ℝ => (1 - v / dzero) ^ 3)
        (3 * (1 - t / dzero) ^ 2 * (-(1 / dzero))) t :=
      (heta_d t).pow 3
    have hsub := (hasDerivAt_const t (1 : ℝ)).sub hcube
    exact (hsub.const_mul cH).congr_deriv (by
      dsimp [H', cH]
      field_simp [hd_ne]
      ring)
  have heta_nn : ∀ t ∈ Set.Icc (0 : ℝ) dzero, 0 ≤ eta t := by
    intro t ht
    dsimp [eta]
    have hle1 : t / dzero ≤ 1 := (div_le_one hdzero).mpr ht.2
    linarith
  have hkato_eq : ∀ t : ℝ, (m : ℝ) * ((m : ℝ) + 1) * (eta t) ^ 2 = H' t * (-eta' t) := by
    intro t
    dsimp [eta, eta', H']
    field_simp [hd_ne]
  let mdl : SecondOrderReillyTubeModel m :=
    { lamOne := lamStar
      tau := dzero
      eta := eta
      etaDeriv := eta'
      hessShell := H
      hessShellDeriv := H'
      hDim := hm
      hTauPos := hdzero
      hEtaZeroPos := by simp [eta]
      hEtaNonneg := heta_nn
      hEtaDerivNonpos := fun _ _ => by dsimp [eta']; linarith [one_div_pos.mpr hdzero]
      hEtaHasDeriv := fun t _ => heta_d t
      hHessZero := by simp [H]
      hHessDerivNonneg := fun t _ => by dsimp [H']; positivity
      hHessHasDeriv := fun t _ => hH_d t
      hSliceKato := fun t _ => le_of_eq (hkato_eq t)
      hReilly := fun s hs => by
        have hu_nn : 0 ≤ 1 - s / dzero := heta_nn s hs
        have hcube_nn : 0 ≤ (1 - s / dzero) ^ 3 := pow_nonneg hu_nn 3
        have hcH_nn : 0 ≤ cH := by dsimp [cH]; positivity
        have hH_le : H s ≤ cH := by
          dsimp [H]
          nlinarith
        have hrhs : (2 * lamStar - (m : ℝ)) * eta 0 = cH := by
          dsimp [lamStar, eta, cH]
          ring
        linarith }
  have hd_bound := (focalRadius_le_inv_focalMaxCurv hm hLam hdzero hpsi_zero hsin_oo hpsi_oo).2
  have hlam_ub :
      lamStar ≤ (m : ℝ) / 2 + ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) / (6 * ((m : ℝ) - 1) * Lam ^ 2) := by
    dsimp [lamStar]
    have hfac_nn : 0 ≤ ((m : ℝ) * ((m : ℝ) + 1)) / 6 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hd_bound hfac_nn
    have hrew1 : (((m : ℝ) * ((m : ℝ) + 1)) / 6) * dzero ^ 2 =
        ((m : ℝ) * ((m : ℝ) + 1) * dzero ^ 2) / 6 := by ring
    have hrew2 : (((m : ℝ) * ((m : ℝ) + 1)) / 6) * ((m : ℝ) / (((m : ℝ) - 1) * Lam ^ 2)) =
        ((m : ℝ) ^ 2 * ((m : ℝ) + 1)) / (6 * ((m : ℝ) - 1) * Lam ^ 2) := by
      have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
      have hL2_ne : Lam ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hLam)
      field_simp [hm1_ne, hL2_ne]
    linarith
  refine ⟨mdl, eta'', rfl, rfl, hlam_ub, (fun t _ => heta'_d t),
    (fun _ _ => le_refl _), ?_, (fun t _ => hkato_eq t)⟩
  intro t ht
  dsimp [mdl, eta'', eta, eta', lamStar]
  have hterm1_nn :
      0 ≤ 4 * ((m : ℝ) / 2 + ((m : ℝ) * ((m : ℝ) + 1) * dzero ^ 2) / 6) * (1 - 0 / dzero) := by
    rw [zero_div, sub_zero, mul_one]
    positivity
  have hpsi_pos : 0 < parallelTubeFactor m Lam t := hpsi_oo t ht
  have hsin_nn : 0 ≤ Real.sin t := hsin_oo t ht
  have hterm2_nn :
      0 ≤ ((((m : ℝ) + Lam ^ 2) * Real.sin t) / parallelTubeFactor m Lam t) * - -(1 / dzero) := by
    rw [neg_neg]
    exact mul_nonneg (div_nonneg (mul_nonneg (by positivity) hsin_nn) (le_of_lt hpsi_pos))
      (le_of_lt (one_div_pos.mpr hdzero))
  linarith

end TruthMines.YauMinimalHypersurfaceEigenvalue
