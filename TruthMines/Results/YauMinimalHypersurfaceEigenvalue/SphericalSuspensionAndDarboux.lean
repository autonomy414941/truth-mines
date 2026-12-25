module

public import TruthMines.Results.YauMinimalHypersurfaceEigenvalue.SphericalPoincareHierarchy

/-!
# Inductive Spherical Poincaré Hierarchy on `S^{n+1}` (`P_1`, `P_2`, and `P_{3,odd}`)

Establishes the three unconditional `C¹` spherical Poincaré / Rayleigh lower bounds on the unit
sphere `UnitSphere (n + 1)` (`S^{n+1} ⊂ ℝ^{n+2}`) for all `n : ℕ` (`d = n + 1 ≥ 1`) with respect to
the true recursive Riemannian measure `sphereRiemannianIntegral n`, requiring **only `C¹`
regularity** (`HasContPartialsOn U F dF` on any open neighborhood `U` of `UnitSphere (n + 1)`) and
**zero eigenfunction-attainment assumptions**:

1. **Finite-Interval `[ε, π - ε]` 1D Dual Lichnerowicz + Additive Young Ladder**:
   - Proves `Real.pi ≤ 4`, `φ ≤ 2 sin φ` on `[0, π / 2]`, and weighted antiderivative endpoint
     estimates `|W(φ)| ≤ 2 M (sin φ)^{ν + 1}` on `[0, π]`.
   - Combines the 1D Dual Lichnerowicz identity on `[ε, π - ε]` with additive Young completion of
     the square (`0 ≤ (g' + Λ v sin φ)²`) to establish Rungs 1 (`μ + 1`), 2 (`2(μ + 2)`),
     3 (`3(μ + 3)`), and singular Rung 1 (`μ + 1` on `q = u / sin² φ` for `μ ≥ 3`) with explicit
     `O(sin ε)` boundary remainders and zero division by `L²` norms.
2. **Finite-Interval `[ε, π - ε]` Darboux Radial Factorization (`L_1`, `L_2`, `L_3`)**:
   - Proves for all `m = m₀ + 1 ≥ 1`, `k = k₀ + 1 ≥ 1`, and `C¹` functions `u` with
     `u(0) = u(π) = 0` and `|u'| ≤ M₁` that
     `∫_ε^{π-ε} [(u')² + k(m+k-1) u² / sin² φ] sin^m φ dφ` bounds
     `∫_ε^{π-ε} (q')² sin^{m+2k} φ dφ + k(m + k) ∫_ε^{π-ε} u² sin^m φ dφ - 8 k M₁² sin ε`.
3. **Inductive Spherical Poincaré Theorems on `UnitSphere (n + 1)` (`∀ n : ℕ`)**:
   - `sphere_poincare_first`: `∫_{S^{n+1}} F = 0 ⟹ (n + 1) ∫ F² ≤ ∫ |∇^{S^{n+1}} F|²`.
   - `sphere_poincare_second`: `∫ F = 0` and `∀ i, ∫ y_i F = 0 ⟹ 2(n + 2) ∫ F² ≤ ∫ |∇^{S^{n+1}} F|²`.
   - `sphere_poincare_third_odd`: `F(-p) = -F(p)` and `∀ i, ∫ y_i F = 0 ⟹ 3(n + 3) ∫ F² ≤ ∫ |∇^{S^{n+1}} F|²`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.YauMinimalHypersurfaceEigenvalue

open scoped BigOperators

lemma pcont_neg {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) :
    Continuous (fun x => -f x) := hf.neg

lemma pcont_pow {X : Type*} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f) (k : ℕ) :
    Continuous (fun x => (f x) ^ k) := hf.pow k

lemma cInt_neg_fn {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b)) :
    cInt a b (fun x => -f x) = -cInt a b f := by
  have hc : cInt a b (fun x => -f x) = cInt a b (fun x => (-1 : ℝ) * f x) :=
    cInt_congr hab (fun _ _ => by ring)
  rw [hc, cInt_const_mul hab (-1) hf]
  ring

lemma sq_le_sq_of_abs_le {x B : ℝ} (h : |x| ≤ B) : x ^ 2 ≤ B ^ 2 := by
  rw [← sq_abs x]
  exact pow_le_pow_left₀ (abs_nonneg x) h 2

/-- Named antiderivative `φ ↦ signedCInt 0 φ H` preventing `isDefEq` unfolding of `signedCInt`. -/
noncomputable def zeroAntideriv (H : ℝ → ℝ) (φ : ℝ) : ℝ :=
  signedCInt 0 φ H

/-! ## Section 1: Elementary Trigonometric Bounds and `[ε, π - ε]` Closing Principle -/

/-- Pure-kernel FTC proof that `π ≤ 4` via `∫_{π/4}^{π/2} sin x dx = cos(π/4) = √2 / 2`. -/
lemma pi_le_four_pure : Real.pi ≤ 4 := by
  have hab : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hftc : cInt (Real.pi / 4) (Real.pi / 2) Real.sin =
      (-Real.cos (Real.pi / 2)) - (-Real.cos (Real.pi / 4)) :=
    cInt_deriv_eq_sub hab Real.continuous_sin.continuousOn
      (fun x _ => (Real.hasDerivAt_cos x).neg.congr_deriv (by ring))
  have hmono :
      cInt (Real.pi / 4) (Real.pi / 2) (fun _ => Real.sin (Real.pi / 4)) ≤
        cInt (Real.pi / 4) (Real.pi / 2) Real.sin := by
    refine cInt_mono hab continuousOn_const Real.continuous_sin.continuousOn (fun x hx => ?_)
    exact Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [Real.pi_pos, hx.1]) hx.2 hx.1
  rw [cInt_const, hftc, Real.cos_pi_div_two, Real.sin_pi_div_four, Real.cos_pi_div_four] at hmono
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hlin : (Real.pi / 4) * (Real.sqrt 2 / 2) ≤ Real.sqrt 2 / 2 := by linarith
  have hdiv : Real.pi / 4 ≤ 1 :=
    le_of_mul_le_mul_right (by simpa only [one_mul] using hlin) (half_pos hs2)
  linarith

/-- For `0 ≤ φ`, `sin φ ≤ φ`. -/
lemma sin_le_self_of_nonneg {φ : ℝ} (hφ : 0 ≤ φ) : Real.sin φ ≤ φ := by
  have hftc : cInt 0 φ Real.cos = Real.sin φ - Real.sin 0 :=
    cInt_deriv_eq_sub hφ Real.continuous_cos.continuousOn
      (fun x _ => Real.hasDerivAt_sin x)
  have hmono : cInt 0 φ Real.cos ≤ cInt 0 φ (fun _ => (1 : ℝ)) :=
    cInt_mono hφ Real.continuous_cos.continuousOn continuousOn_const
      (fun x _ => Real.cos_le_one x)
  rw [hftc, Real.sin_zero, sub_zero, cInt_const] at hmono
  linarith

/-- On `[0, π / 2]`, `φ ≤ 2 * sin φ`. -/
lemma self_le_two_mul_sin_of_mem_Icc {φ : ℝ} (h0 : 0 ≤ φ) (h1 : φ ≤ Real.pi / 2) :
    φ ≤ 2 * Real.sin φ := by
  let g : ℝ → ℝ := fun x => 2 * Real.sin x - x
  let g' : ℝ → ℝ := fun x => 2 * Real.cos x - 1
  have hg'c : Continuous g' := pcont_sub (pcont_const_mul 2 Real.continuous_cos) (pcont_const 1)
  have hgd : ∀ x : ℝ, HasDerivAt g (g' x) x := fun x =>
    (((Real.hasDerivAt_sin x).const_mul 2).sub (hasDerivAt_id' x)).congr_deriv (by ring)
  by_cases hle : φ ≤ Real.pi / 3
  · have hftc : cInt 0 φ g' = g φ - g 0 :=
      cInt_deriv_eq_sub h0 hg'c.continuousOn (fun x _ => hgd x)
    have hnn : 0 ≤ cInt 0 φ g' := by
      refine cInt_nonneg h0 hg'c.continuousOn (fun x hx => ?_)
      have hcos : Real.cos (Real.pi / 3) ≤ Real.cos x :=
        Real.cos_le_cos_of_nonneg_of_le_pi hx.1 (by linarith [Real.pi_pos, hle])
          (le_trans hx.2 hle)
      rw [Real.cos_pi_div_three] at hcos
      dsimp [g']; linarith
    have hg0 : g 0 = 0 := by dsimp [g]; rw [Real.sin_zero]; ring
    dsimp [g] at hftc; linarith
  · have hlt : Real.pi / 3 < φ := not_le.mp hle
    have hftc : cInt φ (Real.pi / 2) g' = g (Real.pi / 2) - g φ :=
      cInt_deriv_eq_sub h1 hg'c.continuousOn (fun x _ => hgd x)
    have hnp : cInt φ (Real.pi / 2) g' ≤ 0 := by
      have h0' : 0 ≤ cInt φ (Real.pi / 2) (fun x => -g' x) := by
        refine cInt_nonneg h1 (pcont_neg hg'c).continuousOn (fun x hx => ?_)
        have hcos : Real.cos x ≤ Real.cos (Real.pi / 3) :=
          Real.cos_le_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
            (by linarith [Real.pi_pos, hx.2]) (le_trans (le_of_lt hlt) hx.1)
        rw [Real.cos_pi_div_three] at hcos
        dsimp [g']; linarith
      rw [cInt_neg_fn h1 hg'c.continuousOn] at h0'
      linarith
    have hgtop : 0 ≤ 2 * Real.sin (Real.pi / 2) - Real.pi / 2 := by
      rw [Real.sin_pi_div_two]; linarith [pi_le_four_pure]
    dsimp [g] at hftc; linarith

/-- On `[π / 2, π]`, `π - φ ≤ 2 * sin φ`. -/
lemma pi_sub_le_two_mul_sin_of_mem_Icc {φ : ℝ} (h0 : Real.pi / 2 ≤ φ) (h1 : φ ≤ Real.pi) :
    Real.pi - φ ≤ 2 * Real.sin φ := by
  have h := self_le_two_mul_sin_of_mem_Icc (φ := Real.pi - φ) (by linarith) (by linarith)
  rw [Real.sin_pi_sub] at h
  exact h

/-- For `x ∈ [0, 1]` and `r : ℕ`, `x ^ (r + 1) ≤ x` and `x ^ r ≤ 1`. -/
lemma pow_succ_le_self_of_unit {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (r : ℕ) :
    x ^ (r + 1) ≤ x := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [pow_succ]
      calc x ^ (r + 1) * x ≤ x * 1 := mul_le_mul ih hx1 hx0 hx0
        _ = x := mul_one x

lemma sin_pow_succ_le_sin {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ Real.pi) (r : ℕ) :
    (Real.sin ε) ^ (r + 1) ≤ Real.sin ε :=
  pow_succ_le_self_of_unit (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1) (Real.sin_le_one ε) r

/-- Any `C¹` function `u : ℝ → ℝ` with `u 0 = 0`, `u π = 0`, and `∀ φ ∈ [0, π], |u' φ| ≤ M₁`
(`0 ≤ M₁`) satisfies `|u φ| ≤ 2 * M₁ * sin φ` for all `φ ∈ [0, π]`. -/
lemma abs_le_two_mul_deriv_bound_mul_sin {u u' : ℝ → ℝ}
    (hu' : Continuous u') (hd : ∀ φ : ℝ, HasDerivAt u (u' φ) φ)
    (hu0 : u 0 = 0) (hupi : u Real.pi = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hbnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |u' φ| ≤ M₁)
    {φ : ℝ} (hφ : φ ∈ Set.Icc (0 : ℝ) Real.pi) :
    |u φ| ≤ 2 * M₁ * Real.sin φ := by
  by_cases hhalf : φ ≤ Real.pi / 2
  · have hftc : cInt 0 φ u' = u φ - u 0 :=
      cInt_deriv_eq_sub hφ.1 hu'.continuousOn (fun x _ => hd x)
    have habs := abs_cInt_le hφ.1 hu'.continuousOn (M := M₁)
      (fun x hx => hbnd x ⟨hx.1, le_trans hx.2 hφ.2⟩)
    rw [hftc, hu0, sub_zero, sub_zero] at habs
    have hsin := self_le_two_mul_sin_of_mem_Icc hφ.1 hhalf
    nlinarith
  · have hgt : Real.pi / 2 < φ := not_le.mp hhalf
    have hle : φ ≤ Real.pi := hφ.2
    have hftc : cInt φ Real.pi u' = u Real.pi - u φ :=
      cInt_deriv_eq_sub hle hu'.continuousOn (fun x _ => hd x)
    have habs := abs_cInt_le hle hu'.continuousOn (M := M₁)
      (fun x hx => hbnd x ⟨le_trans hφ.1 hx.1, hx.2⟩)
    rw [hftc, hupi, zero_sub, abs_neg] at habs
    have hsin := pi_sub_le_two_mul_sin_of_mem_Icc (le_of_lt hgt) hle
    nlinarith

/-- Reflection invariance on `[0, π]`: `∫_0^π f(π - φ) dφ = ∫_0^π f(φ) dφ`. -/
lemma cInt_zero_pi_reflect {f : ℝ → ℝ} (hf : Continuous f) :
    cInt 0 Real.pi (fun φ => f (Real.pi - φ)) = cInt 0 Real.pi f := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  let G : ℝ → ℝ := fun x => signedCInt 0 x f
  let F : ℝ → ℝ := fun φ => -G (Real.pi - φ)
  have hdF : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, HasDerivAt F (f (Real.pi - φ)) φ := by
    intro φ _
    have h1 := hasDerivAt_comp_affine1D (G := G) (a := -1) (b := Real.pi) (t := φ)
      (by
        have heq : (-1 : ℝ) * φ + Real.pi = Real.pi - φ := by ring
        rw [heq]
        exact hasDerivAt_signedCInt 0 hf (Real.pi - φ))
    have h2 : HasDerivAt (fun u => G (Real.pi - u)) (-f (Real.pi - φ)) φ := by
      have hfn : (fun u : ℝ => G ((-1 : ℝ) * u + Real.pi)) = (fun u => G (Real.pi - u)) := by
        funext u; ring_nf
      rw [hfn] at h1
      exact h1.congr_deriv (by ring)
    exact h2.neg.congr_deriv (by ring)
  have hfc_ref : ContinuousOn (fun φ => f (Real.pi - φ)) (Set.Icc 0 Real.pi) :=
    (pcont_comp hf (pcont_sub (pcont_const Real.pi) continuous_id)).continuousOn
  have hftc := cInt_deriv_eq_sub hpi hfc_ref hdF
  have hG0 : G 0 = 0 := by
    unfold G signedCInt
    split_ifs <;> simp [cInt_self]
  have hGpi : G Real.pi = cInt 0 Real.pi f := by
    unfold G signedCInt
    simp [hpi]
  rw [hftc]
  dsimp [F]
  rw [sub_self, hG0, sub_zero, hGpi]
  ring

/-- Any continuous function on `ℝ` antisymmetric under `φ ↦ π - φ` has zero integral on `[0, π]`. -/
lemma cInt_zero_pi_eq_zero_of_odd_pi {f : ℝ → ℝ} (hf : Continuous f)
    (hodd : ∀ φ : ℝ, f (Real.pi - φ) = -f φ) :
    cInt 0 Real.pi f = 0 := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have href := cInt_zero_pi_reflect hf
  have hcongr : cInt 0 Real.pi (fun φ => f (Real.pi - φ)) = -cInt 0 Real.pi f := by
    rw [cInt_congr hpi (fun φ _ => hodd φ), cInt_neg_fn hpi hf.continuousOn]
  linarith

/-- Closing principle from `[ε, π - ε]` to `[0, π]`: if `Φ, Ψ` are continuous and nonnegative on
`[0, π]` and `Λ * ∫_ε^{π-ε} Φ - C_err * sin ε ≤ ∫_ε^{π-ε} Ψ` holds for all `ε ∈ (0, π / 3)`,
then `Λ * ∫_0^π Φ ≤ ∫_0^π Ψ`. -/
lemma cInt_zero_pi_le_of_Icc_eps {Φ Ψ : ℝ → ℝ}
    (hΦ : Continuous Φ) (hΨ : Continuous Ψ)
    (_hΦ_nn : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ Φ φ)
    (hΨ_nn : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, 0 ≤ Ψ φ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (C_err : ℝ)
    (heps : ∀ ε : ℝ, 0 < ε → ε < Real.pi / 3 →
      Λ * cInt ε (Real.pi - ε) Φ - C_err * Real.sin ε ≤ cInt ε (Real.pi - ε) Ψ) :
    Λ * cInt 0 Real.pi Φ ≤ cInt 0 Real.pi Ψ := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) Real.pi) hΦ.continuousOn
  set B : ℝ := max B₀ 0 + 1
  have hB_pos : 0 < B := by positivity
  have hΦ_le : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, Φ φ ≤ B := by
    intro φ hφ
    have h := hB₀ φ hφ
    rw [Real.norm_eq_abs] at h
    have : Φ φ ≤ B₀ := le_trans (le_abs_self _) h
    have : B₀ ≤ max B₀ 0 := le_max_left _ _
    dsimp [B]; linarith
  by_contra hnot
  have hgap : 0 < Λ * cInt 0 Real.pi Φ - cInt 0 Real.pi Ψ := by linarith
  set K : ℝ := 2 * Λ * B + max C_err 0 + 1
  have hK_pos : 0 < K := by positivity
  set ε : ℝ := min (Real.pi / 4) ((Λ * cInt 0 Real.pi Φ - cInt 0 Real.pi Ψ) / (2 * K))
  have hε_pos : 0 < ε := lt_min (by linarith [Real.pi_pos]) (div_pos hgap (by positivity))
  have hε_lt : ε < Real.pi / 3 :=
    lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have h0ε : 0 ≤ ε := le_of_lt hε_pos
  have hεm : ε ≤ Real.pi - ε := by linarith
  have hmpi : Real.pi - ε ≤ Real.pi := by linarith
  -- Upper bound on ∫_ε^{π-ε} Ψ ≤ ∫_0^π Ψ:
  have hΨ_split1 := cInt_split h0ε (le_trans hεm hmpi) hΨ.continuousOn
  have hΨ_split2 := cInt_split hεm hmpi hΨ.continuousOn
  have hΨ_l : 0 ≤ cInt 0 ε Ψ :=
    cInt_nonneg h0ε hΨ.continuousOn
      (fun x hx => hΨ_nn x ⟨hx.1, le_trans hx.2 (le_trans hεm hmpi)⟩)
  have hΨ_r : 0 ≤ cInt (Real.pi - ε) Real.pi Ψ :=
    cInt_nonneg hmpi hΨ.continuousOn
      (fun x hx => hΨ_nn x ⟨le_trans (le_trans h0ε hεm) hx.1, hx.2⟩)
  have hΨ_le : cInt ε (Real.pi - ε) Ψ ≤ cInt 0 Real.pi Ψ := by linarith
  -- Lower bound on ∫_ε^{π-ε} Φ ≥ ∫_0^π Φ - 2 B ε:
  have hΦ_split1 := cInt_split h0ε (le_trans hεm hmpi) hΦ.continuousOn
  have hΦ_split2 := cInt_split hεm hmpi hΦ.continuousOn
  have hΦ_l : cInt 0 ε Φ ≤ ε * B := by
    have hm := cInt_mono h0ε hΦ.continuousOn continuousOn_const
      (fun x hx => hΦ_le x ⟨hx.1, le_trans hx.2 (le_trans hεm hmpi)⟩)
    rw [cInt_const] at hm; linarith
  have hΦ_r : cInt (Real.pi - ε) Real.pi Φ ≤ ε * B := by
    have hm := cInt_mono hmpi hΦ.continuousOn continuousOn_const
      (fun x hx => hΦ_le x ⟨le_trans (le_trans h0ε hεm) hx.1, hx.2⟩)
    rw [cInt_const] at hm; linarith
  have hΦ_ge : cInt 0 Real.pi Φ - 2 * B * ε ≤ cInt ε (Real.pi - ε) Φ := by linarith
  have hmain := heps ε hε_pos hε_lt
  have hsin_nn : 0 ≤ Real.sin ε :=
    Real.sin_nonneg_of_nonneg_of_le_pi h0ε (by linarith)
  have hsin_le : Real.sin ε ≤ ε := sin_le_self_of_nonneg h0ε
  have hCerr : C_err * Real.sin ε ≤ max C_err 0 * ε := by
    calc C_err * Real.sin ε ≤ max C_err 0 * Real.sin ε :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hsin_nn
      _ ≤ max C_err 0 * ε :=
          mul_le_mul_of_nonneg_left hsin_le (le_max_right _ _)
  have hΛ_ge : Λ * (cInt 0 Real.pi Φ - 2 * B * ε) ≤ Λ * cInt ε (Real.pi - ε) Φ :=
    mul_le_mul_of_nonneg_left hΦ_ge hΛ
  have hgap_le : Λ * cInt 0 Real.pi Φ - cInt 0 Real.pi Ψ ≤ K * ε := by
    dsimp [K]; nlinarith
  have hε_le : ε ≤ (Λ * cInt 0 Real.pi Φ - cInt 0 Real.pi Ψ) / (2 * K) := min_le_right _ _
  have hKε : K * ε ≤ (Λ * cInt 0 Real.pi Φ - cInt 0 Real.pi Ψ) / 2 := by
    calc K * ε ≤ K * ((Λ * cInt 0 Real.pi Φ - cInt 0 Real.pi Ψ) / (2 * K)) :=
          mul_le_mul_of_nonneg_left hε_le (le_of_lt hK_pos)
      _ = (Λ * cInt 0 Real.pi Φ - cInt 0 Real.pi Ψ) / 2 := by
          have hKn : K ≠ 0 := ne_of_gt hK_pos
          field_simp [hKn]
  linarith

/-! ## Section 2: Finite-Interval `[ε, π - ε]` 1D Dual Lichnerowicz + Additive Young Engine -/

/-- **Unified Weighted Antiderivative Endpoint Bound**:
If `H : ℝ → ℝ` is continuous with `∫_0^π H(s) ds = 0` and `|H(s)| ≤ M (sin s)^ν` on `[0, π]`,
then `W(φ) = signedCInt 0 φ H` is `C¹` on `ℝ` with `W(0) = W(π) = 0`, `W' = H`, and
`|W(φ)| ≤ 2 M (sin φ)^{ν + 1}` for all `φ ∈ [0, π]`. -/
lemma antideriv_sin_pow_bound {H : ℝ → ℝ} (hH : Continuous H)
    (hmean : cInt 0 Real.pi H = 0) (ν : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbnd : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H s| ≤ M * (Real.sin s) ^ ν) :
    zeroAntideriv H 0 = 0 ∧
      zeroAntideriv H Real.pi = 0 ∧
      Continuous (zeroAntideriv H) ∧
      (∀ φ : ℝ, HasDerivAt (zeroAntideriv H) (H φ) φ) ∧
      (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |zeroAntideriv H φ| ≤ 2 * M * (Real.sin φ) ^ (ν + 1)) := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have hW0 : zeroAntideriv H 0 = 0 := by
    unfold zeroAntideriv signedCInt
    split_ifs <;> simp [cInt_self]
  have hWpi : zeroAntideriv H Real.pi = 0 := by
    unfold zeroAntideriv signedCInt
    simp [hpi, hmean]
  have hdW : ∀ φ : ℝ, HasDerivAt (zeroAntideriv H) (H φ) φ := fun φ => by
    unfold zeroAntideriv; exact hasDerivAt_signedCInt 0 hH φ
  have hcW : Continuous (zeroAntideriv H) :=
    continuous_iff_continuousAt.mpr (fun φ => (hdW φ).continuousAt)
  refine ⟨hW0, hWpi, hcW, hdW, fun φ hφ => ?_⟩
  by_cases hhalf : φ ≤ Real.pi / 2
  · have hW_eq : zeroAntideriv H φ = cInt 0 φ H := by
      unfold zeroAntideriv signedCInt
      split_ifs with h
      · rfl
      · exfalso; exact h hφ.1
    rw [hW_eq]
    have hsin_φ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
    have habs := abs_cInt_le hφ.1 hH.continuousOn (M := M * (Real.sin φ) ^ ν) (fun s hs => by
      have hs_in : s ∈ Set.Icc (0 : ℝ) Real.pi := ⟨hs.1, le_trans hs.2 hφ.2⟩
      have hsin_le : Real.sin s ≤ Real.sin φ :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hs.1]) hhalf hs.2
      have hsin_s : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs_in.1 hs_in.2
      exact le_trans (hbnd s hs_in)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_s hsin_le ν) hM))
    rw [sub_zero] at habs
    have hφ_le := self_le_two_mul_sin_of_mem_Icc hφ.1 hhalf
    have hpow_nn : 0 ≤ (Real.sin φ) ^ ν := pow_nonneg hsin_φ ν
    calc |cInt 0 φ H| ≤ φ * (M * (Real.sin φ) ^ ν) := habs
      _ ≤ (2 * Real.sin φ) * (M * (Real.sin φ) ^ ν) :=
          mul_le_mul_of_nonneg_right hφ_le (mul_nonneg hM hpow_nn)
      _ = 2 * M * (Real.sin φ) ^ (ν + 1) := by rw [pow_succ]; ring
  · have hgt : Real.pi / 2 < φ := not_le.mp hhalf
    have hdiff := signedCInt_sub_eq_of_le hφ.2 hH (a := 0)
    change zeroAntideriv H Real.pi - zeroAntideriv H φ = cInt φ Real.pi H at hdiff
    rw [hWpi, zero_sub] at hdiff
    have hW_eq : |zeroAntideriv H φ| = |cInt φ Real.pi H| := by
      have : zeroAntideriv H φ = -cInt φ Real.pi H := by linarith
      rw [this, abs_neg]
    rw [hW_eq]
    have hsin_φ : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2
    have habs := abs_cInt_le hφ.2 hH.continuousOn (M := M * (Real.sin φ) ^ ν) (fun s hs => by
      have hs_in : s ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_trans hφ.1 hs.1, hs.2⟩
      have hsin_le : Real.sin s ≤ Real.sin φ := by
        rw [← Real.sin_pi_sub s, ← Real.sin_pi_sub φ]
        exact Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [Real.pi_pos, hs.2]) (by linarith) (by linarith [hs.1])
      have hsin_s : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi hs_in.1 hs_in.2
      exact le_trans (hbnd s hs_in)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_s hsin_le ν) hM))
    have hφ_le := pi_sub_le_two_mul_sin_of_mem_Icc (le_of_lt hgt) hφ.2
    have hpow_nn : 0 ≤ (Real.sin φ) ^ ν := pow_nonneg hsin_φ ν
    calc |cInt φ Real.pi H| ≤ (Real.pi - φ) * (M * (Real.sin φ) ^ ν) := habs
      _ ≤ (2 * Real.sin φ) * (M * (Real.sin φ) ^ ν) :=
          mul_le_mul_of_nonneg_right hφ_le (mul_nonneg hM hpow_nn)
      _ = 2 * M * (Real.sin φ) ^ (ν + 1) := by rw [pow_succ]; ring

/-- **Core Finite-Interval `[ε, π - ε]` Dual Lichnerowicz & Additive Young Step**:
For `0 < ε < π / 3` and weight `μ ≥ 1`, let `W' = g sin^μ` and `v = W / sin^{μ+1}` on `[ε, π - ε]`.
Then:
1. `∫_ε^{π-ε} g² sin^μ = ∫_ε^{π-ε} (v')² sin^{μ+2} + (μ + 1) ∫_ε^{π-ε} v² sin^{μ+2} + [B_v]_ε^{π-ε}`,
2. For every `Λ > 0`,
   `2 Λ ∫_ε^{π-ε} g² sin^μ ≤ 2 Λ [g W]_ε^{π-ε} + ∫_ε^{π-ε} (g')² sin^μ + Λ² ∫_ε^{π-ε} v² sin^{μ+2}`. -/
lemma dual_lichnerowicz_and_young_step_Icc
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 3) (μ : ℕ)
    {g g' W : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc ε (Real.pi - ε)))
    (hg' : ContinuousOn g' (Set.Icc ε (Real.pi - ε)))
    (hdg : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt g (g' φ) φ)
    (hdW : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt W (g φ * (Real.sin φ) ^ μ) φ) :
    let v : ℝ → ℝ := fun φ => W φ / (Real.sin φ) ^ (μ + 1)
    let v' : ℝ → ℝ := fun φ =>
      (g φ - ((μ + 1 : ℕ) : ℝ) * v φ * Real.cos φ) / Real.sin φ
    let Bv : ℝ → ℝ := fun φ =>
      ((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 * Real.cos φ * (Real.sin φ) ^ (μ + 1)
    ContinuousOn v (Set.Icc ε (Real.pi - ε)) ∧
    ContinuousOn v' (Set.Icc ε (Real.pi - ε)) ∧
    (∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt v (v' φ) φ) ∧
    (cInt ε (Real.pi - ε) (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ) =
      cInt ε (Real.pi - ε) (fun φ => (v' φ) ^ 2 * (Real.sin φ) ^ (μ + 2)) +
      ((μ + 1 : ℕ) : ℝ) *
        cInt ε (Real.pi - ε) (fun φ => (v φ) ^ 2 * (Real.sin φ) ^ (μ + 2)) +
      (Bv (Real.pi - ε) - Bv ε)) ∧
    (∀ {Λ : ℝ}, 0 < Λ →
      2 * Λ * cInt ε (Real.pi - ε) (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ) ≤
        2 * Λ * (g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε) +
        cInt ε (Real.pi - ε) (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ) +
        Λ ^ 2 * cInt ε (Real.pi - ε) (fun φ => (v φ) ^ 2 * (Real.sin φ) ^ (μ + 2))) := by
  intro v v' Bv
  have hab : ε ≤ Real.pi - ε := by linarith
  have hsin_pos : ∀ φ ∈ Set.Icc ε (Real.pi - ε), 0 < Real.sin φ :=
    fun φ hφ => Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
  have hW_c : ContinuousOn W (Set.Icc ε (Real.pi - ε)) :=
    fun φ hφ => (hdW φ hφ).continuousAt.continuousWithinAt
  have hv_c : ContinuousOn v (Set.Icc ε (Real.pi - ε)) :=
    hW_c.div (contOn_pt_pow Real.continuous_sin.continuousOn (μ + 1))
      (fun φ hφ => pow_ne_zero _ (ne_of_gt (hsin_pos φ hφ)))
  have hv'_c : ContinuousOn v' (Set.Icc ε (Real.pi - ε)) :=
    (contOn_pt_sub hg
      (contOn_pt_mul (contOn_pt_const_mul _ hv_c) Real.continuous_cos.continuousOn)).div
      Real.continuous_sin.continuousOn (fun φ hφ => ne_of_gt (hsin_pos φ hφ))
  have hdv : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt v (v' φ) φ := by
    intro φ hφ
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    have hsp_ne : (Real.sin φ) ^ (μ + 1) ≠ 0 := pow_ne_zero _ hs_ne
    have hd_pow : HasDerivAt (fun x => (Real.sin x) ^ (μ + 1))
        (((μ + 1 : ℕ) : ℝ) * (Real.sin φ) ^ μ * Real.cos φ) φ := by
      have h := (Real.hasDerivAt_sin φ).pow (μ + 1)
      exact h.congr_deriv (by push_cast; ring)
    refine ((hdW φ hφ).div hd_pow hsp_ne).congr_deriv ?_
    dsimp [v', v]
    have hpow2 : ((Real.sin φ) ^ (μ + 1)) ^ 2 = (Real.sin φ) ^ (μ + 1) * (Real.sin φ) ^ (μ + 1) := sq _
    have hps : (Real.sin φ) ^ (μ + 1) = (Real.sin φ) ^ μ * Real.sin φ := pow_succ _ _
    field_simp [hs_ne, hsp_ne]
    rw [hps]; ring
  refine ⟨hv_c, hv'_c, hdv, ?_, ?_⟩
  · -- 1. Dual Lichnerowicz identity on [ε, π - ε]:
    have hdBv : ∀ φ ∈ Set.Icc ε (Real.pi - ε),
        HasDerivAt Bv
          ((g φ) ^ 2 * (Real.sin φ) ^ μ -
            (v' φ) ^ 2 * (Real.sin φ) ^ (μ + 2) -
            ((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 * (Real.sin φ) ^ (μ + 2)) φ := by
      intro φ hφ
      have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
      have hd_v2 : HasDerivAt (fun x => (v x) ^ 2) (2 * v φ * v' φ) φ :=
        (phd_sq (hdv φ hφ)).congr_deriv (by ring)
      have hd_pow : HasDerivAt (fun x => (Real.sin x) ^ (μ + 1))
          (((μ + 1 : ℕ) : ℝ) * (Real.sin φ) ^ μ * Real.cos φ) φ :=
        ((Real.hasDerivAt_sin φ).pow (μ + 1)).congr_deriv (by push_cast; ring)
      have hd1 := phd_mul
        (phd_mul (phd_const_mul ((μ + 1 : ℕ) : ℝ) hd_v2) (Real.hasDerivAt_cos φ)) hd_pow
      refine hd1.congr_deriv ?_
      have hg_rel : g φ = v' φ * Real.sin φ + ((μ + 1 : ℕ) : ℝ) * v φ * Real.cos φ := by
        dsimp [v']; field_simp [hs_ne]; ring
      have hp1 : (Real.sin φ) ^ (μ + 1) = (Real.sin φ) ^ μ * Real.sin φ := pow_succ _ _
      have hp2 : (Real.sin φ) ^ (μ + 2) = (Real.sin φ) ^ μ * (Real.sin φ) ^ 2 := by
        rw [pow_succ, pow_succ]; ring
      rw [hg_rel, hp1, hp2]
      ring
    have hc1 : ContinuousOn (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ)
        (Set.Icc ε (Real.pi - ε)) :=
      contOn_pt_mul (contOn_pt_pow hg 2) (contOn_pt_pow Real.continuous_sin.continuousOn μ)
    have hc2 : ContinuousOn (fun φ => (v' φ) ^ 2 * (Real.sin φ) ^ (μ + 2))
        (Set.Icc ε (Real.pi - ε)) :=
      contOn_pt_mul (contOn_pt_pow hv'_c 2) (contOn_pt_pow Real.continuous_sin.continuousOn (μ + 2))
    have hc3 : ContinuousOn (fun φ => (v φ) ^ 2 * (Real.sin φ) ^ (μ + 2))
        (Set.Icc ε (Real.pi - ε)) :=
      contOn_pt_mul (contOn_pt_pow hv_c 2) (contOn_pt_pow Real.continuous_sin.continuousOn (μ + 2))
    have hftc := cInt_deriv_eq_sub hab
      (contOn_pt_sub (contOn_pt_sub hc1 hc2) (contOn_pt_const_mul _ hc3))
      (fun φ hφ => (hdBv φ hφ).congr_deriv (by ring))
    rw [cInt_sub hab (contOn_pt_sub hc1 hc2) (contOn_pt_const_mul _ hc3),
      cInt_sub hab hc1 hc2, cInt_const_mul hab _ hc3] at hftc
    linarith
  · -- 2. Additive Young completion of the square on [ε, π - ε]:
    intro Λ _hΛ
    have hd_gW : ∀ φ ∈ Set.Icc ε (Real.pi - ε),
        HasDerivAt (fun x => g x * W x)
          (g' φ * (v φ * (Real.sin φ) ^ (μ + 1)) + (g φ) ^ 2 * (Real.sin φ) ^ μ) φ := by
      intro φ hφ
      have hs_ne : (Real.sin φ) ^ (μ + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (hsin_pos φ hφ))
      have hWv : W φ = v φ * (Real.sin φ) ^ (μ + 1) := by
        dsimp [v]; exact (div_mul_cancel₀ _ hs_ne).symm
      refine ((hdg φ hφ).mul (hdW φ hφ)).congr_deriv ?_
      rw [hWv]; ring
    have hc_g'v : ContinuousOn (fun φ => g' φ * (v φ * (Real.sin φ) ^ (μ + 1)))
        (Set.Icc ε (Real.pi - ε)) :=
      contOn_pt_mul hg' (contOn_pt_mul hv_c (contOn_pt_pow Real.continuous_sin.continuousOn (μ + 1)))
    have hc_g2 : ContinuousOn (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ)
        (Set.Icc ε (Real.pi - ε)) :=
      contOn_pt_mul (contOn_pt_pow hg 2) (contOn_pt_pow Real.continuous_sin.continuousOn μ)
    have hftc := cInt_deriv_eq_sub hab (contOn_pt_add hc_g'v hc_g2) hd_gW
    rw [cInt_add hab hc_g'v hc_g2] at hftc
    have hc_d2 : ContinuousOn (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ)
        (Set.Icc ε (Real.pi - ε)) :=
      contOn_pt_mul (contOn_pt_pow hg' 2) (contOn_pt_pow Real.continuous_sin.continuousOn μ)
    have hc_v2 : ContinuousOn (fun φ => (v φ) ^ 2 * (Real.sin φ) ^ (μ + 2))
        (Set.Icc ε (Real.pi - ε)) :=
      contOn_pt_mul (contOn_pt_pow hv_c 2) (contOn_pt_pow Real.continuous_sin.continuousOn (μ + 2))
    have hyoung :
        cInt ε (Real.pi - ε)
          (fun φ => (-2 * Λ) * (g' φ * (v φ * (Real.sin φ) ^ (μ + 1)))) ≤
        cInt ε (Real.pi - ε)
          (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ +
            Λ ^ 2 * ((v φ) ^ 2 * (Real.sin φ) ^ (μ + 2))) := by
      refine cInt_mono hab (contOn_pt_const_mul _ hc_g'v)
        (contOn_pt_add hc_d2 (contOn_pt_const_mul _ hc_v2)) (fun φ hφ => ?_)
      have hsin_nn : 0 ≤ (Real.sin φ) ^ μ :=
        pow_nonneg (le_of_lt (hsin_pos φ hφ)) μ
      have hsq : 0 ≤ (g' φ + Λ * v φ * Real.sin φ) ^ 2 * (Real.sin φ) ^ μ :=
        mul_nonneg (sq_nonneg _) hsin_nn
      have hid :
          (g' φ) ^ 2 * (Real.sin φ) ^ μ +
            Λ ^ 2 * ((v φ) ^ 2 * (Real.sin φ) ^ (μ + 2)) -
            (-2 * Λ) * (g' φ * (v φ * (Real.sin φ) ^ (μ + 1))) =
          (g' φ + Λ * v φ * Real.sin φ) ^ 2 * (Real.sin φ) ^ μ := by
        rw [pow_succ, pow_succ]; ring
      linarith
    rw [cInt_const_mul hab _ hc_g'v,
      cInt_add hab hc_d2 (contOn_pt_const_mul _ hc_v2),
      cInt_const_mul hab _ hc_v2] at hyoung
    nlinarith

/-- **Finite-Interval 1D Rung 1 (`Λ_1(μ) = μ + 1`)** on `[ε, π - ε]` for any `(g, g', W)` with
`|g| ≤ M` and `|W φ| ≤ 2 M (sin φ)^{μ + 1}` on `[ε, π - ε]`. -/
lemma poincare_1d_rung1_core_Icc
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 3) (μ : ℕ)
    {g g' W : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc ε (Real.pi - ε)))
    (hg' : ContinuousOn g' (Set.Icc ε (Real.pi - ε)))
    (hdg : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt g (g' φ) φ)
    (hdW : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt W (g φ * (Real.sin φ) ^ μ) φ)
    {M : ℝ} (hM : 0 ≤ M)
    (hg_bnd : ∀ φ ∈ Set.Icc ε (Real.pi - ε), |g φ| ≤ M)
    (hW_bnd : ∀ φ ∈ Set.Icc ε (Real.pi - ε), |W φ| ≤ 2 * M * (Real.sin φ) ^ (μ + 1)) :
    ((μ + 1 : ℕ) : ℝ) * cInt ε (Real.pi - ε) (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ) -
      (16 * ((μ + 1 : ℕ) : ℝ) ^ 2 * M ^ 2) * Real.sin ε ≤
    cInt ε (Real.pi - ε) (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ) := by
  have hab : ε ≤ Real.pi - ε := by linarith
  obtain ⟨_, hv'_c, _, hdl, hyoung⟩ :=
    dual_lichnerowicz_and_young_step_Icc hε0 hε1 μ hg hg' hdg hdW
  set Λ : ℝ := ((μ + 1 : ℕ) : ℝ)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hy := hyoung hΛ_pos
  have hv'_nn : 0 ≤ cInt ε (Real.pi - ε)
      (fun φ => (((g φ - ((μ + 1 : ℕ) : ℝ) * (W φ / (Real.sin φ) ^ (μ + 1)) * Real.cos φ) /
        Real.sin φ)) ^ 2 * (Real.sin φ) ^ (μ + 2)) :=
    cInt_nonneg hab
      (contOn_pt_mul (contOn_pt_pow hv'_c 2) (contOn_pt_pow Real.continuous_sin.continuousOn (μ + 2)))
      (fun φ hφ => mul_nonneg (sq_nonneg _)
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])) _))
  -- Endpoint bounds at ε and π - ε:
  have hend : ∀ φ : ℝ, (φ = ε ∨ φ = Real.pi - ε) →
      |g φ * W φ| ≤ 2 * M ^ 2 * Real.sin ε ∧
      |((μ + 1 : ℕ) : ℝ) * (W φ / (Real.sin φ) ^ (μ + 1)) ^ 2 * Real.cos φ *
        (Real.sin φ) ^ (μ + 1)| ≤ 4 * Λ * M ^ 2 * Real.sin ε := by
    intro φ hφ_or
    have hφ_mem : φ ∈ Set.Icc ε (Real.pi - ε) := by
      rcases hφ_or with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hsin_eq : Real.sin φ = Real.sin ε := by
      rcases hφ_or with rfl | rfl
      · rfl
      · exact Real.sin_pi_sub ε
    have hsin_pos : 0 < Real.sin ε :=
      Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
    have hpow_le : (Real.sin ε) ^ (μ + 1) ≤ Real.sin ε :=
      sin_pow_succ_le_sin (le_of_lt hε0) (by linarith) μ
    have hg1 := hg_bnd φ hφ_mem
    have hW1 := hW_bnd φ hφ_mem
    rw [hsin_eq] at hW1
    have hv1 : |W φ / (Real.sin φ) ^ (μ + 1)| ≤ 2 * M := by
      rw [hsin_eq, abs_div, abs_of_pos (pow_pos hsin_pos _)]
      exact (div_le_iff₀ (pow_pos hsin_pos _)).mpr hW1
    constructor
    · rw [abs_mul]
      calc |g φ| * |W φ| ≤ M * (2 * M * (Real.sin ε) ^ (μ + 1)) :=
            mul_le_mul hg1 hW1 (abs_nonneg _) hM
        _ ≤ M * (2 * M * Real.sin ε) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hM
        _ = 2 * M ^ 2 * Real.sin ε := by ring
    · have hcos_le : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
      have hv2 : (W φ / (Real.sin φ) ^ (μ + 1)) ^ 2 ≤ 4 * M ^ 2 := by
        have hsq := sq_le_sq_of_abs_le hv1
        nlinarith
      have hsp_pos : 0 < (Real.sin φ) ^ (μ + 1) := by rw [hsin_eq]; exact pow_pos hsin_pos _
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos hΛ_pos, abs_sq, abs_of_pos hsp_pos]
      have hpow_le' : (Real.sin φ) ^ (μ + 1) ≤ Real.sin ε := by rwa [hsin_eq]
      calc Λ * (W φ / (Real.sin φ) ^ (μ + 1)) ^ 2 * |Real.cos φ| * (Real.sin φ) ^ (μ + 1)
          ≤ Λ * (4 * M ^ 2) * 1 * Real.sin ε := by
            have h1 : Λ * (W φ / (Real.sin φ) ^ (μ + 1)) ^ 2 ≤ Λ * (4 * M ^ 2) :=
              mul_le_mul_of_nonneg_left hv2 (le_of_lt hΛ_pos)
            have h2 : Λ * (W φ / (Real.sin φ) ^ (μ + 1)) ^ 2 * |Real.cos φ| ≤ Λ * (4 * M ^ 2) * 1 :=
              mul_le_mul h1 hcos_le (abs_nonneg _) (by positivity)
            exact mul_le_mul h2 hpow_le' (le_of_lt hsp_pos) (by positivity)
        _ = 4 * Λ * M ^ 2 * Real.sin ε := by ring
  obtain ⟨hgW_r, hBv_r⟩ := hend (Real.pi - ε) (Or.inr rfl)
  obtain ⟨hgW_l, hBv_l⟩ := hend ε (Or.inl rfl)
  have hgW_diff : g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε ≤ 4 * M ^ 2 * Real.sin ε := by
    have h1 := le_abs_self (g (Real.pi - ε) * W (Real.pi - ε))
    have h2 := neg_le_abs (g ε * W ε)
    linarith
  have hBv_diff :
      -(((μ + 1 : ℕ) : ℝ) * (W (Real.pi - ε) / (Real.sin (Real.pi - ε)) ^ (μ + 1)) ^ 2 *
          Real.cos (Real.pi - ε) * (Real.sin (Real.pi - ε)) ^ (μ + 1) -
        ((μ + 1 : ℕ) : ℝ) * (W ε / (Real.sin ε) ^ (μ + 1)) ^ 2 *
          Real.cos ε * (Real.sin ε) ^ (μ + 1)) ≤
      8 * Λ * M ^ 2 * Real.sin ε := by
    have h1 := neg_le_abs (((μ + 1 : ℕ) : ℝ) *
      (W (Real.pi - ε) / (Real.sin (Real.pi - ε)) ^ (μ + 1)) ^ 2 *
      Real.cos (Real.pi - ε) * (Real.sin (Real.pi - ε)) ^ (μ + 1))
    have h2 := le_abs_self (((μ + 1 : ℕ) : ℝ) *
      (W ε / (Real.sin ε) ^ (μ + 1)) ^ 2 * Real.cos ε * (Real.sin ε) ^ (μ + 1))
    linarith
  have hΛ_ge1 : 1 ≤ Λ := by
    dsimp [Λ]; exact_mod_cast (by omega : 1 ≤ μ + 1)
  have hsin_nn : 0 ≤ Real.sin ε :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith))
  -- From hdl and hv'_nn: Λ * V_ε ≤ I_ε + 8 Λ M² sin ε
  set Iε := cInt ε (Real.pi - ε) (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ)
  set Dε := cInt ε (Real.pi - ε) (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ)
  set Vε := cInt ε (Real.pi - ε)
    (fun φ => (W φ / (Real.sin φ) ^ (μ + 1)) ^ 2 * (Real.sin φ) ^ (μ + 2))
  set DVε := cInt ε (Real.pi - ε)
    (fun φ => (((g φ - ((μ + 1 : ℕ) : ℝ) * (W φ / (Real.sin φ) ^ (μ + 1)) * Real.cos φ) /
      Real.sin φ)) ^ 2 * (Real.sin φ) ^ (μ + 2))
  dsimp only at hdl hy
  change 0 ≤ DVε at hv'_nn
  change Iε = DVε + Λ * Vε +
    (((μ + 1 : ℕ) : ℝ) * (W (Real.pi - ε) / (Real.sin (Real.pi - ε)) ^ (μ + 1)) ^ 2 *
        Real.cos (Real.pi - ε) * (Real.sin (Real.pi - ε)) ^ (μ + 1) -
      ((μ + 1 : ℕ) : ℝ) * (W ε / (Real.sin ε) ^ (μ + 1)) ^ 2 *
        Real.cos ε * (Real.sin ε) ^ (μ + 1)) at hdl
  change 2 * Λ * Iε ≤ 2 * Λ * (g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε) + Dε + Λ ^ 2 * Vε at hy
  have hV_le : Λ * Vε ≤ Iε + 8 * Λ * M ^ 2 * Real.sin ε := by linarith
  have hΛV_le : Λ ^ 2 * Vε ≤ Λ * Iε + 8 * Λ ^ 2 * M ^ 2 * Real.sin ε := by
    calc Λ ^ 2 * Vε = Λ * (Λ * Vε) := by ring
      _ ≤ Λ * (Iε + 8 * Λ * M ^ 2 * Real.sin ε) :=
          mul_le_mul_of_nonneg_left hV_le (le_of_lt hΛ_pos)
      _ = Λ * Iε + 8 * Λ ^ 2 * M ^ 2 * Real.sin ε := by ring
  have h2Λ_gW : 2 * Λ * (g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε) ≤
      8 * Λ ^ 2 * M ^ 2 * Real.sin ε := by
    have h1 : Λ ≤ Λ ^ 2 := by nlinarith
    have hms : 0 ≤ M ^ 2 * Real.sin ε := mul_nonneg (sq_nonneg M) hsin_nn
    calc 2 * Λ * (g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε)
        ≤ 2 * Λ * (4 * M ^ 2 * Real.sin ε) :=
          mul_le_mul_of_nonneg_left hgW_diff (show 0 ≤ 2 * Λ by positivity)
      _ = (8 * Λ) * (M ^ 2 * Real.sin ε) := by ring
      _ ≤ (8 * Λ ^ 2) * (M ^ 2 * Real.sin ε) :=
          mul_le_mul_of_nonneg_right (by linarith) hms
      _ = 8 * Λ ^ 2 * M ^ 2 * Real.sin ε := by ring
  have hy2 : 2 * (Λ * Iε) ≤
      2 * Λ * (g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε) + Dε + Λ ^ 2 * Vε := by
    calc 2 * (Λ * Iε) = 2 * Λ * Iε := by ring
      _ ≤ _ := hy
  change Λ * Iε - (16 * Λ ^ 2 * M ^ 2) * Real.sin ε ≤ Dε
  have herr_eq : (16 * Λ ^ 2 * M ^ 2) * Real.sin ε = 16 * Λ ^ 2 * M ^ 2 * Real.sin ε := by ring
  rw [herr_eq]
  linarith

/-- **Global 1D Rung 1 (`Λ_1(μ) = μ + 1`) on `[0, π]`**:
For any globally `C¹` function `g` with `∫_0^π g(φ) sin^μ φ dφ = 0`,
`(μ + 1) ∫_0^π g(φ)² sin^μ φ dφ ≤ ∫_0^π (g'(φ))² sin^μ φ dφ`. -/
theorem poincare_1d_rung1 (μ : ℕ) {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hdg : ∀ φ : ℝ, HasDerivAt g (g' φ) φ)
    (hmean : cInt 0 Real.pi (fun φ => g φ * (Real.sin φ) ^ μ) = 0) :
    ((μ + 1 : ℕ) : ℝ) * cInt 0 Real.pi (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ) ≤
      cInt 0 Real.pi (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) Real.pi) hg.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hg_bnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |g φ| ≤ M := by
    intro φ hφ
    have h := hM₀ φ hφ; rw [Real.norm_eq_abs] at h
    exact le_trans h (le_max_left _ _)
  let H : ℝ → ℝ := fun s => g s * (Real.sin s) ^ μ
  have hHc : Continuous H := pcont_mul hg (pcont_pow Real.continuous_sin μ)
  have hHb : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H s| ≤ M * (Real.sin s) ^ μ := by
    intro s hs
    dsimp [H]; rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) _)]
    exact mul_le_mul_of_nonneg_right (hg_bnd s hs)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) _)
  obtain ⟨_, _, _, hdW, hWb⟩ := antideriv_sin_pow_bound hHc hmean μ hM_nn hHb
  refine cInt_zero_pi_le_of_Icc_eps
    (pcont_mul (pcont_sq hg) (pcont_pow Real.continuous_sin μ))
    (pcont_mul (pcont_sq hg') (pcont_pow Real.continuous_sin μ))
    (fun φ hφ => mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _))
    (fun φ hφ => mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _))
    (by positivity) (16 * ((μ + 1 : ℕ) : ℝ) ^ 2 * M ^ 2) (fun ε hε0 hε1 => ?_)
  have hsub : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact poincare_1d_rung1_core_Icc hε0 hε1 μ hg.continuousOn hg'.continuousOn
    (fun φ _ => hdg φ) (fun φ _ => hdW φ) hM_nn
    (fun φ hφ => hg_bnd φ (hsub hφ)) (fun φ hφ => hWb φ (hsub hφ))

/-- Helper: if `W' = g sin^μ`, `W(0) = W(π) = 0`, and `∫_0^π g(φ) cos φ sin^μ φ dφ = 0`,
then `∫_0^π W(φ) sin φ dφ = 0`. -/
lemma cInt_antideriv_mul_sin_eq_zero (μ : ℕ) {g W : ℝ → ℝ}
    (hg : Continuous g) (hW : Continuous W)
    (hW0 : W 0 = 0) (hWpi : W Real.pi = 0)
    (hdW : ∀ φ : ℝ, HasDerivAt W (g φ * (Real.sin φ) ^ μ) φ)
    (horth : cInt 0 Real.pi (fun φ => g φ * Real.cos φ * (Real.sin φ) ^ μ) = 0) :
    cInt 0 Real.pi (fun φ => W φ * Real.sin φ) = 0 := by
  have hpi : (0 : ℝ) ≤ Real.pi := le_of_lt Real.pi_pos
  have hd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi,
      HasDerivAt (fun x => W x * Real.cos x)
        (g φ * Real.cos φ * (Real.sin φ) ^ μ - W φ * Real.sin φ) φ :=
    fun φ _ => ((hdW φ).mul (Real.hasDerivAt_cos φ)).congr_deriv (by ring)
  have hc1 := (pcont_mul (pcont_mul hg Real.continuous_cos) (pcont_pow Real.continuous_sin μ)).continuousOn
    (s := Set.Icc 0 Real.pi)
  have hc2 := (pcont_mul hW Real.continuous_sin).continuousOn (s := Set.Icc 0 Real.pi)
  have hftc := cInt_deriv_eq_sub hpi (contOn_pt_sub hc1 hc2) hd
  rw [cInt_sub hpi hc1 hc2, hWpi, hW0, zero_mul, zero_mul, sub_zero, horth] at hftc
  linarith

/-- **Finite-Interval 1D Rung 2 (`Λ_2(μ) = 2(μ + 2)`)** on `[ε, π - ε]` for `(g, g', W, W₂)` with
`|g| ≤ M`, `|W φ| ≤ 2 M (sin φ)^{μ + 1}`, and `|W₂ φ| ≤ 4 M (sin φ)^{μ + 3}`. -/
lemma poincare_1d_rung2_core_Icc
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 3) (μ : ℕ)
    {g g' W W₂ : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc ε (Real.pi - ε)))
    (hg' : ContinuousOn g' (Set.Icc ε (Real.pi - ε)))
    (hdg : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt g (g' φ) φ)
    (hdW : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt W (g φ * (Real.sin φ) ^ μ) φ)
    (hdW₂ : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt W₂ (W φ * Real.sin φ) φ)
    {M : ℝ} (hM : 0 ≤ M)
    (hg_bnd : ∀ φ ∈ Set.Icc ε (Real.pi - ε), |g φ| ≤ M)
    (hW_bnd : ∀ φ ∈ Set.Icc ε (Real.pi - ε), |W φ| ≤ 2 * M * (Real.sin φ) ^ (μ + 1))
    (hW₂_bnd : ∀ φ ∈ Set.Icc ε (Real.pi - ε), |W₂ φ| ≤ 4 * M * (Real.sin φ) ^ (μ + 3)) :
    (2 * ((μ + 2 : ℕ) : ℝ)) * cInt ε (Real.pi - ε) (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ) -
      (160 * ((μ + 3 : ℕ) : ℝ) ^ 3 * M ^ 2) * Real.sin ε ≤
    cInt ε (Real.pi - ε) (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ) := by
  obtain ⟨hv_c, hv'_c, hdv, hdl, hyoung⟩ :=
    dual_lichnerowicz_and_young_step_Icc hε0 hε1 μ hg hg' hdg hdW
  let v : ℝ → ℝ := fun φ => W φ / (Real.sin φ) ^ (μ + 1)
  let v' : ℝ → ℝ := fun φ => (g φ - ((μ + 1 : ℕ) : ℝ) * v φ * Real.cos φ) / Real.sin φ
  have hsin_pos : ∀ φ ∈ Set.Icc ε (Real.pi - ε), 0 < Real.sin φ :=
    fun φ hφ => Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
  have hdW₂_v : ∀ φ ∈ Set.Icc ε (Real.pi - ε),
      HasDerivAt W₂ (v φ * (Real.sin φ) ^ (μ + 2)) φ := by
    intro φ hφ
    have hsp_ne : (Real.sin φ) ^ (μ + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (hsin_pos φ hφ))
    refine (hdW₂ φ hφ).congr_deriv ?_
    dsimp [v]; rw [pow_succ (Real.sin φ) (μ + 1), ← mul_assoc, div_mul_cancel₀ _ hsp_ne]
  have hv_bnd : ∀ φ ∈ Set.Icc ε (Real.pi - ε), |v φ| ≤ 2 * M := by
    intro φ hφ
    have hsp_pos : 0 < (Real.sin φ) ^ (μ + 1) := pow_pos (hsin_pos φ hφ) _
    dsimp [v]; rw [abs_div, abs_of_pos hsp_pos]
    exact (div_le_iff₀ hsp_pos).mpr (hW_bnd φ hφ)
  have hW₂_bnd' : ∀ φ ∈ Set.Icc ε (Real.pi - ε),
      |W₂ φ| ≤ 2 * (2 * M) * (Real.sin φ) ^ ((μ + 2) + 1) := by
    intro φ hφ
    calc |W₂ φ| ≤ 4 * M * (Real.sin φ) ^ (μ + 3) := hW₂_bnd φ hφ
      _ = 2 * (2 * M) * (Real.sin φ) ^ ((μ + 2) + 1) := by ring
  have hr1_v := poincare_1d_rung1_core_Icc hε0 hε1 (μ + 2) hv_c hv'_c hdv hdW₂_v
    (by positivity : 0 ≤ 2 * M) hv_bnd hW₂_bnd'
  set Λ : ℝ := 2 * ((μ + 2 : ℕ) : ℝ)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hy := hyoung hΛ_pos
  -- Endpoint bounds at ε and π - ε:
  have hend : ∀ φ : ℝ, (φ = ε ∨ φ = Real.pi - ε) →
      |g φ * W φ| ≤ 2 * M ^ 2 * Real.sin ε ∧
      |((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 * Real.cos φ * (Real.sin φ) ^ (μ + 1)| ≤
        4 * ((μ + 3 : ℕ) : ℝ) * M ^ 2 * Real.sin ε := by
    intro φ hφ_or
    have hφ_mem : φ ∈ Set.Icc ε (Real.pi - ε) := by
      rcases hφ_or with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hsin_eq : Real.sin φ = Real.sin ε := by
      rcases hφ_or with rfl | rfl
      · rfl
      · exact Real.sin_pi_sub ε
    have hsin_e : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
    have hpow_le : (Real.sin ε) ^ (μ + 1) ≤ Real.sin ε :=
      sin_pow_succ_le_sin (le_of_lt hε0) (by linarith) μ
    have hg1 := hg_bnd φ hφ_mem
    have hW1 := hW_bnd φ hφ_mem; rw [hsin_eq] at hW1
    have hv1 := hv_bnd φ hφ_mem
    constructor
    · rw [abs_mul]
      calc |g φ| * |W φ| ≤ M * (2 * M * (Real.sin ε) ^ (μ + 1)) :=
            mul_le_mul hg1 hW1 (abs_nonneg _) hM
        _ ≤ M * (2 * M * Real.sin ε) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hM
        _ = 2 * M ^ 2 * Real.sin ε := by ring
    · have hcos_le : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
      have hμ_le : ((μ + 1 : ℕ) : ℝ) ≤ ((μ + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : μ + 1 ≤ μ + 3)
      have hv2 : (v φ) ^ 2 ≤ 4 * M ^ 2 := by
        have hsq := sq_le_sq_of_abs_le hv1; nlinarith
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((μ + 1 : ℕ) : ℝ)),
        abs_sq, hsin_eq, abs_of_pos (pow_pos hsin_e _)]
      calc ((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 * |Real.cos φ| * (Real.sin ε) ^ (μ + 1)
          ≤ ((μ + 3 : ℕ) : ℝ) * (4 * M ^ 2) * 1 * Real.sin ε := by
            have h1 : ((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 ≤ ((μ + 3 : ℕ) : ℝ) * (4 * M ^ 2) :=
              mul_le_mul hμ_le hv2 (sq_nonneg _) (by positivity)
            have h2 : ((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 * |Real.cos φ| ≤
                ((μ + 3 : ℕ) : ℝ) * (4 * M ^ 2) * 1 :=
              mul_le_mul h1 hcos_le (abs_nonneg _) (by positivity)
            exact mul_le_mul h2 hpow_le (pow_nonneg (le_of_lt hsin_e) _) (by positivity)
        _ = 4 * ((μ + 3 : ℕ) : ℝ) * M ^ 2 * Real.sin ε := by ring
  obtain ⟨hgW_r, hBv_r⟩ := hend (Real.pi - ε) (Or.inr rfl)
  obtain ⟨hgW_l, hBv_l⟩ := hend ε (Or.inl rfl)
  have hgW_diff : g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε ≤ 4 * M ^ 2 * Real.sin ε := by
    have h1 := le_abs_self (g (Real.pi - ε) * W (Real.pi - ε))
    have h2 := neg_le_abs (g ε * W ε)
    linarith
  have hBv_diff :
      -(((μ + 1 : ℕ) : ℝ) * (v (Real.pi - ε)) ^ 2 * Real.cos (Real.pi - ε) *
          (Real.sin (Real.pi - ε)) ^ (μ + 1) -
        ((μ + 1 : ℕ) : ℝ) * (v ε) ^ 2 * Real.cos ε * (Real.sin ε) ^ (μ + 1)) ≤
      8 * ((μ + 3 : ℕ) : ℝ) * M ^ 2 * Real.sin ε := by
    have h1 := neg_le_abs (((μ + 1 : ℕ) : ℝ) * (v (Real.pi - ε)) ^ 2 *
      Real.cos (Real.pi - ε) * (Real.sin (Real.pi - ε)) ^ (μ + 1))
    have h2 := le_abs_self (((μ + 1 : ℕ) : ℝ) * (v ε) ^ 2 *
      Real.cos ε * (Real.sin ε) ^ (μ + 1))
    linarith
  set K : ℝ := ((μ + 3 : ℕ) : ℝ)
  have hK_ge3 : 3 ≤ K := by dsimp [K]; exact_mod_cast (by omega : 3 ≤ μ + 3)
  have hΛ_eq : Λ = 2 * (K - 1) := by dsimp [Λ, K]; push_cast; ring
  have hμ1_eq : ((μ + 1 : ℕ) : ℝ) = K - 2 := by dsimp [K]; push_cast; ring
  have hμ21_eq : ((μ + 2 + 1 : ℕ) : ℝ) = K := rfl
  set Iε := cInt ε (Real.pi - ε) (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ)
  set Dε := cInt ε (Real.pi - ε) (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ)
  set Vε := cInt ε (Real.pi - ε) (fun φ => (v φ) ^ 2 * (Real.sin φ) ^ (μ + 2))
  set DVε := cInt ε (Real.pi - ε) (fun φ => (v' φ) ^ 2 * (Real.sin φ) ^ (μ + 2))
  have hDV_nn : 0 ≤ DVε :=
    cInt_nonneg (by linarith)
      (contOn_pt_mul (contOn_pt_pow hv'_c 2) (contOn_pt_pow Real.continuous_sin.continuousOn (μ + 2)))
      (fun φ hφ => mul_nonneg (sq_nonneg _)
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])) _))
  dsimp only at hdl hy hr1_v
  change Iε = DVε + ((μ + 1 : ℕ) : ℝ) * Vε +
    (((μ + 1 : ℕ) : ℝ) * (v (Real.pi - ε)) ^ 2 * Real.cos (Real.pi - ε) *
        (Real.sin (Real.pi - ε)) ^ (μ + 1) -
      ((μ + 1 : ℕ) : ℝ) * (v ε) ^ 2 * Real.cos ε * (Real.sin ε) ^ (μ + 1)) at hdl
  change ((μ + 2 + 1 : ℕ) : ℝ) * Vε - (16 * ((μ + 2 + 1 : ℕ) : ℝ) ^ 2 * (2 * M) ^ 2) * Real.sin ε ≤ DVε at hr1_v
  change 2 * Λ * Iε ≤ 2 * Λ * (g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε) + Dε + Λ ^ 2 * Vε at hy
  have hsin_nn : 0 ≤ Real.sin ε :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith))
  have hV_le : Λ * Vε ≤ Iε + 72 * K ^ 2 * M ^ 2 * Real.sin ε := by
    have h64 : (16 * K ^ 2 * (2 * M) ^ 2) * Real.sin ε = 64 * K ^ 2 * M ^ 2 * Real.sin ε := by ring
    rw [hμ21_eq, h64] at hr1_v
    have hK_le_sq : K ≤ K ^ 2 := by nlinarith
    have h8 : 8 * K * M ^ 2 * Real.sin ε ≤ 8 * K ^ 2 * M ^ 2 * Real.sin ε :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hK_le_sq (by positivity : (0 : ℝ) ≤ 8)) (sq_nonneg M)) hsin_nn
    have hcomb : ((μ + 1 : ℕ) : ℝ) * Vε + K * Vε = Λ * Vε := by
      rw [hμ1_eq, hΛ_eq]; ring
    change -(_ - _) ≤ 8 * K * M ^ 2 * Real.sin ε at hBv_diff
    linarith
  have hΛV_le : Λ ^ 2 * Vε ≤ Λ * Iε + Λ * (72 * K ^ 2 * M ^ 2 * Real.sin ε) := by
    calc Λ ^ 2 * Vε = Λ * (Λ * Vε) := by ring
      _ ≤ Λ * (Iε + 72 * K ^ 2 * M ^ 2 * Real.sin ε) :=
          mul_le_mul_of_nonneg_left hV_le (le_of_lt hΛ_pos)
      _ = Λ * Iε + Λ * (72 * K ^ 2 * M ^ 2 * Real.sin ε) := by ring
  have h2Λ_gW := mul_le_mul_of_nonneg_left hgW_diff (show 0 ≤ 2 * Λ by positivity)
  have hcoeff : 2 * Λ * (4 * M ^ 2 * Real.sin ε) + Λ * (72 * K ^ 2 * M ^ 2 * Real.sin ε) ≤
      (160 * K ^ 3 * M ^ 2) * Real.sin ε := by
    have hK_le3 : K ≤ K ^ 3 := by
      have hK2 : K ≤ K ^ 2 := by nlinarith [hK_ge3]
      calc K ≤ K ^ 2 := hK2
        _ ≤ K ^ 2 * K := by nlinarith [hK_ge3, hK2]
        _ = K ^ 3 := by ring
    have hΛ_le : Λ ≤ 2 * K := by rw [hΛ_eq]; linarith
    have h1 : 8 * Λ ≤ 16 * K ^ 3 := by linarith
    have h2 : 72 * Λ * K ^ 2 ≤ 144 * K ^ 3 := by
      calc 72 * Λ * K ^ 2 = (72 * Λ) * K ^ 2 := by ring
        _ ≤ (72 * (2 * K)) * K ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg K)
        _ = 144 * K ^ 3 := by ring
    have hpoly : 8 * Λ + 72 * Λ * K ^ 2 ≤ 160 * K ^ 3 := by linarith
    have hms : 0 ≤ M ^ 2 * Real.sin ε := mul_nonneg (sq_nonneg M) hsin_nn
    calc 2 * Λ * (4 * M ^ 2 * Real.sin ε) + Λ * (72 * K ^ 2 * M ^ 2 * Real.sin ε)
        = (8 * Λ + 72 * Λ * K ^ 2) * (M ^ 2 * Real.sin ε) := by ring
      _ ≤ (160 * K ^ 3) * (M ^ 2 * Real.sin ε) := mul_le_mul_of_nonneg_right hpoly hms
      _ = (160 * K ^ 3 * M ^ 2) * Real.sin ε := by ring
  have hy2 : 2 * (Λ * Iε) ≤
      2 * Λ * (g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε) + Dε + Λ ^ 2 * Vε := by
    calc 2 * (Λ * Iε) = 2 * Λ * Iε := by ring
      _ ≤ _ := hy
  change Λ * Iε - (160 * K ^ 3 * M ^ 2) * Real.sin ε ≤ Dε
  linarith

/-- **Global 1D Rung 2 (`Λ_2(μ) = 2(μ + 2)`) on `[0, π]`**:
For any globally `C¹` function `g` with `∫_0^π g sin^μ = 0` and `∫_0^π g cos sin^μ = 0`,
`2(μ + 2) ∫_0^π g(φ)² sin^μ φ dφ ≤ ∫_0^π (g'(φ))² sin^μ φ dφ`. -/
theorem poincare_1d_rung2 (μ : ℕ) {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hdg : ∀ φ : ℝ, HasDerivAt g (g' φ) φ)
    (hmean : cInt 0 Real.pi (fun φ => g φ * (Real.sin φ) ^ μ) = 0)
    (horth : cInt 0 Real.pi (fun φ => g φ * Real.cos φ * (Real.sin φ) ^ μ) = 0) :
    (2 * ((μ + 2 : ℕ) : ℝ)) * cInt 0 Real.pi (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ) ≤
      cInt 0 Real.pi (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ) := by
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) Real.pi) hg.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hg_bnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |g φ| ≤ M := by
    intro φ hφ
    have h := hM₀ φ hφ; rw [Real.norm_eq_abs] at h
    exact le_trans h (le_max_left _ _)
  let H : ℝ → ℝ := fun s => g s * (Real.sin s) ^ μ
  have hHc : Continuous H := pcont_mul hg (pcont_pow Real.continuous_sin μ)
  have hHb : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H s| ≤ M * (Real.sin s) ^ μ := by
    intro s hs; dsimp [H]
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) _)]
    exact mul_le_mul_of_nonneg_right (hg_bnd s hs)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) _)
  obtain ⟨W, hW0, hWpi, hWc, hdW, hWb⟩ :
      ∃ W : ℝ → ℝ, W 0 = 0 ∧ W Real.pi = 0 ∧ Continuous W ∧
        (∀ φ : ℝ, HasDerivAt W (H φ) φ) ∧
        (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |W φ| ≤ 2 * M * (Real.sin φ) ^ (μ + 1)) :=
    ⟨zeroAntideriv H, antideriv_sin_pow_bound hHc hmean μ hM_nn hHb⟩
  have hmean₂ : cInt 0 Real.pi (fun φ => W φ * Real.sin φ) = 0 :=
    cInt_antideriv_mul_sin_eq_zero μ hg hWc hW0 hWpi hdW horth
  let H₂ : ℝ → ℝ := fun s => W s * Real.sin s
  have hH₂c : Continuous H₂ := pcont_mul hWc Real.continuous_sin
  have hH₂b : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H₂ s| ≤ (2 * M) * (Real.sin s) ^ (μ + 2) := by
    intro s hs; dsimp [H₂]
    have hsin_s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
    rw [abs_mul, abs_of_nonneg hsin_s]
    calc |W s| * Real.sin s ≤ (2 * M * (Real.sin s) ^ (μ + 1)) * Real.sin s :=
          mul_le_mul_of_nonneg_right (hWb s hs) hsin_s
      _ = (2 * M) * (Real.sin s) ^ (μ + 2) := by rw [pow_succ]; ring
  obtain ⟨W₂, _, _, _, hdW₂, hW₂b⟩ :
      ∃ W₂ : ℝ → ℝ, W₂ 0 = 0 ∧ W₂ Real.pi = 0 ∧ Continuous W₂ ∧
        (∀ φ : ℝ, HasDerivAt W₂ (H₂ φ) φ) ∧
        (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |W₂ φ| ≤ 2 * (2 * M) * (Real.sin φ) ^ (μ + 3)) :=
    ⟨zeroAntideriv H₂, antideriv_sin_pow_bound hH₂c hmean₂ (μ + 2) (by positivity) hH₂b⟩
  have hW₂b' : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
      |W₂ s| ≤ 4 * M * (Real.sin s) ^ (μ + 3) := by
    intro s hs; calc |W₂ s| ≤ 2 * (2 * M) * (Real.sin s) ^ (μ + 3) := hW₂b s hs
      _ = 4 * M * (Real.sin s) ^ (μ + 3) := by ring
  refine cInt_zero_pi_le_of_Icc_eps
    (pcont_mul (pcont_sq hg) (pcont_pow Real.continuous_sin μ))
    (pcont_mul (pcont_sq hg') (pcont_pow Real.continuous_sin μ))
    (fun φ hφ => mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _))
    (fun φ hφ => mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _))
    (by positivity) (160 * ((μ + 3 : ℕ) : ℝ) ^ 3 * M ^ 2) (fun ε hε0 hε1 => ?_)
  have hsub : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  exact poincare_1d_rung2_core_Icc hε0 hε1 μ hg.continuousOn hg'.continuousOn
    (fun φ _ => hdg φ) (fun φ _ => hdW φ) (fun φ _ => hdW₂ φ) hM_nn
    (fun φ hφ => hg_bnd φ (hsub hφ)) (fun φ hφ => hWb φ (hsub hφ))
    (fun φ hφ => hW₂b' φ (hsub hφ))

/-- **Global 1D Rung 3 (`Λ_3(μ) = 3(μ + 3)`) on `[0, π]`**:
For any globally `C¹` function `g` satisfying `g(π - φ) = -g(φ)` and `∫_0^π g cos sin^μ = 0`,
`3(μ + 3) ∫_0^π g(φ)² sin^μ φ dφ ≤ ∫_0^π (g'(φ))² sin^μ φ dφ`. -/
theorem poincare_1d_rung3 (μ : ℕ) {g g' : ℝ → ℝ}
    (hg : Continuous g) (hg' : Continuous g')
    (hdg : ∀ φ : ℝ, HasDerivAt g (g' φ) φ)
    (hodd : ∀ φ : ℝ, g (Real.pi - φ) = -g φ)
    (horth : cInt 0 Real.pi (fun φ => g φ * Real.cos φ * (Real.sin φ) ^ μ) = 0) :
    (3 * ((μ + 3 : ℕ) : ℝ)) * cInt 0 Real.pi (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ) ≤
      cInt 0 Real.pi (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ) := by
  have hH_odd : ∀ φ : ℝ, g (Real.pi - φ) * (Real.sin (Real.pi - φ)) ^ μ =
      -(g φ * (Real.sin φ) ^ μ) := by
    intro φ; rw [hodd φ, Real.sin_pi_sub]; ring
  let H : ℝ → ℝ := fun s => g s * (Real.sin s) ^ μ
  have hHc : Continuous H := pcont_mul hg (pcont_pow Real.continuous_sin μ)
  have hmean : cInt 0 Real.pi H = 0 := cInt_zero_pi_eq_zero_of_odd_pi hHc hH_odd
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (0 : ℝ) Real.pi) hg.continuousOn
  set M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hg_bnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |g φ| ≤ M := by
    intro φ hφ
    have h := hM₀ φ hφ; rw [Real.norm_eq_abs] at h
    exact le_trans h (le_max_left _ _)
  have hHb : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H s| ≤ M * (Real.sin s) ^ μ := by
    intro s hs; dsimp [H]
    rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) _)]
    exact mul_le_mul_of_nonneg_right (hg_bnd s hs)
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2) _)
  obtain ⟨W, hW0, hWpi, hWc, hdW, hWb⟩ :
      ∃ W : ℝ → ℝ, W 0 = 0 ∧ W Real.pi = 0 ∧ Continuous W ∧
        (∀ φ : ℝ, HasDerivAt W (H φ) φ) ∧
        (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |W φ| ≤ 2 * M * (Real.sin φ) ^ (μ + 1)) :=
    ⟨zeroAntideriv H, antideriv_sin_pow_bound hHc hmean μ hM_nn hHb⟩
  -- Symmetry W(π - φ) = W(φ):
  have hW_even : ∀ φ : ℝ, W (Real.pi - φ) = W φ := by
    intro φ
    let Δ : ℝ → ℝ := fun x => W (Real.pi - x) - W x
    have hdΔ : ∀ x : ℝ, HasDerivAt Δ 0 x := by
      intro x
      have h1 := hasDerivAt_comp_affine1D (G := W) (a := -1) (b := Real.pi) (t := x)
        (by
          have heq : (-1 : ℝ) * x + Real.pi = Real.pi - x := by ring
          rw [heq]; exact hdW (Real.pi - x))
      have h2 : HasDerivAt (fun u => W (Real.pi - u)) (-H (Real.pi - x)) x := by
        have hfn : (fun u : ℝ => W ((-1 : ℝ) * u + Real.pi)) = (fun u => W (Real.pi - u)) := by
          funext u; ring_nf
        rw [hfn] at h1; exact h1.congr_deriv (by ring)
      refine (h2.sub (hdW x)).congr_deriv ?_
      dsimp [H]; rw [hH_odd x]; ring
    have hΔ0 : Δ 0 = 0 := by dsimp [Δ]; rw [sub_zero, hWpi, hW0, sub_self]
    by_cases h0 : 0 ≤ φ
    · have hftc := cInt_deriv_eq_sub h0 continuousOn_const (fun x _ => hdΔ x)
      rw [cInt_const, hΔ0] at hftc
      dsimp [Δ] at hftc; linarith
    · have hle : φ ≤ 0 := le_of_lt (not_le.mp h0)
      have hftc := cInt_deriv_eq_sub hle continuousOn_const (fun x _ => hdΔ x)
      rw [cInt_const, hΔ0] at hftc
      dsimp [Δ] at hftc; linarith
  have hmean₂ : cInt 0 Real.pi (fun φ => W φ * Real.sin φ) = 0 :=
    cInt_antideriv_mul_sin_eq_zero μ hg hWc hW0 hWpi hdW horth
  let H₂ : ℝ → ℝ := fun s => W s * Real.sin s
  have hH₂c : Continuous H₂ := pcont_mul hWc Real.continuous_sin
  have hH₂b : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H₂ s| ≤ (2 * M) * (Real.sin s) ^ (μ + 2) := by
    intro s hs; dsimp [H₂]
    have hsin_s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
    rw [abs_mul, abs_of_nonneg hsin_s]
    calc |W s| * Real.sin s ≤ (2 * M * (Real.sin s) ^ (μ + 1)) * Real.sin s :=
          mul_le_mul_of_nonneg_right (hWb s hs) hsin_s
      _ = (2 * M) * (Real.sin s) ^ (μ + 2) := by rw [pow_succ]; ring
  obtain ⟨W₂, hW₂0, hW₂pi, hW₂c, hdW₂, hW₂b⟩ :
      ∃ W₂ : ℝ → ℝ, W₂ 0 = 0 ∧ W₂ Real.pi = 0 ∧ Continuous W₂ ∧
        (∀ φ : ℝ, HasDerivAt W₂ (H₂ φ) φ) ∧
        (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |W₂ φ| ≤ 2 * (2 * M) * (Real.sin φ) ^ (μ + 3)) :=
    ⟨zeroAntideriv H₂, antideriv_sin_pow_bound hH₂c hmean₂ (μ + 2) (by positivity) hH₂b⟩
  have hW₂b' : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
      |W₂ s| ≤ 4 * M * (Real.sin s) ^ (μ + 3) := by
    intro s hs; calc |W₂ s| ≤ 2 * (2 * M) * (Real.sin s) ^ (μ + 3) := hW₂b s hs
      _ = 4 * M * (Real.sin s) ^ (μ + 3) := by ring
  -- Since W(π - φ) = W(φ), W(φ) * cos φ * sin φ is odd around π / 2, so ∫_0^π W₂ sin = 0!
  have horth₂ : cInt 0 Real.pi (fun φ => W φ * Real.cos φ * Real.sin φ) = 0 := by
    refine cInt_zero_pi_eq_zero_of_odd_pi
      (pcont_mul (pcont_mul hWc Real.continuous_cos) Real.continuous_sin) (fun φ => ?_)
    rw [hW_even φ, Real.cos_pi_sub, Real.sin_pi_sub]; ring
  have hmean₃ : cInt 0 Real.pi (fun φ => W₂ φ * Real.sin φ) = 0 := by
    have hd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi,
        HasDerivAt (fun x => W₂ x * Real.cos x)
          (W φ * Real.cos φ * Real.sin φ - W₂ φ * Real.sin φ) φ :=
      fun φ _ => ((hdW₂ φ).mul (Real.hasDerivAt_cos φ)).congr_deriv (by dsimp [H₂]; ring)
    have hc1 := (pcont_mul (pcont_mul hWc Real.continuous_cos) Real.continuous_sin).continuousOn
      (s := Set.Icc 0 Real.pi)
    have hc2 := (pcont_mul hW₂c Real.continuous_sin).continuousOn (s := Set.Icc 0 Real.pi)
    have hftc := cInt_deriv_eq_sub (le_of_lt Real.pi_pos) (contOn_pt_sub hc1 hc2) hd
    rw [cInt_sub (le_of_lt Real.pi_pos) hc1 hc2, hW₂pi, hW₂0, zero_mul, zero_mul, sub_zero,
      horth₂] at hftc
    linarith only [hftc]
  let H₃ : ℝ → ℝ := fun s => W₂ s * Real.sin s
  have hH₃c : Continuous H₃ := pcont_mul hW₂c Real.continuous_sin
  have hH₃b : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H₃ s| ≤ (4 * M) * (Real.sin s) ^ (μ + 4) := by
    intro s hs; dsimp [H₃]
    have hsin_s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
    rw [abs_mul, abs_of_nonneg hsin_s]
    calc |W₂ s| * Real.sin s ≤ (4 * M * (Real.sin s) ^ (μ + 3)) * Real.sin s :=
          mul_le_mul_of_nonneg_right (hW₂b' s hs) hsin_s
      _ = (4 * M) * (Real.sin s) ^ (μ + 4) := by rw [pow_succ]; ring
  obtain ⟨W₃, _, _, _, hdW₃, hW₃b⟩ :
      ∃ W₃ : ℝ → ℝ, W₃ 0 = 0 ∧ W₃ Real.pi = 0 ∧ Continuous W₃ ∧
        (∀ φ : ℝ, HasDerivAt W₃ (H₃ φ) φ) ∧
        (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |W₃ φ| ≤ 2 * (4 * M) * (Real.sin φ) ^ (μ + 5)) :=
    ⟨zeroAntideriv H₃, antideriv_sin_pow_bound hH₃c hmean₃ (μ + 4) (by positivity) hH₃b⟩
  have hW₃b' : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi,
      |W₃ s| ≤ 8 * M * (Real.sin s) ^ (μ + 5) := by
    intro s hs; calc |W₃ s| ≤ 2 * (4 * M) * (Real.sin s) ^ (μ + 5) := hW₃b s hs
      _ = 8 * M * (Real.sin s) ^ (μ + 5) := by ring
  -- Close on [ε, π - ε] using Rung 2 on v at weight μ + 2!
  set C_tot : ℝ := 2000 * ((μ + 5 : ℕ) : ℝ) ^ 4 * M ^ 2
  refine cInt_zero_pi_le_of_Icc_eps
    (pcont_mul (pcont_sq hg) (pcont_pow Real.continuous_sin μ))
    (pcont_mul (pcont_sq hg') (pcont_pow Real.continuous_sin μ))
    (fun φ hφ => mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _))
    (fun φ hφ => mul_nonneg (sq_nonneg _) (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hφ.1 hφ.2) _))
    (by positivity) C_tot (fun ε hε0 hε1 => ?_)
  have hsub : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨hv_c, hv'_c, hdv, hdl, hyoung⟩ :=
    dual_lichnerowicz_and_young_step_Icc hε0 hε1 μ hg.continuousOn hg'.continuousOn
      (fun φ _ => hdg φ) (fun φ _ => hdW φ)
  let v : ℝ → ℝ := fun φ => W φ / (Real.sin φ) ^ (μ + 1)
  let v' : ℝ → ℝ := fun φ => (g φ - ((μ + 1 : ℕ) : ℝ) * v φ * Real.cos φ) / Real.sin φ
  have hsin_pos : ∀ φ ∈ Set.Icc ε (Real.pi - ε), 0 < Real.sin φ :=
    fun φ hφ => Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
  have hdW₂_v : ∀ φ ∈ Set.Icc ε (Real.pi - ε),
      HasDerivAt W₂ (v φ * (Real.sin φ) ^ (μ + 2)) φ := by
    intro φ hφ
    have hsp_ne : (Real.sin φ) ^ (μ + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt (hsin_pos φ hφ))
    refine (hdW₂ φ).congr_deriv ?_
    dsimp [H₂, v]; rw [pow_succ (Real.sin φ) (μ + 1), ← mul_assoc, div_mul_cancel₀ _ hsp_ne]
  have hv_bnd : ∀ φ ∈ Set.Icc ε (Real.pi - ε), |v φ| ≤ 2 * M := by
    intro φ hφ
    have hsp_pos : 0 < (Real.sin φ) ^ (μ + 1) := pow_pos (hsin_pos φ hφ) _
    dsimp [v]; rw [abs_div, abs_of_pos hsp_pos]
    exact (div_le_iff₀ hsp_pos).mpr (hWb φ (hsub hφ))
  have hr2_v := poincare_1d_rung2_core_Icc hε0 hε1 (μ + 2) hv_c hv'_c hdv hdW₂_v
    (fun φ _ => hdW₃ φ) (M := 2 * M) (by positivity) hv_bnd
    (fun φ hφ => by
      calc |W₂ φ| ≤ 4 * M * (Real.sin φ) ^ (μ + 3) := hW₂b' φ (hsub hφ)
        _ = 2 * (2 * M) * (Real.sin φ) ^ ((μ + 2) + 1) := by ring)
    (fun φ hφ => by
      calc |W₃ φ| ≤ 8 * M * (Real.sin φ) ^ (μ + 5) := hW₃b' φ (hsub hφ)
        _ = 4 * (2 * M) * (Real.sin φ) ^ ((μ + 2) + 3) := by ring)
  set Λ : ℝ := 3 * ((μ + 3 : ℕ) : ℝ)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hy := hyoung hΛ_pos
  have hend : ∀ φ : ℝ, (φ = ε ∨ φ = Real.pi - ε) →
      |g φ * W φ| ≤ 2 * M ^ 2 * Real.sin ε ∧
      |((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 * Real.cos φ * (Real.sin φ) ^ (μ + 1)| ≤
        4 * ((μ + 5 : ℕ) : ℝ) * M ^ 2 * Real.sin ε := by
    intro φ hφ_or
    have hφ_mem : φ ∈ Set.Icc ε (Real.pi - ε) := by
      rcases hφ_or with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hsin_eq : Real.sin φ = Real.sin ε := by
      rcases hφ_or with rfl | rfl
      · rfl
      · exact Real.sin_pi_sub ε
    have hsin_e : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
    have hpow_le : (Real.sin ε) ^ (μ + 1) ≤ Real.sin ε :=
      sin_pow_succ_le_sin (le_of_lt hε0) (by linarith) μ
    have hg1 := hg_bnd φ (hsub hφ_mem)
    have hW1 := hWb φ (hsub hφ_mem); rw [hsin_eq] at hW1
    have hv1 := hv_bnd φ hφ_mem
    constructor
    · rw [abs_mul]
      calc |g φ| * |W φ| ≤ M * (2 * M * (Real.sin ε) ^ (μ + 1)) :=
            mul_le_mul hg1 hW1 (abs_nonneg _) hM_nn
        _ ≤ M * (2 * M * Real.sin ε) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hM_nn
        _ = 2 * M ^ 2 * Real.sin ε := by ring
    · have hcos_le : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
      have hμ_le : ((μ + 1 : ℕ) : ℝ) ≤ ((μ + 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : μ + 1 ≤ μ + 5)
      have hv2 : (v φ) ^ 2 ≤ 4 * M ^ 2 := by
        have hsq := sq_le_sq_of_abs_le hv1; nlinarith
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((μ + 1 : ℕ) : ℝ)),
        abs_sq, hsin_eq, abs_of_pos (pow_pos hsin_e _)]
      calc ((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 * |Real.cos φ| * (Real.sin ε) ^ (μ + 1)
          ≤ ((μ + 5 : ℕ) : ℝ) * (4 * M ^ 2) * 1 * Real.sin ε := by
            have h1 : ((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 ≤ ((μ + 5 : ℕ) : ℝ) * (4 * M ^ 2) :=
              mul_le_mul hμ_le hv2 (sq_nonneg _) (by positivity)
            have h2 : ((μ + 1 : ℕ) : ℝ) * (v φ) ^ 2 * |Real.cos φ| ≤
                ((μ + 5 : ℕ) : ℝ) * (4 * M ^ 2) * 1 :=
              mul_le_mul h1 hcos_le (abs_nonneg _) (by positivity)
            exact mul_le_mul h2 hpow_le (pow_nonneg (le_of_lt hsin_e) _) (by positivity)
        _ = 4 * ((μ + 5 : ℕ) : ℝ) * M ^ 2 * Real.sin ε := by ring
  obtain ⟨hgW_r, hBv_r⟩ := hend (Real.pi - ε) (Or.inr rfl)
  obtain ⟨hgW_l, hBv_l⟩ := hend ε (Or.inl rfl)
  have hgW_diff : g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε ≤ 4 * M ^ 2 * Real.sin ε := by
    have h1 := le_abs_self (g (Real.pi - ε) * W (Real.pi - ε))
    have h2 := neg_le_abs (g ε * W ε)
    linarith
  have hBv_diff :
      -(((μ + 1 : ℕ) : ℝ) * (v (Real.pi - ε)) ^ 2 * Real.cos (Real.pi - ε) *
          (Real.sin (Real.pi - ε)) ^ (μ + 1) -
        ((μ + 1 : ℕ) : ℝ) * (v ε) ^ 2 * Real.cos ε * (Real.sin ε) ^ (μ + 1)) ≤
      8 * ((μ + 5 : ℕ) : ℝ) * M ^ 2 * Real.sin ε := by
    have h1 := neg_le_abs (((μ + 1 : ℕ) : ℝ) * (v (Real.pi - ε)) ^ 2 *
      Real.cos (Real.pi - ε) * (Real.sin (Real.pi - ε)) ^ (μ + 1))
    have h2 := le_abs_self (((μ + 1 : ℕ) : ℝ) * (v ε) ^ 2 *
      Real.cos ε * (Real.sin ε) ^ (μ + 1))
    linarith
  set K : ℝ := ((μ + 5 : ℕ) : ℝ)
  have hK_ge5 : 5 ≤ K := by dsimp [K]; exact_mod_cast (by omega : 5 ≤ μ + 5)
  have hΛ_eq : Λ = 3 * (K - 2) := by dsimp [Λ, K]; push_cast; ring
  have hμ1_eq : ((μ + 1 : ℕ) : ℝ) = K - 4 := by dsimp [K]; push_cast; ring
  have hμ22_eq : ((μ + 2 + 2 : ℕ) : ℝ) = K - 1 := by dsimp [K]; push_cast; ring
  have hμ23_eq : ((μ + 2 + 3 : ℕ) : ℝ) = K := rfl
  set Iε := cInt ε (Real.pi - ε) (fun φ => (g φ) ^ 2 * (Real.sin φ) ^ μ)
  set Dε := cInt ε (Real.pi - ε) (fun φ => (g' φ) ^ 2 * (Real.sin φ) ^ μ)
  set Vε := cInt ε (Real.pi - ε) (fun φ => (v φ) ^ 2 * (Real.sin φ) ^ (μ + 2))
  set DVε := cInt ε (Real.pi - ε) (fun φ => (v' φ) ^ 2 * (Real.sin φ) ^ (μ + 2))
  have hDV_nn : 0 ≤ DVε :=
    cInt_nonneg (by linarith)
      (contOn_pt_mul (contOn_pt_pow hv'_c 2) (contOn_pt_pow Real.continuous_sin.continuousOn (μ + 2)))
      (fun φ hφ => mul_nonneg (sq_nonneg _)
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])) _))
  dsimp only at hdl hy hr2_v
  change Iε = DVε + ((μ + 1 : ℕ) : ℝ) * Vε +
    (((μ + 1 : ℕ) : ℝ) * (v (Real.pi - ε)) ^ 2 * Real.cos (Real.pi - ε) *
        (Real.sin (Real.pi - ε)) ^ (μ + 1) -
      ((μ + 1 : ℕ) : ℝ) * (v ε) ^ 2 * Real.cos ε * (Real.sin ε) ^ (μ + 1)) at hdl
  change (2 * ((μ + 2 + 2 : ℕ) : ℝ)) * Vε -
    (160 * ((μ + 2 + 3 : ℕ) : ℝ) ^ 3 * (2 * M) ^ 2) * Real.sin ε ≤ DVε at hr2_v
  change 2 * Λ * Iε ≤ 2 * Λ * (g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε) + Dε + Λ ^ 2 * Vε at hy
  have hsin_nn : 0 ≤ Real.sin ε :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith))
  have hK1 : 1 ≤ K := by linarith only [hK_ge5]
  have hK_le3 : K ≤ K ^ 3 := le_self_pow₀ hK1 (by decide)
  have hK_le4 : K ≤ K ^ 4 := le_self_pow₀ hK1 (by decide)
  have hV_le : Λ * Vε ≤ Iε + 648 * K ^ 3 * M ^ 2 * Real.sin ε := by
    have h640 : (160 * K ^ 3 * (2 * M) ^ 2) * Real.sin ε = 640 * K ^ 3 * M ^ 2 * Real.sin ε := by ring
    rw [hμ22_eq, hμ23_eq, h640] at hr2_v
    have h8 : 8 * K * M ^ 2 * Real.sin ε ≤ 8 * K ^ 3 * M ^ 2 * Real.sin ε :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK_le3 (by positivity)) (sq_nonneg M)) hsin_nn
    have hcomb : ((μ + 1 : ℕ) : ℝ) * Vε + 2 * (K - 1) * Vε = Λ * Vε := by
      rw [hμ1_eq, hΛ_eq]; ring
    change -(_ - _) ≤ 8 * K * M ^ 2 * Real.sin ε at hBv_diff
    linarith only [hdl, hr2_v, hDV_nn, hBv_diff, h8, hcomb]
  have hΛV_le : Λ ^ 2 * Vε ≤ Λ * Iε + Λ * (648 * K ^ 3 * M ^ 2 * Real.sin ε) := by
    calc Λ ^ 2 * Vε = Λ * (Λ * Vε) := by ring
      _ ≤ Λ * (Iε + 648 * K ^ 3 * M ^ 2 * Real.sin ε) :=
          mul_le_mul_of_nonneg_left hV_le (le_of_lt hΛ_pos)
      _ = Λ * Iε + Λ * (648 * K ^ 3 * M ^ 2 * Real.sin ε) := by ring
  have h2Λ_gW := mul_le_mul_of_nonneg_left hgW_diff (show 0 ≤ 2 * Λ by positivity)
  have hcoeff : 2 * Λ * (4 * M ^ 2 * Real.sin ε) + Λ * (648 * K ^ 3 * M ^ 2 * Real.sin ε) ≤
      C_tot * Real.sin ε := by
    have hΛ_le : Λ ≤ 3 * K := by rw [hΛ_eq]; linarith only [hK_ge5]
    have h1 : 8 * Λ ≤ 24 * K ^ 4 := by linarith only [hΛ_le, hK_le4]
    have hK3_nn : 0 ≤ K ^ 3 := pow_nonneg (by linarith only [hK_ge5]) 3
    have h2 : 648 * Λ * K ^ 3 ≤ 1944 * K ^ 4 := by
      calc 648 * Λ * K ^ 3 = (648 * Λ) * K ^ 3 := by ring
        _ ≤ (648 * (3 * K)) * K ^ 3 := mul_le_mul_of_nonneg_right (by linarith only [hΛ_le]) hK3_nn
        _ = 1944 * K ^ 4 := by ring
    have hpoly : 8 * Λ + 648 * Λ * K ^ 3 ≤ 2000 * K ^ 4 := by
      have hK4_nn : 0 ≤ K ^ 4 := pow_nonneg (by linarith only [hK_ge5]) 4
      linarith only [h1, h2, hK4_nn]
    have hms : 0 ≤ M ^ 2 * Real.sin ε := mul_nonneg (sq_nonneg M) hsin_nn
    calc 2 * Λ * (4 * M ^ 2 * Real.sin ε) + Λ * (648 * K ^ 3 * M ^ 2 * Real.sin ε)
        = (8 * Λ + 648 * Λ * K ^ 3) * (M ^ 2 * Real.sin ε) := by ring
      _ ≤ (2000 * K ^ 4) * (M ^ 2 * Real.sin ε) := mul_le_mul_of_nonneg_right hpoly hms
      _ = C_tot * Real.sin ε := by dsimp [C_tot, K]; ring
  have hy2 : 2 * (Λ * Iε) ≤
      2 * Λ * (g (Real.pi - ε) * W (Real.pi - ε) - g ε * W ε) + Dε + Λ ^ 2 * Vε := by
    calc 2 * (Λ * Iε) = 2 * Λ * Iε := by ring
      _ ≤ _ := hy
  change Λ * Iε - C_tot * Real.sin ε ≤ Dε
  linarith only [hy2, h2Λ_gW, hΛV_le, hcoeff]

/-- **Finite-Interval Singular 1D Rung 1 on `[ε, π - ε]`** (`q = u / sin^k φ`, `k = 1` or `k = 2`):
- For `q = u / sin φ` at weight `m + 2` (`m = m₀ + 1 ≥ 1`): if `u` is `C¹` on `ℝ` with
  `u 0 = u π = 0`, `|u'| ≤ M₁` on `[0, π]`, and `∫_0^π u(φ) (sin φ)^{m + 1} dφ = 0`, then
  `(m + 3) ∫_ε^{π-ε} u² sin^m - 64 (m + 3)² M₁² sin ε ≤ ∫_ε^{π-ε} (q')² sin^{m + 2}`.
- For `q = u / sin² φ` at weight `m + 4` (`m = m₀ + 1 ≥ 1`): if `u` is `C¹` on `ℝ` with
  `u 0 = u π = 0`, `|u'| ≤ M₁` on `[0, π]`, and `∫_0^π u(φ) (sin φ)^{m + 2} dφ = 0`, then
  `(m + 5) ∫_ε^{π-ε} u² sin^m - 64 (m + 5)² M₁² sin ε ≤ ∫_ε^{π-ε} (q')² sin^{m + 4}`. -/
lemma poincare_1d_quot_sin_rung1_Icc
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 3) (m₀ : ℕ)
    {u u' : ℝ → ℝ} (hu : Continuous u) (hu' : Continuous u')
    (hdu : ∀ φ : ℝ, HasDerivAt u (u' φ) φ)
    (hu0 : u 0 = 0) (hupi : u Real.pi = 0)
    (hmean : cInt 0 Real.pi (fun φ => u φ * (Real.sin φ) ^ (m₀ + 2)) = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hbnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |u' φ| ≤ M₁) :
    let q' : ℝ → ℝ := fun φ => (u' φ * Real.sin φ - u φ * Real.cos φ) / (Real.sin φ) ^ 2
    ((m₀ + 4 : ℕ) : ℝ) * cInt ε (Real.pi - ε) (fun φ => (u φ) ^ 2 * (Real.sin φ) ^ (m₀ + 1)) -
      (64 * ((m₀ + 4 : ℕ) : ℝ) ^ 2 * M₁ ^ 2) * Real.sin ε ≤
    cInt ε (Real.pi - ε) (fun φ => (q' φ) ^ 2 * (Real.sin φ) ^ (m₀ + 3)) := by
  intro q'
  have hub : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |u φ| ≤ 2 * M₁ * Real.sin φ :=
    fun φ hφ => abs_le_two_mul_deriv_bound_mul_sin hu' hdu hu0 hupi hM₁ hbnd hφ
  let q : ℝ → ℝ := fun φ => u φ / Real.sin φ
  have hsub : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsin_pos : ∀ φ ∈ Set.Icc ε (Real.pi - ε), 0 < Real.sin φ :=
    fun φ hφ => Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
  have hq_c : ContinuousOn q (Set.Icc ε (Real.pi - ε)) :=
    hu.continuousOn.div Real.continuous_sin.continuousOn (fun φ hφ => ne_of_gt (hsin_pos φ hφ))
  have hq'_c : ContinuousOn q' (Set.Icc ε (Real.pi - ε)) :=
    (contOn_pt_sub (contOn_pt_mul hu'.continuousOn Real.continuous_sin.continuousOn)
      (contOn_pt_mul hu.continuousOn Real.continuous_cos.continuousOn)).div
      (contOn_pt_pow Real.continuous_sin.continuousOn 2)
      (fun φ hφ => pow_ne_zero 2 (ne_of_gt (hsin_pos φ hφ)))
  have hdq : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt q (q' φ) φ := by
    intro φ hφ
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    exact (hdu φ).div (Real.hasDerivAt_sin φ) hs_ne
  let H : ℝ → ℝ := fun s => u s * (Real.sin s) ^ (m₀ + 2)
  have hHc : Continuous H := pcont_mul hu (pcont_pow Real.continuous_sin (m₀ + 2))
  have hHb : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H s| ≤ (2 * M₁) * (Real.sin s) ^ (m₀ + 3) := by
    intro s hs; dsimp [H]
    have hsin_s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
    rw [abs_mul, abs_of_nonneg (pow_nonneg hsin_s _)]
    calc |u s| * (Real.sin s) ^ (m₀ + 2)
        ≤ (2 * M₁ * Real.sin s) * (Real.sin s) ^ (m₀ + 2) :=
          mul_le_mul_of_nonneg_right (hub s hs) (pow_nonneg hsin_s _)
      _ = (2 * M₁) * (Real.sin s) ^ (m₀ + 3) := by rw [pow_succ]; ring
  obtain ⟨_, _, _, hdW, hWb⟩ :=
    antideriv_sin_pow_bound hHc hmean (m₀ + 3) (by positivity) hHb
  let W : ℝ → ℝ := zeroAntideriv H
  have hdW_q : ∀ φ ∈ Set.Icc ε (Real.pi - ε),
      HasDerivAt W (q φ * (Real.sin φ) ^ (m₀ + 3)) φ := by
    intro φ hφ
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    refine (hdW φ).congr_deriv ?_
    dsimp [H, q]; rw [pow_succ (Real.sin φ) (m₀ + 2)]; field_simp [hs_ne]
  have hq_bnd : ∀ φ ∈ Set.Icc ε (Real.pi - ε), |q φ| ≤ 2 * M₁ := by
    intro φ hφ
    have hs_pos := hsin_pos φ hφ
    dsimp [q]; rw [abs_div, abs_of_pos hs_pos]
    exact (div_le_iff₀ hs_pos).mpr (hub φ (hsub hφ))
  have hr1 := poincare_1d_rung1_core_Icc hε0 hε1 (m₀ + 3) hq_c hq'_c hdq hdW_q
    (M := 2 * M₁) (by positivity) hq_bnd
    (fun φ hφ => hWb φ (hsub hφ))
  have hcongr :
      cInt ε (Real.pi - ε) (fun φ => (q φ) ^ 2 * (Real.sin φ) ^ (m₀ + 3)) =
        cInt ε (Real.pi - ε) (fun φ => (u φ) ^ 2 * (Real.sin φ) ^ (m₀ + 1)) := by
    refine cInt_congr (by linarith) (fun φ hφ => ?_)
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    dsimp [q]; rw [pow_succ (Real.sin φ) (m₀ + 2), pow_succ (Real.sin φ) (m₀ + 1)]
    field_simp [hs_ne]
  rw [hcongr] at hr1
  have hcast : ((m₀ + 3 + 1 : ℕ) : ℝ) = ((m₀ + 4 : ℕ) : ℝ) := rfl
  have herr : (16 * ((m₀ + 3 + 1 : ℕ) : ℝ) ^ 2 * (2 * M₁) ^ 2) * Real.sin ε =
      (64 * ((m₀ + 4 : ℕ) : ℝ) ^ 2 * M₁ ^ 2) * Real.sin ε := by
    rw [hcast]; ring
  linarith

/-- **Finite-Interval Singular 1D Rung 2 on `[ε, π - ε]` for `q = u / sin φ` (`u(π - φ) = +u(φ)`)**:
When `u` is `C¹` on `ℝ` with `u 0 = u π = 0`, `u(π - φ) = u(φ)` (`⟹ q` even around `π / 2`, so
`∫_0^π q cos sin^{m + 2} = 0`), `|u'| ≤ M₁`, and `∫_0^π u (sin φ)^{m + 1} = 0` (`m = m₀ + 1`),
`2(m + 4) ∫_ε^{π-ε} u² sin^m - 640 (m + 5)³ M₁² sin ε ≤ ∫_ε^{π-ε} (q')² sin^{m + 2}`. -/
lemma poincare_1d_quot_sin_rung2_Icc
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 3) (m₀ : ℕ)
    {u u' : ℝ → ℝ} (hu : Continuous u) (hu' : Continuous u')
    (hdu : ∀ φ : ℝ, HasDerivAt u (u' φ) φ)
    (hu0 : u 0 = 0) (hupi : u Real.pi = 0)
    (heven : ∀ φ : ℝ, u (Real.pi - φ) = u φ)
    (hmean : cInt 0 Real.pi (fun φ => u φ * (Real.sin φ) ^ (m₀ + 2)) = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hbnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |u' φ| ≤ M₁) :
    let q' : ℝ → ℝ := fun φ => (u' φ * Real.sin φ - u φ * Real.cos φ) / (Real.sin φ) ^ 2
    (2 * ((m₀ + 5 : ℕ) : ℝ)) *
      cInt ε (Real.pi - ε) (fun φ => (u φ) ^ 2 * (Real.sin φ) ^ (m₀ + 1)) -
      (640 * ((m₀ + 6 : ℕ) : ℝ) ^ 3 * M₁ ^ 2) * Real.sin ε ≤
    cInt ε (Real.pi - ε) (fun φ => (q' φ) ^ 2 * (Real.sin φ) ^ (m₀ + 3)) := by
  intro q'
  have hub : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |u φ| ≤ 2 * M₁ * Real.sin φ :=
    fun φ hφ => abs_le_two_mul_deriv_bound_mul_sin hu' hdu hu0 hupi hM₁ hbnd hφ
  let q : ℝ → ℝ := fun φ => u φ / Real.sin φ
  have hsub : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsin_pos : ∀ φ ∈ Set.Icc ε (Real.pi - ε), 0 < Real.sin φ :=
    fun φ hφ => Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
  have hq_c : ContinuousOn q (Set.Icc ε (Real.pi - ε)) :=
    hu.continuousOn.div Real.continuous_sin.continuousOn (fun φ hφ => ne_of_gt (hsin_pos φ hφ))
  have hq'_c : ContinuousOn q' (Set.Icc ε (Real.pi - ε)) :=
    (contOn_pt_sub (contOn_pt_mul hu'.continuousOn Real.continuous_sin.continuousOn)
      (contOn_pt_mul hu.continuousOn Real.continuous_cos.continuousOn)).div
      (contOn_pt_pow Real.continuous_sin.continuousOn 2)
      (fun φ hφ => pow_ne_zero 2 (ne_of_gt (hsin_pos φ hφ)))
  have hdq : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt q (q' φ) φ := by
    intro φ hφ
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    exact (hdu φ).div (Real.hasDerivAt_sin φ) hs_ne
  let H : ℝ → ℝ := fun s => u s * (Real.sin s) ^ (m₀ + 2)
  have hHc : Continuous H := pcont_mul hu (pcont_pow Real.continuous_sin (m₀ + 2))
  have hHb : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H s| ≤ (2 * M₁) * (Real.sin s) ^ (m₀ + 3) := by
    intro s hs; dsimp [H]
    have hsin_s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
    rw [abs_mul, abs_of_nonneg (pow_nonneg hsin_s _)]
    calc |u s| * (Real.sin s) ^ (m₀ + 2)
        ≤ (2 * M₁ * Real.sin s) * (Real.sin s) ^ (m₀ + 2) :=
          mul_le_mul_of_nonneg_right (hub s hs) (pow_nonneg hsin_s _)
      _ = (2 * M₁) * (Real.sin s) ^ (m₀ + 3) := by rw [pow_succ]; ring
  obtain ⟨W, hW0, hWpi, hWc, hdW, hWb⟩ :
      ∃ W : ℝ → ℝ, W 0 = 0 ∧ W Real.pi = 0 ∧ Continuous W ∧
        (∀ φ : ℝ, HasDerivAt W (H φ) φ) ∧
        (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |W φ| ≤ 2 * (2 * M₁) * (Real.sin φ) ^ (m₀ + 4)) :=
    ⟨zeroAntideriv H, antideriv_sin_pow_bound hHc hmean (m₀ + 3) (by positivity) hHb⟩
  -- Because u(π - φ) = u(φ), u(φ) cos φ sin^{m₀+2} φ is odd around π / 2, so ∫_0^π W sin = 0!
  have horth_u : cInt 0 Real.pi (fun φ => u φ * Real.cos φ * (Real.sin φ) ^ (m₀ + 2)) = 0 := by
    refine cInt_zero_pi_eq_zero_of_odd_pi
      (pcont_mul (pcont_mul hu Real.continuous_cos) (pcont_pow Real.continuous_sin (m₀ + 2)))
      (fun φ => ?_)
    rw [heven φ, Real.cos_pi_sub, Real.sin_pi_sub]; ring
  have hmean₂ : cInt 0 Real.pi (fun φ => W φ * Real.sin φ) = 0 := by
    have hd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi,
        HasDerivAt (fun x => W x * Real.cos x)
          (u φ * Real.cos φ * (Real.sin φ) ^ (m₀ + 2) - W φ * Real.sin φ) φ :=
      fun φ _ => ((hdW φ).mul (Real.hasDerivAt_cos φ)).congr_deriv (by dsimp [H]; ring)
    have hc1 := (pcont_mul (pcont_mul hu Real.continuous_cos)
      (pcont_pow Real.continuous_sin (m₀ + 2))).continuousOn (s := Set.Icc 0 Real.pi)
    have hc2 := (pcont_mul hWc Real.continuous_sin).continuousOn (s := Set.Icc 0 Real.pi)
    have hftc := cInt_deriv_eq_sub (le_of_lt Real.pi_pos) (contOn_pt_sub hc1 hc2) hd
    rw [cInt_sub (le_of_lt Real.pi_pos) hc1 hc2, hWpi, hW0, zero_mul, zero_mul, sub_zero,
      horth_u] at hftc
    linarith only [hftc]
  let H₂ : ℝ → ℝ := fun s => W s * Real.sin s
  have hH₂c : Continuous H₂ := pcont_mul hWc Real.continuous_sin
  have hH₂b : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H₂ s| ≤ (4 * M₁) * (Real.sin s) ^ (m₀ + 5) := by
    intro s hs; dsimp [H₂]
    have hsin_s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
    rw [abs_mul, abs_of_nonneg hsin_s]
    calc |W s| * Real.sin s ≤ (2 * (2 * M₁) * (Real.sin s) ^ (m₀ + 4)) * Real.sin s :=
          mul_le_mul_of_nonneg_right (hWb s hs) hsin_s
      _ = (4 * M₁) * (Real.sin s) ^ (m₀ + 5) := by rw [pow_succ]; ring
  obtain ⟨W₂, _, _, _, hdW₂, hW₂b⟩ :
      ∃ W₂ : ℝ → ℝ, W₂ 0 = 0 ∧ W₂ Real.pi = 0 ∧ Continuous W₂ ∧
        (∀ φ : ℝ, HasDerivAt W₂ (H₂ φ) φ) ∧
        (∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |W₂ φ| ≤ 2 * (4 * M₁) * (Real.sin φ) ^ (m₀ + 6)) :=
    ⟨zeroAntideriv H₂, antideriv_sin_pow_bound hH₂c hmean₂ (m₀ + 5) (by positivity) hH₂b⟩
  have hdW_q : ∀ φ ∈ Set.Icc ε (Real.pi - ε),
      HasDerivAt W (q φ * (Real.sin φ) ^ (m₀ + 3)) φ := by
    intro φ hφ
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    refine (hdW φ).congr_deriv ?_
    dsimp [H, q]; rw [pow_succ (Real.sin φ) (m₀ + 2)]; field_simp [hs_ne]
  have hq_bnd : ∀ φ ∈ Set.Icc ε (Real.pi - ε), |q φ| ≤ 2 * M₁ := by
    intro φ hφ
    have hs_pos := hsin_pos φ hφ
    dsimp [q]; rw [abs_div, abs_of_pos hs_pos]
    exact (div_le_iff₀ hs_pos).mpr (hub φ (hsub hφ))
  have hr2 := poincare_1d_rung2_core_Icc hε0 hε1 (m₀ + 3) hq_c hq'_c hdq hdW_q
    (fun φ _ => hdW₂ φ) (M := 2 * M₁) (by positivity) hq_bnd
    (fun φ hφ => hWb φ (hsub hφ))
    (fun φ hφ => by
      calc |W₂ φ| ≤ 2 * (4 * M₁) * (Real.sin φ) ^ (m₀ + 6) := hW₂b φ (hsub hφ)
        _ = 4 * (2 * M₁) * (Real.sin φ) ^ (m₀ + 6) := by ring)
  have hcongr :
      cInt ε (Real.pi - ε) (fun φ => (q φ) ^ 2 * (Real.sin φ) ^ (m₀ + 3)) =
        cInt ε (Real.pi - ε) (fun φ => (u φ) ^ 2 * (Real.sin φ) ^ (m₀ + 1)) := by
    refine cInt_congr (by linarith) (fun φ hφ => ?_)
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    dsimp [q]; rw [pow_succ (Real.sin φ) (m₀ + 2), pow_succ (Real.sin φ) (m₀ + 1)]
    field_simp [hs_ne]
  rw [hcongr] at hr2
  have hc1 : ((m₀ + 3 + 2 : ℕ) : ℝ) = ((m₀ + 5 : ℕ) : ℝ) := rfl
  have hc2 : ((m₀ + 3 + 3 : ℕ) : ℝ) = ((m₀ + 6 : ℕ) : ℝ) := rfl
  have herr : (160 * ((m₀ + 3 + 3 : ℕ) : ℝ) ^ 3 * (2 * M₁) ^ 2) * Real.sin ε =
      (640 * ((m₀ + 6 : ℕ) : ℝ) ^ 3 * M₁ ^ 2) * Real.sin ε := by
    rw [hc2]; ring
  linarith

/-- **Finite-Interval Singular 1D Rung 1 on `[ε, π - ε]` for `q = u / sin² φ` at weight `m + 4`**
(`m = m₀ + 1 ≥ 1`, requiring ONLY `C¹` regularity `u 0 = u π = 0` and `|u'| ≤ M₁`!):
`(m + 5) ∫_ε^{π-ε} u² sin^m - 64 (m + 6)² M₁² sin ε ≤ ∫_ε^{π-ε} (q')² sin^{m + 4}`. -/
lemma poincare_1d_quot_sin_sq_rung1_Icc
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 3) (m₀ : ℕ)
    {u u' : ℝ → ℝ} (hu : Continuous u) (hu' : Continuous u')
    (hdu : ∀ φ : ℝ, HasDerivAt u (u' φ) φ)
    (hu0 : u 0 = 0) (hupi : u Real.pi = 0)
    (hmean : cInt 0 Real.pi (fun φ => u φ * (Real.sin φ) ^ (m₀ + 3)) = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hbnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |u' φ| ≤ M₁) :
    let q' : ℝ → ℝ :=
      fun φ => (u' φ * Real.sin φ - 2 * u φ * Real.cos φ) / (Real.sin φ) ^ 3
    ((m₀ + 6 : ℕ) : ℝ) * cInt ε (Real.pi - ε) (fun φ => (u φ) ^ 2 * (Real.sin φ) ^ (m₀ + 1)) -
      (64 * ((m₀ + 6 : ℕ) : ℝ) ^ 2 * M₁ ^ 2) * Real.sin ε ≤
    cInt ε (Real.pi - ε) (fun φ => (q' φ) ^ 2 * (Real.sin φ) ^ (m₀ + 5)) := by
  intro q'
  have hab : ε ≤ Real.pi - ε := by linarith
  have hub : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |u φ| ≤ 2 * M₁ * Real.sin φ :=
    fun φ hφ => abs_le_two_mul_deriv_bound_mul_sin hu' hdu hu0 hupi hM₁ hbnd hφ
  let q : ℝ → ℝ := fun φ => u φ / (Real.sin φ) ^ 2
  have hsub : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsin_pos : ∀ φ ∈ Set.Icc ε (Real.pi - ε), 0 < Real.sin φ :=
    fun φ hφ => Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
  have hq_c : ContinuousOn q (Set.Icc ε (Real.pi - ε)) :=
    hu.continuousOn.div (contOn_pt_pow Real.continuous_sin.continuousOn 2)
      (fun φ hφ => pow_ne_zero 2 (ne_of_gt (hsin_pos φ hφ)))
  have hq'_c : ContinuousOn q' (Set.Icc ε (Real.pi - ε)) :=
    (contOn_pt_sub (contOn_pt_mul hu'.continuousOn Real.continuous_sin.continuousOn)
      (contOn_pt_mul (contOn_pt_const_mul 2 hu.continuousOn) Real.continuous_cos.continuousOn)).div
      (contOn_pt_pow Real.continuous_sin.continuousOn 3)
      (fun φ hφ => pow_ne_zero 3 (ne_of_gt (hsin_pos φ hφ)))
  have hdq : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt q (q' φ) φ := by
    intro φ hφ
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    have hs2_ne : (Real.sin φ) ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
    have hds2 : HasDerivAt (fun x => (Real.sin x) ^ 2) (2 * Real.sin φ * Real.cos φ) φ :=
      ((Real.hasDerivAt_sin φ).pow 2).congr_deriv (by push_cast; ring)
    refine ((hdu φ).div hds2 hs2_ne).congr_deriv ?_
    dsimp [q']
    rw [div_eq_div_iff (pow_ne_zero 2 hs2_ne) (pow_ne_zero 3 hs_ne)]
    ring
  let H : ℝ → ℝ := fun s => u s * (Real.sin s) ^ (m₀ + 3)
  have hHc : Continuous H := pcont_mul hu (pcont_pow Real.continuous_sin (m₀ + 3))
  have hHb : ∀ s ∈ Set.Icc (0 : ℝ) Real.pi, |H s| ≤ (2 * M₁) * (Real.sin s) ^ (m₀ + 4) := by
    intro s hs; dsimp [H]
    have hsin_s := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
    rw [abs_mul, abs_of_nonneg (pow_nonneg hsin_s _)]
    calc |u s| * (Real.sin s) ^ (m₀ + 3)
        ≤ (2 * M₁ * Real.sin s) * (Real.sin s) ^ (m₀ + 3) :=
          mul_le_mul_of_nonneg_right (hub s hs) (pow_nonneg hsin_s _)
      _ = (2 * M₁) * (Real.sin s) ^ (m₀ + 4) := by rw [pow_succ]; ring
  obtain ⟨_, _, _, hdW, hWb⟩ :=
    antideriv_sin_pow_bound hHc hmean (m₀ + 4) (by positivity) hHb
  let W : ℝ → ℝ := zeroAntideriv H
  have hdW_q : ∀ φ ∈ Set.Icc ε (Real.pi - ε),
      HasDerivAt W (q φ * (Real.sin φ) ^ (m₀ + 5)) φ := by
    intro φ hφ
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    refine (hdW φ).congr_deriv ?_
    dsimp [H, q]
    rw [pow_succ (Real.sin φ) (m₀ + 4), pow_succ (Real.sin φ) (m₀ + 3)]
    field_simp [hs_ne]
  obtain ⟨_, hv'_c, _, hdl, hyoung⟩ :=
    dual_lichnerowicz_and_young_step_Icc hε0 hε1 (m₀ + 5) hq_c hq'_c hdq hdW_q
  set Λ : ℝ := ((m₀ + 6 : ℕ) : ℝ)
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hy := hyoung hΛ_pos
  have hv'_nn : 0 ≤ cInt ε (Real.pi - ε)
      (fun φ => (((q φ - ((m₀ + 5 + 1 : ℕ) : ℝ) * (W φ / (Real.sin φ) ^ (m₀ + 5 + 1)) * Real.cos φ) /
        Real.sin φ)) ^ 2 * (Real.sin φ) ^ (m₀ + 5 + 2)) :=
    cInt_nonneg hab
      (contOn_pt_mul (contOn_pt_pow hv'_c 2)
        (contOn_pt_pow Real.continuous_sin.continuousOn (m₀ + 5 + 2)))
      (fun φ hφ => mul_nonneg (sq_nonneg _)
        (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hφ.1]) (by linarith [hφ.2])) _))
  -- Endpoint bounds: |q φ| * sin ε ≤ 2 M₁, |W φ| ≤ 4 M₁ (sin ε)^{m₀ + 5}, so products are O((sin ε)^{m₀ + 4}) ≤ O(sin ε)!
  have hend : ∀ φ : ℝ, (φ = ε ∨ φ = Real.pi - ε) →
      |q φ * W φ| ≤ 8 * M₁ ^ 2 * Real.sin ε ∧
      |((m₀ + 5 + 1 : ℕ) : ℝ) * (W φ / (Real.sin φ) ^ (m₀ + 5 + 1)) ^ 2 * Real.cos φ *
        (Real.sin φ) ^ (m₀ + 5 + 1)| ≤ 16 * Λ * M₁ ^ 2 * Real.sin ε := by
    intro φ hφ_or
    have hφ_mem : φ ∈ Set.Icc ε (Real.pi - ε) := by
      rcases hφ_or with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hsin_eq : Real.sin φ = Real.sin ε := by
      rcases hφ_or with rfl | rfl
      · rfl
      · exact Real.sin_pi_sub ε
    have hsin_e : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
    have hpow_le : (Real.sin ε) ^ (m₀ + 4) ≤ Real.sin ε :=
      sin_pow_succ_le_sin (le_of_lt hε0) (by linarith) (m₀ + 3)
    have hu1 := hub φ (hsub hφ_mem); rw [hsin_eq] at hu1
    have hW1 := hWb φ (hsub hφ_mem); rw [hsin_eq] at hW1
    constructor
    · dsimp [q]
      rw [abs_mul, abs_div, hsin_eq, abs_of_pos (pow_pos hsin_e 2)]
      have h1 : |u φ| / (Real.sin ε) ^ 2 * |W φ| =
          (|u φ| * |W φ|) / (Real.sin ε) ^ 2 := by ring
      rw [h1]
      have h2 : |u φ| * |W φ| ≤ (2 * M₁ * Real.sin ε) * (2 * (2 * M₁) * (Real.sin ε) ^ (m₀ + 5)) :=
        mul_le_mul hu1 hW1 (abs_nonneg _) (by positivity)
      have h3 : (2 * M₁ * Real.sin ε) * (2 * (2 * M₁) * (Real.sin ε) ^ (m₀ + 5)) =
          8 * M₁ ^ 2 * (Real.sin ε) ^ (m₀ + 4) * (Real.sin ε) ^ 2 := by
        rw [pow_succ (Real.sin ε) (m₀ + 4)]; ring
      have h4 : (|u φ| * |W φ|) / (Real.sin ε) ^ 2 ≤ 8 * M₁ ^ 2 * (Real.sin ε) ^ (m₀ + 4) :=
        (div_le_iff₀ (pow_pos hsin_e 2)).mpr (by linarith)
      exact le_trans h4 (mul_le_mul_of_nonneg_left hpow_le (by positivity))
    · have hcos_le : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
      have hcast : ((m₀ + 5 + 1 : ℕ) : ℝ) = Λ := rfl
      rw [hcast, abs_mul, abs_mul, abs_mul, abs_of_pos hΛ_pos, abs_sq, hsin_eq,
        abs_of_pos (pow_pos hsin_e _)]
      have hW_sq : (W φ) ^ 2 ≤ 16 * M₁ ^ 2 * ((Real.sin ε) ^ (m₀ + 5)) ^ 2 := by
        have hsq := sq_le_sq_of_abs_le hW1
        change (W φ) ^ 2 ≤ _ at hsq
        nlinarith
      have hsimp :
          (W φ / (Real.sin ε) ^ (m₀ + 5 + 1)) ^ 2 * (Real.sin ε) ^ (m₀ + 5 + 1) =
            (W φ) ^ 2 / (Real.sin ε) ^ (m₀ + 5 + 1) := by
        have hne : (Real.sin ε) ^ (m₀ + 5 + 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hsin_e)
        field_simp [hne]
      have hquot :
          (W φ) ^ 2 / (Real.sin ε) ^ (m₀ + 5 + 1) ≤ 16 * M₁ ^ 2 * (Real.sin ε) ^ (m₀ + 4) := by
        refine (div_le_iff₀ (pow_pos hsin_e _)).mpr ?_
        have hpow_eq : ((Real.sin ε) ^ (m₀ + 5)) ^ 2 =
            (Real.sin ε) ^ (m₀ + 4) * (Real.sin ε) ^ (m₀ + 5 + 1) := by
          rw [pow_succ (Real.sin ε) (m₀ + 4)]
          ring
        nlinarith
      calc Λ * (W φ / (Real.sin ε) ^ (m₀ + 5 + 1)) ^ 2 * |Real.cos φ| * (Real.sin ε) ^ (m₀ + 5 + 1)
          = Λ * |Real.cos φ| * ((W φ / (Real.sin ε) ^ (m₀ + 5 + 1)) ^ 2 *
              (Real.sin ε) ^ (m₀ + 5 + 1)) := by ring
        _ = Λ * |Real.cos φ| * ((W φ) ^ 2 / (Real.sin ε) ^ (m₀ + 5 + 1)) := by rw [hsimp]
        _ ≤ (Λ * 1) * (16 * M₁ ^ 2 * (Real.sin ε) ^ (m₀ + 4)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcos_le (le_of_lt hΛ_pos)) hquot
              (div_nonneg (sq_nonneg _) (le_of_lt (pow_pos hsin_e _))) (by positivity)
        _ ≤ (Λ * 1) * (16 * M₁ ^ 2 * Real.sin ε) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity))
              (by positivity)
        _ = 16 * Λ * M₁ ^ 2 * Real.sin ε := by ring
  obtain ⟨hqW_r, hBv_r⟩ := hend (Real.pi - ε) (Or.inr rfl)
  obtain ⟨hqW_l, hBv_l⟩ := hend ε (Or.inl rfl)
  have hqW_diff : q (Real.pi - ε) * W (Real.pi - ε) - q ε * W ε ≤ 16 * M₁ ^ 2 * Real.sin ε := by
    have h1 := le_abs_self (q (Real.pi - ε) * W (Real.pi - ε))
    have h2 := neg_le_abs (q ε * W ε)
    linarith
  have hBv_diff :
      -(((m₀ + 5 + 1 : ℕ) : ℝ) * (W (Real.pi - ε) / (Real.sin (Real.pi - ε)) ^ (m₀ + 5 + 1)) ^ 2 *
          Real.cos (Real.pi - ε) * (Real.sin (Real.pi - ε)) ^ (m₀ + 5 + 1) -
        ((m₀ + 5 + 1 : ℕ) : ℝ) * (W ε / (Real.sin ε) ^ (m₀ + 5 + 1)) ^ 2 *
          Real.cos ε * (Real.sin ε) ^ (m₀ + 5 + 1)) ≤
      32 * Λ * M₁ ^ 2 * Real.sin ε := by
    have h1 := neg_le_abs (((m₀ + 5 + 1 : ℕ) : ℝ) *
      (W (Real.pi - ε) / (Real.sin (Real.pi - ε)) ^ (m₀ + 5 + 1)) ^ 2 *
      Real.cos (Real.pi - ε) * (Real.sin (Real.pi - ε)) ^ (m₀ + 5 + 1))
    have h2 := le_abs_self (((m₀ + 5 + 1 : ℕ) : ℝ) *
      (W ε / (Real.sin ε) ^ (m₀ + 5 + 1)) ^ 2 *
      Real.cos ε * (Real.sin ε) ^ (m₀ + 5 + 1))
    linarith
  have hcongr :
      cInt ε (Real.pi - ε) (fun φ => (q φ) ^ 2 * (Real.sin φ) ^ (m₀ + 5)) =
        cInt ε (Real.pi - ε) (fun φ => (u φ) ^ 2 * (Real.sin φ) ^ (m₀ + 1)) := by
    refine cInt_congr hab (fun φ hφ => ?_)
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    dsimp [q]
    rw [pow_succ (Real.sin φ) (m₀ + 4), pow_succ (Real.sin φ) (m₀ + 3),
      pow_succ (Real.sin φ) (m₀ + 2), pow_succ (Real.sin φ) (m₀ + 1)]
    field_simp [hs_ne]
  rw [hcongr] at hdl hy
  set Iε := cInt ε (Real.pi - ε) (fun φ => (u φ) ^ 2 * (Real.sin φ) ^ (m₀ + 1))
  set Dε := cInt ε (Real.pi - ε) (fun φ => (q' φ) ^ 2 * (Real.sin φ) ^ (m₀ + 5))
  set Vε := cInt ε (Real.pi - ε)
    (fun φ => (W φ / (Real.sin φ) ^ (m₀ + 5 + 1)) ^ 2 * (Real.sin φ) ^ (m₀ + 5 + 2))
  set DVε := cInt ε (Real.pi - ε)
    (fun φ => (((q φ - ((m₀ + 5 + 1 : ℕ) : ℝ) * (W φ / (Real.sin φ) ^ (m₀ + 5 + 1)) * Real.cos φ) /
      Real.sin φ)) ^ 2 * (Real.sin φ) ^ (m₀ + 5 + 2))
  dsimp only at hdl hy
  change 0 ≤ DVε at hv'_nn
  change Iε = DVε + Λ * Vε +
    (((m₀ + 5 + 1 : ℕ) : ℝ) * (W (Real.pi - ε) / (Real.sin (Real.pi - ε)) ^ (m₀ + 5 + 1)) ^ 2 *
        Real.cos (Real.pi - ε) * (Real.sin (Real.pi - ε)) ^ (m₀ + 5 + 1) -
      ((m₀ + 5 + 1 : ℕ) : ℝ) * (W ε / (Real.sin ε) ^ (m₀ + 5 + 1)) ^ 2 *
        Real.cos ε * (Real.sin ε) ^ (m₀ + 5 + 1)) at hdl
  change 2 * Λ * Iε ≤ 2 * Λ * (q (Real.pi - ε) * W (Real.pi - ε) - q ε * W ε) + Dε + Λ ^ 2 * Vε at hy
  have hV_le : Λ * Vε ≤ Iε + 32 * Λ * M₁ ^ 2 * Real.sin ε := by linarith
  have hΛV_le : Λ ^ 2 * Vε ≤ Λ * Iε + 32 * Λ ^ 2 * M₁ ^ 2 * Real.sin ε := by
    calc Λ ^ 2 * Vε = Λ * (Λ * Vε) := by ring
      _ ≤ Λ * (Iε + 32 * Λ * M₁ ^ 2 * Real.sin ε) :=
          mul_le_mul_of_nonneg_left hV_le (le_of_lt hΛ_pos)
      _ = Λ * Iε + 32 * Λ ^ 2 * M₁ ^ 2 * Real.sin ε := by ring
  have hΛ_ge1 : 1 ≤ Λ := by dsimp [Λ]; exact_mod_cast (by omega : 1 ≤ m₀ + 6)
  have hsin_nn : 0 ≤ Real.sin ε :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith))
  have h2Λ_qW : 2 * Λ * (q (Real.pi - ε) * W (Real.pi - ε) - q ε * W ε) ≤
      32 * Λ ^ 2 * M₁ ^ 2 * Real.sin ε := by
    have h1 : Λ ≤ Λ ^ 2 := by nlinarith
    have hms : 0 ≤ M₁ ^ 2 * Real.sin ε := mul_nonneg (sq_nonneg M₁) hsin_nn
    calc 2 * Λ * (q (Real.pi - ε) * W (Real.pi - ε) - q ε * W ε)
        ≤ 2 * Λ * (16 * M₁ ^ 2 * Real.sin ε) :=
          mul_le_mul_of_nonneg_left hqW_diff (show 0 ≤ 2 * Λ by positivity)
      _ = (32 * Λ) * (M₁ ^ 2 * Real.sin ε) := by ring
      _ ≤ (32 * Λ ^ 2) * (M₁ ^ 2 * Real.sin ε) :=
          mul_le_mul_of_nonneg_right (by linarith) hms
      _ = 32 * Λ ^ 2 * M₁ ^ 2 * Real.sin ε := by ring
  have hy2 : 2 * (Λ * Iε) ≤
      2 * Λ * (q (Real.pi - ε) * W (Real.pi - ε) - q ε * W ε) + Dε + Λ ^ 2 * Vε := by
    calc 2 * (Λ * Iε) = 2 * Λ * Iε := by ring
      _ ≤ _ := hy
  change Λ * Iε - (64 * Λ ^ 2 * M₁ ^ 2) * Real.sin ε ≤ Dε
  have herr_eq : (64 * Λ ^ 2 * M₁ ^ 2) * Real.sin ε = 64 * Λ ^ 2 * M₁ ^ 2 * Real.sin ε := by ring
  rw [herr_eq]
  linarith

/-! ## Section 3: Finite-Interval `[ε, π - ε]` Darboux Radial Factorization (`L_1`, `L_2`, `L_3`) -/

/-- **Universal Finite-Interval `[ε, π - ε]` Darboux Radial Factorization**:
For `m = m₀ + 1 ≥ 1`, `k = k₀ + 1 ≥ 1`, and any `C¹` function `u : ℝ → ℝ` with `u 0 = u π = 0`
and `∀ φ ∈ [0, π], |u' φ| ≤ M₁`, let `q = u / (sin φ)^k` on `[ε, π - ε]`. Then:
`∫_ε^{π-ε} (q')² sin^{m + 2k} + k(m + k) ∫_ε^{π-ε} u² sin^m - 8 k M₁² sin ε ≤`
`∫_ε^{π-ε} [(u')² + k(m + k - 1) u² / sin² φ] sin^m`. -/
lemma darboux_step_Icc
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < Real.pi / 3) (m₀ k₀ : ℕ)
    {u u' : ℝ → ℝ} (hu : Continuous u) (hu' : Continuous u')
    (hdu : ∀ φ : ℝ, HasDerivAt u (u' φ) φ)
    (hu0 : u 0 = 0) (hupi : u Real.pi = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hbnd : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |u' φ| ≤ M₁) :
    let m : ℕ := m₀ + 1
    let k : ℕ := k₀ + 1
    let q' : ℝ → ℝ :=
      fun φ => (u' φ * Real.sin φ - (k : ℝ) * u φ * Real.cos φ) / (Real.sin φ) ^ (k + 1)
    cInt ε (Real.pi - ε) (fun φ => (q' φ) ^ 2 * (Real.sin φ) ^ (m + 2 * k)) +
      ((k * (m + k) : ℕ) : ℝ) *
        cInt ε (Real.pi - ε) (fun φ => (u φ) ^ 2 * (Real.sin φ) ^ m) -
      (8 * (k : ℝ) * M₁ ^ 2) * Real.sin ε ≤
    cInt ε (Real.pi - ε)
      (fun φ => ((u' φ) ^ 2 + ((k * (m + k - 1) : ℕ) : ℝ) * ((u φ) ^ 2 / (Real.sin φ) ^ 2)) *
        (Real.sin φ) ^ m) := by
  intro m k q'
  have hab : ε ≤ Real.pi - ε := by linarith
  have hub : ∀ φ ∈ Set.Icc (0 : ℝ) Real.pi, |u φ| ≤ 2 * M₁ * Real.sin φ :=
    fun φ hφ => abs_le_two_mul_deriv_bound_mul_sin hu' hdu hu0 hupi hM₁ hbnd hφ
  have hsub : Set.Icc ε (Real.pi - ε) ⊆ Set.Icc (0 : ℝ) Real.pi :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsin_pos : ∀ φ ∈ Set.Icc ε (Real.pi - ε), 0 < Real.sin φ :=
    fun φ hφ => Real.sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le hε0 hφ.1) (by linarith [hφ.2])
  let q : ℝ → ℝ := fun φ => u φ / (Real.sin φ) ^ k
  have hq_c : ContinuousOn q (Set.Icc ε (Real.pi - ε)) :=
    hu.continuousOn.div (contOn_pt_pow Real.continuous_sin.continuousOn k)
      (fun φ hφ => pow_ne_zero k (ne_of_gt (hsin_pos φ hφ)))
  have hq'_c : ContinuousOn q' (Set.Icc ε (Real.pi - ε)) :=
    (contOn_pt_sub (contOn_pt_mul hu'.continuousOn Real.continuous_sin.continuousOn)
      (contOn_pt_mul (contOn_pt_const_mul _ hu.continuousOn) Real.continuous_cos.continuousOn)).div
      (contOn_pt_pow Real.continuous_sin.continuousOn (k + 1))
      (fun φ hφ => pow_ne_zero (k + 1) (ne_of_gt (hsin_pos φ hφ)))
  have hdq : ∀ φ ∈ Set.Icc ε (Real.pi - ε), HasDerivAt q (q' φ) φ := by
    intro φ hφ
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    have hsk_ne : (Real.sin φ) ^ k ≠ 0 := pow_ne_zero k hs_ne
    have hdsk : HasDerivAt (fun x => (Real.sin x) ^ k)
        ((k : ℝ) * (Real.sin φ) ^ k₀ * Real.cos φ) φ := by
      have h := (Real.hasDerivAt_sin φ).pow (k₀ + 1)
      exact h.congr_deriv rfl
    refine ((hdu φ).div hdsk hsk_ne).congr_deriv ?_
    dsimp [q']
    rw [div_eq_div_iff (pow_ne_zero 2 hsk_ne) (pow_ne_zero (k + 1) hs_ne)]
    dsimp [k]
    rw [pow_succ (Real.sin φ) (k₀ + 1), pow_succ (Real.sin φ) k₀]
    ring
  set ν : ℕ := m₀ + 2 * k₀ + 1
  let Bd : ℝ → ℝ := fun φ => (k : ℝ) * (q φ) ^ 2 * Real.cos φ * (Real.sin φ) ^ (ν + 1)
  have hdBd : ∀ φ ∈ Set.Icc ε (Real.pi - ε),
      HasDerivAt Bd
        (((u' φ) ^ 2 + ((k * (m + k - 1) : ℕ) : ℝ) * ((u φ) ^ 2 / (Real.sin φ) ^ 2)) *
          (Real.sin φ) ^ m -
        (q' φ) ^ 2 * (Real.sin φ) ^ (m + 2 * k) -
        ((k * (m + k) : ℕ) : ℝ) * ((u φ) ^ 2 * (Real.sin φ) ^ m)) φ := by
    intro φ hφ
    have hs_ne : Real.sin φ ≠ 0 := ne_of_gt (hsin_pos φ hφ)
    have hd_q2 : HasDerivAt (fun x => (q x) ^ 2) (2 * q φ * q' φ) φ :=
      (phd_sq (hdq φ hφ)).congr_deriv (by ring)
    have hd_pow : HasDerivAt (fun x => (Real.sin x) ^ (ν + 1))
        (((ν + 1 : ℕ) : ℝ) * (Real.sin φ) ^ ν * Real.cos φ) φ :=
      ((Real.hasDerivAt_sin φ).pow (ν + 1)).congr_deriv (by push_cast; ring)
    have hd1 := phd_mul (phd_mul (phd_const_mul (k : ℝ) hd_q2) (Real.hasDerivAt_cos φ)) hd_pow
    refine hd1.congr_deriv ?_
    have hu_eq : u φ = q φ * (Real.sin φ) ^ (k₀ + 1) := by
      dsimp [q, k]; exact (div_mul_cancel₀ _ (pow_ne_zero _ hs_ne)).symm
    have hu'_eq : u' φ = q' φ * (Real.sin φ) ^ (k₀ + 1) +
        (k : ℝ) * q φ * Real.cos φ * (Real.sin φ) ^ k₀ := by
      dsimp [q', q, k]
      rw [pow_succ (Real.sin φ) k₀]
      field_simp [hs_ne]; ring
    have hcs : (Real.cos φ) ^ 2 = 1 - (Real.sin φ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq φ]
    have hcast1 : ((k * (m + k - 1) : ℕ) : ℝ) = (k : ℝ) * ((m₀ : ℝ) + (k₀ : ℝ) + 1) := by
      have : m + k - 1 = m₀ + k₀ + 1 := by dsimp [m, k]; omega
      rw [this]; push_cast; ring
    have hcast2 : ((k * (m + k) : ℕ) : ℝ) = (k : ℝ) * ((m₀ : ℝ) + (k₀ : ℝ) + 2) := by
      have : m + k = m₀ + k₀ + 2 := by dsimp [m, k]; omega
      rw [this]; push_cast; ring
    have hcast3 : ((ν + 1 : ℕ) : ℝ) = (m₀ : ℝ) + 2 * (k₀ : ℝ) + 2 := by
      dsimp [ν]; push_cast; ring
    have hk_eq : (k : ℝ) = (k₀ : ℝ) + 1 := by dsimp [k]; push_cast; ring
    have hp_m2k : (Real.sin φ) ^ (m + 2 * k) = (Real.sin φ) ^ ν * (Real.sin φ) ^ 2 := by
      have : m + 2 * k = ν + 2 := by dsimp [m, k, ν]; omega
      rw [this, pow_succ, pow_succ]; ring
    have hp_n1 : (Real.sin φ) ^ (ν + 1) = (Real.sin φ) ^ ν * Real.sin φ := pow_succ _ _
    have hp_u2m : (u φ) ^ 2 * (Real.sin φ) ^ m = (q φ) ^ 2 * ((Real.sin φ) ^ ν * (Real.sin φ) ^ 2) := by
      rw [hu_eq]
      have : 2 * (k₀ + 1) + m = ν + 2 := by dsimp [m, ν]; omega
      calc (q φ * (Real.sin φ) ^ (k₀ + 1)) ^ 2 * (Real.sin φ) ^ m
          = (q φ) ^ 2 * ((Real.sin φ) ^ (2 * (k₀ + 1) + m)) := by
              rw [mul_pow, ← pow_mul, mul_comm (k₀ + 1) 2, mul_assoc, ← pow_add]
        _ = (q φ) ^ 2 * ((Real.sin φ) ^ ν * (Real.sin φ) ^ 2) := by
              rw [this, pow_succ, pow_succ]; ring
    have hp_u2div : ((u φ) ^ 2 / (Real.sin φ) ^ 2) * (Real.sin φ) ^ m =
        (q φ) ^ 2 * (Real.sin φ) ^ ν := by
      have hs2_ne : (Real.sin φ) ^ 2 ≠ 0 := pow_ne_zero 2 hs_ne
      field_simp [hs2_ne]
      rw [hp_u2m]; ring
    have hp_u'2m : (u' φ) ^ 2 * (Real.sin φ) ^ m =
        (q' φ * Real.sin φ + (k : ℝ) * q φ * Real.cos φ) ^ 2 * (Real.sin φ) ^ ν := by
      rw [hu'_eq]
      have hfac : q' φ * (Real.sin φ) ^ (k₀ + 1) + (k : ℝ) * q φ * Real.cos φ * (Real.sin φ) ^ k₀ =
          (q' φ * Real.sin φ + (k : ℝ) * q φ * Real.cos φ) * (Real.sin φ) ^ k₀ := by
        rw [pow_succ]; ring
      rw [hfac, mul_pow, mul_assoc, ← pow_mul, mul_comm k₀ 2, ← pow_add]
      have : 2 * k₀ + m = ν := by dsimp [m, ν]; omega
      rw [this]
    have hrhs_add :
        ((u' φ) ^ 2 + ((k * (m + k - 1) : ℕ) : ℝ) * ((u φ) ^ 2 / (Real.sin φ) ^ 2)) *
          (Real.sin φ) ^ m =
        (u' φ) ^ 2 * (Real.sin φ) ^ m +
          ((k * (m + k - 1) : ℕ) : ℝ) * (((u φ) ^ 2 / (Real.sin φ) ^ 2) * (Real.sin φ) ^ m) := by
      ring
    trans ((Real.sin φ) ^ ν *
      ((q' φ * Real.sin φ + ((k₀ : ℝ) + 1) * q φ * Real.cos φ) ^ 2 -
        (q' φ) ^ 2 * (Real.sin φ) ^ 2 -
        ((k₀ : ℝ) + 1) * (q φ) ^ 2 * (Real.sin φ) ^ 2 +
        ((k₀ : ℝ) + 1) * ((m₀ : ℝ) + (k₀ : ℝ) + 1) * (q φ) ^ 2 * (Real.cos φ) ^ 2))
    · rw [hp_n1, hcast3, hk_eq]; ring
    · rw [hrhs_add, hp_u'2m, hp_u2div, hp_m2k, hp_u2m, hcast1, hcast2, hk_eq, hcs]; ring
  have hc1 : ContinuousOn
      (fun φ => ((u' φ) ^ 2 + ((k * (m + k - 1) : ℕ) : ℝ) * ((u φ) ^ 2 / (Real.sin φ) ^ 2)) *
        (Real.sin φ) ^ m) (Set.Icc ε (Real.pi - ε)) :=
    contOn_pt_mul
      (contOn_pt_add (contOn_pt_pow hu'.continuousOn 2)
        (contOn_pt_const_mul _ ((contOn_pt_pow hu.continuousOn 2).div
          (contOn_pt_pow Real.continuous_sin.continuousOn 2)
          (fun φ hφ => pow_ne_zero 2 (ne_of_gt (hsin_pos φ hφ))))))
      (contOn_pt_pow Real.continuous_sin.continuousOn m)
  have hc2 : ContinuousOn (fun φ => (q' φ) ^ 2 * (Real.sin φ) ^ (m + 2 * k))
      (Set.Icc ε (Real.pi - ε)) :=
    contOn_pt_mul (contOn_pt_pow hq'_c 2)
      (contOn_pt_pow Real.continuous_sin.continuousOn (m + 2 * k))
  have hc3 : ContinuousOn (fun φ => (u φ) ^ 2 * (Real.sin φ) ^ m)
      (Set.Icc ε (Real.pi - ε)) :=
    contOn_pt_mul (contOn_pt_pow hu.continuousOn 2)
      (contOn_pt_pow Real.continuous_sin.continuousOn m)
  have hftc := cInt_deriv_eq_sub hab
    (contOn_pt_sub (contOn_pt_sub hc1 hc2) (contOn_pt_const_mul _ hc3)) hdBd
  rw [cInt_sub hab (contOn_pt_sub hc1 hc2) (contOn_pt_const_mul _ hc3),
    cInt_sub hab hc1 hc2, cInt_const_mul hab _ hc3] at hftc
  -- Bound |Bd φ| ≤ 4 k M₁² sin ε at φ ∈ {ε, π - ε}:
  have hBd_bnd : ∀ φ : ℝ, (φ = ε ∨ φ = Real.pi - ε) →
      |Bd φ| ≤ 4 * (k : ℝ) * M₁ ^ 2 * Real.sin ε := by
    intro φ hφ_or
    have hφ_mem : φ ∈ Set.Icc ε (Real.pi - ε) := by
      rcases hφ_or with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
    have hsin_eq : Real.sin φ = Real.sin ε := by
      rcases hφ_or with rfl | rfl
      · rfl
      · exact Real.sin_pi_sub ε
    have hsin_e : 0 < Real.sin ε := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
    have hs_ne : Real.sin φ ≠ 0 := by rw [hsin_eq]; exact ne_of_gt hsin_e
    have hBd_eq : Bd φ = (k : ℝ) * (u φ) ^ 2 * Real.cos φ * (Real.sin φ) ^ m₀ := by
      dsimp [Bd, q]
      have hpow : (Real.sin φ) ^ (ν + 1) = ((Real.sin φ) ^ k) ^ 2 * (Real.sin φ) ^ m₀ := by
        rw [← pow_mul, ← pow_add]
        congr 1; dsimp [ν, k]; omega
      rw [div_pow, hpow]
      have hne : ((Real.sin φ) ^ k) ^ 2 ≠ 0 := pow_ne_zero 2 (pow_ne_zero k hs_ne)
      field_simp [hne]
    rw [hBd_eq, abs_mul, abs_mul, abs_mul, abs_of_pos (by dsimp [k]; positivity), abs_sq,
      hsin_eq, abs_of_pos (pow_pos hsin_e m₀)]
    have hu1 := hub φ (hsub hφ_mem); rw [hsin_eq] at hu1
    have hu2 : (u φ) ^ 2 ≤ 4 * M₁ ^ 2 * (Real.sin ε) ^ 2 := by
      have hsq := sq_le_sq_of_abs_le hu1; nlinarith
    have hcos_le : |Real.cos φ| ≤ 1 := Real.abs_cos_le_one φ
    have hpow_le : (Real.sin ε) ^ (m₀ + 2) ≤ Real.sin ε :=
      sin_pow_succ_le_sin (le_of_lt hε0) (by linarith) (m₀ + 1)
    calc (k : ℝ) * (u φ) ^ 2 * |Real.cos φ| * (Real.sin ε) ^ m₀
        ≤ (k : ℝ) * (4 * M₁ ^ 2 * (Real.sin ε) ^ 2) * 1 * (Real.sin ε) ^ m₀ := by
          have h1 : (k : ℝ) * (u φ) ^ 2 ≤ (k : ℝ) * (4 * M₁ ^ 2 * (Real.sin ε) ^ 2) :=
            mul_le_mul_of_nonneg_left hu2 (by dsimp [k]; positivity)
          have h2 : (k : ℝ) * (u φ) ^ 2 * |Real.cos φ| ≤
              (k : ℝ) * (4 * M₁ ^ 2 * (Real.sin ε) ^ 2) * 1 :=
            mul_le_mul h1 hcos_le (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (le_of_lt hsin_e) _)
      _ = 4 * (k : ℝ) * M₁ ^ 2 * (Real.sin ε) ^ (m₀ + 2) := by
          rw [pow_succ (Real.sin ε) (m₀ + 1), pow_succ (Real.sin ε) m₀]; ring
      _ ≤ 4 * (k : ℝ) * M₁ ^ 2 * Real.sin ε :=
          mul_le_mul_of_nonneg_left hpow_le (by dsimp [k]; positivity)
  have hBr := hBd_bnd (Real.pi - ε) (Or.inr rfl)
  have hBl := hBd_bnd ε (Or.inl rfl)
  have h1 := neg_le_abs (Bd (Real.pi - ε))
  have h2 := le_abs_self (Bd ε)
  linarith only [hftc, hBr, hBl, h1, h2]

/-! ## Section 4: Spherical Gradient, Orthogonal Symmetries, and Stokes Linear-Mode Splitting -/

/-- Squared norm `|∇^{S^d} u(y)|²` of the tangential spherical gradient of `u` at `y ∈ ℝ^{d+1}`. -/
def unitSphereGradNormSq {d : ℕ} (du : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (y : Fin (d + 1) → ℝ) : ℝ :=
  vecNormSq (fun i => ∑ j : Fin (d + 1), sphereProj y i j * du y j)

lemma unitSphereGradNormSq_nonneg {d : ℕ} (du : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ)
    (y : Fin (d + 1) → ℝ) : 0 ≤ unitSphereGradNormSq du y :=
  vecNormSq_nonneg _

lemma continuous_unitSphereGradNormSq {n : ℕ}
    {U : Set (Fin (n + 2) → ℝ)} (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
    {u : (Fin (n + 2) → ℝ) → ℝ} {du : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    (hdu : HasContPartialsOn U u du) :
    Continuous (fun p : UnitSphere (n + 1) => unitSphereGradNormSq du p.1) :=
  continuous_sphereGradNormSq hsub hdu

lemma sphereProj_mul_vec_of_unit {d : ℕ} {y : Fin (d + 1) → ℝ} (_hy : vecNormSq y = 1)
    (g : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    (∑ j : Fin (d + 1), sphereProj y i j * g j) = g i - vecDot g y * y i := by
  unfold sphereProj vecDot
  have hpt : ∀ j : Fin (d + 1),
      ((if i = j then (1 : ℝ) else 0) - y i * y j) * g j =
        (if i = j then (1 : ℝ) else 0) * g j - (g j * y j) * y i := fun _ => by ring
  simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then (1 : ℝ) else 0) * g j = 0 :=
    Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
  rw [hoff, add_zero]; simp

lemma unitSphereGradNormSq_eq_sub_dot_sq {d : ℕ}
    (du : (Fin (d + 1) → ℝ) → Fin (d + 1) → ℝ) {y : Fin (d + 1) → ℝ} (hy : vecNormSq y = 1) :
    unitSphereGradNormSq du y = vecNormSq (du y) - (vecDot (du y) y) ^ 2 := by
  unfold unitSphereGradNormSq vecNormSq
  simp_rw [sphereProj_mul_vec_of_unit hy (du y)]
  have hpt : ∀ i : Fin (d + 1),
      (du y i - vecDot (du y) y * y i) ^ 2 =
        (du y i) ^ 2 - 2 * vecDot (du y) y * (du y i * y i) +
          (vecDot (du y) y) ^ 2 * (y i) ^ 2 := fun _ => by ring
  simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  change (∑ i, (du y i) ^ 2) - 2 * vecDot (du y) y * vecDot (du y) y +
      (vecDot (du y) y) ^ 2 * vecNormSq y = _
  rw [hy]; ring

/-- Base `S^1` gradient identity along `circleParam θ = (cos θ, sin θ)`. -/
lemma circleParam_deriv_and_gradNormSq
    {U : Set (Fin 2 → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere 1, p.1 ∈ U)
    {F : (Fin 2 → ℝ) → ℝ} {dF : (Fin 2 → ℝ) → Fin 2 → ℝ}
    (hF : HasContPartialsOn U F dF) (θ : ℝ) :
    let h' : ℝ := -dF (circleParam θ).1 0 * Real.sin θ + dF (circleParam θ).1 1 * Real.cos θ
    HasDerivAt (fun t => F (circleParam t).1) h' θ ∧
      unitSphereGradNormSq dF (circleParam θ).1 = h' ^ 2 := by
  intro h'
  have hd_curve : ∀ k : Fin 2,
      HasDerivAt (fun t => (circleParam t).1 k)
        (if k = 0 then -Real.sin θ else Real.cos θ) θ := by
    intro k
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [circleParam, Fin.cons_zero, ite_true]
      exact Real.hasDerivAt_cos θ
    · have hj0 : j = 0 := Subsingleton.elim j 0
      subst hj0
      have h10 : ((0 : Fin 1).succ : Fin 2) ≠ 0 := Fin.succ_ne_zero 0
      simp only [circleParam, Fin.cons_succ, h10, ite_false]
      exact Real.hasDerivAt_sin θ
  have hd := hF.hasDerivAt_curve hU (hsub (circleParam θ)) hd_curve
  have hsum : (∑ k : Fin 2, dF (circleParam θ).1 k * (if k = 0 then -Real.sin θ else Real.cos θ)) =
      h' := by
    rw [Fin.sum_univ_two]; dsimp [h']; ring
  rw [hsum] at hd
  refine ⟨hd, ?_⟩
  rw [unitSphereGradNormSq_eq_sub_dot_sq dF (circleParam θ).2]
  unfold vecNormSq vecDot
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  dsimp [circleParam, h']
  have hcs := Real.cos_sq_add_sin_sq θ
  calc (dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 0) ^ 2 +
        (dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 1) ^ 2 -
        (dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 0 * Real.cos θ +
          dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 1 * Real.sin θ) ^ 2
      = ((dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 0) ^ 2 +
          (dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 1) ^ 2) *
          ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) -
        (dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 0 * Real.cos θ +
          dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 1 * Real.sin θ) ^ 2 := by
          rw [hcs]; ring
    _ = (-dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 0 * Real.sin θ +
          dF (Fin.cons (Real.cos θ) fun _ => Real.sin θ) 1 * Real.cos θ) ^ 2 := by ring

/-- Single-coordinate sign-flip orthogonal matrix on `ℝ^d`. -/
def flipCoordMat {d : ℕ} (a : Fin d) (i j : Fin d) : ℝ :=
  if i = j then (if i = a then -1 else 1) else 0

lemma matVecMul_flipCoordMat {d : ℕ} (a : Fin d) (y : Fin d → ℝ) (i : Fin d) :
    matVecMul (flipCoordMat a) y i = (if i = a then -1 else 1) * y i := by
  unfold matVecMul flipCoordMat
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i,
      (if i = j then (if i = a then (-1 : ℝ) else 1) else 0) * y j = 0 :=
    Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
  rw [hoff, add_zero]; simp

lemma isOrthogonalMatrix_flipCoordMat {d : ℕ} (a : Fin d) :
    IsOrthogonalMatrix (flipCoordMat a) := by
  intro y
  unfold vecNormSq
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [matVecMul_flipCoordMat]
  by_cases h : i = a <;> simp [h]

/-- Two-coordinate transposition orthogonal matrix on `ℝ^d`. -/
def swapCoordMat {d : ℕ} (a b : Fin d) (i j : Fin d) : ℝ :=
  if i = a then (if j = b then 1 else 0)
  else if i = b then (if j = a then 1 else 0)
  else (if i = j then 1 else 0)

lemma matVecMul_swapCoordMat {d : ℕ} (a b : Fin d) (y : Fin d → ℝ) (i : Fin d) :
    matVecMul (swapCoordMat a b) y i =
      if i = a then y b else if i = b then y a else y i := by
  unfold matVecMul swapCoordMat
  have hsum : ∀ r : Fin d, (∑ j : Fin d, (if j = r then (1 : ℝ) else 0) * y j) = y r := by
    intro r
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r)]
    have hoff : ∑ j ∈ Finset.univ.erase r, (if j = r then (1 : ℝ) else 0) * y j = 0 :=
      Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
    rw [hoff, add_zero]; simp
  split_ifs with hia hib
  · exact hsum b
  · exact hsum a
  ·
      have hconv : (fun j : Fin d => (if i = j then (1 : ℝ) else 0) * y j) =
          (fun j : Fin d => (if j = i then (1 : ℝ) else 0) * y j) := by
        funext j; by_cases h : i = j <;> simp [h, eq_comm]
      rw [hconv]; exact hsum i

lemma isOrthogonalMatrix_swapCoordMat {d : ℕ} (a b : Fin d) :
    IsOrthogonalMatrix (swapCoordMat a b) := by
  intro y
  unfold vecNormSq
  by_cases hab : a = b
  · subst hab
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [matVecMul_swapCoordMat]
    by_cases h : i = a <;> simp [h]
  · have hba : b ≠ a := Ne.symm hab
    have hsplit : ∀ f : Fin d → ℝ,
        (∑ i : Fin d, f i) = f a + f b + ∑ i ∈ (Finset.univ.erase a).erase b, f i := by
      intro f
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)]
      have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩
      rw [← Finset.add_sum_erase (Finset.univ.erase a) f hb_mem, add_assoc]
    rw [hsplit (fun i => (matVecMul (swapCoordMat a b) y i) ^ 2),
      hsplit (fun i => (y i) ^ 2)]
    rw [matVecMul_swapCoordMat, matVecMul_swapCoordMat]
    simp only [ite_true, hab, hba, ite_false]
    have hrest :
        (∑ i ∈ (Finset.univ.erase a).erase b, (matVecMul (swapCoordMat a b) y i) ^ 2) =
          ∑ i ∈ (Finset.univ.erase a).erase b, (y i) ^ 2 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      have hib : i ≠ b := (Finset.mem_erase.mp hi).1
      have hia : i ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      rw [matVecMul_swapCoordMat]; simp [hia, hib]
    rw [hrest]; ring

/-- Antipodal matrix `-I` on `ℝ^d` and antipodal involution on `UnitSphere d`. -/
def negIdMat (d : ℕ) (i j : Fin d) : ℝ :=
  if i = j then -1 else 0

lemma matVecMul_negIdMat {d : ℕ} (y : Fin d → ℝ) (i : Fin d) :
    matVecMul (negIdMat d) y i = -y i := by
  unfold matVecMul negIdMat
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
  have hoff : ∑ j ∈ Finset.univ.erase i, (if i = j then (-1 : ℝ) else 0) * y j = 0 :=
    Finset.sum_eq_zero (fun j hj => by simp [Ne.symm (Finset.ne_of_mem_erase hj)])
  rw [hoff, add_zero]; simp

lemma isOrthogonalMatrix_negIdMat (d : ℕ) : IsOrthogonalMatrix (negIdMat d) := by
  intro y; unfold vecNormSq
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [matVecMul_negIdMat]; ring

def unitSphereAntipode {d : ℕ} (p : UnitSphere d) : UnitSphere d :=
  ⟨fun i => -p.1 i, by
    have h : vecNormSq (fun i => -p.1 i) = vecNormSq p.1 := by
      unfold vecNormSq; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [h]; exact p.2⟩

lemma continuous_unitSphereAntipode (d : ℕ) :
    Continuous (unitSphereAntipode (d := d)) :=
  Continuous.subtype_mk (continuous_pi (fun i => (continuous_unitSphere_coord d i).neg)) _

lemma sphere_int_antipodal_inv (n : ℕ) (f : UnitSphere (n + 1) → ℝ) (hf : Continuous f) :
    (sphereRiemannianIntegral n).eval (fun p => f (unitSphereAntipode p))
      (hf.comp (continuous_unitSphereAntipode (n + 1))) =
    (sphereRiemannianIntegral n).eval f hf := by
  have h := sphereRiemannianIntegral_orthogonal_inv n
    (isOrthogonalMatrix_negIdMat (n + 2)) f hf
  refine (SurfaceIntegralFunctional.eval_congr (sphereRiemannianIntegral n) _ _ (fun p => ?_)).trans h
  congr 1; apply Subtype.ext; funext i
  exact (matVecMul_negIdMat p.1 i).symm

lemma sphere_int_eq_zero_of_odd (n : ℕ) (f : UnitSphere (n + 1) → ℝ) (hf : Continuous f)
    (hodd : ∀ p : UnitSphere (n + 1), f (unitSphereAntipode p) = -f p) :
    (sphereRiemannianIntegral n).eval f hf = 0 := by
  have hinv := sphere_int_antipodal_inv n f hf
  have hneg :
      (sphereRiemannianIntegral n).eval (fun p => f (unitSphereAntipode p))
        (hf.comp (continuous_unitSphereAntipode (n + 1))) =
      -(sphereRiemannianIntegral n).eval f hf := by
    rw [(sphereRiemannianIntegral n).eval_congr _ (pcont_neg hf) hodd,
      (sphereRiemannianIntegral n).map_neg f hf]
  linarith

lemma sphere_int_coord_eq_zero (n : ℕ) (a : Fin (n + 2)) :
    (sphereRiemannianIntegral n).eval (fun p : UnitSphere (n + 1) => p.1 a)
      (continuous_unitSphere_coord (n + 1) a) = 0 :=
  sphere_int_eq_zero_of_odd n _ (continuous_unitSphere_coord (n + 1) a) (fun _ => rfl)

lemma sphere_int_coord_mul_coord (n : ℕ) (a b : Fin (n + 2)) :
    (sphereRiemannianIntegral n).eval (fun p : UnitSphere (n + 1) => p.1 a * p.1 b)
      (pcont_mul (continuous_unitSphere_coord (n + 1) a)
        (continuous_unitSphere_coord (n + 1) b)) =
    if a = b then
      (sphereRiemannianIntegral n).eval (fun _ => (1 : ℝ)) (pcont_const 1) /
        ((n + 2 : ℕ) : ℝ)
    else 0 := by
  let I := sphereRiemannianIntegral n
  split_ifs with hab
  · subst hab
    -- Show ∫ ω_c² is independent of c via swapCoordMat:
    have hswap : ∀ c : Fin (n + 2),
        I.eval (fun p : UnitSphere (n + 1) => p.1 c * p.1 c)
          (pcont_mul (continuous_unitSphere_coord (n + 1) c)
            (continuous_unitSphere_coord (n + 1) c)) =
        I.eval (fun p : UnitSphere (n + 1) => p.1 a * p.1 a)
          (pcont_mul (continuous_unitSphere_coord (n + 1) a)
            (continuous_unitSphere_coord (n + 1) a)) := by
      intro c
      have hinv := sphereRiemannianIntegral_orthogonal_inv n
        (isOrthogonalMatrix_swapCoordMat c a)
        (fun p : UnitSphere (n + 1) => p.1 c * p.1 c)
        (pcont_mul (continuous_unitSphere_coord (n + 1) c)
          (continuous_unitSphere_coord (n + 1) c))
      refine hinv.symm.trans (I.eval_congr _ _ (fun p => ?_))
      change matVecMul (swapCoordMat c a) p.1 c * matVecMul (swapCoordMat c a) p.1 c = p.1 a * p.1 a
      rw [matVecMul_swapCoordMat]; simp
    have hsum :
        (∑ c : Fin (n + 2),
          I.eval (fun p : UnitSphere (n + 1) => p.1 c * p.1 c)
            (pcont_mul (continuous_unitSphere_coord (n + 1) c)
              (continuous_unitSphere_coord (n + 1) c))) =
        I.eval (fun _ => (1 : ℝ)) (pcont_const 1) := by
      rw [← I.eval_univ_sum]
      refine I.eval_congr _ (pcont_const 1) (fun p => ?_)
      have hp := p.2; unfold vecNormSq at hp
      simpa [sq] using hp
    simp_rw [hswap] at hsum
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    exact eq_div_of_mul_eq hn2 (by rw [mul_comm]; exact hsum)
  · have hinv := sphereRiemannianIntegral_orthogonal_inv n
      (isOrthogonalMatrix_flipCoordMat a)
      (fun p : UnitSphere (n + 1) => p.1 a * p.1 b)
      (pcont_mul (continuous_unitSphere_coord (n + 1) a)
        (continuous_unitSphere_coord (n + 1) b))
    have hneg :
        I.eval (fun p : UnitSphere (n + 1) =>
          (matVecMul (flipCoordMat a) p.1 a) * (matVecMul (flipCoordMat a) p.1 b))
          (by exact ((pcont_mul (continuous_unitSphere_coord (n + 1) a)
            (continuous_unitSphere_coord (n + 1) b)).comp
            (Continuous.subtype_mk
              ((continuous_matVecMul (flipCoordMat a)).comp (continuous_unitSphere_val (n + 1)))
              (fun p => (isOrthogonalMatrix_flipCoordMat a p.1).trans p.2)))) =
        -I.eval (fun p : UnitSphere (n + 1) => p.1 a * p.1 b)
          (pcont_mul (continuous_unitSphere_coord (n + 1) a)
            (continuous_unitSphere_coord (n + 1) b)) := by
      have hpt : ∀ p : UnitSphere (n + 1),
          (matVecMul (flipCoordMat a) p.1 a) * (matVecMul (flipCoordMat a) p.1 b) =
            -(p.1 a * p.1 b) := by
        intro p
        rw [matVecMul_flipCoordMat, matVecMul_flipCoordMat]
        have hba : b ≠ a := Ne.symm hab
        simp [hba]
      rw [I.eval_congr _ (pcont_neg (pcont_mul (continuous_unitSphere_coord (n + 1) a)
          (continuous_unitSphere_coord (n + 1) b))) hpt,
        I.map_neg _ (pcont_mul (continuous_unitSphere_coord (n + 1) a)
          (continuous_unitSphere_coord (n + 1) b))]
    change I.eval (fun p : UnitSphere (n + 1) =>
      (matVecMul (flipCoordMat a) p.1 a) * (matVecMul (flipCoordMat a) p.1 b)) _ = _ at hinv
    linarith

lemma HasContPartialsOn.const_mul {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF : (Fin n → ℝ) → Fin n → ℝ}
    (c : ℝ) (hF : HasContPartialsOn U F gF) :
    HasContPartialsOn U (fun y => c * F y) (fun y k => c * gF y k) where
  grad_contOn := fun i => continuousOn_const.mul (hF.grad_contOn i)
  hasDerivAt_line := fun y hy u => by
    refine ((hF.hasDerivAt_line y hy u).const_mul c).congr_deriv ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma HasContPartialsOn.congr_grad {n : ℕ} {U : Set (Fin n → ℝ)}
    {F : (Fin n → ℝ) → ℝ} {gF gF' : (Fin n → ℝ) → Fin n → ℝ}
    (hF : HasContPartialsOn U F gF) (heq : ∀ y ∈ U, ∀ k : Fin n, gF' y k = gF y k) :
    HasContPartialsOn U F gF' where
  grad_contOn := fun i => (hF.grad_contOn i).congr (fun y hy => heq y hy i)
  hasDerivAt_line := fun y hy u =>
    (hF.hasDerivAt_line y hy u).congr_deriv
      (Finset.sum_congr rfl (fun k _ => by rw [heq y hy k]))

lemma HasContPartialsOn.affineFn {n : ℕ} (U : Set (Fin n → ℝ))
    (c₀ : ℝ) (c : Fin n → ℝ) :
    HasContPartialsOn U (fun y => c₀ + ∑ a : Fin n, c a * y a) (fun _ j => c j) := by
  refine ((HasContPartialsOn.const U c₀).add
    (HasContPartialsOn.finsetSum Finset.univ (fun a _ =>
      (HasContPartialsOn.coord U a).const_mul (c a)))).congr_grad (fun _ _ j => ?_)
  simp only [zero_add]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
  have hoff : ∑ a ∈ Finset.univ.erase j, c a * (if j = a then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero (fun a ha => by simp [Ne.symm (Finset.ne_of_mem_erase ha)])
  rw [hoff, add_zero]; simp

/-- **Stokes Cross-Term Identity on `UnitSphere (n + 1)`**:
For any `H` with `HasContPartialsOn U H dH` on an open neighborhood `U` of `UnitSphere (n + 1)` and
any coordinate `a : Fin (n + 2)`,
`∫_{S^{n+1}} (dH ω.1 a - ⟨dH ω.1, ω.1⟩ ω.1 a) dω = (n + 1) ∫_{S^{n+1}} ω_a H(ω) dω`. -/
lemma sphere_int_stokes_coord_cross (n : ℕ)
    {U : Set (Fin (n + 2) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
    {H : (Fin (n + 2) → ℝ) → ℝ} {dH : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    (hH : HasContPartialsOn U H dH) (a : Fin (n + 2)) :
    let hHc : ContinuousOn H U := hH.continuousOn_of_isOpen hU
    let cross : UnitSphere (n + 1) → ℝ :=
      fun p => dH p.1 a - vecDot (dH p.1) p.1 * p.1 a
    have hcross_c : Continuous cross := by
      refine pcont_sub ((hH.grad_contOn a).comp_continuous (continuous_unitSphere_val (n + 1)) hsub) ?_
      refine pcont_mul ?_ (continuous_unitSphere_coord (n + 1) a)
      exact continuous_finsetSum Finset.univ (fun j _ =>
        pcont_mul ((hH.grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub)
          (continuous_unitSphere_coord (n + 1) j))
    (sphereRiemannianIntegral n).eval cross hcross_c =
      ((n + 1 : ℕ) : ℝ) *
        (sphereRiemannianIntegral n).eval (fun p : UnitSphere (n + 1) => p.1 a * H p.1)
          (pcont_mul (continuous_unitSphere_coord (n + 1) a)
            (hHc.comp_continuous (continuous_unitSphere_val (n + 1)) hsub)) := by
  intro hHc cross hcross_c
  let W : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ :=
    fun y i => H y * ((if i = a then (1 : ℝ) else 0) - y i * y a)
  let DW : (Fin (n + 2) → ℝ) → Fin (n + 2) → Fin (n + 2) → ℝ :=
    fun y i j =>
      dH y j * ((if i = a then (1 : ℝ) else 0) - y i * y a) +
      H y * (0 - ((if j = i then (1 : ℝ) else 0) * y a + y i * (if j = a then (1 : ℝ) else 0)))
  have hDW : ∀ i : Fin (n + 2), HasContPartialsOn U (fun y => W y i) (fun y j => DW y i j) := by
    intro i
    have hsp : HasContPartialsOn U
        (fun y : Fin (n + 2) → ℝ => (if i = a then (1 : ℝ) else 0) - y i * y a)
        (fun y j => 0 - ((if j = i then (1 : ℝ) else 0) * y a + y i * (if j = a then (1 : ℝ) else 0))) :=
      (HasContPartialsOn.const U _).sub
        ((HasContPartialsOn.coord U i).mul (continuous_apply i).continuousOn
          (continuous_apply a).continuousOn (HasContPartialsOn.coord U a))
    have hsp_c : ContinuousOn
        (fun y : Fin (n + 2) → ℝ => (if i = a then (1 : ℝ) else 0) - y i * y a) U :=
      continuousOn_const.sub ((continuous_apply i).continuousOn.mul (continuous_apply a).continuousOn)
    exact hH.mul hHc hsp_c hsp
  have hW_c : ∀ i : Fin (n + 2), ContinuousOn (fun y => W y i) U := fun i =>
    hHc.mul (continuousOn_const.sub ((continuous_apply i).continuousOn.mul (continuous_apply a).continuousOn))
  have hTan : ∀ p : UnitSphere (n + 1), (∑ i : Fin (n + 2), W p.1 i * p.1 i) = 0 := by
    intro p; dsimp [W]
    have hpt : ∀ i : Fin (n + 2),
        H p.1 * ((if i = a then (1 : ℝ) else 0) - p.1 i * p.1 a) * p.1 i =
          H p.1 * ((if i = a then (1 : ℝ) else 0) * p.1 i) - H p.1 * p.1 a * (p.1 i) ^ 2 :=
      fun _ => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h1 : (∑ i : Fin (n + 2), (if i = a then (1 : ℝ) else 0) * p.1 i) = p.1 a := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ i ∈ Finset.univ.erase a, (if i = a then (1 : ℝ) else 0) * p.1 i = 0 :=
        Finset.sum_eq_zero (fun i hi => by simp [Finset.ne_of_mem_erase hi])
      rw [hoff, add_zero]; simp
    change H p.1 * (∑ i, (if i = a then 1 else 0) * p.1 i) - H p.1 * p.1 a * vecNormSq p.1 = 0
    rw [h1, p.2]; ring
  have hstokes := sphereRiemannianIntegral_stokes n hU hsub hW_c hDW hTan
  have hdiv_pt : ∀ p : UnitSphere (n + 1),
      sphereDiv DW p.1 = cross p - ((n + 1 : ℕ) : ℝ) * (p.1 a * H p.1) := by
    intro p
    unfold sphereDiv
    have hpt : ∀ i j : Fin (n + 2),
        DW p.1 i j * sphereProj p.1 j i =
          dH p.1 j * (sphereProj p.1 i a * sphereProj p.1 j i) -
          H p.1 * ((if j = i then (1 : ℝ) else 0) * p.1 a * sphereProj p.1 j i +
            p.1 i * (if j = a then (1 : ℝ) else 0) * sphereProj p.1 j i) := by
      intro i j; dsimp [DW]
      change (dH p.1 j * sphereProj p.1 i a +
          H p.1 * (0 - ((if j = i then (1 : ℝ) else 0) * p.1 a +
            p.1 i * (if j = a then (1 : ℝ) else 0)))) * sphereProj p.1 j i = _
      ring
    simp_rw [hpt, Finset.sum_sub_distrib]
    -- First sum: ∑ i, ∑ j, dH_j * (P_{ia} * P_{ji}) = dH_a - ⟨dH, p⟩ p_a:
    have hsum1 :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          dH p.1 j * (sphereProj p.1 i a * sphereProj p.1 j i)) = cross p := by
      rw [Finset.sum_comm]
      have hinner : ∀ j : Fin (n + 2),
          (∑ i : Fin (n + 2), dH p.1 j * (sphereProj p.1 i a * sphereProj p.1 j i)) =
            sphereProj p.1 a j * dH p.1 j := by
        intro j
        rw [← Finset.mul_sum]
        have hproj : (∑ i : Fin (n + 2), sphereProj p.1 i a * sphereProj p.1 j i) =
            sphereProj p.1 a j := by
          have hsym : ∀ i : Fin (n + 2),
              sphereProj p.1 i a * sphereProj p.1 j i =
                sphereProj p.1 a i * sphereProj p.1 j i := by
            intro i; congr 1; unfold sphereProj
            rcases eq_or_ne i a with rfl | h
            · simp only [↓reduceIte]
            · simp only [h, Ne.symm h, ↓reduceIte]; ring
          simp_rw [hsym]
          rw [sphereProj_mul_vec_of_unit p.2 (fun i => sphereProj p.1 j i) a]
          have hdot0 : vecDot (fun i => sphereProj p.1 j i) p.1 = 0 := by
            unfold vecDot sphereProj
            have hp0 : ∀ i : Fin (n + 2),
                ((if j = i then (1 : ℝ) else 0) - p.1 j * p.1 i) * p.1 i =
                  (if i = j then (1 : ℝ) else 0) * p.1 i - p.1 j * (p.1 i) ^ 2 := by
              intro i
              rcases eq_or_ne j i with rfl | h
              · simp only [↓reduceIte]; ring
              · simp only [h, Ne.symm h, ↓reduceIte]; ring
            simp_rw [hp0, Finset.sum_sub_distrib, ← Finset.mul_sum]
            have h1 : (∑ i : Fin (n + 2), (if i = j then (1 : ℝ) else 0) * p.1 i) = p.1 j := by
              rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
              have hoff : ∑ i ∈ Finset.univ.erase j, (if i = j then (1 : ℝ) else 0) * p.1 i = 0 :=
                Finset.sum_eq_zero (fun i hi => by simp [Finset.ne_of_mem_erase hi])
              rw [hoff, add_zero]; simp
            change (∑ i, (if i = j then 1 else 0) * p.1 i) - p.1 j * vecNormSq p.1 = 0
            rw [h1, p.2]; ring
          rw [hdot0, zero_mul, sub_zero]
          unfold sphereProj
          rcases eq_or_ne a j with rfl | h
          · simp only [↓reduceIte]
          · simp only [h, Ne.symm h, ↓reduceIte]; ring
        rw [hproj, mul_comm]
      simp_rw [hinner]
      exact sphereProj_mul_vec_of_unit p.2 (dH p.1) a
    -- Second sum: (n + 1) * (p.1 a * H p.1):
    have hsum2 :
        (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
          H p.1 * ((if j = i then (1 : ℝ) else 0) * p.1 a * sphereProj p.1 j i +
            p.1 i * (if j = a then (1 : ℝ) else 0) * sphereProj p.1 j i)) =
          ((n + 1 : ℕ) : ℝ) * (p.1 a * H p.1) := by
      simp_rw [← Finset.mul_sum]
      have hrow : ∀ i : Fin (n + 2),
          (∑ j : Fin (n + 2),
            ((if j = i then (1 : ℝ) else 0) * p.1 a * sphereProj p.1 j i +
              p.1 i * (if j = a then (1 : ℝ) else 0) * sphereProj p.1 j i)) =
            p.1 a * sphereProj p.1 i i + p.1 i * sphereProj p.1 a i := by
        intro i
        rw [Finset.sum_add_distrib]
        congr 1
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
          have hoff : ∑ j ∈ Finset.univ.erase i,
              (if j = i then (1 : ℝ) else 0) * p.1 a * sphereProj p.1 j i = 0 :=
            Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
          rw [hoff, add_zero]; simp
        · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
          have hoff : ∑ j ∈ Finset.univ.erase a,
              p.1 i * (if j = a then (1 : ℝ) else 0) * sphereProj p.1 j i = 0 :=
            Finset.sum_eq_zero (fun j hj => by simp [Finset.ne_of_mem_erase hj])
          rw [hoff, add_zero]; simp
      simp_rw [hrow]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have htr : (∑ i : Fin (n + 2), sphereProj p.1 i i) = ((n + 1 : ℕ) : ℝ) := by
        unfold sphereProj
        simp only [ite_true]
        have hp0 : ∀ i : Fin (n + 2), (1 : ℝ) - p.1 i * p.1 i = 1 - (p.1 i) ^ 2 :=
          fun _ => by ring
        simp_rw [hp0, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, mul_one]
        change ((n + 2 : ℕ) : ℝ) - vecNormSq p.1 = _
        rw [p.2]; push_cast; ring
      have horth_p : (∑ i : Fin (n + 2), p.1 i * sphereProj p.1 a i) = 0 := by
        have hsym : ∀ i : Fin (n + 2), p.1 i * sphereProj p.1 a i = sphereProj p.1 a i * p.1 i :=
          fun _ => mul_comm _ _
        simp_rw [hsym, sphereProj_mul_vec_of_unit p.2 p.1 a]
        unfold vecDot
        have : (∑ j : Fin (n + 2), p.1 j * p.1 j) = vecNormSq p.1 := by
          unfold vecNormSq; exact Finset.sum_congr rfl (fun _ _ => by ring)
        rw [this, p.2]; ring
      rw [htr, horth_p, add_zero]; ring
    rw [hsum1, hsum2]
  have hpart_c : Continuous (fun p : UnitSphere (n + 1) =>
      ((n + 1 : ℕ) : ℝ) * (p.1 a * H p.1)) :=
    pcont_const_mul _ (pcont_mul (continuous_unitSphere_coord (n + 1) a)
      (hHc.comp_continuous (continuous_unitSphere_val (n + 1)) hsub))
  have hca_c : Continuous (fun p : UnitSphere (n + 1) => p.1 a * H p.1) :=
    pcont_mul (continuous_unitSphere_coord (n + 1) a)
      (hHc.comp_continuous (continuous_unitSphere_val (n + 1)) hsub)
  rw [(sphereRiemannianIntegral n).eval_congr _ (pcont_sub hcross_c hpart_c) hdiv_pt,
    (sphereRiemannianIntegral n).map_sub cross _ hcross_c hpart_c,
    (sphereRiemannianIntegral n).map_const_mul ((n + 1 : ℕ) : ℝ) _ hca_c] at hstokes
  linarith

/-- **Stokes Linear-Mode Gradient Splitting on `UnitSphere (n + 1)`**:
If `dF y j = c j + dH y j` on an open neighborhood `U` of `UnitSphere (n + 1)` and
`∫_{S^{n+1}} ω_a H(ω) = 0` for all `a : Fin (n + 2)`, then:
`∫ |∇^{S^{n+1}} F|² = (n + 1) (V / (n + 2)) (∑_a c_a²) + ∫ |∇^{S^{n+1}} H|²`. -/
lemma sphere_int_grad_linear_split (n : ℕ)
    {U : Set (Fin (n + 2) → ℝ)} (hU : IsOpen U)
    (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ U)
    {F H : (Fin (n + 2) → ℝ) → ℝ}
    {dF dH : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    (hF : HasContPartialsOn U F dF)
    (hH : HasContPartialsOn U H dH)
    (c : Fin (n + 2) → ℝ)
    (hdF_eq : ∀ p : UnitSphere (n + 1), ∀ j : Fin (n + 2), dF p.1 j = c j + dH p.1 j)
    (horth : ∀ a : Fin (n + 2),
      (sphereRiemannianIntegral n).eval (fun p : UnitSphere (n + 1) => p.1 a * H p.1)
        (pcont_mul (continuous_unitSphere_coord (n + 1) a)
          ((hH.continuousOn_of_isOpen hU).comp_continuous (continuous_unitSphere_val (n + 1)) hsub)) = 0) :
    let V : ℝ := (sphereRiemannianIntegral n).eval (fun _ => (1 : ℝ)) (pcont_const 1)
    (sphereRiemannianIntegral n).eval (fun p => unitSphereGradNormSq dF p.1)
      (continuous_unitSphereGradNormSq hsub hF) =
    ((n + 1 : ℕ) : ℝ) * (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (c a) ^ 2) +
      (sphereRiemannianIntegral n).eval (fun p => unitSphereGradNormSq dH p.1)
        (continuous_unitSphereGradNormSq hsub hH) := by
  intro V
  let I := sphereRiemannianIntegral n
  let linG : UnitSphere (n + 1) → ℝ := fun p => vecNormSq c - (vecDot c p.1) ^ 2
  let crossTerm : Fin (n + 2) → UnitSphere (n + 1) → ℝ :=
    fun a p => c a * (dH p.1 a - vecDot (dH p.1) p.1 * p.1 a)
  have hlinG_c : Continuous linG :=
    pcont_sub (pcont_const _)
      (pcont_sq (continuous_finsetSum Finset.univ (fun a _ =>
        pcont_const_mul (c a) (continuous_unitSphere_coord (n + 1) a))))
  have hcross_base_c : ∀ a : Fin (n + 2),
      Continuous (fun p : UnitSphere (n + 1) => dH p.1 a - vecDot (dH p.1) p.1 * p.1 a) :=
    fun a => pcont_sub
      ((hH.grad_contOn a).comp_continuous (continuous_unitSphere_val (n + 1)) hsub)
      (pcont_mul (continuous_finsetSum Finset.univ (fun j _ =>
        pcont_mul ((hH.grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub)
          (continuous_unitSphere_coord (n + 1) j)))
        (continuous_unitSphere_coord (n + 1) a))
  have hcross_c : ∀ a : Fin (n + 2), Continuous (crossTerm a) :=
    fun a => pcont_const_mul (c a) (hcross_base_c a)
  have hpt : ∀ p : UnitSphere (n + 1),
      unitSphereGradNormSq dF p.1 =
        linG p + unitSphereGradNormSq dH p.1 + 2 * ∑ a : Fin (n + 2), crossTerm a p := by
    intro p
    rw [unitSphereGradNormSq_eq_sub_dot_sq dF p.2, unitSphereGradNormSq_eq_sub_dot_sq dH p.2]
    have hdF_p : dF p.1 = fun j => c j + dH p.1 j := funext (hdF_eq p)
    rw [hdF_p]
    unfold linG crossTerm vecNormSq vecDot
    have h1 : (∑ i : Fin (n + 2), (c i + dH p.1 i) ^ 2) =
        (∑ i, (c i) ^ 2) + (∑ i, (dH p.1 i) ^ 2) + 2 * ∑ i, c i * dH p.1 i := by
      have hp0 : ∀ i : Fin (n + 2), (c i + dH p.1 i) ^ 2 = (c i) ^ 2 + (dH p.1 i) ^ 2 + 2 * (c i * dH p.1 i) :=
        fun _ => by ring
      simp_rw [hp0, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h2 : (∑ i : Fin (n + 2), (c i + dH p.1 i) * p.1 i) =
        (∑ i, c i * p.1 i) + (∑ i, dH p.1 i * p.1 i) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have h3 : (∑ a : Fin (n + 2), c a * (dH p.1 a - (∑ i, dH p.1 i * p.1 i) * p.1 a)) =
        (∑ a, c a * dH p.1 a) - (∑ i, dH p.1 i * p.1 i) * (∑ a, c a * p.1 a) := by
      have hp0 : ∀ a : Fin (n + 2),
          c a * (dH p.1 a - (∑ i, dH p.1 i * p.1 i) * p.1 a) =
            c a * dH p.1 a - (∑ i, dH p.1 i * p.1 i) * (c a * p.1 a) := fun _ => by ring
      simp_rw [hp0, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, h2, h3]; ring
  have hsum_c : Continuous (fun p => ∑ a : Fin (n + 2), crossTerm a p) :=
    continuous_finsetSum Finset.univ (fun a _ => hcross_c a)
  have hgradH_c := continuous_unitSphereGradNormSq hsub hH
  rw [I.eval_congr _ (pcont_add (pcont_add hlinG_c hgradH_c) (pcont_const_mul 2 hsum_c)) hpt,
    I.map_add _ _ (pcont_add hlinG_c hgradH_c) (pcont_const_mul 2 hsum_c),
    I.map_add _ _ hlinG_c hgradH_c,
    I.map_const_mul 2 _ hsum_c,
    I.eval_univ_sum hcross_c]
  have hcross_zero : (∑ a : Fin (n + 2), I.eval (crossTerm a) (hcross_c a)) = 0 := by
    refine Finset.sum_eq_zero (fun a _ => ?_)
    dsimp [crossTerm]
    rw [I.map_const_mul (c a) _ (hcross_base_c a)]
    have hst := sphere_int_stokes_coord_cross n hU hsub hH a
    rw [hst, horth a, mul_zero, mul_zero]
  rw [hcross_zero, mul_zero, add_zero]
  congr 1
  -- Compute I.eval linG = (n + 1) * (V / (n + 2)) * ∑ a, (c a)²:
  dsimp [linG]
  have hdot_sq_c : Continuous (fun p : UnitSphere (n + 1) => (vecDot c p.1) ^ 2) :=
    pcont_sq (continuous_finsetSum Finset.univ (fun a _ =>
      pcont_const_mul (c a) (continuous_unitSphere_coord (n + 1) a)))
  rw [I.map_sub _ _ (pcont_const _) hdot_sq_c, I.eval_const]
  have hdot_expand :
      I.eval (fun p : UnitSphere (n + 1) => (vecDot c p.1) ^ 2) hdot_sq_c =
        (V / ((n + 2 : ℕ) : ℝ)) * (∑ a : Fin (n + 2), (c a) ^ 2) := by
    have hpt2 : ∀ p : UnitSphere (n + 1),
        (vecDot c p.1) ^ 2 = ∑ a : Fin (n + 2), ∑ b : Fin (n + 2), (c a * c b) * (p.1 a * p.1 b) := by
      intro p; unfold vecDot; rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun b _ => by ring)
    have hinner_c : ∀ a : Fin (n + 2), Continuous
        (fun p : UnitSphere (n + 1) => ∑ b : Fin (n + 2), (c a * c b) * (p.1 a * p.1 b)) :=
      fun a => continuous_finsetSum Finset.univ (fun b _ =>
        pcont_const_mul (c a * c b)
          (pcont_mul (continuous_unitSphere_coord (n + 1) a)
            (continuous_unitSphere_coord (n + 1) b)))
    rw [I.eval_congr _ (continuous_finsetSum Finset.univ (fun a _ => hinner_c a)) hpt2,
      I.eval_univ_sum hinner_c]
    have hrow : ∀ a : Fin (n + 2),
        I.eval (fun p : UnitSphere (n + 1) => ∑ b : Fin (n + 2), (c a * c b) * (p.1 a * p.1 b))
          (hinner_c a) = (V / ((n + 2 : ℕ) : ℝ)) * (c a) ^ 2 := by
      intro a
      rw [I.eval_univ_sum (fun b => pcont_const_mul (c a * c b)
        (pcont_mul (continuous_unitSphere_coord (n + 1) a)
          (continuous_unitSphere_coord (n + 1) b)))]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ b ∈ Finset.univ.erase a,
          I.eval (fun p : UnitSphere (n + 1) => (c a * c b) * (p.1 a * p.1 b))
            (pcont_const_mul (c a * c b)
              (pcont_mul (continuous_unitSphere_coord (n + 1) a)
                (continuous_unitSphere_coord (n + 1) b))) = 0 := by
        refine Finset.sum_eq_zero (fun b hb => ?_)
        have hab : a ≠ b := (Finset.ne_of_mem_erase hb).symm
        rw [I.map_const_mul (c a * c b) _
            (pcont_mul (continuous_unitSphere_coord (n + 1) a)
              (continuous_unitSphere_coord (n + 1) b)),
          sphere_int_coord_mul_coord n a b]
        simp only [hab, ↓reduceIte, mul_zero]
      rw [hoff, add_zero,
        I.map_const_mul (c a * c a) _
          (pcont_mul (continuous_unitSphere_coord (n + 1) a)
            (continuous_unitSphere_coord (n + 1) a)),
        sphere_int_coord_mul_coord n a a]
      simp only [↓reduceIte]
      dsimp [V, I]; ring
    simp_rw [hrow, ← Finset.mul_sum]
  rw [hdot_expand]
  dsimp only [vecNormSq]
  have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  dsimp [V, I]
  field_simp [hn2]; push_cast; ring

/-- **Antipodal Even/Odd `L²` and Spherical-Gradient Orthogonality on `UnitSphere (n + 1)`**. -/
lemma sphere_int_even_odd_grad_split (n : ℕ)
    {V : Set (Fin (n + 2) → ℝ)} (hsub : ∀ p : UnitSphere (n + 1), p.1 ∈ V)
    {R Rev Rod : (Fin (n + 2) → ℝ) → ℝ}
    {dR dRev dRod : (Fin (n + 2) → ℝ) → Fin (n + 2) → ℝ}
    (hRc : Continuous (fun p : UnitSphere (n + 1) => R p.1))
    (hRevc : Continuous (fun p : UnitSphere (n + 1) => Rev p.1))
    (hRodc : Continuous (fun p : UnitSphere (n + 1) => Rod p.1))
    (hR : HasContPartialsOn V R dR)
    (hRev : HasContPartialsOn V Rev dRev)
    (hRod : HasContPartialsOn V Rod dRod)
    (hsum_val : ∀ p : UnitSphere (n + 1), R p.1 = Rev p.1 + Rod p.1)
    (hsum_grad : ∀ p : UnitSphere (n + 1), ∀ j : Fin (n + 2), dR p.1 j = dRev p.1 j + dRod p.1 j)
    (heven_val : ∀ p : UnitSphere (n + 1), Rev (unitSphereAntipode p).1 = Rev p.1)
    (hodd_val : ∀ p : UnitSphere (n + 1), Rod (unitSphereAntipode p).1 = -Rod p.1)
    (hodd_grad : ∀ p : UnitSphere (n + 1), ∀ j : Fin (n + 2),
      dRev (unitSphereAntipode p).1 j = -dRev p.1 j)
    (heven_grad : ∀ p : UnitSphere (n + 1), ∀ j : Fin (n + 2),
      dRod (unitSphereAntipode p).1 j = dRod p.1 j) :
    ((sphereRiemannianIntegral n).eval (fun p => (R p.1) ^ 2) (pcont_sq hRc) =
      (sphereRiemannianIntegral n).eval (fun p => (Rev p.1) ^ 2) (pcont_sq hRevc) +
      (sphereRiemannianIntegral n).eval (fun p => (Rod p.1) ^ 2) (pcont_sq hRodc)) ∧
    ((sphereRiemannianIntegral n).eval (fun p => unitSphereGradNormSq dR p.1)
        (continuous_unitSphereGradNormSq hsub hR) =
      (sphereRiemannianIntegral n).eval (fun p => unitSphereGradNormSq dRev p.1)
        (continuous_unitSphereGradNormSq hsub hRev) +
      (sphereRiemannianIntegral n).eval (fun p => unitSphereGradNormSq dRod p.1)
        (continuous_unitSphereGradNormSq hsub hRod)) := by
  let I := sphereRiemannianIntegral n
  constructor
  · have hpt : ∀ p : UnitSphere (n + 1),
        (R p.1) ^ 2 = ((Rev p.1) ^ 2 + (Rod p.1) ^ 2) + 2 * (Rev p.1 * Rod p.1) := by
      intro p; rw [hsum_val p]; ring
    have hc1 := pcont_add (pcont_sq hRevc) (pcont_sq hRodc)
    have hc2 := pcont_mul hRevc hRodc
    rw [I.eval_congr _ (pcont_add hc1 (pcont_const_mul 2 hc2)) hpt,
      I.map_add _ _ hc1 (pcont_const_mul 2 hc2),
      I.map_add _ _ (pcont_sq hRevc) (pcont_sq hRodc),
      I.map_const_mul 2 _ hc2]
    have hzero : I.eval (fun p => Rev p.1 * Rod p.1) hc2 = 0 :=
      sphere_int_eq_zero_of_odd n _ hc2 (fun p => by
        rw [heven_val p, hodd_val p]; ring)
    rw [hzero, mul_zero, add_zero]
  · let crossG : UnitSphere (n + 1) → ℝ :=
      fun p => vecDot (dRev p.1) (dRod p.1) - vecDot (dRev p.1) p.1 * vecDot (dRod p.1) p.1
    have hcrossG_c : Continuous crossG := by
      refine pcont_sub ?_ (pcont_mul ?_ ?_)
      · exact continuous_finsetSum Finset.univ (fun j _ =>
          pcont_mul ((hRev.grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub)
            ((hRod.grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub))
      · exact continuous_finsetSum Finset.univ (fun j _ =>
          pcont_mul ((hRev.grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub)
            (continuous_unitSphere_coord (n + 1) j))
      · exact continuous_finsetSum Finset.univ (fun j _ =>
          pcont_mul ((hRod.grad_contOn j).comp_continuous (continuous_unitSphere_val (n + 1)) hsub)
            (continuous_unitSphere_coord (n + 1) j))
    have hpt : ∀ p : UnitSphere (n + 1),
        unitSphereGradNormSq dR p.1 =
          (unitSphereGradNormSq dRev p.1 + unitSphereGradNormSq dRod p.1) + 2 * crossG p := by
      intro p
      rw [unitSphereGradNormSq_eq_sub_dot_sq dR p.2,
        unitSphereGradNormSq_eq_sub_dot_sq dRev p.2,
        unitSphereGradNormSq_eq_sub_dot_sq dRod p.2]
      have hdR_p : dR p.1 = fun j => dRev p.1 j + dRod p.1 j := funext (hsum_grad p)
      rw [hdR_p]
      dsimp [crossG]; unfold vecNormSq vecDot
      have h1 : (∑ i : Fin (n + 2), (dRev p.1 i + dRod p.1 i) ^ 2) =
          (∑ i, (dRev p.1 i) ^ 2) + (∑ i, (dRod p.1 i) ^ 2) + 2 * ∑ i, dRev p.1 i * dRod p.1 i := by
        have hp0 : ∀ i : Fin (n + 2),
            (dRev p.1 i + dRod p.1 i) ^ 2 =
              (dRev p.1 i) ^ 2 + (dRod p.1 i) ^ 2 + 2 * (dRev p.1 i * dRod p.1 i) :=
          fun _ => by ring
        simp_rw [hp0, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h2 : (∑ i : Fin (n + 2), (dRev p.1 i + dRod p.1 i) * p.1 i) =
          (∑ i, dRev p.1 i * p.1 i) + (∑ i, dRod p.1 i * p.1 i) := by
        simp_rw [add_mul, Finset.sum_add_distrib]
      rw [h1, h2]; ring
    have hcev := continuous_unitSphereGradNormSq hsub hRev
    have hcod := continuous_unitSphereGradNormSq hsub hRod
    rw [I.eval_congr _ (pcont_add (pcont_add hcev hcod) (pcont_const_mul 2 hcrossG_c)) hpt,
      I.map_add _ _ (pcont_add hcev hcod) (pcont_const_mul 2 hcrossG_c),
      I.map_add _ _ hcev hcod,
      I.map_const_mul 2 _ hcrossG_c]
    have hzero : I.eval crossG hcrossG_c = 0 := by
      refine sphere_int_eq_zero_of_odd n crossG hcrossG_c (fun p => ?_)
      dsimp [crossG]; unfold vecDot
      have h1 : (∑ i : Fin (n + 2), dRev (unitSphereAntipode p).1 i * dRod (unitSphereAntipode p).1 i) =
          -(∑ i : Fin (n + 2), dRev p.1 i * dRod p.1 i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hodd_grad p i, heven_grad p i]; ring
      have h2 : (∑ i : Fin (n + 2), dRev (unitSphereAntipode p).1 i * (unitSphereAntipode p).1 i) =
          (∑ i : Fin (n + 2), dRev p.1 i * p.1 i) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [hodd_grad p i]; dsimp [unitSphereAntipode]; ring
      have h3 : (∑ i : Fin (n + 2), dRod (unitSphereAntipode p).1 i * (unitSphereAntipode p).1 i) =
          -(∑ i : Fin (n + 2), dRod p.1 i * p.1 i) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [heven_grad p i]; dsimp [unitSphereAntipode]; ring
      rw [h1, h2, h3]; ring
    rw [hzero, mul_zero, add_zero]

/-- **Spherical Suspension `φ`-Derivative and Gradient Decomposition on `UnitSphere (n + 2)`**. -/
noncomputable def sphereSuspPhiDeriv (n : ℕ) (dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ)
    (φ : ℝ) (ω : UnitSphere (n + 1)) : ℝ :=
  -dF (sphereSusp n φ ω).1 0 * Real.sin φ +
    Real.cos φ * ∑ a : Fin (n + 2), dF (sphereSusp n φ ω).1 a.succ * ω.1 a

noncomputable def sphereSuspAngGradSq (n : ℕ) (dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ)
    (φ : ℝ) (ω : UnitSphere (n + 1)) : ℝ :=
  (∑ a : Fin (n + 2), (dF (sphereSusp n φ ω).1 a.succ) ^ 2) -
    (∑ a : Fin (n + 2), dF (sphereSusp n φ ω).1 a.succ * ω.1 a) ^ 2

lemma continuous_sphereSuspPhiDeriv (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    Continuous (fun q : ℝ × UnitSphere (n + 1) => sphereSuspPhiDeriv n dF q.1 q.2) := by
  unfold sphereSuspPhiDeriv
  have hmap : Continuous (fun q : ℝ × UnitSphere (n + 1) => (sphereSusp n q.1 q.2).1) :=
    (continuous_unitSphere_val (n + 2)).comp (continuous_sphereSusp n)
  have hmem : ∀ q : ℝ × UnitSphere (n + 1), (sphereSusp n q.1 q.2).1 ∈ U :=
    fun q => hsub (sphereSusp n q.1 q.2)
  refine pcont_add (pcont_mul (pcont_neg ((hF.grad_contOn 0).comp_continuous hmap hmem))
    (Real.continuous_sin.comp continuous_fst)) ?_
  refine pcont_mul (Real.continuous_cos.comp continuous_fst) ?_
  exact continuous_finsetSum Finset.univ (fun a _ =>
    pcont_mul ((hF.grad_contOn a.succ).comp_continuous hmap hmem)
      ((continuous_unitSphere_coord (n + 1) a).comp continuous_snd))

lemma sphereSusp_deriv_and_gradNormSq (n : ℕ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) (φ : ℝ) (ω : UnitSphere (n + 1)) :
    HasDerivAt (fun t => F (sphereSusp n t ω).1) (sphereSuspPhiDeriv n dF φ ω) φ ∧
    0 ≤ sphereSuspAngGradSq n dF φ ω ∧
    unitSphereGradNormSq dF (sphereSusp n φ ω).1 =
      (sphereSuspPhiDeriv n dF φ ω) ^ 2 + sphereSuspAngGradSq n dF φ ω := by
  let v_φ : Fin (n + 3) → ℝ :=
    Fin.cons (-Real.sin φ) (fun a : Fin (n + 2) => Real.cos φ * ω.1 a)
  have hd_curve : ∀ k : Fin (n + 3),
      HasDerivAt (fun t => (sphereSusp n t ω).1 k) (v_φ k) φ := by
    intro k
    refine Fin.cases ?_ (fun a => ?_) k
    · simp only [sphereSusp, v_φ, Fin.cons_zero]
      exact Real.hasDerivAt_cos φ
    · simp only [sphereSusp, v_φ, Fin.cons_succ]
      exact ((Real.hasDerivAt_sin φ).mul_const (ω.1 a)).congr_deriv (by ring)
  have hd := hF.hasDerivAt_curve hU (hsub (sphereSusp n φ ω)) hd_curve
  have hsum :
      (∑ k : Fin (n + 3), dF (sphereSusp n φ ω).1 k * v_φ k) =
      sphereSuspPhiDeriv n dF φ ω := by
    rw [Fin.sum_univ_succ]
    dsimp [v_φ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    unfold sphereSuspPhiDeriv
    have hpull : (∑ x : Fin (n + 2), dF (sphereSusp n φ ω).1 x.succ * (Real.cos φ * ω.1 x)) =
        Real.cos φ * ∑ x : Fin (n + 2), dF (sphereSusp n φ ω).1 x.succ * ω.1 x := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
    rw [hpull]; ring
  rw [hsum] at hd
  have hcs_ang : 0 ≤ sphereSuspAngGradSq n dF φ ω := by
    unfold sphereSuspAngGradSq
    have hcs := finset_cauchy_schwarz_sq Finset.univ
      (fun a : Fin (n + 2) => dF (sphereSusp n φ ω).1 a.succ) (fun a => ω.1 a)
    have hω : (∑ a : Fin (n + 2), (ω.1 a) ^ 2) = 1 := ω.2
    rw [hω, mul_one] at hcs; linarith
  refine ⟨hd, hcs_ang, ?_⟩
  rw [unitSphereGradNormSq_eq_sub_dot_sq dF (sphereSusp n φ ω).2,
    show vecNormSq (dF (sphereSusp n φ ω).1) =
      ∑ i : Fin (n + 3), (dF (sphereSusp n φ ω).1 i) ^ 2 from rfl,
    show vecDot (dF (sphereSusp n φ ω).1) (sphereSusp n φ ω).1 =
      ∑ i : Fin (n + 3), dF (sphereSusp n φ ω).1 i * (sphereSusp n φ ω).1 i from rfl]
  unfold sphereSuspPhiDeriv sphereSuspAngGradSq
  have hdot_eval :
      (∑ i : Fin (n + 3), dF (sphereSusp n φ ω).1 i * (sphereSusp n φ ω).1 i) =
        dF (sphereSusp n φ ω).1 0 * Real.cos φ +
          Real.sin φ * ∑ x : Fin (n + 2), dF (sphereSusp n φ ω).1 x.succ * ω.1 x := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => ?_)
    change dF (sphereSusp n φ ω).1 x.succ * (Real.sin φ * ω.1 x) = _
    ring
  rw [Fin.sum_univ_succ, hdot_eval]
  set g0 := dF (sphereSusp n φ ω).1 0
  set S2 := ∑ a : Fin (n + 2), (dF (sphereSusp n φ ω).1 a.succ) ^ 2
  set s := ∑ a : Fin (n + 2), dF (sphereSusp n φ ω).1 a.succ * ω.1 a
  have htrig := Real.cos_sq_add_sin_sq φ
  calc g0 ^ 2 + S2 - (g0 * Real.cos φ + Real.sin φ * s) ^ 2
      = (g0 ^ 2 + s ^ 2) * ((Real.cos φ) ^ 2 + (Real.sin φ) ^ 2) + (S2 - s ^ 2) -
          (g0 * Real.cos φ + Real.sin φ * s) ^ 2 := by rw [htrig]; ring
    _ = (-g0 * Real.sin φ + Real.cos φ * s) ^ 2 + (S2 - s ^ 2) := by ring

/-- Affine suspension slice `A_aff(φ)(z) = (cos φ, sin φ • z)` pulling `HasContPartialsOn U F dF`
back to an open neighborhood `Uφ` of `UnitSphere (n + 1)`. -/
noncomputable def suspAffineMap (n : ℕ) (φ : ℝ) (z : Fin (n + 2) → ℝ) : Fin (n + 3) → ℝ :=
  Fin.cons (Real.cos φ) (fun a => Real.sin φ * z a)

lemma suspAffineMap_on_unitSphere (n : ℕ) (φ : ℝ) (ω : UnitSphere (n + 1)) :
    suspAffineMap n φ ω.1 = (sphereSusp n φ ω).1 := rfl

lemma hasContPartialsOn_suspAffineMap (n : ℕ) (φ : ℝ)
    {U : Set (Fin (n + 3) → ℝ)} (hU : IsOpen U) (hsub : ∀ p : UnitSphere (n + 2), p.1 ∈ U)
    {F : (Fin (n + 3) → ℝ) → ℝ} {dF : (Fin (n + 3) → ℝ) → Fin (n + 3) → ℝ}
    (hF : HasContPartialsOn U F dF) :
    let Uφ : Set (Fin (n + 2) → ℝ) := (suspAffineMap n φ) ⁻¹' U
    IsOpen Uφ ∧ (∀ ω : UnitSphere (n + 1), ω.1 ∈ Uφ) ∧
    HasContPartialsOn Uφ (fun z => F (suspAffineMap n φ z))
      (fun z a => Real.sin φ * dF (suspAffineMap n φ z) a.succ) ∧
    (∀ ω : UnitSphere (n + 1),
      unitSphereGradNormSq (fun z a => Real.sin φ * dF (suspAffineMap n φ z) a.succ) ω.1 =
        (Real.sin φ) ^ 2 * sphereSuspAngGradSq n dF φ ω) := by
  intro Uφ
  let c_aff : Fin (n + 3) → ℝ := Fin.cons (Real.cos φ) (fun _ => 0)
  let M_aff : Fin (n + 3) → Fin (n + 2) → ℝ :=
    Fin.cons (fun _ => 0) (fun a b => if a = b then Real.sin φ else 0)
  have hA_eq : ∀ z : Fin (n + 2) → ℝ,
      (fun k => c_aff k + ∑ b : Fin (n + 2), M_aff k b * z b) = suspAffineMap n φ z := by
    intro z; funext k
    refine Fin.cases ?_ (fun a => ?_) k
    · simp [c_aff, M_aff, suspAffineMap]
    · simp only [c_aff, M_aff, suspAffineMap, Fin.cons_succ, zero_add]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
      have hoff : ∑ b ∈ Finset.univ.erase a,
          (if a = b then Real.sin φ else 0) * z b = 0 :=
        Finset.sum_eq_zero (fun b hb => by simp [Ne.symm (Finset.ne_of_mem_erase hb)])
      rw [hoff, add_zero]; simp
  have hA_cont : Continuous (suspAffineMap n φ) := by
    have hc : Continuous (fun z : Fin (n + 2) → ℝ =>
        fun k : Fin (n + 3) => c_aff k + ∑ b : Fin (n + 2), M_aff k b * z b) :=
      continuous_pi (fun k => continuous_const.add
        (continuous_finsetSum Finset.univ (fun b _ => continuous_const.mul (continuous_apply b))))
    exact hc.congr hA_eq
  have hUφ_open : IsOpen Uφ := hU.preimage hA_cont
  have hUφ_sub : ∀ ω : UnitSphere (n + 1), ω.1 ∈ Uφ :=
    fun ω => hsub (sphereSusp n φ ω)
  have hcomp0 := hF.comp_affine (V := Uφ) c_aff M_aff
    (fun z hz => by rw [hA_eq z]; exact hz)
  have hcomp1 : HasContPartialsOn Uφ (fun z => F (suspAffineMap n φ z))
      (fun z a => Real.sin φ * dF (suspAffineMap n φ z) a.succ) := by
    have hfn : (fun z : Fin (n + 2) → ℝ => F (fun k => c_aff k + ∑ b, M_aff k b * z b)) =
        (fun z => F (suspAffineMap n φ z)) := by
      funext z; rw [hA_eq z]
    rw [hfn] at hcomp0
    refine hcomp0.congr_grad (fun z _ a => ?_)
    rw [hA_eq z, Fin.sum_univ_succ]
    simp only [M_aff, Fin.cons_zero, mul_zero, zero_add, Fin.cons_succ]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a)]
    have hoff : ∑ b ∈ Finset.univ.erase a,
        dF (suspAffineMap n φ z) b.succ * (if b = a then Real.sin φ else 0) = 0 :=
      Finset.sum_eq_zero (fun b hb => by simp [Finset.ne_of_mem_erase hb])
    rw [hoff, add_zero]; simp [mul_comm]
  refine ⟨hUφ_open, hUφ_sub, hcomp1, fun ω => ?_⟩
  rw [unitSphereGradNormSq_eq_sub_dot_sq _ ω.2,
    show vecNormSq (fun a : Fin (n + 2) => Real.sin φ * dF (suspAffineMap n φ ω.1) a.succ) =
      ∑ i : Fin (n + 2), (Real.sin φ * dF (suspAffineMap n φ ω.1) i.succ) ^ 2 from rfl,
    show vecDot (fun a : Fin (n + 2) => Real.sin φ * dF (suspAffineMap n φ ω.1) a.succ) ω.1 =
      ∑ i : Fin (n + 2), (Real.sin φ * dF (suspAffineMap n φ ω.1) i.succ) * ω.1 i from rfl]
  unfold sphereSuspAngGradSq
  have hp1 : (∑ i : Fin (n + 2), (Real.sin φ * dF (suspAffineMap n φ ω.1) i.succ) ^ 2) =
      (Real.sin φ) ^ 2 * ∑ i : Fin (n + 2), (dF (sphereSusp n φ ω).1 i.succ) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by dsimp [suspAffineMap_on_unitSphere]; ring)
  have hp2 : (∑ i : Fin (n + 2), (Real.sin φ * dF (suspAffineMap n φ ω.1) i.succ) * ω.1 i) =
      Real.sin φ * ∑ i : Fin (n + 2), dF (sphereSusp n φ ω).1 i.succ * ω.1 i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by dsimp [suspAffineMap_on_unitSphere]; ring)
  rw [hp1, hp2]; ring


end TruthMines.Results.YauMinimalHypersurfaceEigenvalue

end
