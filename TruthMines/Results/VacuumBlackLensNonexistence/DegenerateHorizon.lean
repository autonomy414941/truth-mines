module

public import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvature
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth 5D pure-vacuum degenerate horizon reduction

This module formalizes the assumption-free `C^∞` five-dimensional pure-vacuum degenerate
(`κ = 0`) horizon reduction on a compact horizon cross-section with two polar axes, without
real analyticity and without pre-assuming the Figueras–Lucietti expansion:

1. **Exact scaling covariance of the 5D coordinate Ricci tensor** under the near-horizon
   rescaling `(v, r, σ, φ₁, φ₂) ↦ (v / δ, δ r, σ, φ₁, φ₂)`.
2. **Exact circularity square completion and Frobenius equations** for a smooth circular
   Gaussian-null collar, showing `D₀' = p₀ D₀` and `a₀' = p₀ a₀`.
3. **Exact 5D `Coordinate.ricci` formulas** for the derived near-horizon metric `nhMetric`
   in coordinates `(v, r, σ, φ₁, φ₂)`:
   - `Ric_{σ, φ₁}`, `Ric_{σ, φ₂}`, `Ric_{σ, v}`, `Ric_{v, r}`, and
   - the contracted axial Ricci Bochner identity when `k = 0` and `Γ' = 0`.
4. **Constancy and strict positivity**:
   - `Ric_{σ, φᵢ} = Ric_{σ, v} = 0` forces `k` and `A₀` to be constant across `[s0, s1]`.
   - `Ric_{v, r} = 0` gives the positive integral identity for `-A₀`.
   - The axial Ricci Bochner identity excludes `A₀ = 0` (i.e., `D₀ ≡ 0`), yielding strict
     negativity `A₀ < 0` (so `D₀ = -A₀ / Γ > 0` uniformly across the horizon) and `k ≠ 0`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

open Set Filter Topology Matrix
open TruthMines.Core.Geometry.Lorentzian

/-! ## Five-dimensional circular coordinate frame `(v, r, σ, φ₁, φ₂)` -/

/-- The five coordinates `(v, r, σ, φ₁, φ₂)`, where `v, φ₁, φ₂` are commuting Killing directions
and `(r, σ)` are the radial and horizon-interval coordinates. -/
abbrev Slot5 := Fin 5

/-- Coordinate derivative along `Slot5` for invariant scalar functions of `(r, σ)`. -/
def rate5 : Slot5 → (ℝ × ℝ → ℝ) → ℝ × ℝ → ℝ
  | 1, f, p => fderiv ℝ f p (1, 0)
  | 2, f, p => fderiv ℝ f p (0, 1)
  | _, _, _ => 0

/-- Five-dimensional coordinate Ricci tensor for circular metrics depending on `(r, σ)`. -/
def ricci5 (g : ℝ × ℝ → Matrix Slot5 Slot5 ℝ) : ℝ × ℝ → Slot5 → Slot5 → ℝ :=
  Coordinate.ricci (Coordinate.riemann rate5 (Coordinate.christoffel rate5 g))

/-! ## Near-horizon scaling covariance of `Coordinate.ricci` -/

/-- Scaling factor for each coordinate under `(v, r, σ, φ₁, φ₂) ↦ (v / δ, δ r, σ, φ₁, φ₂)`. -/
def scaleFactor (δ : ℝ) : Slot5 → ℝ
  | 0 => δ⁻¹
  | 1 => δ
  | _ => 1

/-- Pullback of a circular 5D metric under the near-horizon rescaling
`(v, r, σ, φ₁, φ₂) ↦ (v / δ, δ r, σ, φ₁, φ₂)`. -/
def scaleMetric (δ : ℝ) (g : ℝ × ℝ → Matrix Slot5 Slot5 ℝ) (p : ℝ × ℝ) :
    Matrix Slot5 Slot5 ℝ :=
  Matrix.of fun i j => scaleFactor δ i * scaleFactor δ j * g (δ * p.1, p.2) i j

lemma scaleFactor_ne_zero {δ : ℝ} (hδ : δ ≠ 0) (i : Slot5) : scaleFactor δ i ≠ 0 := by
  fin_cases i <;> simp [scaleFactor, hδ]

lemma scaleMetric_inv {δ : ℝ} (hδ : δ ≠ 0) (g : ℝ × ℝ → Matrix Slot5 Slot5 ℝ) (p : ℝ × ℝ)
    (hdet : (g (δ * p.1, p.2)).det ≠ 0) :
    (scaleMetric δ g p)⁻¹ =
      Matrix.of fun i j => (scaleFactor δ i)⁻¹ * (scaleFactor δ j)⁻¹ * (g (δ * p.1, p.2))⁻¹ i j := by
  apply Matrix.inv_eq_right_inv
  ext i j
  simp only [Matrix.mul_apply, scaleMetric, Matrix.of_apply, Matrix.one_apply]
  have hcancel : ∀ k : Slot5,
      scaleFactor δ i * scaleFactor δ k * g (δ * p.1, p.2) i k *
        ((scaleFactor δ k)⁻¹ * (scaleFactor δ j)⁻¹ * (g (δ * p.1, p.2))⁻¹ k j) =
      scaleFactor δ i * (scaleFactor δ j)⁻¹ * (g (δ * p.1, p.2) i k * (g (δ * p.1, p.2))⁻¹ k j) := by
    intro k
    have hk := scaleFactor_ne_zero hδ k
    field_simp
  simp_rw [hcancel, ← Finset.mul_sum]
  have hmul : ∑ k : Slot5, g (δ * p.1, p.2) i k * (g (δ * p.1, p.2))⁻¹ k j =
      (1 : Matrix Slot5 Slot5 ℝ) i j := by
    have h1 := Matrix.mul_nonsing_inv (g (δ * p.1, p.2)) (isUnit_iff_ne_zero.mpr hdet)
    exact congrFun (congrFun h1 i) j
  rw [hmul, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    simp [scaleFactor_ne_zero hδ i]
  · simp [hij]

lemma rate5_comp_scale {δ : ℝ} (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hf : DifferentiableAt ℝ f (δ * p.1, p.2)) (a : Slot5) :
    rate5 a (fun q => f (δ * q.1, q.2)) p = scaleFactor δ a * rate5 a f (δ * p.1, p.2) := by
  let L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (δ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hL : HasFDerivAt (fun q : ℝ × ℝ => (δ * q.1, q.2)) L p := by
    have h1 : HasFDerivAt (fun q : ℝ × ℝ => δ * q.1) (δ • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ)).const_mul δ
    exact h1.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ))
  have hcomp : HasFDerivAt (fun q : ℝ × ℝ => f (δ * q.1, q.2))
      ((fderiv ℝ f (δ * p.1, p.2)).comp L) p :=
    hf.hasFDerivAt.comp p hL
  fin_cases a
  · simp [rate5]
  · change fderiv ℝ (fun q : ℝ × ℝ => f (δ * q.1, q.2)) p (1, 0) =
      δ * fderiv ℝ f (δ * p.1, p.2) (1, 0)
    rw [hcomp.fderiv]
    have hL10 : L (1, 0) = δ • ((1 : ℝ), (0 : ℝ)) := by ext <;> simp [L]
    rw [ContinuousLinearMap.comp_apply, hL10, map_smul, smul_eq_mul]
  · change fderiv ℝ (fun q : ℝ × ℝ => f (δ * q.1, q.2)) p (0, 1) =
      1 * fderiv ℝ f (δ * p.1, p.2) (0, 1)
    rw [hcomp.fderiv]
    have hL01 : L (0, 1) = ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [L]
    rw [ContinuousLinearMap.comp_apply, hL01, one_mul]
  · simp [rate5]
  · simp [rate5]

private lemma rate5_const_mul (e : Slot5) (C : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ)
    (hF : DifferentiableAt ℝ F p) :
    rate5 e (fun q => C * F q) p = C * rate5 e F p := by
  fin_cases e
  · simp [rate5]
  · change fderiv ℝ (fun q => C * F q) p (1, 0) = C * fderiv ℝ F p (1, 0)
    rw [(hF.hasFDerivAt.const_mul C).fderiv]; simp
  · change fderiv ℝ (fun q => C * F q) p (0, 1) = C * fderiv ℝ F p (0, 1)
    rw [(hF.hasFDerivAt.const_mul C).fderiv]; simp
  · simp [rate5]
  · simp [rate5]

lemma scaleMetric_christoffel {δ : ℝ} (hδ : δ ≠ 0) (g : ℝ × ℝ → Matrix Slot5 Slot5 ℝ) (p : ℝ × ℝ)
    (hdet : (g (δ * p.1, p.2)).det ≠ 0)
    (hdiff : ∀ i j, DifferentiableAt ℝ (fun q => g q i j) (δ * p.1, p.2))
    (a i j : Slot5) :
    Coordinate.christoffel rate5 (scaleMetric δ g) p a i j =
      (scaleFactor δ a)⁻¹ * scaleFactor δ i * scaleFactor δ j *
        Coordinate.christoffel rate5 g (δ * p.1, p.2) a i j := by
  unfold Coordinate.christoffel
  rw [scaleMetric_inv hδ g p hdet]
  have hrate : ∀ (b c d : Slot5),
      rate5 b (fun q => scaleMetric δ g q c d) p =
        scaleFactor δ b * scaleFactor δ c * scaleFactor δ d *
          rate5 b (fun q => g q c d) (δ * p.1, p.2) := by
    intro b c d
    have hconst : (fun q => scaleMetric δ g q c d) =
        fun q => (scaleFactor δ c * scaleFactor δ d) * g (δ * q.1, q.2) c d := rfl
    rw [hconst]
    have hcomp_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => g (δ * q.1, q.2) c d) p := by
      have hL : DifferentiableAt ℝ (fun q : ℝ × ℝ => (δ * q.1, q.2)) p :=
        (differentiableAt_fst.const_mul δ).prodMk differentiableAt_snd
      exact DifferentiableAt.comp (g := fun q => g q c d) p (hdiff c d) hL
    rw [rate5_const_mul b _ _ p hcomp_diff, rate5_comp_scale (fun q => g q c d) p (hdiff c d) b]
    ring
  simp_rw [Matrix.of_apply, hrate]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := scaleFactor_ne_zero hδ k
  have ha := scaleFactor_ne_zero hδ a
  field_simp

/-- Exact scaling covariance of the 5D coordinate Ricci tensor under the near-horizon rescaling
`(v, r, σ, φ₁, φ₂) ↦ (v / δ, δ r, σ, φ₁, φ₂)`. In particular, vacuum `ricci5 g = 0` on `r > 0`
implies `ricci5 (scaleMetric δ g) = 0` for every `δ > 0`. -/
theorem scaleMetric_ricci {δ : ℝ} (hδ : δ ≠ 0) (g : ℝ × ℝ → Matrix Slot5 Slot5 ℝ) (p : ℝ × ℝ)
    (hdet : ∀ᶠ q in 𝓝 p, (g (δ * q.1, q.2)).det ≠ 0)
    (hdiff : ∀ᶠ q in 𝓝 p, ∀ i j, DifferentiableAt ℝ (fun z => g z i j) (δ * q.1, q.2))
    (hΓdiff : ∀ a i j, DifferentiableAt ℝ
      (fun z => Coordinate.christoffel rate5 g z a i j) (δ * p.1, p.2))
    (i j : Slot5) :
    ricci5 (scaleMetric δ g) p i j =
      scaleFactor δ i * scaleFactor δ j * ricci5 g (δ * p.1, p.2) i j := by
  have hΓ_ev : ∀ a b c,
      (fun q => Coordinate.christoffel rate5 (scaleMetric δ g) q a b c) =ᶠ[𝓝 p]
      (fun q => (scaleFactor δ a)⁻¹ * scaleFactor δ b * scaleFactor δ c *
        Coordinate.christoffel rate5 g (δ * q.1, q.2) a b c) := by
    intro a b c
    filter_upwards [hdet, hdiff] with q hq1 hq2
    exact scaleMetric_christoffel hδ g q hq1 hq2 a b c
  have hΓ_at : ∀ a b c,
      Coordinate.christoffel rate5 (scaleMetric δ g) p a b c =
        (scaleFactor δ a)⁻¹ * scaleFactor δ b * scaleFactor δ c *
          Coordinate.christoffel rate5 g (δ * p.1, p.2) a b c :=
    fun a b c => (hΓ_ev a b c).self_of_nhds
  have hrate_ev : ∀ (e : Slot5) (F G : ℝ × ℝ → ℝ), F =ᶠ[𝓝 p] G →
      rate5 e F p = rate5 e G p := by
    intro e F G hFG
    fin_cases e <;> simp [rate5, hFG.fderiv_eq]
  have hrate_Γ : ∀ (e a b c : Slot5),
      rate5 e (fun q => Coordinate.christoffel rate5 (scaleMetric δ g) q a b c) p =
        scaleFactor δ e * (scaleFactor δ a)⁻¹ * scaleFactor δ b * scaleFactor δ c *
          rate5 e (fun z => Coordinate.christoffel rate5 g z a b c) (δ * p.1, p.2) := by
    intro e a b c
    rw [hrate_ev e _ _ (hΓ_ev a b c)]
    let φ : ℝ × ℝ → ℝ := fun z => Coordinate.christoffel rate5 g z a b c
    have hcomp_diff : DifferentiableAt ℝ (fun q : ℝ × ℝ => φ (δ * q.1, q.2)) p := by
      have hL : DifferentiableAt ℝ (fun q : ℝ × ℝ => (δ * q.1, q.2)) p :=
        (differentiableAt_fst.const_mul δ).prodMk differentiableAt_snd
      exact DifferentiableAt.comp (g := φ) p (hΓdiff a b c) hL
    rw [rate5_const_mul e _ _ p hcomp_diff, rate5_comp_scale φ p (hΓdiff a b c) e]
    ring
  unfold ricci5 Coordinate.ricci Coordinate.riemann
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hrate_Γ a a j i, hrate_Γ j a a i]
  have ha := scaleFactor_ne_zero hδ a
  have hsum : ∑ k : Slot5,
      (Coordinate.christoffel rate5 (scaleMetric δ g) p a a k *
          Coordinate.christoffel rate5 (scaleMetric δ g) p k j i -
        Coordinate.christoffel rate5 (scaleMetric δ g) p a j k *
          Coordinate.christoffel rate5 (scaleMetric δ g) p k a i) =
      scaleFactor δ i * scaleFactor δ j *
        ∑ k : Slot5,
          (Coordinate.christoffel rate5 g (δ * p.1, p.2) a a k *
              Coordinate.christoffel rate5 g (δ * p.1, p.2) k j i -
            Coordinate.christoffel rate5 g (δ * p.1, p.2) a j k *
              Coordinate.christoffel rate5 g (δ * p.1, p.2) k a i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hΓ_at a a k, hΓ_at k j i, hΓ_at a j k, hΓ_at k a i]
    have hk := scaleFactor_ne_zero hδ k
    field_simp
  rw [hsum]
  field_simp

/-! ## Exact circularity square completion and Frobenius equations -/

/-- Corotating `3 × 3` Killing Gram matrix built from radial lapse `L = ℓ² D`, angular shift
`q = ℓ a`, and symmetric `2 × 2` axial Gram matrix `f`. -/
def corotatingGram (q : Fin 2 → ℝ) (L : ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![-L + (q 0 * (f 0 0 * q 0 + f 0 1 * q 1) + q 1 * (f 1 0 * q 0 + f 1 1 * q 1)),
     f 0 0 * q 0 + f 0 1 * q 1,
     f 1 0 * q 0 + f 1 1 * q 1;
     f 0 0 * q 0 + f 0 1 * q 1, f 0 0, f 0 1;
     f 1 0 * q 0 + f 1 1 * q 1, f 1 0, f 1 1]

/-- Exact determinant of the corotating Killing Gram matrix after completing the square. -/
theorem corotatingGram_det (q : Fin 2 → ℝ) (L : ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ)
    (hsym : f 1 0 = f 0 1) :
    (corotatingGram q L f).det = -L * f.det := by
  rw [Matrix.det_fin_three, Matrix.det_fin_two]
  simp [corotatingGram, hsym]
  ring

/-- Circularity / Frobenius horizon constancy: if `D₀' = p₀ D₀`, `a₀' = p₀ a₀`, and
`Γ' = -p₀ Γ` on `[s0, s1]`, then both `Γ D₀` and `Γ a₀` are constant on `[s0, s1]`. -/
theorem frobenius_horizon_constancy {s0 s1 : ℝ} (hs : s0 ≤ s1)
    {D₀ p₀ Γ : ℝ → ℝ} {a₀ : ℝ → Fin 2 → ℝ}
    (hD_diff : ∀ s ∈ Icc s0 s1, DifferentiableAt ℝ D₀ s)
    (hΓ_diff : ∀ s ∈ Icc s0 s1, DifferentiableAt ℝ Γ s)
    (ha_diff : ∀ i : Fin 2, ∀ s ∈ Icc s0 s1, DifferentiableAt ℝ (fun t => a₀ t i) s)
    (hΓ_eq : ∀ s ∈ Icc s0 s1, deriv Γ s = -p₀ s * Γ s)
    (hD_eq : ∀ s ∈ Icc s0 s1, deriv D₀ s = p₀ s * D₀ s)
    (ha_eq : ∀ i : Fin 2, ∀ s ∈ Icc s0 s1, deriv (fun t => a₀ t i) s = p₀ s * a₀ s i) :
    (∀ s ∈ Icc s0 s1, Γ s * D₀ s = Γ s0 * D₀ s0) ∧
    (∀ i : Fin 2, ∀ s ∈ Icc s0 s1, Γ s * a₀ s i = Γ s0 * a₀ s0 i) := by
  have const_of_ode : ∀ (u : ℝ → ℝ),
      (∀ s ∈ Icc s0 s1, DifferentiableAt ℝ u s) →
      (∀ s ∈ Icc s0 s1, deriv u s = p₀ s * u s) →
      ∀ s ∈ Icc s0 s1, Γ s * u s = Γ s0 * u s0 := by
    intro u hu_diff hu_eq s hsmem
    have hzero : ∀ t ∈ Icc s0 s1, HasDerivAt (fun x => Γ x * u x) 0 t := by
      intro t ht
      convert (hΓ_diff t ht).hasDerivAt.mul (hu_diff t ht).hasDerivAt using 1
      rw [hΓ_eq t ht, hu_eq t ht]
      ring
    have hcont : ContinuousOn (fun x => Γ x * u x) (Icc s0 s1) :=
      fun t ht => (hzero t ht).continuousAt.continuousWithinAt
    rcases eq_or_lt_of_le hs with rfl | hlt
    · have : s = s0 := le_antisymm hsmem.2 hsmem.1
      rw [this]
    · obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => (hzero t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => (hzero t (Ioo_subset_Icc_self ht)).deriv)
      have hcl : EqOn (fun x => Γ x * u x) (fun _ => c) (Icc s0 s1) :=
        Set.EqOn.of_subset_closure hc hcont continuousOn_const Ioo_subset_Icc_self
          (by rw [closure_Ioo hlt.ne])
      exact (hcl hsmem).trans (hcl ⟨le_rfl, hs⟩).symm
  exact ⟨const_of_ode D₀ hD_diff hD_eq, fun i => const_of_ode (fun t => a₀ t i) (ha_diff i) (ha_eq i)⟩

/-! ## Pure-real algebraic kernel for the near-horizon Christoffel and Ricci formulas -/

/-- Explicit symmetric Christoffel symbol table for the derived 5D near-horizon metric. -/
def nhΓVal (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (a i j : Slot5) : ℝ :=
  match a.val with
  | 0 => match i.val, j.val with
    | 0, 0 => -r * (A0 * Γ + (l11 * k1 ^ 2 + 2 * l12 * k1 * k2 + l22 * k2 ^ 2)) / Γ
    | 0, 2 | 2, 0 => Γ' / (2 * Γ)
    | 0, 3 | 3, 0 => -(l11 * k1 + l12 * k2) / (2 * Γ)
    | 0, 4 | 4, 0 => -(l12 * k1 + l22 * k2) / (2 * Γ)
    | _, _ => 0
  | 1 => match i.val, j.val with
    | 0, 0 => r ^ 3 * (A0 * Γ + (l11 * k1 ^ 2 + 2 * l12 * k1 * k2 + l22 * k2 ^ 2)) * A0 / Γ
    | 0, 1 | 1, 0 => r * (2 * A0 * Γ + (l11 * k1 ^ 2 + 2 * l12 * k1 * k2 + l22 * k2 ^ 2)) / (2 * Γ)
    | 0, 2 | 2, 0 => r ^ 2 * (Γ * A0' + k1 * (l11 * k1' + l12 * k2') + k2 * (l12 * k1' + l22 * k2')) / (2 * Γ)
    | 0, 3 | 3, 0 => r ^ 2 * (l11 * k1 + l12 * k2) * A0 / (2 * Γ)
    | 0, 4 | 4, 0 => r ^ 2 * (l12 * k1 + l22 * k2) * A0 / (2 * Γ)
    | 1, 2 | 2, 1 => Γ' / (2 * Γ)
    | 1, 3 | 3, 1 => (l11 * k1 + l12 * k2) / (2 * Γ)
    | 1, 4 | 4, 1 => (l12 * k1 + l22 * k2) / (2 * Γ)
    | 2, 3 | 3, 2 => r * (l11 * k1' + l12 * k2') / (2 * Γ)
    | 2, 4 | 4, 2 => r * (l12 * k1' + l22 * k2') / (2 * Γ)
    | _, _ => 0
  | 2 => match i.val, j.val with
    | 0, 0 => -r ^ 2 * (l11 * l22 - l12 ^ 2) * (A0 * Γ' + Γ * A0' +
        (l11' * k1 ^ 2 + 2 * l11 * k1 * k1' + 2 * l12' * k1 * k2 +
         2 * l12 * k1' * k2 + 2 * l12 * k1 * k2' + l22' * k2 ^ 2 + 2 * l22 * k2 * k2')) / 2
    | 0, 1 | 1, 0 => -(l11 * l22 - l12 ^ 2) * Γ' / 2
    | 0, 3 | 3, 0 => -r * (l11 * l22 - l12 ^ 2) * (l11' * k1 + l11 * k1' + l12' * k2 + l12 * k2') / 2
    | 0, 4 | 4, 0 => -r * (l11 * l22 - l12 ^ 2) * (l12' * k1 + l12 * k1' + l22' * k2 + l22 * k2') / 2
    | 2, 2 => -(l11' * l22 + l11 * l22' - 2 * l12 * l12') / (2 * (l11 * l22 - l12 ^ 2))
    | 3, 3 => -(l11 * l22 - l12 ^ 2) * l11' / 2
    | 3, 4 | 4, 3 => -(l11 * l22 - l12 ^ 2) * l12' / 2
    | 4, 4 => -(l11 * l22 - l12 ^ 2) * l22' / 2
    | _, _ => 0
  | 3 => match i.val, j.val with
    | 0, 0 => r ^ 2 * (A0 * Γ + (l11 * k1 ^ 2 + 2 * l12 * k1 * k2 + l22 * k2 ^ 2)) * k1 / Γ
    | 0, 1 | 1, 0 => k1 / 2
    | 0, 2 | 2, 0 => r * (((l11' * k1 + l11 * k1' + l12' * k2 + l12 * k2') * l22 -
        (l12' * k1 + l12 * k1' + l22' * k2 + l22 * k2') * l12) * Γ - (l11 * l22 - l12 ^ 2) * k1 * Γ') /
        (2 * (l11 * l22 - l12 ^ 2) * Γ)
    | 0, 3 | 3, 0 => r * (l11 * k1 + l12 * k2) * k1 / (2 * Γ)
    | 0, 4 | 4, 0 => r * (l12 * k1 + l22 * k2) * k1 / (2 * Γ)
    | 2, 3 | 3, 2 => (l22 * l11' - l12 * l12') / (2 * (l11 * l22 - l12 ^ 2))
    | 2, 4 | 4, 2 => (l22 * l12' - l12 * l22') / (2 * (l11 * l22 - l12 ^ 2))
    | _, _ => 0
  | 4 => match i.val, j.val with
    | 0, 0 => r ^ 2 * (A0 * Γ + (l11 * k1 ^ 2 + 2 * l12 * k1 * k2 + l22 * k2 ^ 2)) * k2 / Γ
    | 0, 1 | 1, 0 => k2 / 2
    | 0, 2 | 2, 0 => r * (((l12' * k1 + l12 * k1' + l22' * k2 + l22 * k2') * l11 -
        (l11' * k1 + l11 * k1' + l12' * k2 + l12 * k2') * l12) * Γ - (l11 * l22 - l12 ^ 2) * k2 * Γ') /
        (2 * (l11 * l22 - l12 ^ 2) * Γ)
    | 0, 3 | 3, 0 => r * (l11 * k1 + l12 * k2) * k2 / (2 * Γ)
    | 0, 4 | 4, 0 => r * (l12 * k1 + l22 * k2) * k2 / (2 * Γ)
    | 2, 3 | 3, 2 => (l11 * l12' - l12 * l11') / (2 * (l11 * l22 - l12 ^ 2))
    | 2, 4 | 4, 2 => (l11 * l22' - l12 * l12') / (2 * (l11 * l22 - l12 ^ 2))
    | _, _ => 0
  | _ => 0

private lemma nhΓVal_trace (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (_hD : l11 * l22 - l12 ^ 2 ≠ 0) (i : Slot5) :
    ∑ a : Slot5, nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' a a i =
      if i = 2 then Γ' / Γ else 0 := by
  fin_cases i <;>
    (rw [Fin.sum_univ_five]; dsimp [nhΓVal]; try norm_num; try (field_simp [hΓ]; ring))

private lemma nhΓVal_quad_s_phi1 (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (_hD : l11 * l22 - l12 ^ 2 ≠ 0) :
    ∑ a : Slot5, ∑ k : Slot5,
      nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' a 3 k *
      nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k a 2 = 0 := by
  rw [Fin.sum_univ_five]; simp_rw [Fin.sum_univ_five]
  dsimp [nhΓVal]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  field_simp [hΓ]; ring

private lemma nhΓVal_quad_s_phi2 (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (_hD : l11 * l22 - l12 ^ 2 ≠ 0) :
    ∑ a : Slot5, ∑ k : Slot5,
      nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' a 4 k *
      nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k a 2 = 0 := by
  rw [Fin.sum_univ_five]; simp_rw [Fin.sum_univ_five]
  dsimp [nhΓVal]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  field_simp [hΓ]; ring

private lemma nhΓVal_quad_s_v (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (hD : l11 * l22 - l12 ^ 2 ≠ 0) :
    ∑ a : Slot5, ∑ k : Slot5,
      nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' a 0 k *
      nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k a 2 = 0 := by
  rw [Fin.sum_univ_five]; simp_rw [Fin.sum_univ_five]
  dsimp [nhΓVal]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  field_simp [hΓ, hD]; ring

private lemma nhΓVal_quad_v_r (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (_hD : l11 * l22 - l12 ^ 2 ≠ 0) :
    (Γ' / Γ) * nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' 2 1 0 -
    ∑ a : Slot5, ∑ k : Slot5,
      nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' a 1 k *
      nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k a 0 = 0 := by
  rw [Fin.sum_univ_five]; simp_rw [Fin.sum_univ_five]
  dsimp [nhΓVal]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  field_simp [hΓ]; ring

private lemma nhΓVal_quad_axial_zero (r Γ A0 A0' k1' k2' l11 l11' l12 l12' l22 l22' v1 v2 : ℝ)
    (hΓ : Γ ≠ 0) (hD : l11 * l22 - l12 ^ 2 ≠ 0) :
    -(v1 ^ 2 * ∑ a : Slot5, ∑ k : Slot5,
        nhΓVal r Γ 0 A0 A0' 0 k1' 0 k2' l11 l11' l12 l12' l22 l22' a 3 k *
        nhΓVal r Γ 0 A0 A0' 0 k1' 0 k2' l11 l11' l12 l12' l22 l22' k a 3) -
    2 * v1 * v2 * (∑ a : Slot5, ∑ k : Slot5,
        nhΓVal r Γ 0 A0 A0' 0 k1' 0 k2' l11 l11' l12 l12' l22 l22' a 4 k *
        nhΓVal r Γ 0 A0 A0' 0 k1' 0 k2' l11 l11' l12 l12' l22 l22' k a 3) -
    v2 ^ 2 * (∑ a : Slot5, ∑ k : Slot5,
        nhΓVal r Γ 0 A0 A0' 0 k1' 0 k2' l11 l11' l12 l12' l22 l22' a 4 k *
        nhΓVal r Γ 0 A0 A0' 0 k1' 0 k2' l11 l11' l12 l12' l22 l22' k a 4) =
      (1 / 2 : ℝ) *
        (l22 * (l11' * v1 + l12' * v2) ^ 2 -
         2 * l12 * (l11' * v1 + l12' * v2) * (l12' * v1 + l22' * v2) +
         l11 * (l12' * v1 + l22' * v2) ^ 2) := by
  simp_rw [Fin.sum_univ_five]
  dsimp [nhΓVal]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  field_simp [hΓ, hD]; ring

/-! ## Derived near-horizon metric and exact 5D `Coordinate.ricci` -/

/-- Coefficients of the derived 5D circular degenerate near-horizon metric on `[s0, s1]`.
Here `Γ > 0` is the radial integrating factor, `A₀ = -Γ D₀` is the radial lapse coefficient,
`(k₁, k₂)` is the leading twist vector, and `(l₁₁, l₁₂, l₂₂)` is the symmetric `2 × 2` axial
horizon metric with determinant `D_H = l₁₁ l₂₂ - l₁₂²`. -/
structure NHMetric where
  Γ : ℝ → ℝ
  A₀ : ℝ → ℝ
  k₁ : ℝ → ℝ
  k₂ : ℝ → ℝ
  l₁₁ : ℝ → ℝ
  l₁₂ : ℝ → ℝ
  l₂₂ : ℝ → ℝ

namespace NHMetric

/-- Determinant of the `2 × 2` axial block `λ(σ)`. -/
def detL (M : NHMetric) (σ : ℝ) : ℝ :=
  M.l₁₁ σ * M.l₂₂ σ - M.l₁₂ σ ^ 2

/-- Quadratic form `vᵀ λ(σ) v`. -/
def quadL (M : NHMetric) (v₁ v₂ σ : ℝ) : ℝ :=
  M.l₁₁ σ * v₁ ^ 2 + 2 * M.l₁₂ σ * v₁ * v₂ + M.l₂₂ σ * v₂ ^ 2

/-- Derived 5D near-horizon metric in coordinates `(v, r, σ, φ₁, φ₂)`. -/
def metric (M : NHMetric) (p : ℝ × ℝ) : Matrix Slot5 Slot5 ℝ :=
  let r := p.1
  let σ := p.2
  let k1 := M.k₁ σ
  let k2 := M.k₂ σ
  let l11 := M.l₁₁ σ
  let l12 := M.l₁₂ σ
  let l22 := M.l₂₂ σ
  let qk := l11 * k1 ^ 2 + 2 * l12 * k1 * k2 + l22 * k2 ^ 2
  !![M.Γ σ * M.A₀ σ * r ^ 2 + r ^ 2 * qk, M.Γ σ, 0, r * (l11 * k1 + l12 * k2), r * (l12 * k1 + l22 * k2);
     M.Γ σ, 0, 0, 0, 0;
     0, 0, (M.detL σ)⁻¹, 0, 0;
     r * (l11 * k1 + l12 * k2), 0, 0, l11, l12;
     r * (l12 * k1 + l22 * k2), 0, 0, l12, l22]

/-- Explicit inverse of `M.metric`. -/
def metricInv (M : NHMetric) (p : ℝ × ℝ) : Matrix Slot5 Slot5 ℝ :=
  let r := p.1
  let σ := p.2
  let Γ := M.Γ σ
  let D := M.detL σ
  !![0, Γ⁻¹, 0, 0, 0;
     Γ⁻¹, -r ^ 2 * M.A₀ σ / Γ, 0, -r * M.k₁ σ / Γ, -r * M.k₂ σ / Γ;
     0, 0, D, 0, 0;
     0, -r * M.k₁ σ / Γ, 0, M.l₂₂ σ / D, -M.l₁₂ σ / D;
     0, -r * M.k₂ σ / Γ, 0, -M.l₁₂ σ / D, M.l₁₁ σ / D]

theorem metric_mul_inv (M : NHMetric) (p : ℝ × ℝ) (hΓ : M.Γ p.2 ≠ 0) (hD : M.detL p.2 ≠ 0) :
    M.metric p * M.metricInv p = 1 := by
  unfold detL at hD
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [metric, metricInv, detL, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_five, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, ↓reduceIte] <;>
    (try norm_num) <;>
    (try field_simp [hΓ, hD]) <;>
    (try ring)

theorem metric_inv (M : NHMetric) (p : ℝ × ℝ) (hΓ : M.Γ p.2 ≠ 0) (hD : M.detL p.2 ≠ 0) :
    (M.metric p)⁻¹ = M.metricInv p :=
  Matrix.inv_eq_right_inv (M.metric_mul_inv p hΓ hD)

/-- Regularity assumptions on `M` at a point `σ` for computing first and second derivatives
of the metric and Christoffel symbols. -/
structure SmoothAt (M : NHMetric) (σ : ℝ) : Prop where
  Γ_pos : 0 < M.Γ σ
  detL_pos : 0 < M.detL σ
  Γ_d : DifferentiableAt ℝ M.Γ σ
  A₀_d : DifferentiableAt ℝ M.A₀ σ
  k₁_d : DifferentiableAt ℝ M.k₁ σ
  k₂_d : DifferentiableAt ℝ M.k₂ σ
  l₁₁_d : DifferentiableAt ℝ M.l₁₁ σ
  l₁₂_d : DifferentiableAt ℝ M.l₁₂ σ
  l₂₂_d : DifferentiableAt ℝ M.l₂₂ σ
  Γ_dd : DifferentiableAt ℝ (deriv M.Γ) σ
  A₀_dd : DifferentiableAt ℝ (deriv M.A₀) σ
  k₁_dd : DifferentiableAt ℝ (deriv M.k₁) σ
  k₂_dd : DifferentiableAt ℝ (deriv M.k₂) σ
  l₁₁_dd : DifferentiableAt ℝ (deriv M.l₁₁) σ
  l₁₂_dd : DifferentiableAt ℝ (deriv M.l₁₂) σ
  l₂₂_dd : DifferentiableAt ℝ (deriv M.l₂₂) σ

private lemma fderiv_poly_r_s {f : ℝ → ℝ} {σ : ℝ} (hf : DifferentiableAt ℝ f σ) (n : ℕ) (r : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => q.1 ^ n * f q.2) (r, σ) (1, 0) =
      (n : ℝ) * r ^ (n - 1) * f σ ∧
    fderiv ℝ (fun q : ℝ × ℝ => q.1 ^ n * f q.2) (r, σ) (0, 1) =
      r ^ n * deriv f σ := by
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 ^ n)
      (((n : ℝ) * r ^ (n - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) (r, σ) := by
    have hp := (hasDerivAt_pow n r).hasFDerivAt.comp (r, σ) (hasFDerivAt_fst (𝕜 := ℝ))
    have hsm : ((n : ℝ) * r ^ (n - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ =
        ContinuousLinearMap.toSpanSingleton ℝ ((n : ℝ) * r ^ (n - 1)) ∘SL
          ContinuousLinearMap.fst ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun v => by simp [mul_comm]
    rwa [hsm]
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => f q.2)
      ((deriv f σ) • ContinuousLinearMap.snd ℝ ℝ ℝ) (r, σ) := by
    have hs := hf.hasDerivAt.hasFDerivAt.comp (r, σ) (hasFDerivAt_snd (𝕜 := ℝ))
    have hsm : (deriv f σ) • ContinuousLinearMap.snd ℝ ℝ ℝ =
        ContinuousLinearMap.toSpanSingleton ℝ (deriv f σ) ∘SL
          ContinuousLinearMap.snd ℝ ℝ ℝ :=
      ContinuousLinearMap.ext fun v => by simp [mul_comm]
    rwa [hsm]
  have hm := h1.mul h2
  change fderiv ℝ ((fun q : ℝ × ℝ => q.1 ^ n) * fun q => f q.2) (r, σ) (1, 0) = _ ∧
    fderiv ℝ ((fun q : ℝ × ℝ => q.1 ^ n) * fun q => f q.2) (r, σ) (0, 1) = _
  rw [hm.fderiv]
  constructor
  · simp; ring
  · simp

private lemma fderiv_s_only {f : ℝ → ℝ} {σ : ℝ} (hf : DifferentiableAt ℝ f σ) (r : ℝ) :
    fderiv ℝ (fun q : ℝ × ℝ => f q.2) (r, σ) (1, 0) = 0 ∧
    fderiv ℝ (fun q : ℝ × ℝ => f q.2) (r, σ) (0, 1) = deriv f σ := by
  have h := fderiv_poly_r_s hf 0 r
  simpa using h

/-- Closed-form Christoffel symbols of `M.metric`. -/
def christoffelExpr (M : NHMetric) (p : ℝ × ℝ) (a i j : Slot5) : ℝ :=
  nhΓVal p.1 (M.Γ p.2) (deriv M.Γ p.2) (M.A₀ p.2) (deriv M.A₀ p.2)
    (M.k₁ p.2) (deriv M.k₁ p.2) (M.k₂ p.2) (deriv M.k₂ p.2)
    (M.l₁₁ p.2) (deriv M.l₁₁ p.2) (M.l₁₂ p.2) (deriv M.l₁₂ p.2)
    (M.l₂₂ p.2) (deriv M.l₂₂ p.2) a i j

private lemma rate5_metric_entries (M : NHMetric) (r σ : ℝ) (h : M.SmoothAt σ) :
    (∀ i j, rate5 0 (fun q => M.metric q i j) (r, σ) = 0) ∧
    (∀ i j, rate5 3 (fun q => M.metric q i j) (r, σ) = 0) ∧
    (∀ i j, rate5 4 (fun q => M.metric q i j) (r, σ) = 0) ∧
    rate5 1 (fun q => M.metric q 0 0) (r, σ) =
      2 * r * (M.Γ σ * M.A₀ σ + (M.l₁₁ σ * M.k₁ σ ^ 2 + 2 * M.l₁₂ σ * M.k₁ σ * M.k₂ σ + M.l₂₂ σ * M.k₂ σ ^ 2)) ∧
    rate5 1 (fun q => M.metric q 0 3) (r, σ) = M.l₁₁ σ * M.k₁ σ + M.l₁₂ σ * M.k₂ σ ∧
    rate5 1 (fun q => M.metric q 0 4) (r, σ) = M.l₁₂ σ * M.k₁ σ + M.l₂₂ σ * M.k₂ σ ∧
    rate5 1 (fun q => M.metric q 3 0) (r, σ) = M.l₁₁ σ * M.k₁ σ + M.l₁₂ σ * M.k₂ σ ∧
    rate5 1 (fun q => M.metric q 4 0) (r, σ) = M.l₁₂ σ * M.k₁ σ + M.l₂₂ σ * M.k₂ σ ∧
    rate5 1 (fun q => M.metric q 0 1) (r, σ) = 0 ∧
    rate5 1 (fun q => M.metric q 1 0) (r, σ) = 0 ∧
    rate5 1 (fun q => M.metric q 2 2) (r, σ) = 0 ∧
    rate5 1 (fun q => M.metric q 3 3) (r, σ) = 0 ∧
    rate5 1 (fun q => M.metric q 3 4) (r, σ) = 0 ∧
    rate5 1 (fun q => M.metric q 4 3) (r, σ) = 0 ∧
    rate5 1 (fun q => M.metric q 4 4) (r, σ) = 0 := by
  have hqk : DifferentiableAt ℝ (fun s => M.Γ s * M.A₀ s +
      (M.l₁₁ s * M.k₁ s ^ 2 + 2 * M.l₁₂ s * M.k₁ s * M.k₂ s + M.l₂₂ s * M.k₂ s ^ 2)) σ :=
    (h.Γ_d.mul h.A₀_d).add (((h.l₁₁_d.mul (h.k₁_d.pow 2)).add
      (((h.l₁₂_d.const_mul 2).mul h.k₁_d).mul h.k₂_d)).add (h.l₂₂_d.mul (h.k₂_d.pow 2)))
  have hv1 : DifferentiableAt ℝ (fun s => M.l₁₁ s * M.k₁ s + M.l₁₂ s * M.k₂ s) σ :=
    (h.l₁₁_d.mul h.k₁_d).add (h.l₁₂_d.mul h.k₂_d)
  have hv2 : DifferentiableAt ℝ (fun s => M.l₁₂ s * M.k₁ s + M.l₂₂ s * M.k₂ s) σ :=
    (h.l₁₂_d.mul h.k₁_d).add (h.l₂₂_d.mul h.k₂_d)
  have hD : DifferentiableAt ℝ M.detL σ :=
    (h.l₁₁_d.mul h.l₂₂_d).sub (h.l₁₂_d.pow 2)
  have hDinv : DifferentiableAt ℝ (fun s => (M.detL s)⁻¹) σ := hD.inv h.detL_pos.ne'
  refine ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h00 : (fun q => M.metric q 0 0) = fun q =>
        q.1 ^ 2 * (M.Γ q.2 * M.A₀ q.2 +
          (M.l₁₁ q.2 * M.k₁ q.2 ^ 2 + 2 * M.l₁₂ q.2 * M.k₁ q.2 * M.k₂ q.2 + M.l₂₂ q.2 * M.k₂ q.2 ^ 2)) := by
      ext q; simp [metric]; ring
    rw [h00]
    simpa [rate5] using (fderiv_poly_r_s hqk 2 r).1
  · simpa [rate5, metric] using (fderiv_poly_r_s hv1 1 r).1
  · simpa [rate5, metric] using (fderiv_poly_r_s hv2 1 r).1
  · simpa [rate5, metric] using (fderiv_poly_r_s hv1 1 r).1
  · simpa [rate5, metric] using (fderiv_poly_r_s hv2 1 r).1
  · exact (fderiv_s_only h.Γ_d r).1
  · exact (fderiv_s_only h.Γ_d r).1
  · exact (fderiv_s_only hDinv r).1
  · exact (fderiv_s_only h.l₁₁_d r).1
  · exact (fderiv_s_only h.l₁₂_d r).1
  · exact (fderiv_s_only h.l₁₂_d r).1
  · exact (fderiv_s_only h.l₂₂_d r).1

private lemma rate5_metric_s_entries (M : NHMetric) (r σ : ℝ) (h : M.SmoothAt σ) :
    rate5 2 (fun q => M.metric q 0 0) (r, σ) =
      r ^ 2 * (deriv M.Γ σ * M.A₀ σ + M.Γ σ * deriv M.A₀ σ +
        (deriv M.l₁₁ σ * M.k₁ σ ^ 2 + 2 * M.l₁₁ σ * M.k₁ σ * deriv M.k₁ σ +
         2 * deriv M.l₁₂ σ * M.k₁ σ * M.k₂ σ + 2 * M.l₁₂ σ * deriv M.k₁ σ * M.k₂ σ +
         2 * M.l₁₂ σ * M.k₁ σ * deriv M.k₂ σ +
         deriv M.l₂₂ σ * M.k₂ σ ^ 2 + 2 * M.l₂₂ σ * M.k₂ σ * deriv M.k₂ σ)) ∧
    rate5 2 (fun q => M.metric q 0 1) (r, σ) = deriv M.Γ σ ∧
    rate5 2 (fun q => M.metric q 1 0) (r, σ) = deriv M.Γ σ ∧
    rate5 2 (fun q => M.metric q 0 3) (r, σ) =
      r * (deriv M.l₁₁ σ * M.k₁ σ + M.l₁₁ σ * deriv M.k₁ σ +
           deriv M.l₁₂ σ * M.k₂ σ + M.l₁₂ σ * deriv M.k₂ σ) ∧
    rate5 2 (fun q => M.metric q 3 0) (r, σ) =
      r * (deriv M.l₁₁ σ * M.k₁ σ + M.l₁₁ σ * deriv M.k₁ σ +
           deriv M.l₁₂ σ * M.k₂ σ + M.l₁₂ σ * deriv M.k₂ σ) ∧
    rate5 2 (fun q => M.metric q 0 4) (r, σ) =
      r * (deriv M.l₁₂ σ * M.k₁ σ + M.l₁₂ σ * deriv M.k₁ σ +
           deriv M.l₂₂ σ * M.k₂ σ + M.l₂₂ σ * deriv M.k₂ σ) ∧
    rate5 2 (fun q => M.metric q 4 0) (r, σ) =
      r * (deriv M.l₁₂ σ * M.k₁ σ + M.l₁₂ σ * deriv M.k₁ σ +
           deriv M.l₂₂ σ * M.k₂ σ + M.l₂₂ σ * deriv M.k₂ σ) ∧
    rate5 2 (fun q => M.metric q 2 2) (r, σ) =
      -(deriv M.l₁₁ σ * M.l₂₂ σ + M.l₁₁ σ * deriv M.l₂₂ σ - 2 * M.l₁₂ σ * deriv M.l₁₂ σ) / M.detL σ ^ 2 ∧
    rate5 2 (fun q => M.metric q 3 3) (r, σ) = deriv M.l₁₁ σ ∧
    rate5 2 (fun q => M.metric q 3 4) (r, σ) = deriv M.l₁₂ σ ∧
    rate5 2 (fun q => M.metric q 4 3) (r, σ) = deriv M.l₁₂ σ ∧
    rate5 2 (fun q => M.metric q 4 4) (r, σ) = deriv M.l₂₂ σ := by
  have h1 := h.Γ_d.hasDerivAt
  have h2 := h.A₀_d.hasDerivAt
  have h3 := h.k₁_d.hasDerivAt
  have h4 := h.k₂_d.hasDerivAt
  have h5 := h.l₁₁_d.hasDerivAt
  have h6 := h.l₁₂_d.hasDerivAt
  have h7 := h.l₂₂_d.hasDerivAt
  have hqk_d : HasDerivAt (fun s => M.Γ s * M.A₀ s +
      (M.l₁₁ s * M.k₁ s ^ 2 + 2 * M.l₁₂ s * M.k₁ s * M.k₂ s + M.l₂₂ s * M.k₂ s ^ 2))
      (deriv M.Γ σ * M.A₀ σ + M.Γ σ * deriv M.A₀ σ +
        (deriv M.l₁₁ σ * M.k₁ σ ^ 2 + 2 * M.l₁₁ σ * M.k₁ σ * deriv M.k₁ σ +
         2 * deriv M.l₁₂ σ * M.k₁ σ * M.k₂ σ + 2 * M.l₁₂ σ * deriv M.k₁ σ * M.k₂ σ +
         2 * M.l₁₂ σ * M.k₁ σ * deriv M.k₂ σ +
         deriv M.l₂₂ σ * M.k₂ σ ^ 2 + 2 * M.l₂₂ σ * M.k₂ σ * deriv M.k₂ σ)) σ := by
    convert (h1.mul h2).add (((h5.mul (h3.pow 2)).add (((h6.const_mul 2).mul h3).mul h4)).add
      (h7.mul (h4.pow 2))) using 1; norm_num; ring
  have hv1_d : HasDerivAt (fun s => M.l₁₁ s * M.k₁ s + M.l₁₂ s * M.k₂ s)
      (deriv M.l₁₁ σ * M.k₁ σ + M.l₁₁ σ * deriv M.k₁ σ +
       deriv M.l₁₂ σ * M.k₂ σ + M.l₁₂ σ * deriv M.k₂ σ) σ := by
    convert (h5.fun_mul h3).fun_add (h6.fun_mul h4) using 1; ring
  have hv2_d : HasDerivAt (fun s => M.l₁₂ s * M.k₁ s + M.l₂₂ s * M.k₂ s)
      (deriv M.l₁₂ σ * M.k₁ σ + M.l₁₂ σ * deriv M.k₁ σ +
       deriv M.l₂₂ σ * M.k₂ σ + M.l₂₂ σ * deriv M.k₂ σ) σ := by
    convert (h6.fun_mul h3).fun_add (h7.fun_mul h4) using 1; ring
  have hD_d : HasDerivAt M.detL
      (deriv M.l₁₁ σ * M.l₂₂ σ + M.l₁₁ σ * deriv M.l₂₂ σ - 2 * M.l₁₂ σ * deriv M.l₁₂ σ) σ := by
    unfold detL
    have h6sq : HasDerivAt (fun s => M.l₁₂ s ^ 2) (2 * M.l₁₂ σ * deriv M.l₁₂ σ) σ := by
      convert h6.pow 2 using 1; norm_num
    exact (h5.mul h7).sub h6sq
  have hDinv_d : HasDerivAt (fun s => (M.detL s)⁻¹)
      (-(deriv M.l₁₁ σ * M.l₂₂ σ + M.l₁₁ σ * deriv M.l₂₂ σ - 2 * M.l₁₂ σ * deriv M.l₁₂ σ) /
        M.detL σ ^ 2) σ := by
    convert hD_d.inv h.detL_pos.ne' using 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h00 : (fun q => M.metric q 0 0) = fun q =>
        q.1 ^ 2 * (M.Γ q.2 * M.A₀ q.2 +
          (M.l₁₁ q.2 * M.k₁ q.2 ^ 2 + 2 * M.l₁₂ q.2 * M.k₁ q.2 * M.k₂ q.2 + M.l₂₂ q.2 * M.k₂ q.2 ^ 2)) := by
      ext q; simp [metric]; ring
    rw [h00]
    have hf := (fderiv_poly_r_s hqk_d.differentiableAt 2 r).2
    rw [hqk_d.deriv] at hf
    simpa [rate5] using hf
  · exact (fderiv_s_only h.Γ_d r).2
  · exact (fderiv_s_only h.Γ_d r).2
  · have hf := (fderiv_poly_r_s hv1_d.differentiableAt 1 r).2
    rw [hv1_d.deriv] at hf
    simpa [rate5, metric] using hf
  · have hf := (fderiv_poly_r_s hv1_d.differentiableAt 1 r).2
    rw [hv1_d.deriv] at hf
    simpa [rate5, metric] using hf
  · have hf := (fderiv_poly_r_s hv2_d.differentiableAt 1 r).2
    rw [hv2_d.deriv] at hf
    simpa [rate5, metric] using hf
  · have hf := (fderiv_poly_r_s hv2_d.differentiableAt 1 r).2
    rw [hv2_d.deriv] at hf
    simpa [rate5, metric] using hf
  · have hf := (fderiv_s_only hDinv_d.differentiableAt r).2
    rw [hDinv_d.deriv] at hf
    simpa [rate5, metric] using hf
  · exact (fderiv_s_only h.l₁₁_d r).2
  · exact (fderiv_s_only h.l₁₂_d r).2
  · exact (fderiv_s_only h.l₁₂_d r).2
  · exact (fderiv_s_only h.l₂₂_d r).2

private lemma rate5_zero_const (a : Slot5) (p : ℝ × ℝ) :
    rate5 a (fun _ => (0 : ℝ)) p = 0 := by
  fin_cases a <;> simp [rate5]

private def dgTable (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (b i j : Slot5) : ℝ :=
  let D := l11 * l22 - l12 ^ 2
  let D' := l11' * l22 + l11 * l22' - 2 * l12 * l12'
  let qk := l11 * k1 ^ 2 + 2 * l12 * k1 * k2 + l22 * k2 ^ 2
  let qk' := l11' * k1 ^ 2 + 2 * l11 * k1 * k1' + 2 * l12' * k1 * k2 +
      2 * l12 * k1' * k2 + 2 * l12 * k1 * k2' + l22' * k2 ^ 2 + 2 * l22 * k2 * k2'
  let v1 := l11 * k1 + l12 * k2
  let v2 := l12 * k1 + l22 * k2
  let v1' := l11' * k1 + l11 * k1' + l12' * k2 + l12 * k2'
  let v2' := l12' * k1 + l12 * k1' + l22' * k2 + l22 * k2'
  match b.val with
  | 1 => match i.val, j.val with
    | 0, 0 => 2 * r * (Γ * A0 + qk)
    | 0, 3 | 3, 0 => v1
    | 0, 4 | 4, 0 => v2
    | _, _ => 0
  | 2 => match i.val, j.val with
    | 0, 0 => r ^ 2 * (Γ' * A0 + Γ * A0' + qk')
    | 0, 1 | 1, 0 => Γ'
    | 0, 3 | 3, 0 => r * v1'
    | 0, 4 | 4, 0 => r * v2'
    | 2, 2 => -D' / D ^ 2
    | 3, 3 => l11'
    | 3, 4 | 4, 3 => l12'
    | 4, 4 => l22'
    | _, _ => 0
  | _ => 0

private lemma rate5_metric_eq_dgTable (M : NHMetric) (r σ : ℝ) (h : M.SmoothAt σ) (b i j : Slot5) :
    rate5 b (fun q => M.metric q i j) (r, σ) =
      dgTable r (M.Γ σ) (deriv M.Γ σ) (M.A₀ σ) (deriv M.A₀ σ)
        (M.k₁ σ) (deriv M.k₁ σ) (M.k₂ σ) (deriv M.k₂ σ)
        (M.l₁₁ σ) (deriv M.l₁₁ σ) (M.l₁₂ σ) (deriv M.l₁₂ σ)
        (M.l₂₂ σ) (deriv M.l₂₂ σ) b i j := by
  have h1 := rate5_metric_entries M r σ h
  have h2 := rate5_metric_s_entries M r σ h
  have hz : ∀ e : Slot5, rate5 e (fun _ => (0 : ℝ)) (r, σ) = 0 := fun e => rate5_zero_const e (r, σ)
  fin_cases b
  · exact h1.1 i j
  · fin_cases i <;> fin_cases j <;>
      first
      | exact h1.2.2.2.1
      | exact h1.2.2.2.2.1
      | exact h1.2.2.2.2.2.1
      | exact h1.2.2.2.2.2.2.2.2.1
      | exact h1.2.2.2.2.2.2.2.2.2.2.1
      | exact h1.2.2.2.2.2.2.2.2.2.2.2.1
      | exact h1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      | exact h1.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      | exact hz 1
  · fin_cases i <;> fin_cases j <;>
      first
      | exact h2.1
      | exact h2.2.1
      | exact h2.2.2.2.1
      | exact h2.2.2.2.2.2.1
      | exact h2.2.2.2.2.2.2.2.1
      | exact h2.2.2.2.2.2.2.2.2.1
      | exact h2.2.2.2.2.2.2.2.2.2.1
      | exact h2.2.2.2.2.2.2.2.2.2.2.2
      | exact hz 2
  · exact h1.2.1 i j
  · exact h1.2.2.1 i j

private def gInvVal (r Γ A0 k1 k2 l11 l12 l22 : ℝ) : Matrix Slot5 Slot5 ℝ :=
  let D := l11 * l22 - l12 ^ 2
  !![0, Γ⁻¹, 0, 0, 0;
     Γ⁻¹, -r ^ 2 * A0 / Γ, 0, -r * k1 / Γ, -r * k2 / Γ;
     0, 0, D, 0, 0;
     0, -r * k1 / Γ, 0, l22 / D, -l12 / D;
     0, -r * k2 / Γ, 0, -l12 / D, l11 / D]

private lemma christoffel_alg_0
    (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (hD : l11 * l22 - l12 ^ 2 ≠ 0) (i j : Slot5) :
    (1 / 2 : ℝ) * ∑ k : Slot5, gInvVal r Γ A0 k1 k2 l11 l12 l22 0 k *
      (dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' i j k +
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' j i k -
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k i j) =
    nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' 0 i j := by
  have hD' : l22 * l11 - l12 ^ 2 ≠ 0 := by intro h; exact hD (by linarith)
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_five, gInvVal, dgTable, nhΓVal, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two];
     try norm_num; try field_simp [hΓ, hD, hD'])

private lemma christoffel_alg_1
    (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (hD : l11 * l22 - l12 ^ 2 ≠ 0) (i j : Slot5) :
    (1 / 2 : ℝ) * ∑ k : Slot5, gInvVal r Γ A0 k1 k2 l11 l12 l22 1 k *
      (dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' i j k +
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' j i k -
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k i j) =
    nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' 1 i j := by
  have hD' : l22 * l11 - l12 ^ 2 ≠ 0 := by intro h; exact hD (by linarith)
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_five, gInvVal, dgTable, nhΓVal, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two];
     try norm_num; try field_simp [hΓ, hD, hD']; try ring)

private lemma christoffel_alg_2
    (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (_hΓ : Γ ≠ 0) (hD : l11 * l22 - l12 ^ 2 ≠ 0) (i j : Slot5) :
    (1 / 2 : ℝ) * ∑ k : Slot5, gInvVal r Γ A0 k1 k2 l11 l12 l22 2 k *
      (dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' i j k +
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' j i k -
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k i j) =
    nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' 2 i j := by
  have hD' : l22 * l11 - l12 ^ 2 ≠ 0 := by intro h; exact hD (by linarith)
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_five, gInvVal, dgTable, nhΓVal, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two];
     try norm_num; try field_simp [hD, hD']; try ring)

private lemma christoffel_alg_3
    (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (hD : l11 * l22 - l12 ^ 2 ≠ 0) (i j : Slot5) :
    (1 / 2 : ℝ) * ∑ k : Slot5, gInvVal r Γ A0 k1 k2 l11 l12 l22 3 k *
      (dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' i j k +
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' j i k -
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k i j) =
    nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' 3 i j := by
  have hD' : l22 * l11 - l12 ^ 2 ≠ 0 := by intro h; exact hD (by linarith)
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_five, gInvVal, dgTable, nhΓVal, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two];
     try norm_num; try field_simp [hΓ, hD, hD']; try ring)

private lemma christoffel_alg_4
    (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (hD : l11 * l22 - l12 ^ 2 ≠ 0) (i j : Slot5) :
    (1 / 2 : ℝ) * ∑ k : Slot5, gInvVal r Γ A0 k1 k2 l11 l12 l22 4 k *
      (dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' i j k +
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' j i k -
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k i j) =
    nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' 4 i j := by
  have hD' : l22 * l11 - l12 ^ 2 ≠ 0 := by intro h; exact hD (by linarith)
  fin_cases i <;> fin_cases j <;>
    (simp only [Fin.sum_univ_five, gInvVal, dgTable, nhΓVal, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two];
     try norm_num; try field_simp [hΓ, hD, hD']; try ring)

private lemma christoffel_alg_row (a : Slot5)
    (r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' : ℝ)
    (hΓ : Γ ≠ 0) (hD : l11 * l22 - l12 ^ 2 ≠ 0) (i j : Slot5) :
    (1 / 2 : ℝ) * ∑ k : Slot5, gInvVal r Γ A0 k1 k2 l11 l12 l22 a k *
      (dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' i j k +
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' j i k -
       dgTable r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' k i j) =
    nhΓVal r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' a i j := by
  fin_cases a
  · exact christoffel_alg_0 r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' hΓ hD i j
  · exact christoffel_alg_1 r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' hΓ hD i j
  · exact christoffel_alg_2 r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' hΓ hD i j
  · exact christoffel_alg_3 r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' hΓ hD i j
  · exact christoffel_alg_4 r Γ Γ' A0 A0' k1 k1' k2 k2' l11 l11' l12 l12' l22 l22' hΓ hD i j

/-- Exact Christoffel symbols of `M.metric`. -/
theorem christoffel_eq (M : NHMetric) (r σ : ℝ) (h : M.SmoothAt σ) (a i j : Slot5) :
    Coordinate.christoffel rate5 M.metric (r, σ) a i j = M.christoffelExpr (r, σ) a i j := by
  have hΓ := h.Γ_pos.ne'
  have hD := h.detL_pos.ne'
  unfold Coordinate.christoffel christoffelExpr
  rw [M.metric_inv (r, σ) hΓ hD]
  simp_rw [rate5_metric_eq_dgTable M r σ h]
  exact christoffel_alg_row a r (M.Γ σ) (deriv M.Γ σ) (M.A₀ σ) (deriv M.A₀ σ)
    (M.k₁ σ) (deriv M.k₁ σ) (M.k₂ σ) (deriv M.k₂ σ)
    (M.l₁₁ σ) (deriv M.l₁₁ σ) (M.l₁₂ σ) (deriv M.l₁₂ σ)
    (M.l₂₂ σ) (deriv M.l₂₂ σ) hΓ hD i j

lemma christoffel_trace (M : NHMetric) (r σ : ℝ) (h : M.SmoothAt σ) (i : Slot5) :
    ∑ a : Slot5, M.christoffelExpr (r, σ) a a i =
      if i = 2 then deriv M.Γ σ / M.Γ σ else 0 :=
  nhΓVal_trace r (M.Γ σ) (deriv M.Γ σ) (M.A₀ σ) (deriv M.A₀ σ)
    (M.k₁ σ) (deriv M.k₁ σ) (M.k₂ σ) (deriv M.k₂ σ)
    (M.l₁₁ σ) (deriv M.l₁₁ σ) (M.l₁₂ σ) (deriv M.l₁₂ σ)
    (M.l₂₂ σ) (deriv M.l₂₂ σ) h.Γ_pos.ne' h.detL_pos.ne' i

private lemma christoffelExpr_diag_diff (M : NHMetric) (r σ : ℝ) (h : M.SmoothAt σ)
    (a i : Slot5) : DifferentiableAt ℝ (fun q => M.christoffelExpr q a a i) (r, σ) := by
  have hΓ := h.Γ_pos.ne'
  have hD := h.detL_pos.ne'
  unfold detL at hD
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.Γ q.2) (r, σ) := h.Γ_d.comp (r, σ) differentiableAt_snd
  have h1' : DifferentiableAt ℝ (fun q : ℝ × ℝ => deriv M.Γ q.2) (r, σ) :=
    DifferentiableAt.comp (g := deriv M.Γ) (r, σ) h.Γ_dd differentiableAt_snd
  have h2 : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.A₀ q.2) (r, σ) := h.A₀_d.comp (r, σ) differentiableAt_snd
  have h3 : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.k₁ q.2) (r, σ) := h.k₁_d.comp (r, σ) differentiableAt_snd
  have h4 : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.k₂ q.2) (r, σ) := h.k₂_d.comp (r, σ) differentiableAt_snd
  have h5 : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.l₁₁ q.2) (r, σ) := h.l₁₁_d.comp (r, σ) differentiableAt_snd
  have h5' : DifferentiableAt ℝ (fun q : ℝ × ℝ => deriv M.l₁₁ q.2) (r, σ) :=
    DifferentiableAt.comp (g := deriv M.l₁₁) (r, σ) h.l₁₁_dd differentiableAt_snd
  have h6 : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.l₁₂ q.2) (r, σ) := h.l₁₂_d.comp (r, σ) differentiableAt_snd
  have h6' : DifferentiableAt ℝ (fun q : ℝ × ℝ => deriv M.l₁₂ q.2) (r, σ) :=
    DifferentiableAt.comp (g := deriv M.l₁₂) (r, σ) h.l₁₂_dd differentiableAt_snd
  have h7 : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.l₂₂ q.2) (r, σ) := h.l₂₂_d.comp (r, σ) differentiableAt_snd
  have h7' : DifferentiableAt ℝ (fun q : ℝ × ℝ => deriv M.l₂₂ q.2) (r, σ) :=
    DifferentiableAt.comp (g := deriv M.l₂₂) (r, σ) h.l₂₂_dd differentiableAt_snd
  have hr : DifferentiableAt ℝ (fun q : ℝ × ℝ => q.1) (r, σ) := differentiableAt_fst
  have hD_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.l₁₁ q.2 * M.l₂₂ q.2 - M.l₁₂ q.2 ^ 2) (r, σ) :=
    (h5.fun_mul h7).fun_sub (h6.fun_pow 2)
  have hD'_d : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
      deriv M.l₁₁ q.2 * M.l₂₂ q.2 + M.l₁₁ q.2 * deriv M.l₂₂ q.2 - 2 * M.l₁₂ q.2 * deriv M.l₁₂ q.2) (r, σ) :=
    ((h5'.fun_mul h7).fun_add (h5.fun_mul h7')).fun_sub ((h6.const_mul 2).fun_mul h6')
  have hqk_d : DifferentiableAt ℝ (fun q : ℝ × ℝ =>
      M.l₁₁ q.2 * M.k₁ q.2 ^ 2 + 2 * M.l₁₂ q.2 * M.k₁ q.2 * M.k₂ q.2 + M.l₂₂ q.2 * M.k₂ q.2 ^ 2) (r, σ) :=
    ((h5.fun_mul (h3.fun_pow 2)).fun_add (((h6.const_mul 2).fun_mul h3).fun_mul h4)).fun_add (h7.fun_mul (h4.fun_pow 2))
  have hv1_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.l₁₁ q.2 * M.k₁ q.2 + M.l₁₂ q.2 * M.k₂ q.2) (r, σ) :=
    (h5.fun_mul h3).fun_add (h6.fun_mul h4)
  have hv2_d : DifferentiableAt ℝ (fun q : ℝ × ℝ => M.l₁₂ q.2 * M.k₁ q.2 + M.l₂₂ q.2 * M.k₂ q.2) (r, σ) :=
    (h6.fun_mul h3).fun_add (h7.fun_mul h4)
  have hdiv : ∀ {f g : ℝ × ℝ → ℝ}, DifferentiableAt ℝ f (r, σ) → DifferentiableAt ℝ g (r, σ) →
      g (r, σ) ≠ 0 → DifferentiableAt ℝ (fun q => f q / g q) (r, σ) := fun hf hg hne => by
    simpa [div_eq_mul_inv] using hf.fun_mul ((differentiableAt_inv hne).comp (r, σ) hg)
  have h2Γ : 2 * M.Γ σ ≠ 0 := mul_ne_zero two_ne_zero hΓ
  have h2D : 2 * (M.l₁₁ σ * M.l₂₂ σ - M.l₁₂ σ ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hD
  fin_cases a <;> fin_cases i <;>
    simp only [christoffelExpr, nhΓVal] <;>
    first
    | exact differentiableAt_const _
    | exact hdiv (hr.fun_neg.fun_mul ((h2.fun_mul h1).fun_add hqk_d)) h1 hΓ
    | exact hdiv h1' (h1.const_mul 2) h2Γ
    | exact hdiv hv1_d.fun_neg (h1.const_mul 2) h2Γ
    | exact hdiv hv2_d.fun_neg (h1.const_mul 2) h2Γ
    | exact hdiv (hr.fun_mul (((h2.const_mul 2).fun_mul h1).fun_add hqk_d)) (h1.const_mul 2) h2Γ
    | exact hdiv hv1_d (h1.const_mul 2) h2Γ
    | exact hdiv hv2_d (h1.const_mul 2) h2Γ
    | exact hdiv hD'_d.fun_neg (hD_d.const_mul 2) h2D
    | exact hdiv ((hr.fun_mul hv1_d).fun_mul h3) (h1.const_mul 2) h2Γ
    | exact hdiv ((h7.fun_mul h5').fun_sub (h6.fun_mul h6')) (hD_d.const_mul 2) h2D
    | exact hdiv ((hr.fun_mul hv2_d).fun_mul h4) (h1.const_mul 2) h2Γ
    | exact hdiv ((h5.fun_mul h7').fun_sub (h6.fun_mul h6')) (hD_d.const_mul 2) h2D

private lemma ricci_eval_formula (M : NHMetric) (r σ : ℝ)
    (h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s) (i j : Slot5)
    (hj_not_s : j ≠ 2 ∨ i ≠ 2) :
    ricci5 M.metric (r, σ) i j =
      rate5 1 (fun q => M.christoffelExpr q 1 j i) (r, σ) +
      rate5 2 (fun q => M.christoffelExpr q 2 j i) (r, σ) +
      (deriv M.Γ σ / M.Γ σ) * M.christoffelExpr (r, σ) 2 j i -
      ∑ a : Slot5, ∑ k : Slot5,
        M.christoffelExpr (r, σ) a j k * M.christoffelExpr (r, σ) k a i := by
  have hσ := h_ev.self_of_nhds
  have hΓ_ev : ∀ a b c,
      (fun q => Coordinate.christoffel rate5 M.metric q a b c) =ᶠ[𝓝 (r, σ)]
      (fun q => M.christoffelExpr q a b c) := by
    intro a b c
    have hnhds : {q : ℝ × ℝ | M.SmoothAt q.2} ∈ 𝓝 (r, σ) :=
      continuous_snd.continuousAt.preimage_mem_nhds h_ev
    filter_upwards [hnhds] with q hq
    exact M.christoffel_eq q.1 q.2 hq a b c
  have hrate_ev : ∀ (e : Slot5) (F G : ℝ × ℝ → ℝ), F =ᶠ[𝓝 (r, σ)] G →
      rate5 e F (r, σ) = rate5 e G (r, σ) := by
    intro e F G hFG
    fin_cases e <;> simp [rate5, hFG.fderiv_eq]
  have htr_ev : (fun q => ∑ a : Slot5, Coordinate.christoffel rate5 M.metric q a a i) =ᶠ[𝓝 (r, σ)]
      (fun q => if i = 2 then deriv M.Γ q.2 / M.Γ q.2 else 0) := by
    have hnhds : {q : ℝ × ℝ | M.SmoothAt q.2} ∈ 𝓝 (r, σ) :=
      continuous_snd.continuousAt.preimage_mem_nhds h_ev
    filter_upwards [hnhds] with q hq
    simp_rw [M.christoffel_eq q.1 q.2 hq]
    exact M.christoffel_trace q.1 q.2 hq i
  have hdj_tr : ∑ a : Slot5, rate5 j (fun q => Coordinate.christoffel rate5 M.metric q a a i) (r, σ) = 0 := by
    have hlin : ∑ a : Slot5, rate5 j (fun q => Coordinate.christoffel rate5 M.metric q a a i) (r, σ) =
        rate5 j (fun q => ∑ a : Slot5, Coordinate.christoffel rate5 M.metric q a a i) (r, σ) := by
      have hdiff_g : ∀ a : Slot5,
          DifferentiableAt ℝ (fun q => Coordinate.christoffel rate5 M.metric q a a i) (r, σ) :=
        fun a => (M.christoffelExpr_diag_diff r σ hσ a i).congr_of_eventuallyEq (hΓ_ev a a i)
      fin_cases j
      · simp [rate5]
      · change ∑ a : Slot5, fderiv ℝ (fun q => Coordinate.christoffel rate5 M.metric q a a i) (r, σ) (1, 0) =
          fderiv ℝ (fun q => ∑ a : Slot5, Coordinate.christoffel rate5 M.metric q a a i) (r, σ) (1, 0)
        rw [fderiv_fun_sum (fun a _ => hdiff_g a), _root_.sum_apply]
      · change ∑ a : Slot5, fderiv ℝ (fun q => Coordinate.christoffel rate5 M.metric q a a i) (r, σ) (0, 1) =
          fderiv ℝ (fun q => ∑ a : Slot5, Coordinate.christoffel rate5 M.metric q a a i) (r, σ) (0, 1)
        rw [fderiv_fun_sum (fun a _ => hdiff_g a), _root_.sum_apply]
      · simp [rate5]
      · simp [rate5]
    rw [hlin, hrate_ev j _ _ htr_ev]
    by_cases hi2 : i = 2
    · subst hi2
      have hj2 : j ≠ 2 := hj_not_s.resolve_right (by simp)
      fin_cases j
      · simp [rate5]
      · simp only [↓reduceIte]
        exact (fderiv_s_only (hσ.Γ_dd.div hσ.Γ_d hσ.Γ_pos.ne') r).1
      · exact (hj2 rfl).elim
      · simp [rate5]
      · simp [rate5]
    · simp only [hi2, ↓reduceIte]
      exact rate5_zero_const j (r, σ)
  unfold ricci5 Coordinate.ricci Coordinate.riemann
  have hsplit : ∑ a : Slot5,
      (rate5 a (fun q => Coordinate.christoffel rate5 M.metric q a j i) (r, σ) -
       rate5 j (fun q => Coordinate.christoffel rate5 M.metric q a a i) (r, σ) +
       ∑ k : Slot5,
         (Coordinate.christoffel rate5 M.metric (r, σ) a a k *
            Coordinate.christoffel rate5 M.metric (r, σ) k j i -
          Coordinate.christoffel rate5 M.metric (r, σ) a j k *
            Coordinate.christoffel rate5 M.metric (r, σ) k a i)) =
      (∑ a : Slot5, rate5 a (fun q => Coordinate.christoffel rate5 M.metric q a j i) (r, σ)) -
      (∑ a : Slot5, rate5 j (fun q => Coordinate.christoffel rate5 M.metric q a a i) (r, σ)) +
      (∑ k : Slot5, (∑ a : Slot5, Coordinate.christoffel rate5 M.metric (r, σ) a a k) *
        Coordinate.christoffel rate5 M.metric (r, σ) k j i) -
      (∑ a : Slot5, ∑ k : Slot5,
        Coordinate.christoffel rate5 M.metric (r, σ) a j k *
          Coordinate.christoffel rate5 M.metric (r, σ) k a i) := by
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a k => Coordinate.christoffel rate5 M.metric (r, σ) a a k *
        Coordinate.christoffel rate5 M.metric (r, σ) k j i)]
    simp_rw [← Finset.sum_mul]
    ring
  rw [hsplit, hdj_tr, sub_zero]
  have hda : ∑ a : Slot5, rate5 a (fun q => Coordinate.christoffel rate5 M.metric q a j i) (r, σ) =
      rate5 1 (fun q => M.christoffelExpr q 1 j i) (r, σ) +
      rate5 2 (fun q => M.christoffelExpr q 2 j i) (r, σ) := by
    rw [Fin.sum_univ_five, hrate_ev 1 _ _ (hΓ_ev 1 j i), hrate_ev 2 _ _ (hΓ_ev 2 j i)]
    simp only [rate5, zero_add, add_zero]
  rw [hda]
  simp_rw [M.christoffel_eq r σ hσ, M.christoffel_trace r σ hσ]
  rw [Fin.sum_univ_five]
  simp

/-- Exact mixed Ricci component `R_{σ, φ₁}` of `nhMetric`:
`R_{σ, φ₁} = (l₁₁ k₁' + l₁₂ k₂') / (2 Γ)`. -/
theorem ricci_s_phi1 (M : NHMetric) (r σ : ℝ) (h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s) :
    ricci5 M.metric (r, σ) 2 3 =
      (M.l₁₁ σ * deriv M.k₁ σ + M.l₁₂ σ * deriv M.k₂ σ) / (2 * M.Γ σ) := by
  have hσ := h_ev.self_of_nhds
  rw [ricci_eval_formula M r σ h_ev 2 3 (Or.inl (by decide))]
  have h1 : rate5 1 (fun q => M.christoffelExpr q 1 3 2) (r, σ) =
      (M.l₁₁ σ * deriv M.k₁ σ + M.l₁₂ σ * deriv M.k₂ σ) / (2 * M.Γ σ) := by
    have hcoeff : DifferentiableAt ℝ
        (fun s => (M.l₁₁ s * deriv M.k₁ s + M.l₁₂ s * deriv M.k₂ s) / (2 * M.Γ s)) σ :=
      ((hσ.l₁₁_d.mul hσ.k₁_dd).add (hσ.l₁₂_d.mul hσ.k₂_dd)).div
        (hσ.Γ_d.const_mul 2) (mul_ne_zero two_ne_zero hσ.Γ_pos.ne')
    have heq : (fun q => M.christoffelExpr q 1 3 2) = fun q =>
        q.1 ^ 1 * ((M.l₁₁ q.2 * deriv M.k₁ q.2 + M.l₁₂ q.2 * deriv M.k₂ q.2) / (2 * M.Γ q.2)) := by
      ext q; simp [christoffelExpr, nhΓVal]; ring
    rw [heq]
    simpa [rate5] using (fderiv_poly_r_s hcoeff 1 r).1
  have h2 : rate5 2 (fun q => M.christoffelExpr q 2 3 2) (r, σ) = 0 := by
    have heq : (fun q => M.christoffelExpr q 2 3 2) = fun _ => (0 : ℝ) := by
      ext q; simp [christoffelExpr, nhΓVal]
    rw [heq]; exact rate5_zero_const 2 (r, σ)
  have h3 : M.christoffelExpr (r, σ) 2 3 2 = 0 := by simp [christoffelExpr, nhΓVal]
  have h4 := nhΓVal_quad_s_phi1 r (M.Γ σ) (deriv M.Γ σ) (M.A₀ σ) (deriv M.A₀ σ)
    (M.k₁ σ) (deriv M.k₁ σ) (M.k₂ σ) (deriv M.k₂ σ)
    (M.l₁₁ σ) (deriv M.l₁₁ σ) (M.l₁₂ σ) (deriv M.l₁₂ σ)
    (M.l₂₂ σ) (deriv M.l₂₂ σ) hσ.Γ_pos.ne' hσ.detL_pos.ne'
  rw [h1, h2, h3]
  change _ + 0 + _ * 0 - _ = _
  rw [show ∑ a : Slot5, ∑ k : Slot5, M.christoffelExpr (r, σ) a 3 k * M.christoffelExpr (r, σ) k a 2 = 0 from h4]
  ring

/-- Exact mixed Ricci component `R_{σ, φ₂}` of `nhMetric`:
`R_{σ, φ₂} = (l₁₂ k₁' + l₂₂ k₂') / (2 Γ)`. -/
theorem ricci_s_phi2 (M : NHMetric) (r σ : ℝ) (h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s) :
    ricci5 M.metric (r, σ) 2 4 =
      (M.l₁₂ σ * deriv M.k₁ σ + M.l₂₂ σ * deriv M.k₂ σ) / (2 * M.Γ σ) := by
  have hσ := h_ev.self_of_nhds
  rw [ricci_eval_formula M r σ h_ev 2 4 (Or.inl (by decide))]
  have h1 : rate5 1 (fun q => M.christoffelExpr q 1 4 2) (r, σ) =
      (M.l₁₂ σ * deriv M.k₁ σ + M.l₂₂ σ * deriv M.k₂ σ) / (2 * M.Γ σ) := by
    have hcoeff : DifferentiableAt ℝ
        (fun s => (M.l₁₂ s * deriv M.k₁ s + M.l₂₂ s * deriv M.k₂ s) / (2 * M.Γ s)) σ :=
      ((hσ.l₁₂_d.mul hσ.k₁_dd).add (hσ.l₂₂_d.mul hσ.k₂_dd)).div
        (hσ.Γ_d.const_mul 2) (mul_ne_zero two_ne_zero hσ.Γ_pos.ne')
    have heq : (fun q => M.christoffelExpr q 1 4 2) = fun q =>
        q.1 ^ 1 * ((M.l₁₂ q.2 * deriv M.k₁ q.2 + M.l₂₂ q.2 * deriv M.k₂ q.2) / (2 * M.Γ q.2)) := by
      ext q; simp [christoffelExpr, nhΓVal]; ring
    rw [heq]
    simpa [rate5] using (fderiv_poly_r_s hcoeff 1 r).1
  have h2 : rate5 2 (fun q => M.christoffelExpr q 2 4 2) (r, σ) = 0 := by
    have heq : (fun q => M.christoffelExpr q 2 4 2) = fun _ => (0 : ℝ) := by
      ext q; simp [christoffelExpr, nhΓVal]
    rw [heq]; exact rate5_zero_const 2 (r, σ)
  have h3 : M.christoffelExpr (r, σ) 2 4 2 = 0 := by simp [christoffelExpr, nhΓVal]
  have h4 := nhΓVal_quad_s_phi2 r (M.Γ σ) (deriv M.Γ σ) (M.A₀ σ) (deriv M.A₀ σ)
    (M.k₁ σ) (deriv M.k₁ σ) (M.k₂ σ) (deriv M.k₂ σ)
    (M.l₁₁ σ) (deriv M.l₁₁ σ) (M.l₁₂ σ) (deriv M.l₁₂ σ)
    (M.l₂₂ σ) (deriv M.l₂₂ σ) hσ.Γ_pos.ne' hσ.detL_pos.ne'
  rw [h1, h2, h3]
  change _ + 0 + _ * 0 - _ = _
  rw [show ∑ a : Slot5, ∑ k : Slot5, M.christoffelExpr (r, σ) a 4 k * M.christoffelExpr (r, σ) k a 2 = 0 from h4]
  ring

/-- Exact mixed Ricci component `R_{σ, v}` of `nhMetric`:
`R_{σ, v} = r * (A₀' + (k₁ (l₁₁ k₁' + l₁₂ k₂') + k₂ (l₁₂ k₁' + l₂₂ k₂')) / Γ)`. -/
theorem ricci_s_v (M : NHMetric) (r σ : ℝ) (h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s) :
    ricci5 M.metric (r, σ) 2 0 =
      r * (deriv M.A₀ σ +
        (M.k₁ σ * (M.l₁₁ σ * deriv M.k₁ σ + M.l₁₂ σ * deriv M.k₂ σ) +
         M.k₂ σ * (M.l₁₂ σ * deriv M.k₁ σ + M.l₂₂ σ * deriv M.k₂ σ)) / M.Γ σ) := by
  have hσ := h_ev.self_of_nhds
  rw [ricci_eval_formula M r σ h_ev 2 0 (Or.inl (by decide))]
  have h1 : rate5 1 (fun q => M.christoffelExpr q 1 0 2) (r, σ) =
      r * (M.Γ σ * deriv M.A₀ σ +
        M.k₁ σ * (M.l₁₁ σ * deriv M.k₁ σ + M.l₁₂ σ * deriv M.k₂ σ) +
        M.k₂ σ * (M.l₁₂ σ * deriv M.k₁ σ + M.l₂₂ σ * deriv M.k₂ σ)) / M.Γ σ := by
    have hnum : DifferentiableAt ℝ (fun s => M.Γ s * deriv M.A₀ s +
        M.k₁ s * (M.l₁₁ s * deriv M.k₁ s + M.l₁₂ s * deriv M.k₂ s) +
        M.k₂ s * (M.l₁₂ s * deriv M.k₁ s + M.l₂₂ s * deriv M.k₂ s)) σ :=
      ((hσ.Γ_d.mul hσ.A₀_dd).add
        (hσ.k₁_d.mul ((hσ.l₁₁_d.mul hσ.k₁_dd).add (hσ.l₁₂_d.mul hσ.k₂_dd)))).add
        (hσ.k₂_d.mul ((hσ.l₁₂_d.mul hσ.k₁_dd).add (hσ.l₂₂_d.mul hσ.k₂_dd)))
    have hcoeff := hnum.div (hσ.Γ_d.const_mul 2) (mul_ne_zero two_ne_zero hσ.Γ_pos.ne')
    have heq : (fun q => M.christoffelExpr q 1 0 2) = fun q =>
        q.1 ^ 2 * ((M.Γ q.2 * deriv M.A₀ q.2 +
          M.k₁ q.2 * (M.l₁₁ q.2 * deriv M.k₁ q.2 + M.l₁₂ q.2 * deriv M.k₂ q.2) +
          M.k₂ q.2 * (M.l₁₂ q.2 * deriv M.k₁ q.2 + M.l₂₂ q.2 * deriv M.k₂ q.2)) / (2 * M.Γ q.2)) := by
      ext q; simp [christoffelExpr, nhΓVal]; ring
    rw [heq]
    have hf := (fderiv_poly_r_s (f := fun s => (M.Γ s * deriv M.A₀ s +
      M.k₁ s * (M.l₁₁ s * deriv M.k₁ s + M.l₁₂ s * deriv M.k₂ s) +
      M.k₂ s * (M.l₁₂ s * deriv M.k₁ s + M.l₂₂ s * deriv M.k₂ s)) / (2 * M.Γ s)) hcoeff 2 r).1
    have hΓ := hσ.Γ_pos.ne'
    change fderiv ℝ _ (r, σ) (1, 0) = _
    rw [hf]
    field_simp
    ring
  have h2 : rate5 2 (fun q => M.christoffelExpr q 2 0 2) (r, σ) = 0 := by
    have heq : (fun q => M.christoffelExpr q 2 0 2) = fun _ => (0 : ℝ) := by
      ext q; simp [christoffelExpr, nhΓVal]
    rw [heq]; exact rate5_zero_const 2 (r, σ)
  have h3 : M.christoffelExpr (r, σ) 2 0 2 = 0 := by simp [christoffelExpr, nhΓVal]
  have h4 := nhΓVal_quad_s_v r (M.Γ σ) (deriv M.Γ σ) (M.A₀ σ) (deriv M.A₀ σ)
    (M.k₁ σ) (deriv M.k₁ σ) (M.k₂ σ) (deriv M.k₂ σ)
    (M.l₁₁ σ) (deriv M.l₁₁ σ) (M.l₁₂ σ) (deriv M.l₁₂ σ)
    (M.l₂₂ σ) (deriv M.l₂₂ σ) hσ.Γ_pos.ne' hσ.detL_pos.ne'
  rw [h1, h2, h3]
  change _ + 0 + _ * 0 - _ = _
  rw [show ∑ a : Slot5, ∑ k : Slot5, M.christoffelExpr (r, σ) a 0 k * M.christoffelExpr (r, σ) k a 2 = 0 from h4]
  have hΓ := hσ.Γ_pos.ne'
  field_simp
  ring

/-- Exact `v r` Ricci component of `nhMetric`:
`R_{v, r} = A₀ - (1/2) (D_H Γ')' + (l₁₁ k₁² + 2 l₁₂ k₁ k₂ + l₂₂ k₂²) / (2 Γ)`. -/
theorem ricci_v_r (M : NHMetric) (r σ : ℝ) (h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s) :
    ricci5 M.metric (r, σ) 0 1 =
      M.A₀ σ - (1 / 2 : ℝ) * deriv (fun s => M.detL s * deriv M.Γ s) σ +
        M.quadL (M.k₁ σ) (M.k₂ σ) σ / (2 * M.Γ σ) := by
  have hσ := h_ev.self_of_nhds
  rw [ricci_eval_formula M r σ h_ev 0 1 (Or.inl (by decide))]
  have h1 : rate5 1 (fun q => M.christoffelExpr q 1 1 0) (r, σ) =
      (2 * M.A₀ σ * M.Γ σ + M.quadL (M.k₁ σ) (M.k₂ σ) σ) / (2 * M.Γ σ) := by
    have hq_d : DifferentiableAt ℝ (fun s => M.quadL (M.k₁ s) (M.k₂ s) s) σ :=
      ((hσ.l₁₁_d.mul (hσ.k₁_d.pow 2)).add (((hσ.l₁₂_d.const_mul 2).mul hσ.k₁_d).mul hσ.k₂_d)).add
        (hσ.l₂₂_d.mul (hσ.k₂_d.pow 2))
    have hcoeff : DifferentiableAt ℝ
        (fun s => (2 * M.A₀ s * M.Γ s + M.quadL (M.k₁ s) (M.k₂ s) s) / (2 * M.Γ s)) σ :=
      (((hσ.A₀_d.const_mul 2).mul hσ.Γ_d).add hq_d).div
        (hσ.Γ_d.const_mul 2) (mul_ne_zero two_ne_zero hσ.Γ_pos.ne')
    have heq : (fun q => M.christoffelExpr q 1 1 0) = fun q =>
        q.1 ^ 1 * ((2 * M.A₀ q.2 * M.Γ q.2 + M.quadL (M.k₁ q.2) (M.k₂ q.2) q.2) / (2 * M.Γ q.2)) := by
      ext q; simp [christoffelExpr, nhΓVal, quadL]; ring
    rw [heq]
    simpa [rate5] using (fderiv_poly_r_s hcoeff 1 r).1
  have h2 : rate5 2 (fun q => M.christoffelExpr q 2 1 0) (r, σ) =
      -(1 / 2 : ℝ) * deriv (fun s => M.detL s * deriv M.Γ s) σ := by
    have hD_d : DifferentiableAt ℝ M.detL σ :=
      (hσ.l₁₁_d.mul hσ.l₂₂_d).sub (hσ.l₁₂_d.pow 2)
    have hprod_d : DifferentiableAt ℝ (fun s => M.detL s * deriv M.Γ s) σ :=
      hD_d.mul hσ.Γ_dd
    have heq : (fun q => M.christoffelExpr q 2 1 0) = fun q =>
        -(1 / 2 : ℝ) * (M.detL q.2 * deriv M.Γ q.2) := by
      ext q; simp [christoffelExpr, nhΓVal, detL]; ring
    rw [heq]
    have hf := (fderiv_s_only (hprod_d.const_mul (-(1 / 2 : ℝ))) r).2
    rw [deriv_const_mul _ hprod_d] at hf
    simpa [rate5] using hf
  have h4 := nhΓVal_quad_v_r r (M.Γ σ) (deriv M.Γ σ) (M.A₀ σ) (deriv M.A₀ σ)
    (M.k₁ σ) (deriv M.k₁ σ) (M.k₂ σ) (deriv M.k₂ σ)
    (M.l₁₁ σ) (deriv M.l₁₁ σ) (M.l₁₂ σ) (deriv M.l₁₂ σ)
    (M.l₂₂ σ) (deriv M.l₂₂ σ) hσ.Γ_pos.ne' hσ.detL_pos.ne'
  rw [h1, h2]
  have hΓ := hσ.Γ_pos.ne'
  have h4' : deriv M.Γ σ / M.Γ σ * M.christoffelExpr (r, σ) 2 1 0 -
      ∑ a : Slot5, ∑ k : Slot5, M.christoffelExpr (r, σ) a 1 k * M.christoffelExpr (r, σ) k a 0 = 0 := h4
  have hsplit : (2 * M.A₀ σ * M.Γ σ + M.quadL (M.k₁ σ) (M.k₂ σ) σ) / (2 * M.Γ σ) =
      M.A₀ σ + M.quadL (M.k₁ σ) (M.k₂ σ) σ / (2 * M.Γ σ) := by field_simp
  linarith

/-- When `k₁ = k₂ = 0` and `Γ' = 0` near `σ`, the axial Ricci components obey the exact
one-dimensional Bochner identity:
`vᵀ Ric_ax(σ) v = -(1/2) (D_H (vᵀ λ v)')' + (1/2) D_H (λ' v)ᵀ λ⁻¹ (λ' v)`. -/
theorem ricci_axial_bochner_of_zero (M : NHMetric) (r σ : ℝ)
    (h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s)
    (hk₁ : ∀ᶠ s in 𝓝 σ, M.k₁ s = 0)
    (hk₂ : ∀ᶠ s in 𝓝 σ, M.k₂ s = 0)
    (hΓ' : ∀ᶠ s in 𝓝 σ, deriv M.Γ s = 0)
    (v₁ v₂ : ℝ) :
    v₁ ^ 2 * ricci5 M.metric (r, σ) 3 3 +
    2 * v₁ * v₂ * ricci5 M.metric (r, σ) 3 4 +
    v₂ ^ 2 * ricci5 M.metric (r, σ) 4 4 =
      -(1 / 2 : ℝ) * deriv (fun s => M.detL s * deriv (M.quadL v₁ v₂) s) σ +
      (1 / 2 : ℝ) *
        (M.l₂₂ σ * (deriv M.l₁₁ σ * v₁ + deriv M.l₁₂ σ * v₂) ^ 2 -
         2 * M.l₁₂ σ * (deriv M.l₁₁ σ * v₁ + deriv M.l₁₂ σ * v₂) *
           (deriv M.l₁₂ σ * v₁ + deriv M.l₂₂ σ * v₂) +
         M.l₁₁ σ * (deriv M.l₁₂ σ * v₁ + deriv M.l₂₂ σ * v₂) ^ 2) := by
  have hσ := h_ev.self_of_nhds
  have hk10 : M.k₁ σ = 0 := hk₁.self_of_nhds
  have hk20 : M.k₂ σ = 0 := hk₂.self_of_nhds
  have hΓ'0 : deriv M.Γ σ = 0 := hΓ'.self_of_nhds
  have hD_d : DifferentiableAt ℝ M.detL σ :=
    (hσ.l₁₁_d.mul hσ.l₂₂_d).sub (hσ.l₁₂_d.pow 2)
  have haux_step : ∀ (i j : Slot5) (f : ℝ → ℝ),
      (∀ q, M.christoffelExpr q 1 j i = 0) →
      (∀ q, M.christoffelExpr q 2 j i = -(1 / 2 : ℝ) * (M.detL q.2 * deriv f q.2)) →
      DifferentiableAt ℝ (deriv f) σ →
      rate5 1 (fun q => M.christoffelExpr q 1 j i) (r, σ) = 0 ∧
      rate5 2 (fun q => M.christoffelExpr q 2 j i) (r, σ) =
        -(1 / 2 : ℝ) * deriv (fun s => M.detL s * deriv f s) σ := by
    intro i j f h1z h2e hfdd
    constructor
    · rw [funext h1z]; exact rate5_zero_const 1 (r, σ)
    · rw [funext h2e]
      have hpd : DifferentiableAt ℝ (fun s => M.detL s * deriv f s) σ := hD_d.mul hfdd
      have hf := (fderiv_s_only (hpd.const_mul (-(1 / 2 : ℝ))) r).2
      rw [deriv_const_mul _ hpd] at hf
      simpa [rate5] using hf
  have h33 := haux_step 3 3 M.l₁₁
    (fun _ => rfl)
    (fun q => by
      have h : M.christoffelExpr q 2 3 3 =
          -(M.l₁₁ q.2 * M.l₂₂ q.2 - M.l₁₂ q.2 ^ 2) * deriv M.l₁₁ q.2 / 2 := rfl
      rw [h]; unfold detL; ring) hσ.l₁₁_dd
  have h34 := haux_step 3 4 M.l₁₂
    (fun _ => rfl)
    (fun q => by
      have h : M.christoffelExpr q 2 4 3 =
          -(M.l₁₁ q.2 * M.l₂₂ q.2 - M.l₁₂ q.2 ^ 2) * deriv M.l₁₂ q.2 / 2 := rfl
      rw [h]; unfold detL; ring) hσ.l₁₂_dd
  have h44 := haux_step 4 4 M.l₂₂
    (fun _ => rfl)
    (fun q => by
      have h : M.christoffelExpr q 2 4 4 =
          -(M.l₁₁ q.2 * M.l₂₂ q.2 - M.l₁₂ q.2 ^ 2) * deriv M.l₂₂ q.2 / 2 := rfl
      rw [h]; unfold detL; ring) hσ.l₂₂_dd
  have hr33 := ricci_eval_formula M r σ h_ev 3 3 (Or.inl (by decide))
  have hr34 := ricci_eval_formula M r σ h_ev 3 4 (Or.inl (by decide))
  have hr44 := ricci_eval_formula M r σ h_ev 4 4 (Or.inl (by decide))
  rw [hr33, hr34, hr44, h33.1, h33.2, h34.1, h34.2, h44.1, h44.2]
  have hquad_deriv :
      deriv (fun s => M.detL s * deriv (M.quadL v₁ v₂) s) σ =
        v₁ ^ 2 * deriv (fun s => M.detL s * deriv M.l₁₁ s) σ +
        2 * v₁ * v₂ * deriv (fun s => M.detL s * deriv M.l₁₂ s) σ +
        v₂ ^ 2 * deriv (fun s => M.detL s * deriv M.l₂₂ s) σ := by
    have hq_ev : (fun s => M.detL s * deriv (M.quadL v₁ v₂) s) =ᶠ[𝓝 σ]
        fun s => v₁ ^ 2 * (M.detL s * deriv M.l₁₁ s) +
          2 * v₁ * v₂ * (M.detL s * deriv M.l₁₂ s) +
          v₂ ^ 2 * (M.detL s * deriv M.l₂₂ s) := by
      filter_upwards [h_ev] with s hs
      have hdq : HasDerivAt (M.quadL v₁ v₂)
          (deriv M.l₁₁ s * v₁ ^ 2 + 2 * deriv M.l₁₂ s * v₁ * v₂ + deriv M.l₂₂ s * v₂ ^ 2) s := by
        unfold quadL
        convert ((hs.l₁₁_d.hasDerivAt.mul_const (v₁ ^ 2)).add
          (((hs.l₁₂_d.hasDerivAt.const_mul 2).mul_const v₁).mul_const v₂)).add
          (hs.l₂₂_d.hasDerivAt.mul_const (v₂ ^ 2)) using 1
      rw [hdq.deriv]
      ring
    rw [hq_ev.deriv_eq]
    have hd1 : DifferentiableAt ℝ (fun s => M.detL s * deriv M.l₁₁ s) σ := hD_d.mul hσ.l₁₁_dd
    have hd2 : DifferentiableAt ℝ (fun s => M.detL s * deriv M.l₁₂ s) σ := hD_d.mul hσ.l₁₂_dd
    have hd3 : DifferentiableAt ℝ (fun s => M.detL s * deriv M.l₂₂ s) σ := hD_d.mul hσ.l₂₂_dd
    exact (((hd1.hasDerivAt.const_mul (v₁ ^ 2)).add
      (hd2.hasDerivAt.const_mul (2 * v₁ * v₂))).add (hd3.hasDerivAt.const_mul (v₂ ^ 2))).deriv
  rw [hquad_deriv]
  have halg := nhΓVal_quad_axial_zero r (M.Γ σ) (M.A₀ σ) (deriv M.A₀ σ)
    (deriv M.k₁ σ) (deriv M.k₂ σ)
    (M.l₁₁ σ) (deriv M.l₁₁ σ) (M.l₁₂ σ) (deriv M.l₁₂ σ)
    (M.l₂₂ σ) (deriv M.l₂₂ σ) v₁ v₂ hσ.Γ_pos.ne' hσ.detL_pos.ne'
  simp only [christoffelExpr, hΓ'0, hk10, hk20, zero_div, zero_mul, zero_add, add_zero] at *
  linarith

/-! ## Constancy and strict negativity of `A₀` from 5D vacuum -/

/-- A smooth 5D pure-vacuum degenerate near-horizon metric on a compact cross-section `[s0, s1]`
with positive-definite axial metric on `(s0, s1)` and polar axes at `s0, s1` (`detL = 0`). -/
structure VacuumHorizonData (M : NHMetric) (s0 s1 : ℝ) : Prop where
  lt : s0 < s1
  smooth_open : ∀ σ ∈ Ioo s0 s1, M.SmoothAt σ
  l₁₁_pos : ∀ σ ∈ Ioo s0 s1, 0 < M.l₁₁ σ
  Γ_cont : ContinuousOn M.Γ (Icc s0 s1)
  Γ_pos_closed : ∀ σ ∈ Icc s0 s1, 0 < M.Γ σ
  A₀_cont : ContinuousOn M.A₀ (Icc s0 s1)
  k₁_cont : ContinuousOn M.k₁ (Icc s0 s1)
  k₂_cont : ContinuousOn M.k₂ (Icc s0 s1)
  l₁₁_cont : ContinuousOn M.l₁₁ (Icc s0 s1)
  l₁₂_cont : ContinuousOn M.l₁₂ (Icc s0 s1)
  l₂₂_cont : ContinuousOn M.l₂₂ (Icc s0 s1)
  DΓ'_cont : ContinuousOn (fun s => M.detL s * deriv M.Γ s) (Icc s0 s1)
  DΓ'_left : M.detL s0 * deriv M.Γ s0 = 0
  DΓ'_right : M.detL s1 * deriv M.Γ s1 = 0
  Dl'_cont : ∀ v₁ v₂ : ℝ, ContinuousOn (fun s => M.detL s * deriv (M.quadL v₁ v₂) s) (Icc s0 s1)
  Dl'_left : ∀ v₁ v₂ : ℝ, M.detL s0 * deriv (M.quadL v₁ v₂) s0 = 0
  Dl'_right : ∀ v₁ v₂ : ℝ, M.detL s1 * deriv (M.quadL v₁ v₂) s1 = 0
  Dl'_integrable : ∀ v₁ v₂ : ℝ, IntervalIntegrable
    (fun s => deriv (fun t => M.detL t * deriv (M.quadL v₁ v₂) t) s) MeasureTheory.volume s0 s1
  DΓ'_integrable : IntervalIntegrable
    (fun s => deriv (fun t => M.detL t * deriv M.Γ t) s) MeasureTheory.volume s0 s1
  l'_cont_open : ContinuousOn (deriv M.l₁₁) (Ioo s0 s1) ∧
    ContinuousOn (deriv M.l₁₂) (Ioo s0 s1) ∧ ContinuousOn (deriv M.l₂₂) (Ioo s0 s1)
  collapsing_pole : ∃ v₁ v₂ : ℝ, (v₁ ≠ 0 ∨ v₂ ≠ 0) ∧ M.quadL v₁ v₂ s0 = 0
  ricci_zero : ∀ r : ℝ, ∀ σ ∈ Ioo s0 s1, ∀ i j : Slot5, ricci5 M.metric (r, σ) i j = 0

lemma quadL_pos {M : NHMetric} {σ : ℝ} (hl : 0 < M.l₁₁ σ) (hD : 0 < M.detL σ)
    {v₁ v₂ : ℝ} (hv : v₁ ≠ 0 ∨ v₂ ≠ 0) : 0 < M.quadL v₁ v₂ σ := by
  have hsq : M.l₁₁ σ * M.quadL v₁ v₂ σ =
      (M.l₁₁ σ * v₁ + M.l₁₂ σ * v₂) ^ 2 + M.detL σ * v₂ ^ 2 := by
    unfold quadL detL; ring
  have hpos : 0 < (M.l₁₁ σ * v₁ + M.l₁₂ σ * v₂) ^ 2 + M.detL σ * v₂ ^ 2 := by
    by_cases hv2 : v₂ = 0
    · subst hv2
      have hv1 : v₁ ≠ 0 := hv.resolve_right (by simp)
      have : 0 < (M.l₁₁ σ * v₁) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hl.ne' hv1)
      simpa using this
    · have : 0 < M.detL σ * v₂ ^ 2 := mul_pos hD (sq_pos_of_ne_zero hv2)
      nlinarith [sq_nonneg (M.l₁₁ σ * v₁ + M.l₁₂ σ * v₂)]
  nlinarith

lemma quadL_nonneg {M : NHMetric} {σ : ℝ} (hl : 0 < M.l₁₁ σ) (hD : 0 < M.detL σ)
    (v₁ v₂ : ℝ) : 0 ≤ M.quadL v₁ v₂ σ := by
  by_cases hv : v₁ = 0 ∧ v₂ = 0
  · rcases hv with ⟨rfl, rfl⟩; simp [quadL]
  · push Not at hv
    have hv' : v₁ ≠ 0 ∨ v₂ ≠ 0 := by
      by_cases h1 : v₁ = 0
      · exact Or.inr (hv h1)
      · exact Or.inl h1
    exact (quadL_pos hl hD hv').le

/-- **Constancy theorem (`Ric_{σ, φᵢ} = Ric_{σ, v} = 0`)**:
In a 5D pure-vacuum smooth degenerate horizon, the twist vector `(k₁, k₂)` and radial lapse
coefficient `A₀` are constant across the entire horizon interval `[s0, s1]`. -/
theorem constancy_of_vacuum {M : NHMetric} {s0 s1 : ℝ} (h : M.VacuumHorizonData s0 s1) :
    (∀ σ ∈ Icc s0 s1, M.k₁ σ = M.k₁ s0) ∧
    (∀ σ ∈ Icc s0 s1, M.k₂ σ = M.k₂ s0) ∧
    (∀ σ ∈ Icc s0 s1, M.A₀ σ = M.A₀ s0) := by
  have hk_deriv_zero : ∀ σ ∈ Ioo s0 s1, deriv M.k₁ σ = 0 ∧ deriv M.k₂ σ = 0 := by
    intro σ hσ
    have h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hσ) h.smooth_open
    have hs := h.smooth_open σ hσ
    have hr1 := h.ricci_zero 1 σ hσ 2 3
    have hr2 := h.ricci_zero 1 σ hσ 2 4
    rw [M.ricci_s_phi1 1 σ h_ev] at hr1
    rw [M.ricci_s_phi2 1 σ h_ev] at hr2
    have hΓ2 : (2 * M.Γ σ) ≠ 0 := mul_ne_zero two_ne_zero hs.Γ_pos.ne'
    have e1 : M.l₁₁ σ * deriv M.k₁ σ + M.l₁₂ σ * deriv M.k₂ σ = 0 := (div_eq_zero_iff.mp hr1).resolve_right hΓ2
    have e2 : M.l₁₂ σ * deriv M.k₁ σ + M.l₂₂ σ * deriv M.k₂ σ = 0 := (div_eq_zero_iff.mp hr2).resolve_right hΓ2
    have hD : M.detL σ ≠ 0 := hs.detL_pos.ne'
    have h1 : M.detL σ * deriv M.k₁ σ = 0 := by
      unfold detL; linear_combination M.l₂₂ σ * e1 - M.l₁₂ σ * e2
    have h2 : M.detL σ * deriv M.k₂ σ = 0 := by
      unfold detL; linear_combination -M.l₁₂ σ * e1 + M.l₁₁ σ * e2
    exact ⟨(mul_eq_zero.mp h1).resolve_left hD, (mul_eq_zero.mp h2).resolve_left hD⟩
  have hA₀_deriv_zero : ∀ σ ∈ Ioo s0 s1, deriv M.A₀ σ = 0 := by
    intro σ hσ
    have h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hσ) h.smooth_open
    have hr := h.ricci_zero 1 σ hσ 2 0
    rw [M.ricci_s_v 1 σ h_ev] at hr
    have ⟨hk1, hk2⟩ := hk_deriv_zero σ hσ
    simpa [hk1, hk2] using hr
  have const_on : ∀ (f : ℝ → ℝ), ContinuousOn f (Icc s0 s1) →
      (∀ σ ∈ Ioo s0 s1, DifferentiableAt ℝ f σ) →
      (∀ σ ∈ Ioo s0 s1, deriv f σ = 0) →
      ∀ σ ∈ Icc s0 s1, f σ = f s0 := by
    intro f hcont hdiff hdz σ hσ
    obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun t ht => (hdiff t ht).differentiableWithinAt) hdz
    have hcl : EqOn f (fun _ => c) (Icc s0 s1) :=
      Set.EqOn.of_subset_closure hc hcont continuousOn_const Ioo_subset_Icc_self
        (by rw [closure_Ioo h.lt.ne])
    exact (hcl hσ).trans (hcl ⟨le_rfl, h.lt.le⟩).symm
  exact ⟨
    const_on M.k₁ h.k₁_cont (fun σ hσ => (h.smooth_open σ hσ).k₁_d) (fun σ hσ => (hk_deriv_zero σ hσ).1),
    const_on M.k₂ h.k₂_cont (fun σ hσ => (h.smooth_open σ hσ).k₂_d) (fun σ hσ => (hk_deriv_zero σ hσ).2),
    const_on M.A₀ h.A₀_cont (fun σ hσ => (h.smooth_open σ hσ).A₀_d) hA₀_deriv_zero⟩

/-- **Positive integral identity (`Ric_{v, r} = 0`)**:
`A₀ * (s1 - s0) = -(1/2) ∫_{s0}^{s1} (kᵀ λ(σ) k) / Γ(σ) dσ`. -/
theorem radial_coeff_integral_of_vacuum {M : NHMetric} {s0 s1 : ℝ}
    (h : M.VacuumHorizonData s0 s1) :
    M.A₀ s0 * (s1 - s0) =
      -(1 / 2 : ℝ) * ∫ σ in s0..s1, M.quadL (M.k₁ s0) (M.k₂ s0) σ / M.Γ σ := by
  obtain ⟨hk₁, hk₂, hA₀⟩ := constancy_of_vacuum h
  have hftc : ∫ σ in s0..s1, deriv (fun t => M.detL t * deriv M.Γ t) σ = 0 := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.lt.le h.DΓ'_cont
      (fun σ hσ => by
        have hs := h.smooth_open σ hσ
        exact (((hs.l₁₁_d.mul hs.l₂₂_d).sub (hs.l₁₂_d.pow 2)).mul hs.Γ_dd).hasDerivAt)
      h.DΓ'_integrable
    rw [h1, h.DΓ'_right, h.DΓ'_left, sub_self]
  have hint_q : IntervalIntegrable (fun σ => M.quadL (M.k₁ s0) (M.k₂ s0) σ / M.Γ σ)
      MeasureTheory.volume s0 s1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc h.lt.le
    unfold quadL
    have hnum : ContinuousOn (fun σ => M.l₁₁ σ * M.k₁ s0 ^ 2 +
        2 * M.l₁₂ σ * M.k₁ s0 * M.k₂ s0 + M.l₂₂ σ * M.k₂ s0 ^ 2) (Icc s0 s1) :=
      ((h.l₁₁_cont.mul continuousOn_const).add
        (((continuousOn_const.mul h.l₁₂_cont).mul continuousOn_const).mul continuousOn_const)).add
        (h.l₂₂_cont.mul continuousOn_const)
    exact hnum.div h.Γ_cont (fun σ hσ => (h.Γ_pos_closed σ hσ).ne')
  have hpt : ∀ σ ∈ Ioo s0 s1,
      M.A₀ s0 + M.quadL (M.k₁ s0) (M.k₂ s0) σ / (2 * M.Γ σ) =
        (1 / 2 : ℝ) * deriv (fun t => M.detL t * deriv M.Γ t) σ := by
    intro σ hσ
    have h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hσ) h.smooth_open
    have hr := h.ricci_zero 1 σ hσ 0 1
    rw [M.ricci_v_r 1 σ h_ev] at hr
    have hmem := Ioo_subset_Icc_self hσ
    rw [hA₀ σ hmem, hk₁ σ hmem, hk₂ σ hmem] at hr
    linarith
  have heq_int : ∫ σ in s0..s1, (M.A₀ s0 + (1 / 2 : ℝ) * (M.quadL (M.k₁ s0) (M.k₂ s0) σ / M.Γ σ)) =
      ∫ σ in s0..s1, (1 / 2 : ℝ) * deriv (fun t => M.detL t * deriv M.Γ t) σ := by
    apply intervalIntegral.integral_congr_ae
    have hmeas : ∀ᵐ σ ∂MeasureTheory.volume, σ ∈ uIoc s0 s1 → σ ∈ Ioo s0 s1 := by
      rw [uIoc_of_le h.lt.le]
      have hne : ∀ᵐ σ ∂MeasureTheory.volume, σ ≠ s1 :=
        MeasureTheory.ae_iff.mpr (by simp)
      filter_upwards [hne] with σ hne hmem
      exact ⟨hmem.1, lt_of_le_of_ne hmem.2 hne⟩
    filter_upwards [hmeas] with σ hσ hmem
    have hp := hpt σ (hσ hmem)
    have hΓ := (h.Γ_pos_closed σ (Ioo_subset_Icc_self (hσ hmem))).ne'
    have hdiv : M.quadL (M.k₁ s0) (M.k₂ s0) σ / (2 * M.Γ σ) =
        (1 / 2 : ℝ) * (M.quadL (M.k₁ s0) (M.k₂ s0) σ / M.Γ σ) := by field_simp
    rw [← hdiv, hp]
  rw [intervalIntegral.integral_add intervalIntegrable_const (hint_q.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc, mul_zero] at heq_int
  linarith

/-- **Strict negativity of `A₀` (exclusion of `D₀ ≡ 0`)**:
Under 5D pure-vacuum on a compact degenerate horizon cross-section with two polar axes,
the constant radial lapse coefficient satisfies `A₀ < 0` (so `D₀(σ) = -A₀ / Γ(σ) > 0`
strictly everywhere on `[s0, s1]`), and the constant twist vector `k = (k₁, k₂)` is nonzero. -/
theorem radial_coeff_neg_of_vacuum {M : NHMetric} {s0 s1 : ℝ}
    (h : M.VacuumHorizonData s0 s1) :
    M.A₀ s0 < 0 ∧ (M.k₁ s0 ≠ 0 ∨ M.k₂ s0 ≠ 0) := by
  obtain ⟨hk₁, hk₂, hA₀⟩ := constancy_of_vacuum h
  have hint := radial_coeff_integral_of_vacuum h
  have hq_cont_all : ContinuousOn (fun s => M.quadL (M.k₁ s0) (M.k₂ s0) s / M.Γ s) (Icc s0 s1) := by
    unfold quadL
    have hnum : ContinuousOn (fun s => M.l₁₁ s * M.k₁ s0 ^ 2 +
        2 * M.l₁₂ s * M.k₁ s0 * M.k₂ s0 + M.l₂₂ s * M.k₂ s0 ^ 2) (Icc s0 s1) :=
      ((h.l₁₁_cont.mul continuousOn_const).add
        (((continuousOn_const.mul h.l₁₂_cont).mul continuousOn_const).mul continuousOn_const)).add
        (h.l₂₂_cont.mul continuousOn_const)
    exact hnum.div h.Γ_cont (fun s hs => (h.Γ_pos_closed s hs).ne')
  have hnonneg : ∀ σ ∈ Icc s0 s1, 0 ≤ M.quadL (M.k₁ s0) (M.k₂ s0) σ / M.Γ σ := by
    intro σ hσ
    have hmem : ∀ s ∈ Ioo s0 s1, 0 ≤ M.quadL (M.k₁ s0) (M.k₂ s0) s / M.Γ s := fun s hs =>
      div_nonneg (quadL_nonneg (h.l₁₁_pos s hs) (h.smooth_open s hs).detL_pos _ _)
        (h.Γ_pos_closed s (Ioo_subset_Icc_self hs)).le
    have hcl : σ ∈ closure (Ioo s0 s1) := by rw [closure_Ioo h.lt.ne]; exact hσ
    have hne : (𝓝[Ioo s0 s1] σ).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    have hlim : ContinuousWithinAt (fun s => M.quadL (M.k₁ s0) (M.k₂ s0) s / M.Γ s) (Ioo s0 s1) σ :=
      (hq_cont_all σ hσ).mono Ioo_subset_Icc_self
    exact ge_of_tendsto hlim (Filter.eventually_of_mem self_mem_nhdsWithin hmem)
  by_cases hk_nz : M.k₁ s0 ≠ 0 ∨ M.k₂ s0 ≠ 0
  · refine ⟨?_, hk_nz⟩
    have hmid : (s0 + s1) / 2 ∈ Ioo s0 s1 := ⟨by linarith [h.lt], by linarith [h.lt]⟩
    have hpos_mid : 0 < M.quadL (M.k₁ s0) (M.k₂ s0) ((s0 + s1) / 2) / M.Γ ((s0 + s1) / 2) :=
      div_pos (quadL_pos (h.l₁₁_pos _ hmid) (h.smooth_open _ hmid).detL_pos hk_nz)
        (h.Γ_pos_closed _ (Ioo_subset_Icc_self hmid))
    have hI_pos : 0 < ∫ σ in s0..s1, M.quadL (M.k₁ s0) (M.k₂ s0) σ / M.Γ σ :=
      intervalIntegral.integral_pos h.lt hq_cont_all (fun x hx => hnonneg x (Ioc_subset_Icc_self hx))
        ⟨(s0 + s1) / 2, Ioo_subset_Icc_self hmid, hpos_mid⟩
    nlinarith [h.lt]
  · exfalso
    push Not at hk_nz
    rcases hk_nz with ⟨hk10, hk20⟩
    have hk1_all : ∀ σ ∈ Icc s0 s1, M.k₁ σ = 0 := fun σ hσ => (hk₁ σ hσ).trans hk10
    have hk2_all : ∀ σ ∈ Icc s0 s1, M.k₂ σ = 0 := fun σ hσ => (hk₂ σ hσ).trans hk20
    have hA0_zero : M.A₀ s0 = 0 := by
      have hzero : ∫ σ in s0..s1, M.quadL (M.k₁ s0) (M.k₂ s0) σ / M.Γ σ = 0 := by
        simp [quadL, hk10, hk20]
      rw [hzero, mul_zero] at hint
      exact (mul_eq_zero.mp hint).resolve_right (sub_ne_zero.mpr h.lt.ne')
    -- Step 1: `R_{v, r} = 0` gives `(D_H Γ')' = 0` on `(s0, s1)`, so `D_H Γ' ≡ 0`, hence `Γ' ≡ 0`.
    have hDΓ'_dz : ∀ σ ∈ Ioo s0 s1, deriv (fun t => M.detL t * deriv M.Γ t) σ = 0 := by
      intro σ hσ
      have h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hσ) h.smooth_open
      have hr := h.ricci_zero 1 σ hσ 0 1
      rw [M.ricci_v_r 1 σ h_ev] at hr
      have hmem := Ioo_subset_Icc_self hσ
      rw [hA₀ σ hmem, hA0_zero, hk1_all σ hmem, hk2_all σ hmem] at hr
      simp only [quadL, zero_pow (by norm_num : 2 ≠ 0), mul_zero, add_zero, zero_div] at hr
      linarith
    have hDΓ'_zero : ∀ σ ∈ Icc s0 s1, M.detL σ * deriv M.Γ σ = 0 := by
      intro σ hσ
      obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => by
          have hs := h.smooth_open t ht
          exact (((hs.l₁₁_d.mul hs.l₂₂_d).sub (hs.l₁₂_d.pow 2)).mul hs.Γ_dd).differentiableWithinAt)
        hDΓ'_dz
      have hcl : EqOn (fun t => M.detL t * deriv M.Γ t) (fun _ => c) (Icc s0 s1) :=
        Set.EqOn.of_subset_closure hc h.DΓ'_cont continuousOn_const Ioo_subset_Icc_self
          (by rw [closure_Ioo h.lt.ne])
      exact ((hcl hσ).trans (hcl ⟨le_rfl, h.lt.le⟩).symm).trans h.DΓ'_left
    have hΓ'_zero : ∀ σ ∈ Ioo s0 s1, deriv M.Γ σ = 0 := fun σ hσ =>
      (mul_eq_zero.mp (hDΓ'_zero σ (Ioo_subset_Icc_self hσ))).resolve_left
        (h.smooth_open σ hσ).detL_pos.ne'
    -- Step 2: Apply the axial Ricci Bochner identity to the collapsing vector `(v₁, v₂)`.
    obtain ⟨v₁, v₂, hv_nz, hv_pole⟩ := h.collapsing_pole
    let Q (σ : ℝ) : ℝ :=
      M.l₂₂ σ * (deriv M.l₁₁ σ * v₁ + deriv M.l₁₂ σ * v₂) ^ 2 -
      2 * M.l₁₂ σ * (deriv M.l₁₁ σ * v₁ + deriv M.l₁₂ σ * v₂) *
        (deriv M.l₁₂ σ * v₁ + deriv M.l₂₂ σ * v₂) +
      M.l₁₁ σ * (deriv M.l₁₂ σ * v₁ + deriv M.l₂₂ σ * v₂) ^ 2
    have hQ_eq : ∀ σ ∈ Ioo s0 s1,
        Q σ = deriv (fun t => M.detL t * deriv (M.quadL v₁ v₂) t) σ := by
      intro σ hσ
      have h_ev : ∀ᶠ s in 𝓝 σ, M.SmoothAt s :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hσ) h.smooth_open
      have hk1_ev : ∀ᶠ s in 𝓝 σ, M.k₁ s = 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hσ) (fun s hs => hk1_all s (Ioo_subset_Icc_self hs))
      have hk2_ev : ∀ᶠ s in 𝓝 σ, M.k₂ s = 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hσ) (fun s hs => hk2_all s (Ioo_subset_Icc_self hs))
      have hΓ'_ev : ∀ᶠ s in 𝓝 σ, deriv M.Γ s = 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hσ) hΓ'_zero
      have hb := M.ricci_axial_bochner_of_zero 1 σ h_ev hk1_ev hk2_ev hΓ'_ev v₁ v₂
      rw [h.ricci_zero 1 σ hσ 3 3, h.ricci_zero 1 σ hσ 3 4, h.ricci_zero 1 σ hσ 4 4] at hb
      change _ = -(1 / 2 : ℝ) * deriv (fun s => M.detL s * deriv (M.quadL v₁ v₂) s) σ + (1 / 2 : ℝ) * Q σ at hb
      linarith
    have hQ_nonneg : ∀ σ ∈ Ioo s0 s1, 0 ≤ Q σ := by
      intro σ hσ
      have hl := h.l₁₁_pos σ hσ
      have hD := (h.smooth_open σ hσ).detL_pos
      set w₁ := deriv M.l₁₁ σ * v₁ + deriv M.l₁₂ σ * v₂
      set w₂ := deriv M.l₁₂ σ * v₁ + deriv M.l₂₂ σ * v₂
      have hsq : M.l₁₁ σ * Q σ = (M.l₁₁ σ * w₂ - M.l₁₂ σ * w₁) ^ 2 + M.detL σ * w₁ ^ 2 := by
        dsimp only [Q, w₁, w₂, detL]; ring
      nlinarith [sq_nonneg (M.l₁₁ σ * w₂ - M.l₁₂ σ * w₁), mul_nonneg hD.le (sq_nonneg w₁)]
    have hint_zero : ∫ σ in s0..s1, deriv (fun t => M.detL t * deriv (M.quadL v₁ v₂) t) σ = 0 := by
      have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.lt.le (h.Dl'_cont v₁ v₂)
        (fun σ hσ => by
          have hs := h.smooth_open σ hσ
          have hD_d : DifferentiableAt ℝ M.detL σ := (hs.l₁₁_d.mul hs.l₂₂_d).sub (hs.l₁₂_d.pow 2)
          have hq_dd : DifferentiableAt ℝ (deriv (M.quadL v₁ v₂)) σ := by
            have h_ev : (deriv (M.quadL v₁ v₂)) =ᶠ[𝓝 σ] fun s =>
                deriv M.l₁₁ s * v₁ ^ 2 + 2 * deriv M.l₁₂ s * v₁ * v₂ + deriv M.l₂₂ s * v₂ ^ 2 := by
              filter_upwards [isOpen_Ioo.mem_nhds hσ] with s hs'
              have hsm := h.smooth_open s hs'
              have hdq : HasDerivAt (M.quadL v₁ v₂)
                  (deriv M.l₁₁ s * v₁ ^ 2 + 2 * deriv M.l₁₂ s * v₁ * v₂ + deriv M.l₂₂ s * v₂ ^ 2) s := by
                unfold quadL
                convert ((hsm.l₁₁_d.hasDerivAt.mul_const (v₁ ^ 2)).add
                  (((hsm.l₁₂_d.hasDerivAt.const_mul 2).mul_const v₁).mul_const v₂)).add
                  (hsm.l₂₂_d.hasDerivAt.mul_const (v₂ ^ 2)) using 1
              exact hdq.deriv
            have hd' : DifferentiableAt ℝ (fun s =>
                deriv M.l₁₁ s * v₁ ^ 2 + 2 * deriv M.l₁₂ s * v₁ * v₂ + deriv M.l₂₂ s * v₂ ^ 2) σ :=
              ((hs.l₁₁_dd.mul_const _).add (((hs.l₁₂_dd.const_mul 2).mul_const _).mul_const _)).add
                (hs.l₂₂_dd.mul_const _)
            exact hd'.congr_of_eventuallyEq h_ev
          exact (hD_d.mul hq_dd).hasDerivAt)
        (h.Dl'_integrable v₁ v₂)
      rw [h1, h.Dl'_right v₁ v₂, h.Dl'_left v₁ v₂, sub_self]
    have hQ_cont : ContinuousOn Q (Ioo s0 s1) := by
      have hl1 := h.l₁₁_cont.mono Ioo_subset_Icc_self
      have hl2 := h.l₁₂_cont.mono Ioo_subset_Icc_self
      have hl3 := h.l₂₂_cont.mono Ioo_subset_Icc_self
      have ⟨hd1, hd2, hd3⟩ := h.l'_cont_open
      unfold Q
      fun_prop
    have hQ_zero : ∀ σ ∈ Ioo s0 s1, Q σ = 0 := by
      intro σ hσ
      by_contra hne
      have hpos : 0 < Q σ := lt_of_le_of_ne (hQ_nonneg σ hσ) (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo σ hσ
      have hcont_at : ContinuousAt Q σ := hQ_cont.continuousAt (isOpen_Ioo.mem_nhds hσ)
      obtain ⟨ε, hε_pos, hε_gt⟩ := Metric.continuousAt_iff.mp hcont_at (Q σ / 2) (half_pos hpos)
      set η := min (δ / 2) (ε / 2)
      have hη_pos : 0 < η := lt_min (half_pos hδ_pos) (half_pos hε_pos)
      have hsub_Ioo : Icc (σ - η) (σ + η) ⊆ Ioo s0 s1 := fun x hx => by
        apply hδ_sub
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hηδ : η ≤ δ / 2 := min_le_left _ _
        constructor <;> linarith [hx.1, hx.2]
      have hge_half : ∀ x ∈ Icc (σ - η) (σ + η), Q σ / 2 ≤ Q x := fun x hx => by
        have hdist : dist x σ < ε := by
          rw [Real.dist_eq, abs_lt]
          have hηε : η ≤ ε / 2 := min_le_right _ _
          constructor <;> linarith [hx.1, hx.2]
        have hd := hε_gt hdist
        rw [Real.dist_eq, abs_lt] at hd
        linarith
      let f (t : ℝ) := deriv (fun u => M.detL u * deriv (M.quadL v₁ v₂) u) t
      have hae_nonneg : ∀ a b, s0 ≤ a → a ≤ b → b ≤ s1 → 0 ≤ ∫ t in a..b, f t := by
        intro a b ha hab hb
        apply intervalIntegral.integral_nonneg_of_ae_restrict hab
        have hne1 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ s0 := MeasureTheory.ae_iff.mpr (by simp)
        have hne2 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ s1 := MeasureTheory.ae_iff.mpr (by simp)
        filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Icc,
          MeasureTheory.ae_restrict_of_ae hne1,
          MeasureTheory.ae_restrict_of_ae hne2] with t ht ht1 ht2
        have ht_oo : t ∈ Ioo s0 s1 :=
          ⟨lt_of_le_of_ne (ha.trans ht.1) (Ne.symm ht1), lt_of_le_of_ne (ht.2.trans hb) ht2⟩
        change 0 ≤ f t
        dsimp only [f]
        rw [← hQ_eq t ht_oo]
        exact hQ_nonneg t ht_oo
      have hle1 : s0 ≤ σ - η := (hsub_Ioo ⟨le_rfl, by linarith⟩).1.le
      have hle2 : σ + η ≤ s1 := (hsub_Ioo ⟨by linarith, le_rfl⟩).2.le
      have hint_sub1 := (h.Dl'_integrable v₁ v₂).mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le h.lt.le]; exact ⟨le_rfl, h.lt.le⟩)
        (by rw [uIcc_of_le h.lt.le]; exact ⟨hle1, by linarith⟩))
      have hint_sub2 := (h.Dl'_integrable v₁ v₂).mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le h.lt.le]; exact ⟨hle1, by linarith⟩)
        (by rw [uIcc_of_le h.lt.le]; exact ⟨by linarith, hle2⟩))
      have hint_sub3 := (h.Dl'_integrable v₁ v₂).mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le h.lt.le]; exact ⟨by linarith, hle2⟩)
        (by rw [uIcc_of_le h.lt.le]; exact ⟨h.lt.le, le_rfl⟩))
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hint_sub1 hint_sub2
      have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_sub1.trans hint_sub2) hint_sub3
      have hmid_ge : (Q σ / 2) * (2 * η) ≤ ∫ t in (σ - η)..(σ + η), f t := by
        have hle_int : ∫ _ in (σ - η)..(σ + η), (Q σ / 2) ≤ ∫ t in (σ - η)..(σ + η), f t := by
          apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint_sub2
          intro x hx
          rw [← hQ_eq x (hsub_Ioo hx)]
          exact hge_half x hx
        rw [intervalIntegral.integral_const, smul_eq_mul] at hle_int
        linarith
      have h1_nn := hae_nonneg s0 (σ - η) le_rfl hle1 (by linarith)
      have h3_nn := hae_nonneg (σ + η) s1 (by linarith) hle2 le_rfl
      have htotal_zero : ∫ t in s0..s1, f t = 0 := hint_zero
      nlinarith [mul_pos (half_pos hpos) (by linarith : 0 < 2 * η)]
    have hq_dz : ∀ σ ∈ Ioo s0 s1, deriv (M.quadL v₁ v₂) σ = 0 := by
      intro σ hσ
      have hl := h.l₁₁_pos σ hσ
      have hD := (h.smooth_open σ hσ).detL_pos
      set w₁ := deriv M.l₁₁ σ * v₁ + deriv M.l₁₂ σ * v₂
      set w₂ := deriv M.l₁₂ σ * v₁ + deriv M.l₂₂ σ * v₂
      have hsq : M.l₁₁ σ * Q σ = (M.l₁₁ σ * w₂ - M.l₁₂ σ * w₁) ^ 2 + M.detL σ * w₁ ^ 2 := by
        dsimp only [Q, w₁, w₂, detL]; ring
      rw [hQ_zero σ hσ, mul_zero] at hsq
      have hw1 : w₁ = 0 := by
        have : M.detL σ * w₁ ^ 2 = 0 := by
          nlinarith [sq_nonneg (M.l₁₁ σ * w₂ - M.l₁₂ σ * w₁), mul_nonneg hD.le (sq_nonneg w₁)]
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp this).resolve_left hD.ne')
      have hw2 : w₂ = 0 := by
        simp only [hw1, mul_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero] at hsq
        have : M.l₁₁ σ * w₂ = 0 := sq_eq_zero_iff.mp hsq.symm
        exact (mul_eq_zero.mp this).resolve_left hl.ne'
      have hs := h.smooth_open σ hσ
      have hdq : HasDerivAt (M.quadL v₁ v₂) (v₁ * w₁ + v₂ * w₂) σ := by
        unfold quadL
        dsimp only [w₁, w₂]
        convert ((hs.l₁₁_d.hasDerivAt.mul_const (v₁ ^ 2)).add
          (((hs.l₁₂_d.hasDerivAt.const_mul 2).mul_const v₁).mul_const v₂)).add
          (hs.l₂₂_d.hasDerivAt.mul_const (v₂ ^ 2)) using 1; ring
      rw [hdq.deriv, hw1, hw2]; ring
    have hq_cont : ContinuousOn (M.quadL v₁ v₂) (Icc s0 s1) := by
      unfold quadL
      exact ((h.l₁₁_cont.mul continuousOn_const).add
        (((continuousOn_const.mul h.l₁₂_cont).mul continuousOn_const).mul continuousOn_const)).add
        (h.l₂₂_cont.mul continuousOn_const)
    have hmid : (s0 + s1) / 2 ∈ Ioo s0 s1 := ⟨by linarith [h.lt], by linarith [h.lt]⟩
    have hq_mid_zero : M.quadL v₁ v₂ ((s0 + s1) / 2) = 0 := by
      obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht => by
          have hs := h.smooth_open t ht
          unfold quadL
          exact (((hs.l₁₁_d.mul_const _).add (((hs.l₁₂_d.const_mul 2).mul_const _).mul_const _)).add
            (hs.l₂₂_d.mul_const _)).differentiableWithinAt)
        hq_dz
      have hcl : EqOn (M.quadL v₁ v₂) (fun _ => c) (Icc s0 s1) :=
        Set.EqOn.of_subset_closure hc hq_cont continuousOn_const Ioo_subset_Icc_self
          (by rw [closure_Ioo h.lt.ne])
      exact ((hcl (Ioo_subset_Icc_self hmid)).trans (hcl ⟨le_rfl, h.lt.le⟩).symm).trans hv_pole
    have hq_mid_pos := quadL_pos (h.l₁₁_pos _ hmid) (h.smooth_open _ hmid).detL_pos hv_nz
    linarith

end NHMetric

end

end TruthMines.Results.VacuumBlackLensNonexistence
