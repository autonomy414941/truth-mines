module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.PeriodicInfiniteVolumeLimit

/-!
# Free 4D Lattice Maxwell Projection Domination and `r⁻⁸` Plaquette Wick Covariance

Establishes the exact Gaussian free-field backbone of the 4D weak-coupling comparison:

1. **Finite-Tile Orthogonal Projection Domination** (`projection_domination_of_range_subset`):
   Proves that whenever a symmetric positive contraction `Q` maps into the range of a symmetric
   idempotent projection `P`, `0 ≤ ⟨v, Q v⟩ ≤ ⟨v, P v⟩` (`0 ≼ Q ≼ P`).
2. **Exact Time-Frequency Resolvent Identity** (`maxwellTimeBase_pos`, `maxwellTimeBase_le_one`,
   `maxwellTimeBase_lt_one`, `maxwellTimeBase_add_inv`, `maxwellTimeBase_inv_sub`,
   `maxwellTimeResolvent_factor`):
   Factors the 4D lattice Laplacian denominator `4 sin²(p₀ / 2) + Λ` (`Λ ≥ 0`) as
   `q⁻¹ * (1 - 2 q cos p₀ + q²)` with `q = (1 + Λ / 2 + √(Λ(4 + Λ)) / 2)⁻¹ ∈ (0, 1]` for `Λ ≥ 0`
   (`q = 1` at `Λ = 0`) and `q ∈ (0, 1)` (`q < 1`) strictly for `Λ > 0` (matching the separate
   `Λ = 0` spatial zero-mode branch in `freeMaxwellIntegrand`).
3. **Global Continuity and Non-Asymptotic `c₀ r⁻⁴` Propagator Lower Bound**
   (`continuous_freeMaxwellIntegrand`, `freeMaxwellAxialPropagator_ge_inv_r_pow_four`,
   `suNFreeMaxwellWickCovariance_ge_inv_r_pow_eight`):
   Proves global continuity of the 3D Brillouin-zone integrand across `p = 0` and establishes
   `g(r) ≥ (exp(-4) / (16 π⁵ √21)) * r⁻⁴` and
   `((N² - 1) / 2) * g(r)² ≥ c_N * r⁻⁸` (`c_N > 0`) for all `N ≥ 2` and all `r ≥ 1`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory Filter Topology Set Finset
open scoped BigOperators ENNReal

/-! ## Section 1: Finite-Tile Orthogonal Projection Domination -/

/-- **Finite-Tile Orthogonal Projection Domination (`0 ≼ Q ≼ P`)**:
On any finite index set `I` (`l²(I)` with standard inner product `∑ i, u i * v i`), if `P` is a
symmetric idempotent projection (`Pᵀ = P`, `P² = P`) and `Q` is a symmetric positive contraction
(`0 ≤ ⟨v, Q v⟩ ≤ ‖v‖²`) whose range is contained in `range P` (`∀ v, P (Q v) = Q v`), then
`0 ≤ ⟨v, Q v⟩ ≤ ⟨v, P v⟩` for every `v : I → ℝ`. -/
theorem projection_domination_of_range_subset {I : Type*} [Fintype I]
    (P Q : (I → ℝ) → (I → ℝ))
    (hP_symm : ∀ u v : I → ℝ, (∑ i, u i * P v i) = ∑ i, P u i * v i)
    (hP_idem : ∀ v : I → ℝ, P (P v) = P v)
    (hQ_symm : ∀ u v : I → ℝ, (∑ i, u i * Q v i) = ∑ i, Q u i * v i)
    (hQ_nonneg : ∀ v : I → ℝ, 0 ≤ ∑ i, v i * Q v i)
    (hQ_contr : ∀ v : I → ℝ, (∑ i, v i * Q v i) ≤ ∑ i, (v i) ^ 2)
    (hrange : ∀ v : I → ℝ, P (Q v) = Q v) (v : I → ℝ) :
    0 ≤ (∑ i, v i * Q v i) ∧ (∑ i, v i * Q v i) ≤ ∑ i, v i * P v i := by
  refine ⟨hQ_nonneg v, ?_⟩
  have hQP : ∀ w : I → ℝ, (∑ i, w i * Q (P v) i) = ∑ i, w i * Q v i := by
    intro w
    rw [hQ_symm w (P v)]
    have h1 : (∑ i, Q w i * P v i) = ∑ i, P (Q w) i * v i := hP_symm (Q w) v
    rw [h1, hrange w, ← hQ_symm w v]
  have hquad : (∑ i, v i * Q v i) = ∑ i, P v i * Q (P v) i := by
    calc
      (∑ i, v i * Q v i) = ∑ i, v i * P (Q v) i := by rw [hrange v]
      _ = ∑ i, P v i * Q v i := hP_symm v (Q v)
      _ = ∑ i, P v i * Q (P v) i := (hQP (P v)).symm
  have hP_norm : (∑ i, (P v i) ^ 2) = ∑ i, v i * P v i := by
    calc
      (∑ i, (P v i) ^ 2) = ∑ i, P v i * P v i :=
        Finset.sum_congr rfl fun i _ => sq (P v i)
      _ = ∑ i, P (P v) i * v i := hP_symm (P v) v
      _ = ∑ i, P v i * v i := by rw [hP_idem v]
      _ = ∑ i, v i * P v i := Finset.sum_congr rfl fun i _ => mul_comm (P v i) (v i)
  calc
    (∑ i, v i * Q v i) = ∑ i, P v i * Q (P v) i := hquad
    _ ≤ ∑ i, (P v i) ^ 2 := hQ_contr (P v)
    _ = ∑ i, v i * P v i := hP_norm

/-! ## Section 2: Exact 1D Time-Frequency Resolvent Factoring -/

/-- Decay base `q(Λ) = (1 + Λ / 2 + √(Λ(4 + Λ)) / 2)⁻¹ = e⁻ᵏ` for `2(cosh κ - 1) = Λ ≥ 0`. -/
noncomputable def maxwellTimeBase (Λ : ℝ) : ℝ :=
  (1 + Λ / 2 + Real.sqrt (Λ * (4 + Λ)) / 2)⁻¹

theorem maxwellTimeBase_pos {Λ : ℝ} (hΛ : 0 ≤ Λ) : 0 < maxwellTimeBase Λ := by
  unfold maxwellTimeBase
  have hsq : 0 ≤ Real.sqrt (Λ * (4 + Λ)) := Real.sqrt_nonneg _
  exact inv_pos.mpr (by linarith)

theorem maxwellTimeBase_le_one {Λ : ℝ} (hΛ : 0 ≤ Λ) : maxwellTimeBase Λ ≤ 1 := by
  unfold maxwellTimeBase
  have hsq : 0 ≤ Real.sqrt (Λ * (4 + Λ)) := Real.sqrt_nonneg _
  exact inv_le_one_of_one_le₀ (by linarith)

theorem maxwellTimeBase_lt_one {Λ : ℝ} (hΛ : 0 < Λ) : maxwellTimeBase Λ < 1 := by
  unfold maxwellTimeBase
  have hsq : 0 ≤ Real.sqrt (Λ * (4 + Λ)) := Real.sqrt_nonneg _
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem maxwellTimeBase_mul_conj {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (1 + Λ / 2 + Real.sqrt (Λ * (4 + Λ)) / 2) *
      (1 + Λ / 2 - Real.sqrt (Λ * (4 + Λ)) / 2) = 1 := by
  have hnn : 0 ≤ Λ * (4 + Λ) := mul_nonneg hΛ (by linarith)
  have hsq : (Real.sqrt (Λ * (4 + Λ))) ^ 2 = Λ * (4 + Λ) := Real.sq_sqrt hnn
  calc
    (1 + Λ / 2 + Real.sqrt (Λ * (4 + Λ)) / 2) *
        (1 + Λ / 2 - Real.sqrt (Λ * (4 + Λ)) / 2)
        = (1 + Λ / 2) ^ 2 - (Real.sqrt (Λ * (4 + Λ))) ^ 2 / 4 := by ring
    _ = (1 + Λ / 2) ^ 2 - (Λ * (4 + Λ)) / 4 := by rw [hsq]
    _ = 1 := by ring

theorem maxwellTimeBase_add_inv {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    maxwellTimeBase Λ + (maxwellTimeBase Λ)⁻¹ = 2 + Λ := by
  have hq : maxwellTimeBase Λ = 1 + Λ / 2 - Real.sqrt (Λ * (4 + Λ)) / 2 := by
    unfold maxwellTimeBase
    exact inv_eq_of_mul_eq_one_right (maxwellTimeBase_mul_conj hΛ)
  unfold maxwellTimeBase
  rw [inv_inv]
  have hq' : (1 + Λ / 2 + Real.sqrt (Λ * (4 + Λ)) / 2)⁻¹ =
      1 + Λ / 2 - Real.sqrt (Λ * (4 + Λ)) / 2 := hq
  rw [hq']
  ring

theorem maxwellTimeBase_inv_sub {Λ : ℝ} (hΛ : 0 ≤ Λ) :
    (maxwellTimeBase Λ)⁻¹ - maxwellTimeBase Λ = Real.sqrt (Λ * (4 + Λ)) := by
  have hq : maxwellTimeBase Λ = 1 + Λ / 2 - Real.sqrt (Λ * (4 + Λ)) / 2 := by
    unfold maxwellTimeBase
    exact inv_eq_of_mul_eq_one_right (maxwellTimeBase_mul_conj hΛ)
  unfold maxwellTimeBase
  rw [inv_inv]
  have hq' : (1 + Λ / 2 + Real.sqrt (Λ * (4 + Λ)) / 2)⁻¹ =
      1 + Λ / 2 - Real.sqrt (Λ * (4 + Λ)) / 2 := hq
  rw [hq']
  ring

/-- **Exact 4D Lattice Laplacian Time-Frequency Factorization**:
`4 sin²(p₀ / 2) + Λ = q(Λ)⁻¹ * (1 - 2 q(Λ) cos p₀ + q(Λ)²)` for all `Λ ≥ 0` and `p₀ ∈ ℝ`. -/
theorem maxwellTimeResolvent_factor {Λ : ℝ} (hΛ : 0 ≤ Λ) (p₀ : ℝ) :
    4 * (Real.sin (p₀ / 2)) ^ 2 + Λ =
      (maxwellTimeBase Λ)⁻¹ *
        (1 - 2 * maxwellTimeBase Λ * Real.cos p₀ + (maxwellTimeBase Λ) ^ 2) := by
  have hq_ne : maxwellTimeBase Λ ≠ 0 := ne_of_gt (maxwellTimeBase_pos hΛ)
  have hcos : Real.cos p₀ = 1 - 2 * (Real.sin (p₀ / 2)) ^ 2 := by
    have h2 : p₀ = 2 * (p₀ / 2) := by ring
    conv_lhs => rw [h2, Real.cos_two_mul']
    have hpyth := Real.sin_sq_add_cos_sq (p₀ / 2)
    linarith
  have hsum := maxwellTimeBase_add_inv hΛ
  rw [hcos]
  calc
    4 * (Real.sin (p₀ / 2)) ^ 2 + Λ
        = 2 - 2 * (1 - 2 * (Real.sin (p₀ / 2)) ^ 2) + ((maxwellTimeBase Λ + (maxwellTimeBase Λ)⁻¹) - 2) := by
          rw [hsum]; ring
    _ = (maxwellTimeBase Λ)⁻¹ *
          (1 - 2 * maxwellTimeBase Λ * (1 - 2 * (Real.sin (p₀ / 2)) ^ 2) +
            (maxwellTimeBase Λ) ^ 2) := by
          field_simp [hq_ne]; ring

/-! ## Section 3: Global Continuity and `c₀ r⁻⁴` Lower Bound of the Axial Maxwell Propagator -/

/-- Single-axis lattice momentum eigenvalue `4 sin²(x / 2) ≥ 0`. -/
noncomputable def spatialModeLambda (x : ℝ) : ℝ :=
  4 * (Real.sin (x / 2)) ^ 2

/-- Spatial 3D lattice Laplacian symbol `Λ(p) = ∑_{i=0}^2 4 sin²(p_i / 2) ≥ 0`. -/
noncomputable def spatialSymbol (p : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, spatialModeLambda (p i)

theorem spatialModeLambda_nonneg (x : ℝ) : 0 ≤ spatialModeLambda x := by
  unfold spatialModeLambda; positivity

theorem spatialSymbol_nonneg (p : Fin 3 → ℝ) : 0 ≤ spatialSymbol p :=
  Finset.sum_nonneg fun i _ => spatialModeLambda_nonneg (p i)

theorem continuous_spatialModeLambda : Continuous spatialModeLambda := by
  unfold spatialModeLambda
  exact continuous_const.mul ((Real.continuous_sin.comp (continuous_id.div_const 2)).pow 2)

theorem continuous_spatialSymbol : Continuous spatialSymbol := by
  unfold spatialSymbol
  exact continuous_finsetSum _ fun i _ => continuous_spatialModeLambda.comp (continuous_apply i)

/-- Time-integrated 3D Brillouin-zone integrand for the `(1, 2)`-plaquette free Maxwell axial
propagator at integer time separation `r : ℕ`. -/
noncomputable def freeMaxwellIntegrand (r : ℕ) (p : Fin 3 → ℝ) : ℝ :=
  if spatialSymbol p = 0 then 0
  else
    ((spatialModeLambda (p 0) + spatialModeLambda (p 1)) /
      Real.sqrt (spatialSymbol p * (4 + spatialSymbol p))) *
    (maxwellTimeBase (spatialSymbol p)) ^ r

theorem freeMaxwellIntegrand_nonneg (r : ℕ) (p : Fin 3 → ℝ) :
    0 ≤ freeMaxwellIntegrand r p := by
  unfold freeMaxwellIntegrand
  split_ifs with h0
  · exact le_rfl
  · refine mul_nonneg (div_nonneg ?_ (Real.sqrt_nonneg _))
      (pow_nonneg (le_of_lt (maxwellTimeBase_pos (spatialSymbol_nonneg p))) r)
    exact add_nonneg (spatialModeLambda_nonneg _) (spatialModeLambda_nonneg _)

theorem freeMaxwellIntegrand_le_half_sqrt (r : ℕ) (p : Fin 3 → ℝ) :
    freeMaxwellIntegrand r p ≤ (1 / 2 : ℝ) * Real.sqrt (spatialSymbol p) := by
  unfold freeMaxwellIntegrand
  split_ifs with h0
  · rw [h0, Real.sqrt_zero, mul_zero]
  · have hΛ_pos : 0 < spatialSymbol p :=
      lt_of_le_of_ne (spatialSymbol_nonneg p) (Ne.symm h0)
    have hnum_le : spatialModeLambda (p 0) + spatialModeLambda (p 1) ≤ spatialSymbol p := by
      unfold spatialSymbol
      rw [Fin.sum_univ_three]
      linarith [spatialModeLambda_nonneg (p 2)]
    have hden_ge : 2 * Real.sqrt (spatialSymbol p) ≤
        Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) := by
      have h4 : (2 * Real.sqrt (spatialSymbol p)) ^ 2 ≤
          spatialSymbol p * (4 + spatialSymbol p) := by
        calc
          (2 * Real.sqrt (spatialSymbol p)) ^ 2
              = 4 * (Real.sqrt (spatialSymbol p)) ^ 2 := by ring
          _ = 4 * spatialSymbol p := by rw [Real.sq_sqrt (le_of_lt hΛ_pos)]
          _ ≤ spatialSymbol p * (4 + spatialSymbol p) := by nlinarith
      exact Real.le_sqrt_of_sq_le h4
    have hpow_le : (maxwellTimeBase (spatialSymbol p)) ^ r ≤ 1 :=
      pow_le_one₀ (le_of_lt (maxwellTimeBase_pos (le_of_lt hΛ_pos)))
        (maxwellTimeBase_le_one (le_of_lt hΛ_pos))
    have hsqrt_pos : 0 < Real.sqrt (spatialSymbol p) := Real.sqrt_pos.mpr hΛ_pos
    have hfrac : (spatialModeLambda (p 0) + spatialModeLambda (p 1)) /
        Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) ≤
        (1 / 2 : ℝ) * Real.sqrt (spatialSymbol p) := by
      calc
        (spatialModeLambda (p 0) + spatialModeLambda (p 1)) /
            Real.sqrt (spatialSymbol p * (4 + spatialSymbol p))
            ≤ spatialSymbol p / (2 * Real.sqrt (spatialSymbol p)) := by
              refine div_le_div₀ (le_of_lt hΛ_pos) hnum_le (by positivity) hden_ge
        _ = (Real.sqrt (spatialSymbol p)) ^ 2 / (2 * Real.sqrt (spatialSymbol p)) := by
              rw [Real.sq_sqrt (le_of_lt hΛ_pos)]
        _ = (1 / 2 : ℝ) * Real.sqrt (spatialSymbol p) := by
              field_simp [ne_of_gt hsqrt_pos]
    calc
      ((spatialModeLambda (p 0) + spatialModeLambda (p 1)) /
          Real.sqrt (spatialSymbol p * (4 + spatialSymbol p))) *
          (maxwellTimeBase (spatialSymbol p)) ^ r
          ≤ ((1 / 2 : ℝ) * Real.sqrt (spatialSymbol p)) * 1 :=
            mul_le_mul hfrac hpow_le
              (pow_nonneg (le_of_lt (maxwellTimeBase_pos (le_of_lt hΛ_pos))) r)
              (by positivity)
      _ = (1 / 2 : ℝ) * Real.sqrt (spatialSymbol p) := mul_one _

theorem continuous_freeMaxwellIntegrand (r : ℕ) :
    Continuous (freeMaxwellIntegrand r) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  by_cases h0 : spatialSymbol p₀ = 0
  · rw [ContinuousAt, show freeMaxwellIntegrand r p₀ = 0 by simp [freeMaxwellIntegrand, h0]]
    have hupper : Tendsto (fun p => (1 / 2 : ℝ) * Real.sqrt (spatialSymbol p))
        (𝓝 p₀) (𝓝 0) := by
      have hc : Continuous (fun p => (1 / 2 : ℝ) * Real.sqrt (spatialSymbol p)) :=
        continuous_const.mul (Real.continuous_sqrt.comp continuous_spatialSymbol)
      have hct : Tendsto (fun p => (1 / 2 : ℝ) * Real.sqrt (spatialSymbol p))
          (𝓝 p₀) (𝓝 ((1 / 2 : ℝ) * Real.sqrt (spatialSymbol p₀))) :=
        hc.continuousAt.tendsto
      rwa [h0, Real.sqrt_zero, mul_zero] at hct
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
      (freeMaxwellIntegrand_nonneg r) (freeMaxwellIntegrand_le_half_sqrt r)
  · have hopen : IsOpen { p : Fin 3 → ℝ | spatialSymbol p ≠ 0 } :=
      isOpen_ne_fun continuous_spatialSymbol continuous_const
    let g : (Fin 3 → ℝ) → ℝ := fun p =>
      ((spatialModeLambda (p 0) + spatialModeLambda (p 1)) /
        Real.sqrt (spatialSymbol p * (4 + spatialSymbol p))) *
      (maxwellTimeBase (spatialSymbol p)) ^ r
    have hΛ_pos : 0 < spatialSymbol p₀ :=
      lt_of_le_of_ne (spatialSymbol_nonneg p₀) (Ne.symm h0)
    have hden_ne : Real.sqrt (spatialSymbol p₀ * (4 + spatialSymbol p₀)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (mul_pos hΛ_pos (by linarith)))
    have hq_den_ne : 1 + spatialSymbol p₀ / 2 +
        Real.sqrt (spatialSymbol p₀ * (4 + spatialSymbol p₀)) / 2 ≠ 0 := by
      have := Real.sqrt_nonneg (spatialSymbol p₀ * (4 + spatialSymbol p₀)); linarith
    have hg_contAt : ContinuousAt g p₀ := by
      dsimp only [g]
      unfold maxwellTimeBase
      have c_num : ContinuousAt (fun p : Fin 3 → ℝ =>
          spatialModeLambda (p 0) + spatialModeLambda (p 1)) p₀ :=
        ((continuous_spatialModeLambda.comp (continuous_apply 0)).add
          (continuous_spatialModeLambda.comp (continuous_apply 1))).continuousAt
      have c_sqrt : ContinuousAt (fun p : Fin 3 → ℝ =>
          Real.sqrt (spatialSymbol p * (4 + spatialSymbol p))) p₀ :=
        (Real.continuous_sqrt.comp
          (continuous_spatialSymbol.mul (continuous_const.add continuous_spatialSymbol))).continuousAt
      have c_base : ContinuousAt (fun p : Fin 3 → ℝ =>
          (1 + spatialSymbol p / 2 +
            Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) / 2)⁻¹) p₀ :=
        ((continuousAt_const.add (continuous_spatialSymbol.continuousAt.div_const 2)).add
          (c_sqrt.div_const 2)).inv₀ hq_den_ne
      exact (c_num.div c_sqrt hden_ne).mul (c_base.pow r)
    have heq : freeMaxwellIntegrand r =ᶠ[𝓝 p₀] g := by
      filter_upwards [hopen.mem_nhds h0] with p hp
      simp [freeMaxwellIntegrand, g, hp]
    exact hg_contAt.congr heq.symm

/-- Infinite-lattice 1-color `(1, 2)`-plaquette free Maxwell axial propagator `g(r)` along the
Euclidean time axis at separation `r : ℕ`. -/
noncomputable def freeMaxwellAxialPropagator (r : ℕ) : ℝ :=
  ((2 * Real.pi) ^ (3 : ℕ))⁻¹ *
    ∫ p in Set.Icc (fun _ : Fin 3 => -Real.pi) (fun _ : Fin 3 => Real.pi),
      freeMaxwellIntegrand r p

/-- **Non-Asymptotic `c₀ r⁻⁴` Lower Bound for the 4D Free Maxwell Axial Propagator**:
For every integer separation `r ≥ 1`,
`(exp(-4) / (16 π⁵ √21)) / r⁴ ≤ freeMaxwellAxialPropagator r`. -/
theorem freeMaxwellAxialPropagator_ge_inv_r_pow_four {r : ℕ} (hr : 1 ≤ r) :
    (Real.exp (-4) / (16 * Real.pi ^ (5 : ℕ) * Real.sqrt 21)) / ((r : ℝ) ^ (4 : ℕ)) ≤
      freeMaxwellAxialPropagator r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
  have hrinv_pos : (0 : ℝ) < (r : ℝ)⁻¹ := inv_pos.mpr hr_pos
  have hrinv_le1 : (r : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr_ge1
  let a : Fin 3 → ℝ := ![(2 * (r : ℝ))⁻¹, 0, 0]
  let b : Fin 3 → ℝ := ![(r : ℝ)⁻¹, (r : ℝ)⁻¹, (r : ℝ)⁻¹]
  let BZ : Set (Fin 3 → ℝ) := Set.Icc (fun _ : Fin 3 => -Real.pi) (fun _ : Fin 3 => Real.pi)
  let Br : Set (Fin 3 → ℝ) := Set.Icc a b
  have hpi_ge2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h2rinv_pos : (0 : ℝ) < (2 * (r : ℝ))⁻¹ := inv_pos.mpr (by linarith)
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hs21_pos : (0 : ℝ) < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
  have hBr_sub : Br ⊆ BZ := by
    refine Set.Icc_subset_Icc (fun i => ?_) (fun i => ?_)
    · fin_cases i <;> simp [a] <;> linarith
    · fin_cases i <;> simp [b] <;> linarith
  let c_low : ℝ := (Real.exp (-4) / (Real.pi ^ (2 : ℕ) * Real.sqrt 21)) * (r : ℝ)⁻¹
  have hpointwise : ∀ p ∈ Br, c_low ≤ freeMaxwellIntegrand r p := by
    intro p hp
    rcases hp with ⟨hpa, hpb⟩
    have hp_bounds : ∀ i : Fin 3, 0 ≤ p i ∧ p i ≤ (r : ℝ)⁻¹ := by
      intro i
      fin_cases i
      · exact ⟨le_trans (le_of_lt h2rinv_pos) (hpa 0), hpb 0⟩
      · exact ⟨hpa 1, hpb 1⟩
      · exact ⟨hpa 2, hpb 2⟩
    have hlam_upper : ∀ i : Fin 3, spatialModeLambda (p i) ≤ ((r : ℝ)⁻¹) ^ (2 : ℕ) := by
      intro i
      rcases hp_bounds i with ⟨h0, h1⟩
      have hsin_nn : 0 ≤ Real.sin (p i / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hsin_le : Real.sin (p i / 2) ≤ p i / 2 := Real.sin_le (by linarith)
      unfold spatialModeLambda
      nlinarith
    have hΛ_le : spatialSymbol p ≤ 3 * ((r : ℝ)⁻¹) ^ (2 : ℕ) := by
      unfold spatialSymbol
      rw [Fin.sum_univ_three]
      linarith [hlam_upper 0, hlam_upper 1, hlam_upper 2]
    have hΛ_le3 : spatialSymbol p ≤ 3 := by
      have hsq1 : ((r : ℝ)⁻¹) ^ (2 : ℕ) ≤ 1 := pow_le_one₀ (le_of_lt hrinv_pos) hrinv_le1
      linarith
    have hp0_ge : (2 * (r : ℝ))⁻¹ ≤ p 0 := hpa 0
    have hp0_le : p 0 ≤ (r : ℝ)⁻¹ := hpb 0
    have hsin0_ge : (2 * Real.pi * (r : ℝ))⁻¹ ≤ Real.sin (p 0 / 2) := by
      have hjord := Real.mul_le_sin (x := p 0 / 2) (by linarith [(hp_bounds 0).1]) (by linarith)
      have hlin : (2 * Real.pi * (r : ℝ))⁻¹ ≤ 2 / Real.pi * (p 0 / 2) := by
        have hpi_pos : 0 < Real.pi := Real.pi_pos
        rw [show (2 * Real.pi * (r : ℝ))⁻¹ = (2 * (r : ℝ))⁻¹ / Real.pi by field_simp,
          show 2 / Real.pi * (p 0 / 2) = p 0 / Real.pi by ring]
        exact div_le_div_of_nonneg_right hp0_ge (le_of_lt hpi_pos)
      exact le_trans hlin hjord
    have hlam0_ge : (Real.pi ^ (2 : ℕ) * (r : ℝ) ^ (2 : ℕ))⁻¹ ≤ spatialModeLambda (p 0) := by
      unfold spatialModeLambda
      have hpos_lhs : 0 < (2 * Real.pi * (r : ℝ))⁻¹ := by positivity
      have hsq : ((2 * Real.pi * (r : ℝ))⁻¹) ^ (2 : ℕ) ≤ (Real.sin (p 0 / 2)) ^ (2 : ℕ) :=
        pow_le_pow_left₀ (le_of_lt hpos_lhs) hsin0_ge 2
      calc
        (Real.pi ^ (2 : ℕ) * (r : ℝ) ^ (2 : ℕ))⁻¹
            = 4 * ((2 * Real.pi * (r : ℝ))⁻¹) ^ (2 : ℕ) := by
              field_simp [ne_of_gt Real.pi_pos, ne_of_gt hr_pos]; ring
        _ ≤ 4 * (Real.sin (p 0 / 2)) ^ (2 : ℕ) := by linarith
    have hΛ_pos : 0 < spatialSymbol p := by
      unfold spatialSymbol
      rw [Fin.sum_univ_three]
      have hpos0 : 0 < (Real.pi ^ (2 : ℕ) * (r : ℝ) ^ (2 : ℕ))⁻¹ := by positivity
      linarith [hlam0_ge, spatialModeLambda_nonneg (p 1), spatialModeLambda_nonneg (p 2)]
    have hden_le : Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) ≤
        Real.sqrt 21 * (r : ℝ)⁻¹ := by
      have hprod : spatialSymbol p * (4 + spatialSymbol p) ≤
          (Real.sqrt 21 * (r : ℝ)⁻¹) ^ (2 : ℕ) := by
        calc
          spatialSymbol p * (4 + spatialSymbol p)
              ≤ (3 * ((r : ℝ)⁻¹) ^ (2 : ℕ)) * (4 + 3) :=
                mul_le_mul hΛ_le (by linarith) (by linarith) (by positivity)
          _ = 21 * ((r : ℝ)⁻¹) ^ (2 : ℕ) := by ring
          _ = (Real.sqrt 21) ^ (2 : ℕ) * ((r : ℝ)⁻¹) ^ (2 : ℕ) := by
                rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)]
          _ = (Real.sqrt 21 * (r : ℝ)⁻¹) ^ (2 : ℕ) := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hprod⟩
    have hden_pos : 0 < Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) :=
      Real.sqrt_pos.mpr (mul_pos hΛ_pos (by linarith))
    have hpow_ge : Real.exp (-4) ≤ (maxwellTimeBase (spatialSymbol p)) ^ r := by
      have hsqrt21_le5 : Real.sqrt 21 ≤ 5 := by
        rw [Real.sqrt_le_iff]; norm_num
      have hrinv_sq_le : ((r : ℝ)⁻¹) ^ (2 : ℕ) ≤ (r : ℝ)⁻¹ := by
        nlinarith [hrinv_pos, hrinv_le1]
      have hinv_le : (maxwellTimeBase (spatialSymbol p))⁻¹ ≤ Real.exp (4 * (r : ℝ)⁻¹) := by
        unfold maxwellTimeBase
        rw [inv_inv]
        have hsum_le : 1 + spatialSymbol p / 2 +
            Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) / 2 ≤ 1 + 4 * (r : ℝ)⁻¹ := by
          nlinarith [hΛ_le, hrinv_sq_le, hden_le, hsqrt21_le5, hrinv_pos]
        exact le_trans hsum_le (by linarith [Real.add_one_le_exp (4 * (r : ℝ)⁻¹)])
      have hinv_pos : 0 < (maxwellTimeBase (spatialSymbol p))⁻¹ :=
        inv_pos.mpr (maxwellTimeBase_pos (le_of_lt hΛ_pos))
      have hpow_inv : ((maxwellTimeBase (spatialSymbol p))⁻¹) ^ r ≤ Real.exp 4 := by
        calc
          ((maxwellTimeBase (spatialSymbol p))⁻¹) ^ r
              ≤ (Real.exp (4 * (r : ℝ)⁻¹)) ^ r :=
                pow_le_pow_left₀ (le_of_lt hinv_pos) hinv_le r
          _ = Real.exp ((r : ℝ) * (4 * (r : ℝ)⁻¹)) := (Real.exp_nat_mul _ r).symm
          _ = Real.exp 4 := by congr 1; field_simp [ne_of_gt hr_pos]
      have hqr_pos : 0 < (maxwellTimeBase (spatialSymbol p)) ^ r :=
        pow_pos (maxwellTimeBase_pos (le_of_lt hΛ_pos)) r
      rw [inv_pow] at hpow_inv
      rw [Real.exp_neg]
      have hmul1 : 1 ≤ Real.exp 4 * (maxwellTimeBase (spatialSymbol p)) ^ r := by
        have h := mul_le_mul_of_nonneg_right hpow_inv (le_of_lt hqr_pos)
        rwa [inv_mul_cancel₀ (ne_of_gt hqr_pos)] at h
      exact (inv_le_iff_one_le_mul₀' (Real.exp_pos 4)).mpr hmul1
    unfold freeMaxwellIntegrand
    simp only [ne_of_gt hΛ_pos, ↓reduceIte]
    have hnum_ge : (Real.pi ^ (2 : ℕ) * (r : ℝ) ^ (2 : ℕ))⁻¹ ≤
        spatialModeLambda (p 0) + spatialModeLambda (p 1) :=
      le_trans hlam0_ge (le_add_of_nonneg_right (spatialModeLambda_nonneg (p 1)))
    have hnum_nn : 0 ≤ spatialModeLambda (p 0) + spatialModeLambda (p 1) :=
      add_nonneg (spatialModeLambda_nonneg _) (spatialModeLambda_nonneg _)
    have hfrac_ge : (Real.pi ^ (2 : ℕ) * (r : ℝ) ^ (2 : ℕ))⁻¹ / (Real.sqrt 21 * (r : ℝ)⁻¹) ≤
        (spatialModeLambda (p 0) + spatialModeLambda (p 1)) /
          Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) :=
      div_le_div₀ hnum_nn hnum_ge hden_pos hden_le
    have hfrac_nn : 0 ≤ (spatialModeLambda (p 0) + spatialModeLambda (p 1)) /
        Real.sqrt (spatialSymbol p * (4 + spatialSymbol p)) :=
      div_nonneg hnum_nn (le_of_lt hden_pos)
    calc
      c_low = ((Real.pi ^ (2 : ℕ) * (r : ℝ) ^ (2 : ℕ))⁻¹ / (Real.sqrt 21 * (r : ℝ)⁻¹)) *
          Real.exp (-4) := by
            dsimp only [c_low]
            field_simp [ne_of_gt hpi_pos, ne_of_gt hr_pos, ne_of_gt hs21_pos]
      _ ≤ ((spatialModeLambda (p 0) + spatialModeLambda (p 1)) /
            Real.sqrt (spatialSymbol p * (4 + spatialSymbol p))) *
          (maxwellTimeBase (spatialSymbol p)) ^ r :=
            mul_le_mul hfrac_ge hpow_ge (le_of_lt (Real.exp_pos (-4))) hfrac_nn
  have hint_BZ : IntegrableOn (freeMaxwellIntegrand r) BZ volume :=
    (continuous_freeMaxwellIntegrand r).continuousOn.integrableOn_compact isCompact_Icc
  have hint_Br : IntegrableOn (freeMaxwellIntegrand r) Br volume :=
    hint_BZ.mono_set hBr_sub
  have hvol_Br : (volume Br).toReal = ((r : ℝ) ^ (3 : ℕ))⁻¹ / 2 := by
    dsimp only [Br]
    rw [Real.volume_Icc_pi, Fin.prod_univ_three]
    have hd0 : b 0 - a 0 = (2 * (r : ℝ))⁻¹ := by
      change (r : ℝ)⁻¹ - (2 * (r : ℝ))⁻¹ = (2 * (r : ℝ))⁻¹
      field_simp [ne_of_gt hr_pos]; norm_num
    have hd1 : b 1 - a 1 = (r : ℝ)⁻¹ := by change (r : ℝ)⁻¹ - 0 = _; ring
    have hd2 : b 2 - a 2 = (r : ℝ)⁻¹ := by change (r : ℝ)⁻¹ - 0 = _; ring
    rw [hd0, hd1, hd2, ← ENNReal.ofReal_mul (le_of_lt h2rinv_pos),
      ← ENNReal.ofReal_mul (mul_nonneg (le_of_lt h2rinv_pos) (le_of_lt hrinv_pos)),
      ENNReal.toReal_ofReal (by positivity)]
    field_simp [ne_of_gt hr_pos]
  have hBr_int_ge : (volume Br).toReal * c_low ≤ ∫ p in Br, freeMaxwellIntegrand r p := by
    have hconst : ∫ _p in Br, c_low = (volume Br).toReal * c_low := by
      simp [Measure.real, mul_comm]
    rw [← hconst]
    refine setIntegral_mono_on (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
      hint_Br measurableSet_Icc hpointwise
  have hBZ_int_ge : (∫ p in Br, freeMaxwellIntegrand r p) ≤
      ∫ p in BZ, freeMaxwellIntegrand r p :=
    setIntegral_mono_set hint_BZ
      (Eventually.of_forall fun p => freeMaxwellIntegrand_nonneg r p)
      (Eventually.of_forall hBr_sub)
  unfold freeMaxwellAxialPropagator
  calc
    (Real.exp (-4) / (16 * Real.pi ^ (5 : ℕ) * Real.sqrt 21)) / ((r : ℝ) ^ (4 : ℕ))
        = ((2 * Real.pi) ^ (3 : ℕ))⁻¹ * (((r : ℝ) ^ (3 : ℕ))⁻¹ / 2 * c_low) := by
          dsimp only [c_low]
          field_simp [ne_of_gt hpi_pos, ne_of_gt hr_pos, ne_of_gt hs21_pos]
          norm_num
    _ = ((2 * Real.pi) ^ (3 : ℕ))⁻¹ * ((volume Br).toReal * c_low) := by rw [hvol_Br]
    _ ≤ ((2 * Real.pi) ^ (3 : ℕ))⁻¹ * ∫ p in BZ, freeMaxwellIntegrand r p :=
        mul_le_mul_of_nonneg_left (le_trans hBr_int_ge hBZ_int_ge) (by positivity)

/-! ## Section 4: `𝔰𝔲(N)` Plaquette Quadratic Wick Covariance Lower Bound -/

/-- `𝔰𝔲(N)` (`dim = N² - 1`) free Maxwell quadratic plaquette Wick covariance
`Cov_γ(B'_0, B'_{r e_0}) = ((N² - 1) / 2) * g(r)²`. -/
noncomputable def suNFreeMaxwellWickCovariance (N : ℕ) (r : ℕ) : ℝ :=
  (((N ^ (2 : ℕ) - 1 : ℕ) : ℝ) / 2) * (freeMaxwellAxialPropagator r) ^ (2 : ℕ)

/-- Explicit positive constant in the `𝔰𝔲(N)` free Maxwell `r⁻⁸` lower bound. -/
noncomputable def suNFreeMaxwellWickConst (N : ℕ) : ℝ :=
  (((N ^ (2 : ℕ) - 1 : ℕ) : ℝ) / 2) *
    (Real.exp (-4) / (16 * Real.pi ^ (5 : ℕ) * Real.sqrt 21)) ^ (2 : ℕ)

theorem suNFreeMaxwellWickConst_pos {N : ℕ} (hN : 2 ≤ N) :
    0 < suNFreeMaxwellWickConst N := by
  unfold suNFreeMaxwellWickConst
  have hNsq : 1 ≤ N ^ (2 : ℕ) - 1 := by rw [pow_two]; have := Nat.mul_le_mul hN hN; omega
  have hdim_pos : (0 : ℝ) < ((N ^ (2 : ℕ) - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hNsq
  have hbase_pos : 0 < Real.exp (-4) / (16 * Real.pi ^ (5 : ℕ) * Real.sqrt 21) := by
    have : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
    have : 0 < Real.pi := Real.pi_pos
    positivity
  positivity

/-- **Non-Asymptotic `c_N r⁻⁸` Lower Bound for the 4D `𝔰𝔲(N)` Free Maxwell Plaquette Covariance**:
For all `N : ℕ` (`suNFreeMaxwellWickConst N > 0` when `N ≥ 2`) and all integer separations `r ≥ 1`,
`suNFreeMaxwellWickConst N / r⁸ ≤ suNFreeMaxwellWickCovariance N r`. -/
theorem suNFreeMaxwellWickCovariance_ge_inv_r_pow_eight {N : ℕ}
    {r : ℕ} (hr : 1 ≤ r) :
    suNFreeMaxwellWickConst N / ((r : ℝ) ^ (8 : ℕ)) ≤
      suNFreeMaxwellWickCovariance N r := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hg_ge := freeMaxwellAxialPropagator_ge_inv_r_pow_four hr
  have hlow_pos : 0 < (Real.exp (-4) / (16 * Real.pi ^ (5 : ℕ) * Real.sqrt 21)) /
      ((r : ℝ) ^ (4 : ℕ)) := by
    have : 0 < Real.sqrt 21 := Real.sqrt_pos.mpr (by norm_num)
    have : 0 < Real.pi := Real.pi_pos
    positivity
  have hsq : ((Real.exp (-4) / (16 * Real.pi ^ (5 : ℕ) * Real.sqrt 21)) /
      ((r : ℝ) ^ (4 : ℕ))) ^ (2 : ℕ) ≤ (freeMaxwellAxialPropagator r) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (le_of_lt hlow_pos) hg_ge 2
  have hdim_nn : (0 : ℝ) ≤ ((N ^ (2 : ℕ) - 1 : ℕ) : ℝ) / 2 := by positivity
  unfold suNFreeMaxwellWickConst suNFreeMaxwellWickCovariance
  calc
    (((N ^ (2 : ℕ) - 1 : ℕ) : ℝ) / 2) *
        (Real.exp (-4) / (16 * Real.pi ^ (5 : ℕ) * Real.sqrt 21)) ^ (2 : ℕ) /
        ((r : ℝ) ^ (8 : ℕ))
        = (((N ^ (2 : ℕ) - 1 : ℕ) : ℝ) / 2) *
          (((Real.exp (-4) / (16 * Real.pi ^ (5 : ℕ) * Real.sqrt 21)) /
            ((r : ℝ) ^ (4 : ℕ))) ^ (2 : ℕ)) := by
          field_simp [ne_of_gt hr_pos]
    _ ≤ (((N ^ (2 : ℕ) - 1 : ℕ) : ℝ) / 2) * (freeMaxwellAxialPropagator r) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left hsq hdim_nn

end TruthMines.YangMills4DPlaquetteCorrelationLength
